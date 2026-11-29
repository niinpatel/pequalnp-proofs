import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67042

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [18, 5]⟩, ⟨GateOp.and, [19, 9]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [2, 24]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C := by
  decide

theorem sz : C.size ≤ 20 := by
  decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33489543127 (6 * i.val + j.val)) C := by
  decide

end PEqualNP.Outside.L_meta_67042

theorem PEqualNP.Outside.L_meta_67042 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 20 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33489543127 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67042.C, PEqualNP.Outside.L_meta_67042.mono, PEqualNP.Outside.L_meta_67042.back, PEqualNP.Outside.L_meta_67042.sz, PEqualNP.Outside.L_meta_67042.rep⟩

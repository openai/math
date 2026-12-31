module

public import OAI.Geometry.Langlands.EF.DSLCore

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

instance {w : ℕ} : Bits (BitVec w) where
  pos := Fin w
  bits := Equiv.ofBijective (fun x i => x.getLsbD i.val) (by
    have e : BitVec w ≃ Fin (2^w) :=
      ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    let := Finite.of_equiv _ e.symm
    have h : Function.Injective (fun x : BitVec w => fun i : Fin w => x.getLsbD i.val) :=
      fun _ _ h => BitVec.eq_of_getLsbD_eq (fun i hi => congrFun h ⟨i,hi⟩)
    apply h.bijective_of_nat_card_le
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_fin]
    simp [Nat.card_eq_fintype_card])

@[simp] lemma width_bitVec (w : ℕ) : width (BitVec w) = w := Nat.card_fin w

end OAI.Geometry.Langlands.EF

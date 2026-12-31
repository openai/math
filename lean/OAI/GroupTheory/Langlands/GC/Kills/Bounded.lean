module

public import OAI.GroupTheory.Langlands.GC.Kills
public import OAI.NumberTheory.Langlands.QZ
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Size bound for groups with invariant
-/

public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open AddSubgroup

variable {p : ℕ} [NeZero p] {M : Type} [AddCommGroup M] {i : M →+ QZ}

theorem Kills.bounded (k : Kills p M) (h : Function.Injective i) :
    Finite M ∧ Nat.card M ≤ p := by
  let D := zmultiples (QZ.frac p)
  have c : Nat.card D = p :=
    (Nat.card_zmultiples _).trans (QZ.addOrderOf_frac _ (NeZero.ne _))
  have : Finite D := (Nat.card_pos_iff.mp (c.symm ▸ NeZero.pos p)).2
  have mem (x) : i x ∈ D :=
    let ⟨a,ha⟩ := QZ.eq_zsmul_frac (n := p) (x := i x) (NeZero.ne _)
      (by rw [← map_nsmul,k,map_zero])
    ⟨a,ha.symm⟩
  have inj : Function.Injective (fun x ↦ (⟨i x,mem x⟩ : D)) :=
    fun _ _ e ↦ h (congrArg Subtype.val e)
  exact ⟨Finite.of_injective _ inj,(Nat.card_le_card_of_injective _ inj).trans c.le⟩

omit [NeZero p] in
theorem Kills.generates [Fact p.Prime] (k : Kills p M) (h : Function.Injective i)
    {x : M} (hx : x ≠ 0) :
    Nat.card M = p ∧ ∀ y : M, ∃ a : ℤ, a • x = y := by
  have c : Nat.card (zmultiples x) = p :=
    (Nat.card_zmultiples _).trans (addOrderOf_eq_prime (k _) hx)
  obtain ⟨_,hc⟩ := k.bounded h
  have b : Function.Bijective ((↑) : zmultiples x → M) :=
    Subtype.val_injective.bijective_of_nat_card_le (hc.trans c.ge)
  refine ⟨(Nat.card_eq_of_bijective _ b).symm.trans c,fun y ↦ ?_⟩
  obtain ⟨z,rfl⟩ := b.surjective y
  exact z.2

end OAI.GroupTheory.Langlands.GC

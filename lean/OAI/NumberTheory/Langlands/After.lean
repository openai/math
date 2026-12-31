module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.StepsBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Inverts.Shift
import OAI.NumberTheory.Langlands.StepsRank
import Mathlib.RingTheory.WittVector.Complete

/-! # Modifications of rigidified lattices -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Base change passes to a larger module if every element of the latter
is in the image upon multiplying by a scalar which becomes a unit. -/
lemma IsBC.cofinal {R S M N P : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] {σ : R →+* S}
    (f : M →ₗ[R] N) {g : N →ₛₗ[σ] P} (h : IsBC (g.comp f))
    (hc : ∀ x, ∃ a, IsUnit (σ a) ∧ ∃ y, f y = a • x) : IsBC g := by
  intro Q _ _ e
  obtain ⟨l, hl, hu⟩ := h (e.comp f)
  refine ⟨l, fun x => ?_, fun l' hl' => hu l' (fun y => hl' (f y))⟩
  obtain ⟨a, ha, y, hy⟩ := hc x
  have e' := hl y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hy, map_smulₛₗ, map_smul, map_smulₛₗ] at e'
  exact (LinearEquiv.smulOfUnit ha.unit).injective e'

namespace LatticeModifications
open AG

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]

variable (p R) in
lemma leg_p : Leg (p : WittVector p R) WittVector.constantCoeff where
  regular := by
    rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
    intro x y hxy
    apply Ghost.witt_injective p R
    have h := congrArg (algebraMap (WittVector p R) (Ghost p R))
      (show (p : WittVector p R) * x = p * y from hxy)
    rw [map_mul, map_mul, map_natCast] at h
    exact (Lat.isUnit_p p R).mul_right_inj.mp h
  surjective x := ⟨WittVector.mk p (fun _ => x), rfl⟩
  kernel x := by
    cases subsingleton_or_nontrivial R
    · exact iff_of_true (Subsingleton.elim ..) ⟨0, Subsingleton.elim ..⟩
    have := ZeroCast.charP R p
    change x.coeff 0 = 0 ↔ _
    simpa [Ideal.mem_span_singleton] using
      (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero x 1).symm

namespace Lat

variable (L : Lat p n R) {M : Lat.Sub p n R}

lemma rank_of_inc (hb : IsBC (inc M)) (hp : FiniteProjective (WittVector p R) M) :
    HasRank (WittVector p R) M n := by
  exact HasRank.of_injective (isBC_iff.mp hb) hp
    (by simpa using HasRank.pi (Ghost p R) (Fin n))
    (Ghost.witt_injective p R)

lemma isBC_inc (k : ℕ) (hl : (shrinkBy (k : ℤ) L).sub ≤ M) (hu : M ≤ L.sub) :
    IsBC (inc M) := by
  apply IsBC.cofinal (Submodule.inclusion hl) (shrinkBy (k : ℤ) L).isBC
  intro x
  refine ⟨(p : WittVector p R)^k, ?_, ⟨_, ?_⟩, rfl⟩
  · rw [map_pow, map_natCast]
    exact (isUnit_p ..).pow _
  · exact (mem_transport ..).mpr ⟨_, hu x.property, scale_nat k x.val⟩

/-- The new lattice after modification. -/
def after {r} (h : IsModification (p : WittVector p R) WittVector.constantCoeff r L.sub M) :
    Lat p n R where
  sub := M
  rank := by exact h.hasRank_right (leg_p ..) L.rank
  isBC := by
    apply L.isBC_inc 1 _ h.le
    rw [Nat.cast_one]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_transport ..).mp hx
    rw [scale_one]
    exact h.smul_mem hy

end Lat

end

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
  {R : Type} [CommRing R]

namespace Lat

variable (p n R) in
lemma inverts_p : Inverts (p : WittVector p R) (Vec p n R) := by
  unfold Inverts
  rw [show (fun x : Vec p n R => (p : WittVector p R) • x) = ⇑(scale 1)
    from (funext scale_one).symm]
  exact (scale 1).bijective

lemma vec_eq_scale (i : ℤ) (x : Vec p n R) :
    (inverts_p ..).vec i x = scale i x := by
  let h := inverts_p p n R
  change h.vec i x = _
  induction i using Int.induction_on with
  | zero => rw [Inverts.vec_zero, scale_zero]; rfl
  | succ i ih =>
    rw [add_comm, Inverts.vec_add, scale_add, LinearEquiv.mul_apply,
      ih, Inverts.vec_one, scale_one]
  | pred i ih =>
    apply (h.vec 1).injective
    rw [← Inverts.vec_add, add_sub_cancel, ih, Inverts.vec_one, ← scale_one,
      ← LinearEquiv.mul_apply, ← scale_add, add_sub_cancel]

lemma shift_sub [ZeroCast R p] [PerfectRing R p] (i : ℤ) (L : Lat p n R) :
    (inverts_p ..).shift i L.sub = (shrinkBy i L).sub := by
  ext x : 1
  simp only [Inverts.mem_shift, vec_eq_scale, shrink_def, mem_transport]

end Lat

end LatticeModifications
end OAI.NumberTheory.Langlands

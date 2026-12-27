module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Pond
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tropical constraint via j

For a weight-zero modular unit in a full-level packet, integral
q-coefficients with unit leading term at every marking imply a cyclic
constraint on its value under specialization. The common cyclic
group is dictated by the evaluation of the j-invariant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys

open Esis Esis.Y
open Modular.GF Polynomial
open scoped UpperHalfPlane LaurentSeries

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Radius at level D for the given j-value y. -/
structure Radius (v : Valuation ℂ Γ) (D : ℕ) (y : ℂ) (c : Γ) : Prop where
  pos : 0 < c
  le : c ≤ 1
  scale : v y ≤ c ^ (-(D : ℤ))
  at_lt : c < 1 → v y = c ^ (-(D : ℤ))

lemma exists_radius (v : Valuation ℂ Γ) (D : ℕ) [NeZero D] (y : ℂ) :
    ∃ c, Radius v D y c := by
  rcases le_or_gt (v y) 1 with le | gt
  · exact ⟨1, one_pos, le_rfl, by simpa, fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq y (NeZero.pos D)
  have eq : v z ^ D = v y := by rw [← map_pow, h]
  have lt : 1 < v z := lt_of_not_ge fun lh =>
    gt.not_ge (eq ▸ pow_le_one₀ zero_le lh)
  have he : v y = (v z)⁻¹ ^ (-(D : ℤ)) := by simpa using eq.symm
  exact ⟨_, inv_pos.mpr (one_pos.trans lt), (inv_lt_one_of_one_lt₀ lt).le, he.le, fun _ => he⟩

variable {v : Valuation ℂ Γ} {c : Γ} {D : ℕ} [NeZero D]

/-- Integrality/unit-leading packet hypothesis. -/
def AllGold (v : Valuation ℂ Γ) (f : Shore D) : Prop :=
  ∀ M, Gold v (F.qexp D (Shore.entry M f))

private def ringD (D : ℕ) : Subalgebra ℂ F :=
  F.holRing ⊓ (F.levelField D).toSubalgebra

private def eMap (z : ℍ) : ringD D →ₐ[ℂ] ℂ :=
  (F.eval z).comp (Subalgebra.inclusion (show ringD D ≤ F.holRing from inf_le_left))

private def qMap : ringD D →ₐ[ℂ] ℂ⸨X⸩ :=
  (F.qmap D).comp (Subalgebra.inclusion
    (show ringD D ≤ (F.levelField D).toSubalgebra from inf_le_right))

private def embed (M : Label D) : Shore D →+* ringD D :=
  (Shore.entry M).codRestrict _ (fun f => by
    refine ⟨F.mem_holRing.mpr ?_, Pond.level M (Shore.cast f)⟩
    rw [F.Hol, Shore.mer_entry]
    exact Shore.hol f M)

private lemma e_embed (z : ℍ) (M : Label D) (f : Shore D) :
    eMap z (embed M f) = Shore.eval M z f := by
  change F.mer (Shore.entry M f) z = _
  rw [Shore.mer_entry, Shore.eval_coe]

private lemma q_embed (M : Label D) (f : Shore D) :
    qMap (embed M f) = F.qexp D (Shore.entry M f) := by
  change F.qmap D _ = _
  rw [F.qmap_apply]
  rfl

private def J (D : ℕ) : ringD D := ⟨F.j, F.hol_j, F.level_j.mono (one_dvd D)⟩

private lemma q_J : Good (qMap (J D)) (-(D : ℤ)) := by
  change Good (F.qmap D _) _
  rw [F.qmap_apply]
  change Good (F.qexp D F.j) _
  have h := F.q_j.dilate D
  rw [one_mul] at h
  rw [F.qexp_eq h]
  simpa using F.good_j.dilate D

open Modular Auto in
private lemma polynomial (f : Shore D) (a : ℂ) :
    ∃ P : ℂ[X], aeval (J D) P =
      ∏ M : Label D, (embed M f - algebraMap ℂ (ringD D) a) := by
  let u (M : Label D) := embed M f - algebraMap ℂ (ringD D) a
  let g := ∏ M, u M
  let inc := (ringD D).val
  have hl : (inc g).Level 1 := by
    rw [F.level_one]
    intro γ
    let e := Equiv.mulRight (incl D (Esis.red D γ))
    rw [show inc g = ∏ M, inc (u M) from map_prod _ _ _, map_prod]
    refine Eq.trans ?_ (Equiv.prod_comp e (fun M => inc (u M)))
    refine Finset.prod_congr rfl (fun M _ => ?_)
    simp only [u, map_sub, inc.commutes, AlgEquiv.commutes]
    rw [show F.slash (GQ.int γ) (inc (embed M f)) = inc (embed (e M) f) from
      Pond.slash (Shore.cast f) γ M]
  obtain ⟨P,hP⟩ := F.polynomial hl g.property.1
  refine ⟨P, Subtype.ext ?_⟩
  change inc (aeval (J D) P) = inc g
  rw [← aeval_algHom_apply]
  exact hP

lemma AllGold.alternative {f : Shore D} (hf : AllGold v f)
    (N : Label D) (z : ℍ) (hr : Radius v D (F.j.mer z) c) :
    (c = 1 ∧ v (Shore.eval N z f) ≤ 1) ∨
      ∃ M : Label D, v (Shore.eval N z f) = c ^ (F.qexp D (Shore.entry M f)).order := by
  let a := Shore.eval N z f
  by_contra! bad
  obtain ⟨P,hP⟩ := polynomial f a
  have clear : Clear v c (aeval (qMap (J D)) P) := by
    rw [aeval_algHom_apply, hP, map_prod]
    refine Clear.prod hr.pos _ _ (fun M => ?_)
    rw [map_sub, qMap.commutes, q_embed]
    exact (hf M).clear_sub hr.pos hr.le (bad.2 M) bad.1
  have ord := (q_J (D := D)).order
  apply clear.no_root hr.pos hr.le (Gold.of_good q_J) (by rw [ord]; simp; exact NeZero.pos D)
    (y := F.j.mer z) (by rw [ord]; exact hr.scale) (by rw [ord]; exact hr.at_lt)
  change aeval (eMap z (J D)) P = 0
  rw [aeval_algHom_apply, hP, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ N)
  rw [map_sub, (eMap z).commutes, e_embed, Algebra.algebraMap_self_apply, sub_self]

lemma AllGold.le {f : Shore D} (hf : AllGold v f)
    (N : Label D) (z : ℍ) (hr : Radius v D (F.j.mer z) 1) :
    v (Shore.eval N z f) ≤ 1 := by
  rcases hf.alternative N z hr with h | ⟨M,h⟩
  · exact h.2
  · rw [h, one_zpow]

lemma AllGold.of_inverse {f g : Shore D} (hf : AllGold v f)
    (h : f * g = 1) : AllGold v g := by
  intro M
  have e : F.qexp D (Shore.entry M f) * F.qexp D (Shore.entry M g) = 1 := by
    rw [← q_embed, ← q_embed, ← map_mul, ← map_mul, h, map_one, map_one]
  rw [← inv_eq_of_mul_eq_one_right e]
  exact (hf M).inv

/-- The specialized value under the valuation agrees with raising
the radius to the order at infinity for some marking. -/
theorem AllGold.specialize {f : Shore D} (hf : AllGold v f) (hu : IsUnit f)
    (N : Label D) (z : ℍ) (hr : Radius v D (F.j.mer z) c) :
    ∃ M : Label D, v (Shore.eval N z f) = c ^ (F.qexp D (Shore.entry M f)).order := by
  rcases hf.alternative N z hr with ⟨rfl,h⟩ | h
  · obtain ⟨g,e⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨N, ?_⟩
    rw [one_zpow]
    refine le_antisymm h ?_
    have h' := (hf.of_inverse e).le N z hr
    simpa only [← map_mul, e, map_one] using mul_le_of_le_one_right
      (a := v (Shore.eval N z f)) zero_le h'
  · exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys

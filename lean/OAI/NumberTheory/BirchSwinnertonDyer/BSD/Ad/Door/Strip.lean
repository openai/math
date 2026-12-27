module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Etale.Field

/-!
# Strip algebra
* `Strip.R` PID smooth over K (also ℚ if K finite).
* `Latch.delete` exhibits localization at z.
* `Strip.atPoint` detects equality, units.
* Continuous/analytic families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Polynomial

namespace Strip
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (S : Strip K)

instance : IsDomain S.R := IsLocalization.isDomain_of_le_nonZeroDivisors _
  (powers_le_nonZeroDivisors_of_noZeroDivisors S.ne)

lemma lc_injective : Function.Injective S.lc := IsLocalization.injective _
  (powers_le_nonZeroDivisors_of_noZeroDivisors S.ne)

lemma z_ne : S.z ≠ 0 := fun h => X_ne_zero (S.lc_injective (h.trans (map_zero _).symm))

instance : IsPrincipalIdealRing S.R := by
  constructor
  intro J
  rw [← IsLocalization.map_under (Submonoid.powers S.p) _ J]
  infer_instance

instance : Algebra.Smooth K[X] S.R := Algebra.Smooth.of_isLocalization_Away S.p

instance : Algebra.Smooth K S.R := by
  let : Algebra.Smooth K K[X] :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact Algebra.Smooth.comp _ K[X] _

instance [FiniteDimensional ℚ K] : Algebra.Smooth ℚ S.R := by
  let := Algebra.FormallyEtale.of_isSeparable ℚ K
  let : Algebra.Smooth ℚ K :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact Algebra.Smooth.comp _ K _

instance : CharZero S.R where
  cast_injective m n h := Nat.cast_injective (R := K)
    (S.C.injective (by rw [map_natCast, map_natCast]; exact h))

end Strip

namespace Latch
variable (B : Latch)

lemma delete_lc (q : B.K[X]) : B.delete (B.plus.lc q) = B.minus.lc q :=
  (B.plus.eval_lc ..).trans (B.minus.eval₂_z q)

lemma delete_injective : Function.Injective B.delete := by
  apply (injective_iff_map_eq_zero B.delete).mpr
  intro a ha
  obtain ⟨n,q,hq⟩ := B.plus.surj a
  have hq0 : q = 0 := B.minus.lc_injective (by
    rw [← B.delete_lc, ← hq, map_mul, ha, zero_mul, map_zero])
  rw [hq0, map_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_right (B.plus.unit_lc.pow _).ne_zero

lemma delete_surj (r : B.R) : ∃ (n : ℕ) (a : B.A), r * B.minus.z ^ n = B.delete a := by
  obtain ⟨n,q,hq⟩ := B.minus.surj r
  obtain ⟨u,hu⟩ := B.plus.unit_lc.pow n
  refine ⟨n,B.plus.lc q * ↑u⁻¹,?_⟩
  rw [minus_p] at hq
  rw [map_mul, mul_pow, ← mul_assoc] at hq
  rw [map_mul, B.delete_lc, ← hq, mul_assoc, ← B.delete_lc B.p, ← map_pow B.delete, ← map_mul, ← hu,
    Units.mul_inv, map_one, mul_one]; rfl

lemma delete_loc :
    letI := B.delete.toAlgebra
    IsLocalization.Away B.plus.z B.R := by
  let := B.delete.toAlgebra
  apply IsLocalization.Away.mk
  · change IsUnit (B.delete _)
    rw [delete_z]; exact B.unit_z
  · intro r; change ∃ n : ℕ, ∃ a, r * (B.delete _)^n = B.delete a
    rw [delete_z]; exact B.delete_surj r
  · intro a b h
    exact ⟨0, by rw [B.delete_injective h]⟩

lemma center_eq_zero_iff (a : B.A) : B.center a = 0 ↔ B.plus.z ∣ a := by
  constructor
  · intro ha
    obtain ⟨n,q,hq⟩ := B.plus.surj a
    have h : X ∣ q := by
      suffices q.eval 0 = 0 by simpa using (dvd_iff_isRoot.mpr this)
      have e : B.center (B.plus.lc q) = q.eval 0 := B.plus.eval_lc ..
      rw [← e, ← hq, map_mul, ha, zero_mul]
    rw [← (B.plus.unit_lc.pow n).dvd_mul_right, hq]
    exact map_dvd B.plus.lc h
  · rintro ⟨b,rfl⟩
    rw [map_mul, center_z, zero_mul]

end Latch

lemma isUnit_of_homs {K D : Type*} [Field K] [CommRing D] [Algebra K D]
    [Algebra.FiniteType K D] (σ : K →+* ℂ) (a : D)
    (h : ∀ f : D →+* ℂ, f.comp (algebraMap K D) = σ → f a ≠ 0) : IsUnit a := by
  by_contra ha
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (ha ∘ Ideal.span_singleton_eq_top.mp)
  let := Ideal.Quotient.field I
  let := finite_of_finite_type_of_isJacobsonRing K (D ⧸ I)
  let := σ.toAlgebra
  let g : D ⧸ I →ₐ[K] ℂ := IsAlgClosed.lift
  let f := g.comp (Ideal.Quotient.mkₐ K I)
  refine h f.toRingHom (RingHom.ext fun x => f.commutes x) ?_
  change g (Ideal.Quotient.mk I a) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl)), map_zero]

namespace Strip
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (S : Strip K)

lemma hom_mem {g : S.R →+* ℂ} (hg : g.comp S.C = S.σ) : g S.z ∈ S.U := by
  have := S.unit_hom g
  rw [hg] at this
  exact this.ne_zero

lemma hom_eq {g : S.R →+* ℂ} (hg : g.comp S.C = S.σ) :
    S.atPoint ⟨g S.z, S.hom_mem hg⟩ = g := by
  apply S.ext
  · intro a; rw [atPoint_C, ← hg]; rfl
  · exact S.atPoint_z _

lemma isUnit_iff (a : S.R) : IsUnit a ↔ ∀ x, S.atPoint x a ≠ 0 := by
  refine ⟨fun h x => (h.map _).ne_zero, fun h => isUnit_of_homs S.σ a fun g hg => ?_⟩
  rw [← S.hom_eq hg]; exact h _

lemma infinite_U : S.U.Infinite := by simpa using S.finite_compl.infinite_compl

lemma finite_zero {r : S.R} (hr : r ≠ 0) : {x | S.atPoint x r = 0}.Finite := by
  obtain ⟨n,q,hq⟩ := S.surj r
  have hqn : q ≠ 0 := by
    apply mt (congrArg S.lc)
    rw [map_zero, ← hq]
    exact mul_ne_zero hr (S.unit_lc.pow n).ne_zero
  have h := _root_.Polynomial.finite_setOfPred_isRoot (p := q.map S.σ) (map_ne_zero hqn)
  apply (h.preimage (Set.injOn_of_injective Subtype.val_injective)).subset
  intro x hx
  change (q.map S.σ).eval (x : ℂ) = 0
  rw [eval_map, ← S.atPoint_lc x, ← hq, map_mul, show S.atPoint x r = 0 from hx, zero_mul]

lemma eq_of_atPoint {a b : S.R} (h : ∀ x, S.atPoint x a = S.atPoint x b) : a = b := by
  by_contra ha
  let := S.infinite_U.to_subtype
  exact Set.infinite_univ ((S.finite_zero (sub_ne_zero.mpr ha)).subset fun x _ =>
    show S.atPoint x (a-b) = 0 by rw [map_sub, h, sub_self])

lemma induction {P : S.R → Prop} (C : ∀ a, P (S.C a)) (z : P S.z)
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P a → P b → P (a*b))
    (inv : ∀ u : (S.R)ˣ, P u → P ↑(u⁻¹)) (r : S.R) : P r := by
  have pow (a : S.R) (ha : P a) (n : ℕ) : P (a^n) := by
    induction n with
    | zero => rw [pow_zero, ← S.C.map_one]; exact C _
    | succ n ih => rw [pow_succ]; exact mul _ _ ih ha
  have pol (q : K[X]) : P (S.lc q) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add _ _ hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, lc_C, map_pow]
      exact mul _ _ (C a) (pow _ z n)
  obtain ⟨n,q,hq⟩ := S.surj r
  obtain ⟨u,hu⟩ := S.unit_lc.pow n
  have hi := inv u (by rw [hu]; exact pow _ (pol _) n)
  have := mul _ _ (pol q) hi
  rwa [← hq, ← hu, mul_assoc, Units.mul_inv, mul_one] at this

lemma unitInv (u : S.Rˣ) (g : S.R →+* ℂ) : g ↑(u⁻¹) = (g u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

lemma continuous_hom {T : Type*} [TopologicalSpace T] {f : T → S.R →+* ℂ} {x : T}
    (hC : ∀ a, ContinuousAt (fun t => f t (S.C a)) x)
    (hz : ContinuousAt (fun t => f t S.z) x)
    (r : S.R) : ContinuousAt (fun t => f t r) x := by
  induction r using S.induction with
  | C a => exact hC a
  | z => exact hz
  | add a b ha hb => simpa only [map_add] using! ha.add hb
  | mul a b ha hb => simpa only [map_mul] using! ha.mul hb
  | inv u hu =>
    simp only [unitInv]
    exact hu.inv₀ ((u.isUnit.map (f x)).ne_zero)

lemma analytic_hom {f : ℂ → S.R →+* ℂ} {x : ℂ}
    (hC : ∀ a, AnalyticAt ℂ (fun t => f t (S.C a)) x)
    (hz : AnalyticAt ℂ (fun t => f t S.z) x)
    (r : S.R) : AnalyticAt ℂ (fun t => f t r) x := by
  induction r using S.induction with
  | C a => exact hC a
  | z => exact hz
  | add a b ha hb => simpa only [map_add] using! ha.add hb
  | mul a b ha hb => simpa only [map_mul] using! ha.mul hb
  | inv u hu =>
    simp only [unitInv]
    exact hu.inv ((u.isUnit.map (f x)).ne_zero)

lemma continuous_atPoint_apply (r : S.R) : Continuous (fun x => S.atPoint x r) :=
  continuous_iff_continuousAt.mpr fun _ =>
    S.continuous_hom (by intro; simp; fun_prop) (by simp; fun_prop) r

lemma analytic_atPoint_apply {f : ℂ → S.U} {x : ℂ}
    (h : AnalyticAt ℂ (fun t => (f t : ℂ)) x) (r : S.R) :
    AnalyticAt ℂ (fun t => S.atPoint (f t) r) x :=
  S.analytic_hom (f := fun t => S.atPoint (f t)) (by intro; simp; fun_prop) (by simpa using h) r

end Strip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door

module

public import OAI.NumberTheory.Langlands.BZ.CartanShell
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.Combinatorics.Langlands.Orthant.Polynomial
import OAI.Combinatorics.Langlands.Orthant.Sum
import OAI.NumberTheory.Langlands.BZ.SquareUnitary
import OAI.NumberTheory.Langlands.SmRep.Fixed
import OAI.NumberTheory.Langlands.SmRep.Dual

/-!
# From polynomial tails to L^p coefficients

Criterion: on each maximal Jacquet module the action of a raw ray step
satisfies a polynomial with roots in the open convergence disc.
Cartan gaps give a multivariate sequence. Unipotent contraction in each
coordinate makes the polynomial relation a tail recurrence, uniformly in
the other coordinates; then the orthant lemma gives weighted summability.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Langlands.MGL Langlands.FiniteRS _root_.MeasureTheory
open scoped Pointwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : ℕ}

local notation "G" => MGL n K
local notation "D" => centerDomain K n

open Polynomial
variable {p : ℝ} {π : SmRep (MGL n K)} {χ : LocalChar K}

/-- Annihilating polynomials for unnormalized Jacquet action along each ray,
with strict pole bound. -/
def RayBounds (π : SmRep (MGL n K)) (p : ℝ) : Prop :=
  ∀ a b : ℕ, ∀ h : a + b = n, 0 < a → 0 < b → ∃ P : ℂ[X], P ≠ 0 ∧
    (∀ v : π, jacquetProj a b h π (aeval (π.ρ (ray a b h (uniformizer K))) P v) = 0) ∧
    ∀ z, P.IsRoot z → ‖z‖ ^ p < cost K a b ^ 2

open Combinatorics.Langlands.Orthant

private lemma rec_face (hs : RayBounds π p) (l : π.dual) (v : π) (i : Fin n) :
    Rec i {z | ‖z‖ ^ p < borelDelta (avec K (step i))}
      ((positiveCone n).indicator (fun r => π.eval l (π.ρ (tor K r) v))) := by
  classical
  rcases (cut_le i).eq_or_lt with hi|hi
  · exact .tail ⟨1,fun r hr => Set.indicator_of_notMem
      (fun h => (lt_of_lt_of_le zero_lt_one hr).ne' (h.2 i hi)) _⟩
  let e := Nat.add_sub_of_le (cut_le i)
  obtain ⟨P,hP,hj,hz⟩ := hs _ _ e (cut_pos i) (Nat.sub_pos_of_lt hi)
  have hd : borelDelta (avec K (step i)) = cost K (cut i) (n-cut i) ^ 2 := by
    simpa [step_eq_single] using delta_single K i e 1
  rw [hd]
  let S : Set (Grid n) := {r | ∀ j, j ≠ i → 0 ≤ r j ∧ (cut j = n → r j = 0)}
  have hc (r : Grid n) (hr : 0 ≤ r i) : r ∈ positiveCone n ↔ r ∈ S := by
    refine ⟨fun h j _ => ⟨h.1 j,h.2 j⟩, fun h => ⟨?_,?_⟩⟩
    · intro j
      by_cases he : j = i
      · subst j; exact hr
      exact (h j he).1
    · exact fun j hn => (h j (fun g => hi.ne ((congrArg cut g).symm.trans hn))).2 hn
  have hm (r : Grid n) : r + step i ∈ S ↔ r ∈ S := by
    unfold S
    simp only [Set.mem_ofPred,Pi.add_apply]
    congr! 2 with j h
    rw [step_other h,add_zero]
  let T := π.ρ (ray _ _ e (uniformizer K))
  let F (r) := if r ∈ S then (π.eval l).comp (π.ρ (tor K r)) else 0
  have ht (r w) : F r (T w) = F (r + step i) w := by
    simp only [F, hm]
    split
    · rw [tor_add,step_eq_single,tor_single K i e,zpow_one,LinearMap.comp_apply,
        LinearMap.comp_apply,SmRep.ρ_mul]
      rfl
    · rfl
  rw [← add_sub_cancel (fun r => F r v) ((positiveCone n).indicator _)]
  refine Rec.add_tail (rec_of_aeval T F ht hP hz v ?_) ?_
  · obtain ⟨N,hN⟩ := eval_tor_zero e (hj v) l
    refine ⟨max 0 N,fun r hr => ?_⟩
    dsimp only [F]
    split
    · rename_i h
      have hh := (hc r (le_trans (le_max_left ..) hr)).mpr h
      simpa only [map_one,one_mul,T, LinearMap.comp_apply] using hN r hh.1 (le_trans (le_max_right ..) hr) 1
    · rfl
  · refine ⟨0,fun r hr => ?_⟩
    rw [Pi.sub_apply,sub_eq_zero]
    simp only [Set.indicator,hc r hr,F]
    split <;> rfl

lemma RayBounds.summable (hs : RayBounds π p) (hp : 1 ≤ p) (l : π.dual) (v : π) :
    Summable (fun r : positiveCone n =>
      ‖π.eval l (π.ρ (tor K r) v)‖ ^ p * (borelDelta (avec K r.val))⁻¹) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let f := (positiveCone n).indicator (fun r => π.eval l (π.ρ (tor K r) v))
  let w (r : Grid n) : ℂ := ((borelDelta (avec K r) ^ (-p⁻¹) : ℝ) : ℂ)
  have hw (z : ℂ) (r) : ‖z * w r‖ ^ p = ‖z‖ ^ p * (borelDelta (avec K r))⁻¹ := by
    have hd := borelDelta_pos (avec K r)
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    simp only [w, Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hd.le, neg_mul, inv_mul_cancel₀ hp0.ne', Real.rpow_neg_one]
  have hu : Summable (fun r => f r * w r) := by
    refine summable_weight _ ?_ (rec_face hs l v) _ (fun i => w (step i)) ?_ ?_
    · refine fun i => ⟨-1,fun r hr => Set.indicator_of_notMem (fun h => ?_) _⟩
      exact (show ¬(0:ℤ) ≤ -1 by decide) (le_trans (h.1 i) hr)
    · intro i x
      dsimp only [w]
      rw [add_comm,avec_add,map_mul,Real.mul_rpow (borelDelta_pos _).le (borelDelta_pos _).le,
        Complex.ofReal_mul]
    · intro i z hz
      rw [← Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one hp0,
        Real.one_rpow,hw, ← div_eq_mul_inv, div_lt_one (borelDelta_pos _)]
      exact hz
  have hu' : Summable (fun r => ‖f r * w r‖ ^ p) := by
    apply hu.norm.of_norm_bounded_eventually
    filter_upwards [hu.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_self_of_le_one (norm_nonneg _) hr.le hp
  refine (hu'.subtype _).congr fun r => ?_
  rw [Function.comp_apply, hw]
  simp [f, r.property]

lemma RayBounds.hasLp [MeasurableSpace K] [BorelSpace K]
    (hs : RayBounds π p) (hp : 1 ≤ p) (hc : HasCentral π χ) (hu : χ.IsUnitary)
    (μ : Measure G) [μ.IsHaarMeasure] : HasLpCoefficients π μ p := by
  intro v l
  let f (g) := ‖π.eval l (π.ρ g v)‖ ^ p
  have hf : Continuous f := (continuous_coeff l v).norm.rpow_const
    (fun _ => Or.inr (zero_le_one.trans hp))
  apply IntegrableOn.mono_set _ shell_cover
  have hK := isCompact_maxK n K
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun r => hf.continuousOn.integrableOn_compact (isCompact_shell hK _)) ?_
  obtain ⟨C,hC,hvol⟩ := upper_shell μ
  let L := (π.dual.finite_image_ρ l hK).toFinset
  let V := (π.finite_image_ρ v hK).toFinset
  let B (z : π.dual × π) (r : positiveCone n) := ‖π.eval z.1 (π.ρ (tor K r) z.2)‖ ^ p
  let M r := ∑ z ∈ L ×ˢ V, B z r
  have hb (z r) : 0 ≤ B z r := Real.rpow_nonneg (norm_nonneg _) _
  have hS : Summable (fun r => M r * (C * (borelDelta (avec K r.val))⁻¹)) := by
    simp only [M, Finset.sum_mul]
    refine summable_sum fun z _ => ?_
    simp_rw [mul_left_comm _ C]
    exact (hs.summable hp z.1 z.2).mul_left C
  apply hS.of_norm_bounded
  intro r
  have hv : μ.real (shell (maxK n K) r) ≤ C * (borelDelta (avec K r.val))⁻¹ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol _ r.property.1)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le (inv_nonneg.mpr (borelDelta_pos _).le)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (Finset.sum_nonneg fun z _ => hb z r))
  apply norm_setIntegral_le_of_norm_le_const (isCompact_shell hK _).measure_lt_top
  intro g hg
  rw [norm_norm, Real.norm_of_nonneg (show 0 ≤ f g from Real.rpow_nonneg (norm_nonneg _) _)]
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_shell.mp hg
  have hL : π.dual.ρ x⁻¹ l ∈ L :=
    (Set.Finite.mem_toFinset _).mpr ⟨_,(maxK n K).inv_mem hx,rfl⟩
  have hV : π.ρ y v ∈ V := (Set.Finite.mem_toFinset _).mpr ⟨_,hy,rfl⟩
  refine le_trans ?_ (Finset.single_le_sum (fun z _ => hb z r) (Finset.mk_mem_product hL hV))
  dsimp only [f,B]
  rw [← norm_coeff_core hc hu,SmRep.eval_ρ,inv_inv,SmRep.ρ_mul, SmRep.ρ_mul]

end OAI.NumberTheory.Langlands.BZ

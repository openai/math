module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingFlux
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The residue criterion

Vanishing via flux, with one residue at infinity.
Uses the regularized kernel zbar/(1+|z|²); only its qualitative properties
are needed, no computation of any integrals.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

namespace EmbeddingLaw
open MeasureTheory Set
open scoped ComplexOrder

variable {p : ℂ →L[ℝ] ℝ} {W V : ℂ → ℂ} {c : ℂ} {l : Filter ℂ}

lemma Quiet.add (hw : Quiet p W c l) (hv : Quiet p V c l) :
    Quiet p (fun z => W z + V z) c l := by
  obtain ⟨f, hf, ha, he⟩ := hw
  obtain ⟨g, hg, hb, hd⟩ := hv
  refine ⟨fun z => f z + g z, (hf.and hg).mono fun z h => h.1.add h.2, ?_, ?_⟩
  · simpa using ha.add hb
  have h := he.add hd
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hf, hg] with z hz hz'
  rw [dd_add _ (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))]
  ring

lemma Quiet.congr (hw : Quiet p W c l) (he : W =ᶠ[l] V) : Quiet p V c l := by
  obtain ⟨f, hf, ha, hb⟩ := hw
  refine ⟨f, hf, ha, hb.congr' ?_⟩
  filter_upwards [he] with z hz
  rw [hz]

lemma Quiet.small (h : Tendsto (fun z => W z * (z - c)) l (𝓝 0)) : Quiet p W c l :=
  ⟨fun _ => 0, .of_forall fun _ => contDiffAt_const, by simp [tendsto_const_nhds], by simpa [dd_const]⟩

lemma Quiet.dp (hs : ∀ᶠ z in l, ContDiffAt ℝ ∞ W z)
    (hp : Tendsto (fun z => p (W z)) l (𝓝 0)) : Quiet p (∂ₚ W) c l :=
  ⟨W, hs, hp, by simp [tendsto_const_nhds]⟩

lemma Quiet.holo (hs : ∀ᶠ z in l, ContDiffAt ℝ ∞ W z)
    (hh : ∀ᶠ z in l, DifferentiableAt ℂ W z) : Quiet p (∂ₚ W) c l := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := p.toLinearMap) (by norm_num)
  rw [Ne, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨v, hv, hn⟩ := h
  change p v = 0 at hv
  let g := fun z => v⁻¹ * W z
  let f := fun z => v * (g z + star (g z))
  refine (Quiet.dp (W := f) ?_ ?_).congr ?_
  · filter_upwards [hs] with z hz
    have hg : ContDiffAt ℝ ∞ g z := contDiffAt_const.mul hz
    exact contDiffAt_const.mul (hg.add (smooth_star hg))
  · refine tendsto_const_nhds.congr fun z => ?_
    dsimp only [f]
    rw [mul_comm, mul_real _ (by rw [star_add, star_star, add_comm]), hv, mul_zero]
  · filter_upwards [hh] with z hz
    have hol : DifferentiableAt ℂ g z := (differentiableAt_const _).mul hz
    have hg := hol.restrictScalars ℝ
    dsimp only [f]
    rw [dd_const_mul _ (hg.fun_add hg.star), dd_add _ hg hg.star, dd_star, Bool.not_false, dm_zero hol]
    simp [g, dd_const_mul _ (hz.restrictScalars ℝ), hn]

def denom (z : ℂ) : ℂ := star z * z + 1
def reg (z : ℂ) : ℂ := star z * (denom z)⁻¹

lemma denom_cast (z : ℂ) : denom z = ((‖z‖ ^ 2 + 1 : ℝ) : ℂ) := by
  rw [denom, ofReal_add, ofReal_one, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]; rfl

lemma denom_ne (z : ℂ) : denom z ≠ 0 := by
  rw [denom_cast, ofReal_ne_zero]
  positivity

lemma denom_sm (z : ℂ) : ContDiffAt ℝ ∞ denom z :=
  ((smooth_star contDiffAt_id).mul contDiffAt_id).add contDiffAt_const

lemma reg_sm (z : ℂ) : ContDiffAt ℝ ∞ reg z :=
  (smooth_star contDiffAt_id).mul ((denom_sm z).inv (denom_ne z))

lemma dm_star_id (z : ℂ) : ∂ₘ (fun x => star x) z = 1 := by
  rw [dd_star (f := fun x => x), Bool.not_true, dp_deriv (hasDerivAt_id' z), star_one]

lemma dm_denom (z : ℂ) : ∂ₘ denom z = z := by
  have h : DifferentiableAt ℝ (fun x => x) z := differentiableAt_id
  unfold denom
  rw [dd_add _ (h.star.fun_mul h) (differentiableAt_const _), dd_const, dd_mul _ h.star h,
    dm_star_id, dm_zero (f := fun x => x) differentiableAt_id]
  ring

lemma dm_reg (z : ℂ) : ∂ₘ reg z = ((denom z) ^ 2)⁻¹ := by
  have h : (fun x => reg x * denom x) = fun x => star x :=
    funext fun x => by rw [reg, mul_assoc, inv_mul_cancel₀ (denom_ne x), mul_one]
  have hh := dd_mul true ((reg_sm z).differentiableAt (by simp))
    ((denom_sm z).differentiableAt (by simp))
  rw [h, dm_star_id, dm_denom] at hh
  rw [← one_div, eq_div_iff (pow_ne_zero _ (denom_ne z)), sq, ← mul_assoc,
    ← (sub_eq_of_eq_add hh)]
  have hv : reg z * denom z = star z := congrFun h z
  rw [sub_mul, one_mul, mul_right_comm, hv, denom]
  ring

lemma reg_tail (r : ℂ) : Quiet p (fun z => r * reg z - r / z) 0 (cocompact ℂ) := by
  have h : Tendsto (fun z => (denom z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    have h : Tendsto (fun z => ‖z‖ ^ 2 + 1) (cocompact ℂ) atTop :=
      ((tendsto_pow_atTop (by decide)).comp tendsto_norm_cocompact_atTop).atTop_add tendsto_const_nhds
    simpa only [Pi.inv_apply, ofReal_inv, ofReal_zero, denom_cast] using h.inv_tendsto_atTop.ofReal
  apply Quiet.small
  replace h := h.const_mul (-r)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [isCompact_singleton.compl_mem_cocompact (s := {(0 : ℂ)})] with z hz
  rw [sub_zero, sub_mul, div_mul_cancel₀ _ hz, reg]
  have := denom_ne z
  field_simp
  rw [denom]
  ring

/-- Under these boundary asymptotics with residue r, if the flux density
and residue project to nonnegative numbers, both projections vanish. -/
lemma score {s : Set ℂ} {r : ℂ}
    (hf : sᶜ.Finite)
    (hw : ∀ z ∈ s, ContDiffAt ℝ ∞ W z)
    (hq : ∀ c ∉ s, Quiet p W c (𝓝[≠] c))
    (hi : Quiet p (fun z => W z + r / z) 0 (cocompact ℂ))
    (hp : ∀ z ∈ s, 0 ≤ p (∂ₘ W z))
    (hr : 0 ≤ p r) :
    p r = 0 ∧ ∀ z ∈ s, p (∂ₘ W z) = 0 := by
  let F := fun z => W z + r * reg z
  have sm z : ContDiffAt ℝ ∞ (fun x => r * reg x) z := contDiffAt_const.mul (reg_sm z)
  have hd z (hz : z ∈ s) : ∃ a : ℝ, 0 < a ∧ p (∂ₘ F z) = p (∂ₘ W z) + a * p r := by
    refine ⟨((‖z‖ ^ 2 + 1)^2)⁻¹, by positivity, ?_⟩
    dsimp only [F]
    rw [dd_add _ ((hw z hz).differentiableAt (by simp)) ((sm z).differentiableAt (by simp)),
      dd_const_mul _ ((reg_sm z).differentiableAt (by simp)), dm_reg, map_add, denom_cast,
      ← ofReal_pow, ← ofReal_inv, mul_comm r, ← real_smul, map_smul, smul_eq_mul]

  have hv z (hz : z ∈ s) : p (∂ₘ F z) = 0 := by
    refine vanishes hf (fun x hx => (hw x (not_not.mp hx)).add (sm x)) ?_ ?_ ?_ (not_not.mpr hz)
    · intro x hx
      obtain ⟨a, ha, he⟩ := hd x (not_not.mp hx)
      rw [he]
      exact add_nonneg (hp x (not_not.mp hx)) (mul_nonneg ha.le hr)
    · intro c hc
      refine (hq c hc).add (.small ?_)
      have h := ((sm c).continuousAt.tendsto.mul (tendsto_id.sub_const c))
      rw [sub_self, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · refine (hi.add (reg_tail r)).congr (.of_forall fun z => ?_)
      dsimp only [F]
      ring
  have e z (hz : z ∈ s) : p (∂ₘ W z) = 0 ∧ p r = 0 := by
    obtain ⟨a, ha, he⟩ := hd z hz
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hp z hz) (mul_nonneg ha.le hr)).mp
      (he.symm.trans (hv z hz))
    exact ⟨h1, (mul_eq_zero.mp h2).resolve_left ha.ne'⟩
  obtain ⟨z, hz⟩ := hf.exists_notMem
  exact ⟨(e z (not_not.mp hz)).2, fun x hx => (e x hx).1⟩

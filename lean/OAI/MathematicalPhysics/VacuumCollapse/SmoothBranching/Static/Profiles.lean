module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Radial profiles of the static metric

The ordinary coordinates can be singular (at Scri, and in log mass at
the flat limit). We won't solve the implicit equation for `r` directly;
instead nonsingular dimensionless profiles (`profF`, `profL`) suffice.
Here we give their domain bounds, smoothness, and identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Filter _root_.Set Topology Raw
open scoped _root_.ContDiff FastInstances

/-! ## The elementary inverse function -/
namespace Raw

section Root

variable {a b x : ℝ}

private lemma log_bound (hx : x ∈ Icc (1/4) 4) : |Real.log x| ≤ 3 := by
  have h : 0 < x := by rarith [hx.1]
  have hi : x⁻¹ ≤ 4 := by rarith [one_div_le_one_div_of_le (by rarith) hx.1]
  apply abs_le.mpr
  exact ⟨by rarith [Real.one_sub_inv_le_log_of_pos h, hi],
    by rarith [Real.log_le_sub_one_of_pos h, hx.2]⟩

lemma err_bound (ha : |a| ≤ 1/1000) (hx : x ∈ Icc (1/4) 4) :
    -(3/1000) ≤ a * Real.log x ∧ a * Real.log x ≤ 3/1000 := by
  apply abs_le.mp
  rw [abs_mul]
  rarith [mul_le_mul ha (log_bound hx) (abs_nonneg _) (by rarith)]

private def fn (a x : ℝ) := x + a * Real.log x

private lemma fn_deriv (a : ℝ) (hx : 0 < x) :
    HasDerivAt (fn a) (1 + a * x⁻¹) x :=
  (hasDerivAt_id' x).add ((Real.hasDerivAt_log hx.ne').const_mul a)

private lemma fn_deriv_pos (ha : -(1/1000) ≤ a) (hx : 1/4 ≤ x) :
    0 < 1 + a * x⁻¹ := by
  have h : 0 < x := by rarith [hx]
  rarith [ha * inv_pos.mpr h, one_div_le_one_div_of_le (by rarith) hx]

private lemma fn_cont (a : ℝ) : ContinuousOn (fn a) (Icc (1/4) 4) :=
  fun _ hx => (fn_deriv a (by rarith [hx.1])).continuousAt.continuousWithinAt

private lemma fn_mono (ha : -(1/1000) ≤ a) :
    StrictMonoOn (fn a) (Icc (1/4) 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) (fn_cont _) fun x hx => ?_
  have hl := (interior_subset hx).1
  rw [(fn_deriv _ (by rarith [hl])).deriv]
  exact fn_deriv_pos ha hl

def RootRange (a b : ℝ) : Prop := |a| < 1/1000 ∧ b ∈ Ioo (2/5) 3

lemma RootRange.spec (h : RootRange a b) :
    root a b ∈ Ioo (1/4) 4 ∧ root a b + a * Real.log (root a b) = b := by
  have hle : (1/4:ℝ) ≤ 4 := by rarith
  have hlo : 1/4 + a * Real.log (1/4) < b := by
    rarith [h.2.1, err_bound h.1.le (left_mem_Icc.mpr hle)]
  have hhi : b < 4 + a * Real.log 4 := by
    rarith [h.2.2, err_bound h.1.le (right_mem_Icc.mpr hle)]
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo hle (fn_cont a) (show b ∈ _ from ⟨hlo,hhi⟩)
  exact Classical.epsilon_spec (p := fun x => x ∈ Ioo (1/4) 4 ∧ fn a x = b) ⟨x,hx,he⟩

lemma RootRange.err (h : RootRange a b) :
    b - 3/1000 ≤ root a b ∧ root a b ≤ b + 3/1000 := by
  have he := err_bound h.1.le (Ioo_subset_Icc_self h.spec.1)
  constructor <;> rarith [he, h.spec.2]

lemma RootRange.eventually (h : RootRange a b) :
    ∀ᶠ p in 𝓝 (a,b), RootRange p.1 p.2 :=
  ((continuous_fst.abs).continuousAt.eventually (gt_mem_nhds h.1)).and
    (continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds h.2))

lemma root_zero (hb : b ∈ Ioo (2/5) 3) : root 0 b = b := by
  have h : RootRange 0 b := ⟨by norm_num, hb⟩
  rarith [h.spec.2]

/-- Scalar wrapper around implicit function theorem. -/
private lemma scalar_ift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : E} {x d : ℝ} {f : E × ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f (p,x)) (hd : HasDerivAt (fun x => f (p,x)) d x)
    (hn : d ≠ 0) :
    ∃ g, ContDiffAt ℝ ∞ g p ∧ g p = x ∧ ∀ᶠ q in 𝓝 p, f (q, g q) = f (p,x) := by
  have hi : (fderiv ℝ f (p,x) ∘L .inr ℝ E ℝ).IsInvertible := by
    have h1 := ((hf.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)).unique hd.hasFDerivAt
    rw [h1]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hn), rfl⟩
  have hp : (∞:ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, hf.contDiffAt_implicitFunction hp hi, hf.implicitFunction_apply_self hp hi,
    hf.eventually_apply_implicitFunction hp hi⟩

lemma RootRange.cd (h : RootRange a b) :
    ContDiffAt ℝ ∞ (Function.uncurry root) (a,b) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p => fn p.1.1 p.2 - p.1.2
  let x := root a b
  have hx : x ∈ Ioo (1/4) 4 := h.spec.1
  have h0 : 0 < x := by rarith [hx.1]
  have hf : ContDiffAt ℝ ∞ f ((a,b),x) :=
    (contDiffAt_snd.add (contDiffAt_fst.fst.mul
      (contDiffAt_snd.log h0.ne'))).sub contDiffAt_fst.snd
  have hd := fn_deriv_pos (abs_lt.mp h.1).1.le hx.1.le
  obtain ⟨g, hg, hgx, he⟩ := scalar_ift hf ((fn_deriv a h0).sub_const _) hd.ne'
  rw [show f ((a,b),x) = 0 from sub_eq_zero.mpr h.spec.2] at he
  apply hg.congr_of_eventuallyEq
  rw [← hgx] at hx
  filter_upwards [he, h.eventually, hg.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)]
    with p hp hp' hx'
  exact (fn_mono (abs_lt.mp hp'.1).1.le).injOn (Ioo_subset_Icc_self hp'.spec.1)
    (Ioo_subset_Icc_self hx') (hp'.spec.2.trans (sub_eq_zero.mp hp).symm)

end Root

/-! ## Bounds -/

variable {v : ℝ}

lemma entropy_zero : entropy 0 = 0 := by rw [entropy, neg_zero, zero_mul]

lemma entropy_cont : Continuous entropy := Real.continuous_negMulLog

lemma entropy_sqrt (hv : 0 ≤ v) : entropy v ≤ √v := by
  rcases hv.eq_or_lt with he | hv
  · rw [← he, entropy_zero, Real.sqrt_zero]
  have hs := Real.sqrt_pos.mpr hv
  have hi := inv_pos.mpr hs
  have hh := Real.log_le_sub_one_of_pos (div_pos hi (show (0:ℝ) < 2 by rarith))
  rw [Real.log_div hi.ne' (by rarith), Real.log_inv, Real.log_sqrt hv.le] at hh
  have h : -Real.log v ≤ (√v)⁻¹ := by
    rarith [hh, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by rarith)]
  unfold entropy
  rarith [hv * h, Real.sq_sqrt hv.le * ((√v)⁻¹), mul_inv_cancel₀ hs.ne' * (√v)]

/-- Small dimensionless mass argument. -/
def Tiny (v : ℝ) : Prop := 0 ≤ v ∧ v ≤ 1/10000

namespace Tiny

lemma entropy_bounds (hv : Tiny v) : 0 ≤ entropy v ∧ entropy v ≤ 1/100 :=
  ⟨Real.negMulLog_nonneg hv.1 (by rarith [hv.2]),
    (entropy_sqrt hv.1).trans ((Real.sqrt_le_left (by rarith)).mpr (by rarith [hv.2]))⟩

lemma abs_bound (hv : Tiny v) : |v| < 1/1000 := by
  rw [abs_of_nonneg hv.1]
  rarith [hv.2]

lemma one_sub_pos (hv : Tiny v) : 0 < 1 - v := by rarith [hv.2]

lemma one_sub_quarter_pos (hv : Tiny v) : 0 < 1 - v / 4 := by rarith [hv.2]

lemma sq_bounds (hv : Tiny v) :
    1 ≤ (1 + v/4)^2 ∧ (1 + v/4)^2 ≤ 1001/1000 := by
  exact ⟨by rarith [hv.1, sq_nonneg v], by rarith [hv.2, hv.1 * hv.2]⟩

lemma tort_bounds (hv : Tiny v) :
    997/1000 ≤ tort v (entropy v) ∧ tort v (entropy v) ≤ 1014/1000 := by
  have hi : (1 + v/4)^2 - v ∈ Icc (1/4) 4 :=
    ⟨by rarith [hv.2,hv.sq_bounds], by rarith [hv.1,hv.sq_bounds]⟩
  have herr := err_bound hv.abs_bound.le hi
  unfold tort
  constructor <;> rarith [herr, hv.entropy_bounds, hv.sq_bounds]

lemma alpha_bounds (hv : Tiny v) : 1 ≤ alpha v ∧ alpha v ≤ 1001/1000 := by
  unfold alpha
  rw [le_div_iff₀ hv.one_sub_quarter_pos, div_le_iff₀ hv.one_sub_quarter_pos]
  have hn : 0 ≤ 1 + v/4 := by rarith [hv.1]
  exact ⟨by rarith [hv.sq_bounds.1 * hn, hv.1],
    by rarith [hv.2, hv.1 * hv.2, sq_nonneg v * hv.2]⟩

lemma F_range (hv : Tiny v) : RootRange v (tort v (entropy v) / 2 - entropy v - v) :=
  ⟨hv.abs_bound,
    by rarith [hv.tort_bounds, hv.entropy_bounds, hv.2],
    by rarith [hv.tort_bounds, hv.entropy_bounds, hv.1]⟩

lemma F_denom_pos (hv : Tiny v) :
    0 < v + root v (tort v (entropy v) / 2 - entropy v - v) := by
  rarith [hv.F_range.spec.1.1, hv.1]

lemma profF_bounds (hv : Tiny v) : profF v (entropy v) ∈ Ioo (19/10) (21/10) := by
  refine ⟨?_, ?_⟩
  · rw [profF, ← one_div, lt_div_iff₀ hv.F_denom_pos]
    rarith [hv.F_range.err, hv.tort_bounds, hv.entropy_bounds]
  · rw [profF, ← one_div, div_lt_iff₀ hv.F_denom_pos]
    rarith [hv.F_range.err, hv.tort_bounds, hv.entropy_bounds]

variable {Y : ℝ}

lemma Y_abs (hv : Tiny v) (hY : Y ∈ Ioo (-1/4) (9/4)) : |v*Y| < 1/1000 :=
  abs_lt.mpr ⟨by rarith [hv.1 * hY.1, hv.2], by rarith [hv.1 * hY.2, hv.2]⟩

lemma one_sub_Y_pos (hv : Tiny v) (hY : Y ∈ Ioo (-1/4) (9/4)) : 0 < 1-v*Y := by
  rarith [(abs_lt.mp (hv.Y_abs hY)).2]

private lemma L_target (hv : Tiny v) (hY : Y ∈ Ioo (-1/4) (9/4)) :
    1-v*Y + Y * (tort v (entropy v) / 2 + v * Real.log (1-v*Y)) ∈ Ioo (85/100) (22/10) := by
  let a := tort v (entropy v) / 2 + v * Real.log (1-v*Y)
  have hh := abs_lt.mp (hv.Y_abs hY)
  have he := err_bound hv.abs_bound.le (x := 1-v*Y) ⟨by rarith [hh], by rarith [hh]⟩
  have hlo : 0 ≤ a := by unfold a; rarith [he,hv.tort_bounds]
  have hhi : a ≤ 51/100 := by unfold a; rarith [he,hv.tort_bounds]
  change 1 - v*Y + Y*a ∈ _
  exact ⟨by rarith [hhi, hlo * hY.1, hh], by rarith [hhi, hlo * hY.2, hh]⟩

lemma L_range (hv : Tiny v) (hY : Y ∈ Ioo (-1/4) (9/4)) :
    RootRange (v*Y) (1-v*Y + Y * (tort v (entropy v) / 2 + v * Real.log (1-v*Y))) :=
  ⟨hv.Y_abs hY, Ioo_subset_Ioo (by rarith) (by rarith) (hv.L_target hY)⟩

lemma profL_bounds (hv : Tiny v) (hY : Y ∈ Ioo (-1/4) (9/4)) :
    profL v (entropy v) Y ∈ Ioo (4/5) (9/4) := by
  obtain ⟨hl,hu⟩ := hv.L_target hY
  have he := (hv.L_range hY).err
  have habs := abs_lt.mp (hv.Y_abs hY)
  unfold profL
  exact ⟨by rarith [hl, he, habs], by rarith [hu, he, habs]⟩

lemma lap_bounds (hv : Tiny v) (hY : Y ∈ Ioo (-1/4) (9/4)) {l : ℝ} (hl : 4/5 < l) :
    alpha v * (1 - v * Y / l) / (1 - v * Y) ∈ Ioo (99/100) (101/100) := by
  have hla : 0 < l := by rarith [hl]
  have hh := abs_lt.mp (hv.Y_abs hY)
  have h₁ : -(2/1000) < v * Y / l := (lt_div_iff₀ hla).mpr (by rarith [hl, hh])
  have h₂ : v * Y / l < 2/1000 := (div_lt_iff₀ hla).mpr (by rarith [hl, hh])
  have hn : 0 < alpha v := by rarith [hv.alpha_bounds]
  exact ⟨(lt_div_iff₀ (hv.one_sub_Y_pos hY)).mpr (by rarith [hn * h₂, hv.alpha_bounds, hh]),
    (div_lt_iff₀ (hv.one_sub_Y_pos hY)).mpr (by rarith [hn * h₁, hv.alpha_bounds, hh])⟩

end Tiny

lemma profL_scri (v w : ℝ) : profL v w 0 = 1 := by
  simp only [profL, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
  exact root_zero ⟨by rarith, by rarith⟩

end Raw

variable {m : ℝ} {x : V 3} {p : V 4}

lemma make_F_flat (x : V 3) : F 0 x = 2 := by
  have hh : root 0 2⁻¹ = 2⁻¹ := root_zero ⟨by rarith, by rarith⟩
  simp [F,z,entropy_zero,profF,tort,hh]

lemma make_L_flat (hp : Zone 0 p) : L 0 p = 1 + p 0 / 2 := by
  have hh : root 0 (1 + p 0 / 2) = 1 + p 0 / 2 :=
    root_zero ⟨by rarith [hp.2.1], by rarith [hp.2.2]⟩
  simpa [L,z,entropy_zero,profL,tort,div_eq_mul_inv] using hh

lemma make_lap_flat (p : V 4) : lap 0 p = 1 := by simp [lap, z, alpha]

lemma Outer.tiny (hx : Outer m x) : Tiny (z m x) :=
  ⟨div_nonneg (by rarith [hx.1]) hx.rad_pos.le,
    (div_le_iff₀ hx.rad_pos).mpr (by rarith [hx.2])⟩

lemma Outer.F_bounds (hx : Outer m x) : F m x ∈ Ioo (19/10) (21/10) :=
  hx.tiny.profF_bounds

lemma Outer.F_pos (hx : Outer m x) : 0 < F m x := by rarith [hx.F_bounds.1]

lemma Outer.alpha_pos (hx : Outer m x) : 0 < alpha (z m x) := by
  rarith [hx.tiny.alpha_bounds]

lemma Zone.L_bounds (hp : Zone m p) : L m p ∈ Ioo (4/5) (9/4) :=
  hp.outer.tiny.profL_bounds hp.2

lemma Zone.L_pos (hp : Zone m p) : 0 < L m p := by rarith [hp.L_bounds.1]

lemma Zone.lap_bounds (hp : Zone m p) : lap m p ∈ Ioo (99/100) (101/100) :=
  hp.outer.tiny.lap_bounds hp.2 hp.L_bounds.1

lemma Zone.lap_pos (hp : Zone m p) : 0 < lap m p := by rarith [hp.lap_bounds.1]

lemma make_L_scri (h0 : p 0 = 0) : L m p = 1 := by rw [L, h0, profL_scri]

lemma Outer.bottom_zone (hx : Outer m x) : Zone m (bottom m x) := by
  rw [Zone, sp_bottom, bottom_zero]
  exact ⟨hx, Ioo_subset_Ioo (by rarith) (by rarith) hx.F_bounds⟩

/-! ## Smooth dependence through mass zero -/

lemma mass_cont : Continuous massPar :=
  continuous_id'.prodMk (entropy_cont.comp (continuous_const.mul continuous_id'))

namespace SmoothMass

variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : ℝ → E → G} {q : E}

lemma via {φ : (ℝ × ℝ) × E → G} (hc : ContDiffAt ℝ ∞ φ (massPar m, q))
    (he : ∀ᶠ a in 𝓝 (m, q), φ (massPar a.1, a.2) = f a.1 a.2) : SmoothMass f m q := by
  refine ⟨⟨_, hc, he⟩, ?_⟩
  have hp : TendsCAt ∞ (𝓝 m) (fun m q => (massPar m, q)) (fun q => (massPar m,q)) q :=
    (tendsCAt_const mass_cont.continuousAt).prodMk tendsCAt_id
  exact (hp.andThen hc.tendsCAt).congr (by rwa [← nhds_prod_eq])
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he)

lemma tendsto (hf : SmoothMass f m q) :
    Tendsto (fun a => f a.1 a.2) (𝓝 (m,q)) (𝓝 (f m q)) := by
  rw [nhds_prod_eq]
  exact hf.tends.tendsto

lemma congr {g : ℝ → E → G} (hf : SmoothMass f m q)
    (h : ∀ᶠ a in 𝓝 (m,q), f a.1 a.2 = g a.1 a.2) : SmoothMass g m q := by
  obtain ⟨_, hc, he⟩ := hf.factor
  exact via hc ((he.and h).mono fun _ h' => h'.1.trans h'.2)

lemma mass : SmoothMass (fun m (_ : E) => m) m q :=
  via contDiffAt_fst.fst (Eventually.of_forall fun _ => rfl)

lemma mass_entropy : SmoothMass (fun m (_ : E) => entropy (2*m)) m q :=
  via contDiffAt_fst.snd (Eventually.of_forall fun _ => rfl)

lemma fixed {g : E → G} (hc : ContDiffAt ℝ ∞ g q) :
    SmoothMass (fun _ => g) m q :=
  via (hc.comp (massPar m,q) contDiffAt_snd) (Eventually.of_forall fun _ => rfl)

lemma const (c : G) : SmoothMass (fun _ (_ : E) => c) m q := fixed contDiffAt_const

@[elab_without_expected_type]
lemma andThen {g : ℝ → G → H} (hf : SmoothMass f m q) (hg : SmoothMass g m (f m q)) :
    SmoothMass (fun m q => g m (f m q)) m q := by
  obtain ⟨φ, hc, he⟩ := hf.factor
  obtain ⟨ψ, hc', he'⟩ := hg.factor
  have hφ : φ (massPar m,q) = f m q := he.self_of_nhds
  rw [← hφ] at hc'
  refine via (hc'.comp (massPar m,q) (f := fun a => (a.1, φ a)) (contDiffAt_fst.prodMk hc)) ?_
  filter_upwards [he, (continuousAt_fst.prodMk_nhds hf.tendsto).eventually he'] with a h h'
  change ψ (massPar a.1, φ _) = _
  rw [h]
  exact h'

lemma prodMk {g : ℝ → E → H} (hf : SmoothMass f m q) (hg : SmoothMass g m q) :
    SmoothMass (fun m q => (f m q, g m q)) m q := by
  obtain ⟨_, hc, he⟩ := hf.factor
  obtain ⟨_, hc', he'⟩ := hg.factor
  exact via (hc.prodMk hc') ((he.and he').mono fun _ h => Prod.ext h.1 h.2)

lemma map (hf : SmoothMass f m q) (u : G → H) (hc : ContDiffAt ℝ ∞ u (f m q)) :
    SmoothMass (fun m q => u (f m q)) m q :=
  hf.andThen (fixed hc)

lemma smul {g : ℝ → E → ℝ} (hg : SmoothMass g m q) (hf : SmoothMass f m q) :
    SmoothMass (fun m q => g m q • f m q) m q :=
  (hg.prodMk hf).map (fun a => a.1 • a.2) (contDiffAt_fst.smul contDiffAt_snd)

lemma add {g : ℝ → E → G} (hf : SmoothMass f m q) (hg : SmoothMass g m q) :
    SmoothMass (fun m q => f m q + g m q) m q :=
  (hf.prodMk hg).map (fun a => a.1 + a.2) (contDiffAt_fst.add contDiffAt_snd)

lemma sub {g : ℝ → E → G} (hf : SmoothMass f m q) (hg : SmoothMass g m q) :
    SmoothMass (fun m q => f m q - g m q) m q :=
  (hf.prodMk hg).map (fun a => a.1 - a.2) (contDiffAt_fst.sub contDiffAt_snd)

lemma neg (hf : SmoothMass f m q) : SmoothMass (fun m q => -f m q) m q :=
  hf.map (fun a => -a) contDiffAt_id.neg

variable {a b : ℝ → E → ℝ}

lemma mul (ha : SmoothMass a m q) (hb : SmoothMass b m q) :
    SmoothMass (fun m q => a m q * b m q) m q :=
  ha.smul hb

lemma div (ha : SmoothMass a m q) (hb : SmoothMass b m q) (hn : b m q ≠ 0) :
    SmoothMass (fun m q => a m q / b m q) m q :=
  (ha.prodMk hb).map (fun p => p.1 / p.2) (contDiffAt_fst.div contDiffAt_snd hn)

lemma inv (ha : SmoothMass a m q) (hn : a m q ≠ 0) :
    SmoothMass (fun m q => (a m q)⁻¹) m q :=
  ha.map (fun x => x⁻¹) (contDiffAt_id.inv hn)

lemma pow (ha : SmoothMass a m q) (n : ℕ) :
    SmoothMass (fun m q => a m q ^ n) m q :=
  ha.map (fun x => x ^ n) (contDiffAt_id.pow n)

lemma log (ha : SmoothMass a m q) (hn : a m q ≠ 0) :
    SmoothMass (fun m q => Real.log (a m q)) m q :=
  ha.map Real.log (contDiffAt_id.log hn)

lemma sqrt (ha : SmoothMass a m q) (hn : a m q ≠ 0) :
    SmoothMass (fun m q => √(a m q)) m q :=
  ha.map Real.sqrt (contDiffAt_id.sqrt hn)

lemma root_op (ha : SmoothMass a m q) (hb : SmoothMass b m q)
    (hn : RootRange (a m q) (b m q)) :
    SmoothMass (fun m q => root (a m q) (b m q)) m q :=
  (ha.prodMk hb).map _ hn.cd

lemma star_op (ha : SmoothMass a m q) (hn : a m q - 2*m ≠ 0) :
    SmoothMass (fun m q => star m (a m q)) m q := by
  have hd : SmoothMass (fun m (_ : E) => 2*m) m q := (const 2).mul mass
  exact (ha.add (hd.mul ((ha.sub hd).log hn))).add mass_entropy

end SmoothMass

lemma Raw.entropy_div (a b : ℝ) :
    entropy (a / b) = (entropy a + a * Real.log b) / b := by
  by_cases hb : b = 0
  · rw [hb, div_zero, entropy_zero, div_zero]
  by_cases ha : a = 0
  · simp [ha, entropy_zero]
  rw [entropy, entropy, Real.log_div ha hb]
  rarith

open SmoothMass (mass mass_entropy fixed)

lemma Outer.rad_smooth (hx : Outer m x) : SmoothMass (fun _ => rad) m x :=
  fixed (contDiffAt_rad hx.ne_zero)

lemma Outer.z_smooth (hx : Outer m x) : SmoothMass z m x :=
  ((SmoothMass.const 2).mul mass).div hx.rad_smooth hx.rad_pos.ne'

lemma Outer.w_smooth (hx : Outer m x) :
    SmoothMass (fun m x => entropy (z m x)) m x := by
  simp only [z, entropy_div]
  exact (mass_entropy.add (((SmoothMass.const 2).mul mass).mul
    (hx.rad_smooth.log hx.rad_pos.ne'))).div hx.rad_smooth hx.rad_pos.ne'

lemma Outer.tort_smooth (hx : Outer m x) :
    SmoothMass (fun m x => tort (z m x) (entropy (z m x))) m x := by
  have hz := hx.z_smooth
  have ha := ((SmoothMass.const 1).add (hz.div (.const 4) (by rarith))).pow 2
  have hn : (1 + z m x / 4)^2 - z m x ≠ 0 := by
    rarith [hx.tiny.sq_bounds, hx.tiny.2]
  exact (ha.add (hz.mul ((ha.sub hz).log hn))).add hx.w_smooth

lemma Outer.F_smooth (hx : Outer m x) : SmoothMass F m x := by
  have hz := hx.z_smooth
  have hb := ((hx.tort_smooth.div (.const 2) (by rarith)).sub hx.w_smooth).sub hz
  exact (hz.add (hz.root_op hb hx.tiny.F_range)).inv hx.tiny.F_denom_pos.ne'

lemma Outer.alpha_smooth (hx : Outer m x) :
    SmoothMass (fun m x => alpha (z m x)) m x := by
  have h := hx.z_smooth.div (.const 4) (by rarith)
  exact (((SmoothMass.const 1).add h).pow 3).div ((SmoothMass.const 1).sub h)
    hx.tiny.one_sub_quarter_pos.ne'

lemma sp_smooth : SmoothMass (fun _ => sp) m p := fixed contDiff_sp.contDiffAt

lemma Y_smooth : SmoothMass (fun _ (p : V 4) => p 0) m p := fixed (contDiffAt_apply ..)

lemma Zone.L_smooth (hp : Zone m p) : SmoothMass L m p := by
  have hs := sp_smooth (m := m) (p := p)
  have hz := hs.andThen hp.outer.z_smooth
  have ha := hz.mul Y_smooth
  have hd := (SmoothMass.const 1).sub ha
  have hlog := hd.log (hp.outer.tiny.one_sub_Y_pos hp.2).ne'
  have ht := (hs.andThen hp.outer.tort_smooth).div (.const 2) (by rarith)
  have hb := hd.add (Y_smooth.mul (ht.add (hz.mul hlog)))
  exact ha.add (ha.root_op hb (hp.outer.tiny.L_range hp.2))

lemma Zone.lap_smooth (hp : Zone m p) : SmoothMass lap m p := by
  have hs := sp_smooth (m := m) (p := p)
  have ha := (hs.andThen hp.outer.z_smooth).mul Y_smooth
  have hn := (SmoothMass.const 1).sub (ha.div hp.L_smooth hp.L_pos.ne')
  exact ((hs.andThen hp.outer.alpha_smooth).mul hn).div ((SmoothMass.const 1).sub ha)
    (hp.outer.tiny.one_sub_Y_pos hp.2).ne'

/-! ## Isotropic and areal radius

Both radii carry a sign (negative beyond Scri).
-/

namespace Raw

def A (m ρ : ℝ) : ℝ := m / (2 * ρ)

def H (m R : ℝ) : ℝ := 1 - 2*m/R

def GoodIso (m ρ : ℝ) : Prop := |m| / 2 < |ρ|

def GoodR (m R : ℝ) : Prop := R ≠ 0 ∧ 0 < H m R

variable {ρ R c : ℝ}

lemma mul_A (hρ : ρ ≠ 0) : 2 * ρ * A m ρ = m :=
  mul_div_cancel₀ _ (mul_ne_zero (by rarith) hρ)

lemma mul_H (hR : R ≠ 0) : R * H m R = R - 2*m := by
  unfold H; rarith [mul_div_cancel₀ (2*m) hR]

lemma A_scale (hc : c ≠ 0) : A (c*m) (c*ρ) = A m ρ := by
  rw [A, A, mul_left_comm (2:ℝ) c, mul_div_mul_left _ _ hc]

lemma H_scale (hc : c ≠ 0) : H (c*m) (c*R) = H m R := by
  rw [H, H, mul_left_comm (2:ℝ) c, mul_div_mul_left _ _ hc]

lemma areal_eq (m ρ : ℝ) : areal m ρ = ρ * (1 + A m ρ)^2 := rfl

lemma isoRadius_eq (m R : ℝ) :
    isoRadius m R = R * ((1 + √(H m R)) / 2)^2 := rfl

lemma areal_scale (hc : c ≠ 0) : areal (c*m) (c*ρ) = c * areal m ρ := by
  rw [areal_eq, areal_eq, A_scale hc, mul_assoc]

lemma isoRadius_scale (hc : c ≠ 0) :
    isoRadius (c*m) (c*R) = c * isoRadius m R := by
  rw [isoRadius_eq, isoRadius_eq, H_scale hc, mul_assoc]

lemma goodIso_iff (hρ : ρ ≠ 0) : GoodIso m ρ ↔ |A m ρ| < 1 := by
  rw [GoodIso, A, abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2 by rarith),
    div_lt_iff₀ (by rarith), div_lt_iff₀ (by rarith [abs_pos.mpr hρ])]
  constructor <;> intro h <;> rarith [h]

namespace GoodIso

lemma ne (h : GoodIso m ρ) : ρ ≠ 0 :=
  abs_pos.mp (lt_of_le_of_lt (by rarith [abs_nonneg m]) h)

lemma pair (h : GoodIso m ρ) : -1 < A m ρ ∧ A m ρ < 1 :=
  abs_lt.mp ((goodIso_iff h.ne).mp h)

lemma plus (h : GoodIso m ρ) : 0 < 1 + A m ρ := by rarith [h.pair]

lemma minus (h : GoodIso m ρ) : 0 < 1 - A m ρ := by rarith [h.pair]

lemma one_sub_sq (h : GoodIso m ρ) : 0 < 1 - A m ρ ^ 2 := by
  rarith [h.plus * h.minus]

lemma areal_ne (h : GoodIso m ρ) : areal m ρ ≠ 0 :=
  mul_ne_zero h.ne (pow_ne_zero _ h.plus.ne')

lemma areal_pos (h : GoodIso m ρ) (hρ : 0 < ρ) : 0 < areal m ρ :=
  mul_pos hρ (pow_pos h.plus _)

lemma H_areal (h : GoodIso m ρ) :
    H m (areal m ρ) = ((1 - A m ρ)/(1 + A m ρ))^2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero _ h.plus.ne')]
  apply mul_left_cancel₀ h.ne
  rw [mul_left_comm, ← areal_eq, mul_comm, mul_H h.areal_ne, areal_eq]
  rarith [mul_A (m := m) h.ne]

lemma areal_good (h : GoodIso m ρ) : GoodR m (areal m ρ) := by
  refine ⟨h.areal_ne, ?_⟩
  rw [h.H_areal]
  exact pow_pos (div_pos h.minus h.plus) _

lemma iso_areal (h : GoodIso m ρ) : isoRadius m (areal m ρ) = ρ := by
  rw [isoRadius_eq, h.H_areal, Real.sqrt_sq (div_pos h.minus h.plus).le]
  have hh : (1 + (1 - A m ρ) / (1 + A m ρ)) / 2 = 1 / (1 + A m ρ) := by
    rw [eq_div_iff h.plus.ne']
    rarith [mul_div_cancel₀ (1 - A m ρ) h.plus.ne']
  rw [hh, areal_eq, mul_assoc, ← mul_pow, mul_div_cancel₀ _ h.plus.ne', one_pow, mul_one]

end GoodIso

lemma isoRadius_pos (hR : 0 < R) : 0 < isoRadius m R :=
  mul_pos hR (pow_pos (by rarith [Real.sqrt_nonneg (1 - 2*m/R)]) _)

namespace GoodR

lemma ne (h : GoodR m R) : R ≠ 0 := h.1

lemma pos (h : GoodR m R) : 0 < H m R := h.2

lemma sq_pos (h : GoodR m R) : 0 < √(H m R) := Real.sqrt_pos.mpr h.pos

lemma star_ne (h : GoodR m R) : R - 2*m ≠ 0 := by
  rw [← mul_H h.ne]
  exact mul_ne_zero h.ne h.pos.ne'

lemma bound (h : GoodR m R) (hR : 0 < R) : 2*m < R := by
  rw [← sub_pos, ← mul_H h.ne]
  exact mul_pos hR h.pos

lemma iso_ne (h : GoodR m R) : isoRadius m R ≠ 0 := by
  rw [isoRadius_eq]
  exact mul_ne_zero h.ne (pow_ne_zero _ (by rarith [h.sq_pos]))

lemma A_iso (h : GoodR m R) :
    A m (isoRadius m R) * (1 + √(H m R)) = 1 - √(H m R) := by
  apply mul_left_cancel₀ (mul_ne_zero h.ne (show 1 + √(H m R) ≠ 0 by rarith [h.sq_pos]))
  have ha := mul_A (m := m) h.iso_ne
  rw [isoRadius_eq] at ha ⊢
  rarith [ha, Real.sq_sqrt h.pos.le * R, mul_H (m := m) h.ne]

lemma iso_good (h : GoodR m R) : GoodIso m (isoRadius m R) := by
  rw [goodIso_iff h.iso_ne, abs_lt]
  have hh : 0 < 1 + √(H m R) := by rarith [h.sq_pos]
  constructor <;> apply (mul_lt_mul_iff_left₀ hh).mp <;> rarith [h.A_iso, h.sq_pos]

lemma areal_iso (h : GoodR m R) : areal m (isoRadius m R) = R := by
  have hh : ((1 + √(H m R)) / 2) * (1 + A m (isoRadius m R)) = 1 := by
    rarith [h.A_iso]
  rw [areal_eq]
  nth_rw 1 [isoRadius_eq]
  rw [mul_assoc, ← mul_pow, hh, one_pow, mul_one]

end GoodR

/-! ### Ordinary derivatives -/

lemma d_A (m : ℝ) (hρ : ρ ≠ 0) : HasDerivAt (A m) (-(A m ρ) / ρ) ρ := by
  have he : -(A m ρ) / ρ = (0 * (2 * ρ) - m * (2 * 1)) / (2 * ρ)^2 := by
    rw [div_eq_div_iff hρ (pow_ne_zero _ (mul_ne_zero (by rarith) hρ))]
    rarith [mul_A (m := m) hρ * ρ]
  rw [he]
  exact (hasDerivAt_const _ _).div ((hasDerivAt_id' ρ).const_mul 2)
    (mul_ne_zero (by rarith) hρ)

lemma d_areal (m : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (areal m) (1 - A m ρ ^ 2) ρ := by
  have hd := (hasDerivAt_id' ρ).mul (((d_A m hρ).const_add 1).pow 2)
  norm_num at hd
  refine hd.congr_deriv ?_
  rarith [mul_div_cancel₀ (-(A m ρ)) hρ * (1 + A m ρ)]

lemma GoodR.d_star (h : GoodR m R) :
    HasDerivAt (star m) (H m R)⁻¹ R := by
  have id' := hasDerivAt_id' R
  have hd := (id'.add (((id'.sub_const _).log h.star_ne).const_mul (2*m))).add_const
    (entropy (2*m))
  refine hd.congr_deriv ?_
  apply mul_right_cancel₀ h.star_ne
  have hi := inv_mul_cancel₀ h.pos.ne'
  rarith [mul_div_cancel₀ (1:ℝ) h.star_ne * m, mul_H (m := m) h.ne * (H m R)⁻¹, hi * R]

lemma good_of_gt (hm : 0 ≤ m) (hR : 2*m < R) : GoodR m R := by
  have hr : 0 < R := by rarith [hm,hR]
  exact ⟨hr.ne', sub_pos.mpr ((div_lt_iff₀ hr).mpr (by rarith [hR]))⟩

lemma star_mono (hm : 0 ≤ m) : StrictMonoOn (star m) (Ioi (2*m)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ h => (good_of_gt hm h).d_star.continuousAt.continuousWithinAt
  intro R hR
  have h := good_of_gt hm (interior_subset hR)
  rw [h.d_star.deriv]
  exact inv_pos.mpr h.pos

/-! ## Tortoise normalization -/

lemma star_normalize {v : ℝ} (hc : c ≠ 0) (hv : c * v = 2*m) (hne : R - v ≠ 0) :
    star m (c*R) = c * (R + v * Real.log (R - v) + entropy v) := by
  have he := entropy_div (2*m) c
  rw [show 2*m / c = v by rw [← hv, mul_div_cancel_left₀ _ hc]] at he
  rw [eq_div_iff hc] at he
  rw [star, show c*R - 2*m = c*(R-v) by rarith [hv], Real.log_mul hc hne]
  rarith [he, hv * Real.log (R-v)]

lemma star_scale (hc : c ≠ 0) (hne : R - 2*m ≠ 0) :
    star (c*m) (c*R) = c * star m R :=
  star_normalize hc (by rarith) hne

lemma star_flat (R : ℝ) : star 0 R = R := by simp [star, entropy_zero]

lemma areal_flat (ρ : ℝ) : areal 0 ρ = ρ := by simp [areal]

lemma isoRadius_flat (R : ℝ) : isoRadius 0 R = R := by norm_num [isoRadius]

end Raw

lemma ret_flat (x : V 3) : ret 0 x = -rad x := by rw [ret, star_flat, areal_flat]

namespace Outer

lemma iso_good (hx : Outer m x) : GoodIso m (rad x) := by
  rw [GoodIso, abs_of_pos hx.rad_pos, abs_of_nonneg hx.1]
  rarith [hx.1,hx.2]

lemma areal_bound (hx : Outer m x) : 2*m < areal m (rad x) :=
  hx.iso_good.areal_good.bound (hx.iso_good.areal_pos hx.rad_pos)

lemma ret_smooth (hx : Outer m x) : SmoothMass ret m x := by
  have hr := hx.rad_smooth
  have ha := mass.div ((SmoothMass.const 2).mul hr) (by rarith [hx.rad_pos])
  have hR := hr.mul (((SmoothMass.const 1).add ha).pow 2)
  exact (hR.star_op hx.iso_good.areal_good.star_ne).neg

lemma ret_scale (hx : Outer m x) {c : ℝ} (hc : 0 < c) :
    ret (c*m) (c • x) = c * ret m x := by
  rw [ret, ret, rad_smul, abs_of_pos hc, areal_scale hc.ne',
    star_scale hc.ne' hx.iso_good.areal_good.star_ne, mul_neg]

lemma mul_z (hx : Outer m x) : rad x * z m x = 2*m :=
  mul_div_cancel₀ _ hx.rad_pos.ne'

lemma z_quarter (hx : Outer m x) : z m x / 4 = A m (rad x) := by
  rw [A, eq_div_iff (mul_ne_zero (by rarith) hx.rad_pos.ne')]
  rarith [hx.mul_z]

lemma ret_tort (hx : Outer m x) :
    ret m x = -(rad x * tort (z m x) (entropy (z m x))) := by
  rw [ret, areal_eq, ← hx.z_quarter, star_normalize hx.rad_pos.ne' hx.mul_z]
  · rfl
  · rarith [hx.tiny.sq_bounds, hx.tiny.2]

lemma starF (hx : Outer m x) : star m (rad x / F m x) = -(ret m x) / 2 := by
  let v := z m x
  let b := tort v (entropy v) / 2 - entropy v - v
  let R := root v b
  have hv : Tiny v := hx.tiny
  have hne : 0 < R := by
    have hh : 1/4 < R := hv.F_range.spec.1.1
    rarith [hh]
  have he : R + v * Real.log R = b := hv.F_range.spec.2
  rw [hx.ret_tort, neg_neg]
  change star m (rad x / (v + R)⁻¹) = rad x * tort v (entropy v) / 2
  have hm : rad x * v = 2*m := hx.mul_z
  rw [div_inv_eq_mul, star_normalize hx.rad_pos.ne' hm (by rarith [hne]), add_sub_cancel_left]
  unfold b at he
  rarith [he * rad x]

lemma H_F : H m (rad x / F m x) = 1 - z m x * F m x := by
  rw [H, z, div_div_eq_mul_div]; rarith

lemma Fbound (hx : Outer m x) : 2*m < rad x / F m x :=
  (lt_div_iff₀ hx.F_pos).mpr (by rarith [hx.1, hx.2, hx.1 * hx.F_bounds.2])

lemma Fgood (hx : Outer m x) : GoodR m (rad x / F m x) :=
  good_of_gt hx.1 hx.Fbound

end Outer

lemma y_ratio (hne : sp p ≠ 0) : Far.y p = p 0 / rad (sp p) := by
  rw [Far.y, ← Far.exp_neg_t hne, Real.exp_neg, div_inv_eq_mul, mul_comm]

namespace Zone

lemma mul_y (hp : Zone m p) : rad (sp p) * Far.y p = p 0 := by
  rw [y_ratio hp.sp_ne, mul_div_cancel₀ _ hp.outer.rad_pos.ne']

lemma z_Y (hp : Zone m p) : z m (sp p) * p 0 = 2*m * Far.y p := by
  rarith [hp.outer.mul_z * Far.y p, hp.mul_y * z m (sp p)]

lemma H_unit (hp : Zone m p) : 0 < 1 - 2*m * Far.y p := by
  rw [← hp.z_Y]
  exact hp.outer.tiny.one_sub_Y_pos hp.2

lemma L_gap (hp : Zone m p) : 0 < L m p - 2*m * Far.y p := by
  rarith [hp.z_Y, hp.L_bounds.1, abs_lt.mp (hp.outer.tiny.Y_abs hp.2)]

lemma H_ren (hp : Zone m p) : 0 < 1 - 2*m * Far.y p / L m p :=
  sub_pos.mpr ((div_lt_iff₀ hp.L_pos).mpr (by rarith [hp.L_gap]))

lemma lap_eq (hp : Zone m p) :
    lap m p = alpha (z m (sp p)) *
      ((1 - 2*m * Far.y p / L m p) / (1 - 2*m * Far.y p)) := by
  rw [← hp.z_Y, ← mul_div_assoc]
  rfl

end Zone

lemma H_y : H m (1 / Far.y p) = 1 - 2*m * Far.y p := by rw [H, one_div, div_inv_eq_mul]

lemma H_r : H m (r m p) = 1 - 2*m * Far.y p / L m p := by
  rw [H, r, div_div_eq_mul_div]

/-- On either side of Scri. -/
def Bulk (m : ℝ) (p : V 4) : Prop := Zone m p ∧ p 0 ≠ 0

namespace Bulk

lemma zone (hp : Bulk m p) : Zone m p := hp.1

lemma eventually (hp : Bulk m p) : ∀ᶠ q in 𝓝 p, Bulk m q :=
  hp.zone.eventually.and ((continuous_apply _).continuousAt.eventually_ne hp.2)

lemma y_ne (hp : Bulk m p) : Far.y p ≠ 0 := mt Far.y_eq_zero.mp hp.2

lemma y_r (hp : Bulk m p) : Far.y p * r m p = L m p :=
  mul_div_cancel₀ _ hp.y_ne

lemma r_good (hp : Bulk m p) : GoodR m (r m p) :=
  ⟨div_ne_zero hp.zone.L_pos.ne' hp.y_ne, by rw [H_r]; exact hp.zone.H_ren⟩

lemma y_good (hp : Bulk m p) : GoodR m (1 / Far.y p) :=
  ⟨div_ne_zero one_ne_zero hp.y_ne, by rw [H_y]; exact hp.zone.H_unit⟩

lemma r_smooth (hp : Bulk m p) : SmoothMass r m p :=
  hp.zone.L_smooth.div (fixed (Far.contDiffAt_y hp.zone.sp_ne)) hp.y_ne

lemma lap_eq (hp : Bulk m p) :
    lap m p = alpha (z m (sp p)) * (H m (r m p) / H m (1 / Far.y p)) := by
  rw [H_r, H_y]; exact hp.zone.lap_eq

end Bulk

lemma Zone.L_eqn (hp : Zone m p) :
    L m p + (2*m * Far.y p) * Real.log (L m p - 2*m * Far.y p) =
      1 + (2*m * Far.y p) * Real.log (1 - 2*m * Far.y p) - Far.y p * ret m (sp p) / 2 := by
  let v := z m (sp p)
  let Y := p 0
  let τ := tort v (entropy v)
  let R := root (v*Y) (1-v*Y + Y * (τ/2 + v * Real.log (1-v*Y)))
  have he : R + v*Y*Real.log R = 1-v*Y + Y * (τ/2 + v * Real.log (1-v*Y)) :=
    (hp.outer.tiny.L_range hp.2).spec.2
  have hret : Far.y p * ret m (sp p) = -(Y*τ) := by
    rw [hp.outer.ret_tort, mul_neg, ← mul_assoc, mul_comm (Far.y p), hp.mul_y]
  have hz : 2*m * Far.y p = v*Y := hp.z_Y.symm
  rw [hret, hz, show L m p = v*Y + R from rfl, add_sub_cancel_left]
  rarith [he]

lemma Zone.L_lift (hp : Zone m p) :
    ∃ g, ContDiffAt ℝ ∞ g p ∧ ∀ᶠ q in 𝓝 p, L m q = 1 + Far.y q * g q := by
  have hy : ContDiffAt ℝ ∞ Far.y p := Far.contDiffAt_y hp.sp_ne
  have hret := hp.outer.ret_smooth.cd.comp p contDiff_sp.contDiffAt
  have hz := (contDiffAt_const (c := 2*m)).mul hy
  have hlog := ((contDiffAt_const (c := (1:ℝ))).sub hz).log hp.H_unit.ne'
  have hd := hlog.sub ((hp.L_smooth.cd.sub hz).log hp.L_gap.ne')
  refine ⟨_, ((contDiffAt_const (c := 2*m)).mul hd).sub (hret.div_const 2), ?_⟩
  refine hp.eventually.mono fun q hq => ?_
  dsimp
  rarith [hq.L_eqn]

lemma Bulk.star_r (hp : Bulk m p) :
    star m (r m p) = star m (1 / Far.y p) - ret m (sp p) / 2 := by
  let c := (Far.y p)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hp.y_ne
  have hi : c * Far.y p = 1 := inv_mul_cancel₀ hp.y_ne
  have hv : c * (2*m * Far.y p) = 2*m := by rarith [hi * m]
  rw [show r m p = c * L m p by rw [r, div_eq_inv_mul],
    show 1 / Far.y p = c * 1 by rw [one_div, mul_one],
    star_normalize hc hv hp.zone.L_gap.ne', star_normalize hc hv hp.zone.H_unit.ne']
  rarith [hp.zone.L_eqn * c, hi * ret m (sp p)]

lemma Zone.r_pos (hp : Zone m p) (h0 : 0 < p 0) : 0 < r m p :=
  div_pos hp.L_pos (Far.y_pos.mpr h0)

lemma Zone.r_lower (hp : Zone m p) (h0 : 0 < p 0) : 2*m < r m p :=
  (Bulk.r_good ⟨hp, h0.ne'⟩).bound (hp.r_pos h0)

lemma Outer.bottom_bulk (hx : Outer m x) : Bulk m (bottom m x) :=
  ⟨hx.bottom_zone, hx.F_pos.ne'⟩

lemma Outer.r_bottom (hx : Outer m x) : r m (bottom m x) = areal m (rad x) := by
  apply (star_mono hx.1).injOn (hx.bottom_zone.r_lower hx.F_pos) hx.areal_bound
  rw [hx.bottom_bulk.star_r, y_ratio hx.bottom_zone.sp_ne, sp_bottom, bottom_zero,
    div_div_eq_mul_div, one_mul, hx.starF, ret]
  rarith

/-! ## Directional calculus

It is convenient to pass derivatives evaluated on a particular tangent
vector through the calculation, together with differentiability.
-/

namespace Raw

section

variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup J] [NormedSpace ℝ J]

def DA (q v : E) (f : E → G) (d : G) : Prop :=
  ∃ L : E →L[ℝ] G, HasFDerivAt f L q ∧ L v = d

namespace DA

variable {q v : E} {f g : E → G} {d e : G}

lemma ofDiff (h : DifferentiableAt ℝ f q) (v : E) :
    DA q v f (fderiv ℝ f q v) :=
  ⟨_, h.hasFDerivAt, rfl⟩

lemma ofCd (h : ContDiffAt ℝ ∞ f q) (v : E) :
    DA q v f (fderiv ℝ f q v) :=
  ofDiff (h.differentiableAt (by simp)) v

lemma diff (hf : DA q v f d) : DifferentiableAt ℝ f q := by
  obtain ⟨_,h,_⟩ := hf
  exact h.differentiableAt

lemma eq (hf : DA q v f d) : fderiv ℝ f q v = d := by
  obtain ⟨_,h,rfl⟩ := hf
  rw [h.fderiv]

lemma change (hf : DA q v f d) (h : d = e) : DA q v f e := h ▸ hf

lemma congr (hf : DA q v f d) (h : f =ᶠ[𝓝 q] g) : DA q v g d := by
  obtain ⟨_,hl,rfl⟩ := hf
  exact ⟨_,hl.congr_of_eventuallyEq h.symm,rfl⟩

lemma unique (hf : DA q v f d) (hg : DA q v g e) (h : f =ᶠ[𝓝 q] g) : d = e :=
  (hf.congr h).eq.symm.trans hg.eq

lemma const (c : G) : DA q v (fun _ => c) 0 :=
  ⟨_, hasFDerivAt_const _ _, rfl⟩

lemma self (q v : E) : DA q v (fun x => x) v :=
  ⟨_, hasFDerivAt_id _, rfl⟩

@[elab_without_expected_type]
lemma chain {u : G → J} {du : J} (hf : DA q v f d) (hu : DA (f q) d u du) :
    DA q v (fun x => u (f x)) du := by
  obtain ⟨_, h, rfl⟩ := hf
  obtain ⟨_, h', rfl⟩ := hu
  exact ⟨_, h'.comp _ h, rfl⟩

lemma add (hf : DA q v f d) (hg : DA q v g e) :
    DA q v (fun x => f x + g x) (d + e) := by
  obtain ⟨_, h, rfl⟩ := hf
  obtain ⟨_, h', rfl⟩ := hg
  exact ⟨_, h.add h', rfl⟩

lemma sub (hf : DA q v f d) (hg : DA q v g e) :
    DA q v (fun x => f x - g x) (d - e) := by
  obtain ⟨_, h, rfl⟩ := hf
  obtain ⟨_, h', rfl⟩ := hg
  exact ⟨_, h.sub h', rfl⟩

lemma neg (hf : DA q v f d) : DA q v (fun x => -f x) (-d) := by
  obtain ⟨_, h, rfl⟩ := hf
  exact ⟨_, h.neg, rfl⟩

variable {a b : E → ℝ} {da db : ℝ}

lemma smul (ha : DA q v a da) (hf : DA q v f d) :
    DA q v (fun x => a x • f x) (a q • d + da • f q) := by
  obtain ⟨_, h, rfl⟩ := ha
  obtain ⟨_, h', rfl⟩ := hf
  exact ⟨_, h.smul h', rfl⟩

lemma mul (ha : DA q v a da) (hb : DA q v b db) :
    DA q v (fun x => a x * b x) (a q * db + da * b q) :=
  ha.smul hb

@[elab_without_expected_type]
lemma unary {u : ℝ → ℝ} {du : ℝ} (ha : DA q v a da) (hu : HasDerivAt u du (a q)) :
    DA q v (fun x => u (a x)) (da * du) :=
  ha.chain ⟨_, hu.hasFDerivAt, rfl⟩

lemma div_const (ha : DA q v a da) (c : ℝ) : DA q v (fun x => a x / c) (da / c) := by
  simp only [div_eq_mul_inv]
  exact (ha.mul (.const c⁻¹)).change (by rarith)

lemma inv (ha : DA q v a da) (hn : a q ≠ 0) :
    DA q v (fun x => (a x)⁻¹) (-(da / (a q)^2)) :=
  (ha.unary (hasDerivAt_inv hn)).change (by rarith)

lemma recip (ha : DA q v a da) (hn : a q ≠ 0) :
    DA q v (fun x => 1 / a x) (-(da / (a q)^2)) := by
  simp only [one_div]
  exact ha.inv hn

lemma div (ha : DA q v a da) (hb : DA q v b db) (hn : b q ≠ 0) :
    DA q v (fun x => a x / b x) ((da * b q - a q * db) / (b q)^2) := by
  simp only [div_eq_mul_inv]
  refine (ha.mul (hb.inv hn)).change ?_
  simp only [div_eq_mul_inv, ← inv_pow]
  rarith [mul_inv_cancel₀ hn * (da * (b q)⁻¹)]

lemma tx' {φ : E → V 3} {u : V 3} (ha : DA q v a da) (hφ : DA q v φ u) :
    DA q v (fun x => tx (a x) (φ x)) (tx da u) := by
  obtain ⟨_, h, rfl⟩ := ha
  obtain ⟨_, h', rfl⟩ := hφ
  exact ⟨_, (txCLE 3).hasFDerivAt.comp q (h.prodMk h'), rfl⟩

end DA
end

lemma da_sp (p v : V 4) : DA p v sp (sp v) :=
  ⟨_, (spCLM 3).hasFDerivAt, rfl⟩

lemma da_zero (p v : V 4) : DA p v (fun q => q 0) (v 0) :=
  ⟨_, hasFDerivAt_apply _ _, rfl⟩

lemma da_rad (hne : x ≠ 0) (v : V 3) : DA x v rad (dir x ⬝ᵥ v) :=
  (DA.ofDiff (differentiableAt_rad hne) v).change (fderiv_rad hne v)

end Raw

namespace Outer

lemma inv_H_mul (hx : Outer m x) :
    (1 - A m (rad x)^2) * (H m (areal m (rad x)))⁻¹ = alpha (z m x) := by
  rw [alpha, hx.z_quarter, hx.iso_good.H_areal, div_pow, inv_div,
    ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ hx.iso_good.minus.ne')
      hx.iso_good.minus.ne']
  rarith

lemma da_ret (hx : Outer m x) (v : V 3) :
    DA x v (ret m) (-(alpha (z m x)) * (dir x ⬝ᵥ v)) := by
  have ha := (da_rad hx.ne_zero v).unary (d_areal m hx.rad_pos.ne')
  refine (ha.unary hx.iso_good.areal_good.d_star).neg.change ?_
  rarith [hx.inv_H_mul * (dir x ⬝ᵥ v)]

lemma d_F (hx : Outer m x) (v : V 3) :
    fderiv ℝ (F m) x v =
      (alpha (z m x) * (F m x)^2 * (1 - z m x * F m x) / 2 - F m x) *
        (-(dir x ⬝ᵥ v) / rad x) := by
  have hd := ((da_rad hx.ne_zero v).div (DA.ofCd hx.F_smooth.cd v) hx.F_pos.ne').unary
    hx.Fgood.d_star
  have he := hd.unique ((hx.da_ret v).neg.div_const 2)
    (hx.eventually.mono fun _ h => h.starF)
  rw [← div_eq_mul_inv, div_eq_iff hx.Fgood.pos.ne',
    div_eq_iff (pow_ne_zero _ hx.F_pos.ne'), H_F] at he
  rw [← mul_div_assoc, eq_div_iff hx.rad_pos.ne']
  rarith [he]

end Outer

namespace Raw

lemma da_t (hne : sp p ≠ 0) (v : V 4) : DA p v Far.t (Far.dt p ⬝ᵥ v) :=
  (DA.ofDiff (Far.differentiableAt_t hne) v).change (Far.fderiv_t ..)

lemma da_y (hne : sp p ≠ 0) (v : V 4) : DA p v Far.y (Far.dy p ⬝ᵥ v) :=
  (DA.ofDiff (Far.differentiableAt_y hne) v).change (Far.fderiv_y ..)

lemma dir_sp_dot (hne : sp p ≠ 0) (v : V 4) :
    dir (sp p) ⬝ᵥ sp v = -(rad (sp p)) * (Far.dt p ⬝ᵥ v) := by
  rw [Far.dt_dot hne, dir, smul_dotProduct, smul_eq_mul, div_eq_mul_inv, ← inv_pow]
  rarith [mul_inv_cancel₀ (rad_pos_iff.mpr hne).ne' *
    ((rad (sp p))⁻¹ * (sp p ⬝ᵥ sp v))]

lemma da_rho (hne : sp p ≠ 0) (v : V 4) :
    DA p v (fun q => rad (sp q)) (-(rad (sp p)) * (Far.dt p ⬝ᵥ v)) :=
  ((da_sp p v).chain (da_rad hne _)).change (dir_sp_dot hne v)

end Raw

lemma Outer.da_U (hp : Outer m (sp p)) (v : V 4) :
    DA p v (ret m ∘ sp)
      (alpha (z m (sp p)) * rad (sp p) * (Far.dt p ⬝ᵥ v)) := by
  refine ((da_sp p v).chain (hp.da_ret _)).change ?_
  rw [dir_sp_dot hp.ne_zero]
  rarith

/-- Radial coefficient in retarded time and conformal-scale coordinates. -/
def flux (m : ℝ) (p : V 4) : ℝ :=
  (1 - 2*m * Far.y p / L m p) / (1 - 2*m * Far.y p)

lemma Zone.flux_pos (hp : Zone m p) : 0 < flux m p :=
  div_pos hp.H_ren hp.H_unit

lemma flux_eq : flux m p = H m (r m p) / H m (1 / Far.y p) := by
  rw [H_r, H_y]; rfl

lemma Bulk.d_r (hp : Bulk m p) (v : V 4) :
    fderiv ℝ (r m) p v =
      -(H m (r m p)) * fderiv ℝ (ret m ∘ sp) p v / 2 -
        flux m p * (Far.y p)⁻¹^2 * (Far.dy p ⬝ᵥ v) := by
  have hl := (DA.ofCd hp.r_smooth.cd v).unary hp.r_good.d_star
  have hy := ((da_y hp.zone.sp_ne v).recip hp.y_ne).unary hp.y_good.d_star
  have he := hl.unique (hy.sub ((hp.zone.outer.da_U v).div_const 2))
    (hp.eventually.mono fun _ h => h.star_r)
  rw [← div_eq_mul_inv, div_eq_iff hp.r_good.pos.ne'] at he
  rw [flux_eq, (hp.zone.outer.da_U v).eq, inv_pow]
  rarith [he]

/-! ## The isotropic chart -/

lemma SmoothMass.isoRadius_op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E} {a b : ℝ → E → ℝ}
    (ha : SmoothMass a m q) (hb : SmoothMass b m q) (hn : GoodR (a m q) (b m q)) :
    SmoothMass (fun m q => isoRadius (a m q) (b m q)) m q := by
  have hs := ((const 1).sub (((const 2).mul ha).div hb hn.ne)).sqrt hn.pos.ne'
  exact hb.mul ((((const 1).add hs).div (.const 2) (by rarith)).pow 2)

lemma SmoothMass.tx' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E} {a : ℝ → E → ℝ} {b : ℝ → E → V 3}
    (ha : SmoothMass a m q) (hb : SmoothMass b m q) :
    SmoothMass (fun m q => tx (a m q) (b m q)) m q :=
  (ha.prodMk hb).map (fun x => tx x.1 x.2) (contDiffAt_fst.tx contDiffAt_snd)

lemma ang_cd (hne : sp p ≠ 0) : ContDiffAt ℝ ∞ ang p :=
  (contDiffAt_dir hne).comp p contDiff_sp.contDiffAt

/-- Signed isotropic radius. -/
def isRad (m : ℝ) (p : V 4) : ℝ := isoRadius m (r m p)

lemma Ξ_sp : sp (Ξ m p) = isRad m p • ang p := sp_tx ..

namespace Bulk

lemma iso_smooth (hp : Bulk m p) : SmoothMass isRad m p :=
  mass.isoRadius_op hp.r_smooth hp.r_good

lemma iso_good (hp : Bulk m p) : GoodIso m (isRad m p) := hp.r_good.iso_good

lemma iso_areal (hp : Bulk m p) : areal m (isRad m p) = r m p := hp.r_good.areal_iso

lemma Ξ_smooth (hp : Bulk m p) : SmoothMass Ξ m p :=
  ((sp_smooth.andThen hp.zone.outer.ret_smooth).add (hp.r_smooth.star_op hp.r_good.star_ne)).tx'
    (hp.iso_smooth.smul (fixed (ang_cd hp.zone.sp_ne)))

lemma Ξ_rad (hp : Bulk m p) : rad (sp (Ξ m p)) = |isRad m p| := by
  rw [Ξ_sp, rad_smul, ang, rad_dir hp.zone.sp_ne, mul_one]

lemma Ξ_radius (hp : Bulk m p) : m / 2 < rad (sp (Ξ m p)) := by
  rw [hp.Ξ_rad]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (le_abs_self m) (by rarith)) hp.iso_good

lemma d_iso (hp : Bulk m p) (v : V 4) :
    fderiv ℝ (r m) p v =
      fderiv ℝ (isRad m) p v * (1 - A m (isRad m p)^2) :=
  ((DA.ofCd hp.iso_smooth.cd v).unary (d_areal m hp.iso_good.ne)).congr
    (hp.eventually.mono fun _ h => h.iso_areal) |>.eq

lemma d_Ξ (hp : Bulk m p) (v : V 4) :
    fderiv ℝ (Ξ m) p v =
      tx (fderiv ℝ (ret m ∘ sp) p v + fderiv ℝ (r m) p v * (H m (r m p))⁻¹)
        (isRad m p • fderiv ℝ ang p v + fderiv ℝ (isRad m) p v • ang p) := by
  have hr := (DA.ofCd hp.r_smooth.cd v).unary hp.r_good.d_star
  have hU := hp.zone.outer.da_U v
  rw [hU.eq]
  exact ((hU.add hr).tx' ((DA.ofCd hp.iso_smooth.cd v).smul
    (DA.ofCd (ang_cd hp.zone.sp_ne) v))).eq

lemma Ξ_neg (hp : Bulk m p) : jacmat (Ξ m) p 0 0 < 0 := by
  let v : V 4 := Pi.single 0 1
  have he : jacmat (Ξ m) p 0 0 = fderiv ℝ (Ξ m) p v 0 := by
    rfl
  have hU : fderiv ℝ (ret m ∘ sp) p v = 0 := by
    simp [v, (hp.zone.outer.da_U v).eq, Far.dt_zero hp.zone.sp_ne]
  have hy : 0 < Far.dy p ⬝ᵥ v := by
    simpa [v, Far.dy_zero hp.zone.sp_ne] using Real.exp_pos (Far.t p)
  rw [he, hp.d_Ξ, tx_zero, hU, zero_add, hp.d_r, hU, mul_zero, zero_div, zero_sub]
  exact mul_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (mul_pos hp.zone.flux_pos
      (sq_pos_of_ne_zero (inv_ne_zero hp.y_ne))) hy)) (inv_pos.mpr hp.r_good.pos)

end Bulk

lemma Outer.Ξ_bottom (hx : Outer m x) : Ξ m (bottom m x) = tx 0 x := by
  rw [Ξ, ret, ang, hx.r_bottom, sp_bottom, neg_add_cancel, hx.iso_good.iso_areal, rad_smul_dir]

variable {c : ℝ}

lemma ang_dil (hc : 0 < c) : ang (dil c p) = ang p := by
  rw [ang, ang, sp_dil, dir_smul hc]

lemma ne_dil (hc : c ≠ 0) (hne : sp p ≠ 0) : sp (dil c p) ≠ 0 := by
  rw [sp_dil]; exact smul_ne_zero hc hne

lemma y_dil (hc : 0 < c) (hne : sp p ≠ 0) : Far.y (dil c p) = Far.y p / c := by
  rw [y_ratio (ne_dil hc.ne' hne), y_ratio hne, sp_dil, dil_zero, rad_smul, abs_of_pos hc,
    mul_comm c, div_div]

lemma r_dil (hc : 0 < c) (hne : sp p ≠ 0) : r (c*m) (dil c p) = c * r m p := by
  rw [r, r, L_dil hc, y_dil hc hne, div_div_eq_mul_div]
  rarith

lemma Bulk.Ξ_dil (hp : Bulk m p) (hc : 0 < c) :
    Ξ (c*m) (dil c p) = c • Ξ m p := by
  rw [Ξ, Ξ, sp_dil, hp.zone.outer.ret_scale hc, r_dil hc hp.zone.sp_ne, ang_dil hc,
    star_scale hc.ne' hp.r_good.star_ne, isoRadius_scale hc.ne', ← mul_add,
    ← smul_smul, tx_smul]

lemma make_Ξ_flat (hp : Zone 0 p) (h0 : 0 < p 0) :
    Ξ 0 p = tx ((1 / p 0 - 1/2) * rad (sp p)) ((1 / p 0 + 1/2) • sp p) := by
  have hr : r 0 p = (1 / p 0 + 1/2) * rad (sp p) := by
    rw [r, make_L_flat hp, y_ratio hp.sp_ne, div_div_eq_mul_div]
    rarith [mul_inv_cancel₀ h0.ne' * rad (sp p)]
  rw [Ξ, ret_flat, star_flat, isoRadius_flat, hr, ang,
    ← smul_smul, rad_smul_dir]
  exact congrArg (fun a => tx a _) (by rarith)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

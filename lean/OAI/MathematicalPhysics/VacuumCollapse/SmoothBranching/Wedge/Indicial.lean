module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.RetAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# The indicial operator on pure fields

With time-dependent transport matrix. Under a weight gap condition,
it has a canonical inverse: take primitive in v, then retarded solve
along the dilation orbits. In particular **no** choice of a fundamental
solution coefficient, or of a polyhomogeneous expansion of the input,
is necessary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option genInjectivity false
set_option genSizeOf false
set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix
open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `c ∂v (∂t + dilation - R)`, expanded. -/
def lzero (r : Frame.Rates) (c : ℝ → ℝ) (R : ℝ → Matrix ι ι ℝ) (u : V 4 → ι → ℝ)
    (x : V 4) : ι → ℝ :=
  c (x 0) • (pd 1 (pd 0 u) x + r.κ • pd 1 u x +
    (∑ i : Fin 3, (r.speed i * sp x i) • pd 1 (pd i.succ u) x) -
    R (x 0) *ᵥ pd 1 u x)

namespace Sector

/-- Longitudinal primitive anchored in the lower region. -/
def vprim (S : Sector) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) (x : V 4) : E :=
  ∫ v in ((S.bot + S.R * S.lo) / 2)..(sp x 0), f (tx (x 0) (tx v (sp (sp x))))

/-- Solve `(∂t + dilation - R) u = g` along the dilation orbits. -/
def vret (r : Frame.Rates) (R : ℝ → Matrix ι ι ℝ) (g : V 4 → ι → ℝ)
    (x : V 4) : ι → ℝ :=
  ret R (fun t => g (tx t (r.dil (t - x 0) * sp x))) (x 0)

/-- The indicial inverse. -/
@[no_expose] def lift0 (S : Sector) (c : ℝ → ℝ) (R : ℝ → Matrix ι ι ℝ)
    (f : V 4 → ι → ℝ) : V 4 → ι → ℝ :=
  vret S.r R (S.vprim (fun x => (c (x 0))⁻¹ • f x))

lemma lift0_def (S : Sector) (c : ℝ → ℝ) (R : ℝ → Matrix ι ι ℝ)
    (f : V 4 → ι → ℝ) :
    S.lift0 c R f = vret S.r R (S.vprim (fun x => (c (x 0))⁻¹ • f x)) := by
  unfold lift0
  exact Eq.refl _

end Sector

/-- Conditions for indicial inversion at weight `b`.

`gap` says explicit decay of the envelope-normalized propagator after
factoring out the growth due to weight `b`. `local_bound` is local
comparability of the envelope (also with budgeted constants).
-/
structure Indicial (B : Budget) (S : Hy Sector) (c : Hy (ℝ → ℝ))
    (R : Hy (ℝ → Matrix ι ι ℝ)) (A : Hy (ℝ → ℝ)) (b : Hy ℝ) : Prop where
  valid : WValid S
  past : Ev (IsLowerSet S.time)
  wt : b ≲ 1
  pos : Ev (∀ t ∈ S.time, 0 < A t)
  local_bound (s t : Hy ℝ) : Ev (s ∈ S.time) → Ev (t ∈ S.time) → Ev (|s - t| ≤ 1) →
    A s ≲[B] A t
  ne : Ev (∀ t ∈ S.time, c t ≠ 0)
  jet_c (t : Hy ℝ) : Ev (t ∈ S.time) → AllJetAt B 1 c t
  jet_inv (t : Hy ℝ) : Ev (t ∈ S.time) → AllJetAt B 1 (fun s => (c s)⁻¹) t
  jet_R (t : Hy ℝ) : Ev (t ∈ S.time) → AllJetAt B 1 R t
  gap : ∃ ε : ℝ, 0 < ε ∧ ∀ s t : Hy ℝ, Ev (t ∈ S.time) → Ev (s ≤ t) →
    ‖Micro.ampAlong R s t‖ * A s ≲[B] Real.exp ((b * S.r.κ - ε) * (t - s)) * A t

/-! ## Forward operator -/

section
open SmoothBranching.Extensions

variable {u v : V 4 → ι → ℝ} {x : V 4} (r : Frame.Rates) (c : ℝ → ℝ)
  (R : ℝ → Matrix ι ι ℝ)
omit [DecidableEq ι]

lemma lzero_congr (h : u =ᶠ[𝓝 x] v) :
    lzero r c R u x = lzero r c R v x := by
  simp only [lzero, h.pd_eq, (h.pd _).pd_eq]

lemma lzero_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lzero r c R (u - v) x = lzero r c R u x - lzero r c R v x := by
  have h1 := pd_sub (i := 1) (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))
  have h2 i : pd 1 (pd i (u - v)) x = pd 1 (pd i u) x - pd 1 (pd i v) x :=
    pds_sub (l := [1, i]) hu hv
  simp only [lzero, h1, h2, smul_sub, Matrix.mulVec_sub, Finset.sum_sub_distrib,
    sub_add_sub_comm]
  rw [sub_sub_sub_comm]

end

variable {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {b : Hy ℝ}
variable {c : Hy (ℝ → ℝ)} {R : Hy (ℝ → Matrix ι ι ℝ)} {u f : Hy (V 4 → ι → ℝ)}

omit [DecidableEq ι] in
protected lemma WPure.lzero (hu : WPure B S A b u) (hs : WValid S)
    (hc : ∀ t : Hy ℝ, Ev (t ∈ S.time) → AllJetAt B 1 c t)
    (hR : ∀ t : Hy ℝ, Ev (t ∈ S.time) → AllJetAt B 1 R t) :
    WPure B S A (b - 1) (lzero S.r c R u) := by
  have hv : WPure B S A (b - 1) (pd 1 u) := hu.pd 1 hs
  have ht : WPure B S A (b - 1) (pd 1 (pd 0 u)) := by
    simpa only [Frame.Rates.weight4_one, Frame.Rates.weight4_zero, sub_zero] using
      (hu.pd 0 hs).pd 1 hs
  have hk : WPure B S A (b - 1) (fun x => S.r.κ • pd 1 u x) :=
    (WBand.const hs (B.of_bound hs.κ.1.abs)).smul_pure' hv hs
  have hr : WPure B S A (b - 1) (fun x => R (x 0) *ᵥ pd 1 u x) := by
    simpa only [one_mul, zero_add, mulVecB_apply] using
      (WBand.of_time hs hR).bilinear_pure mulVecB hv hs
  have hsp : WPure B S A (b - 1)
      (fun x => ∑ i : Fin 3, (S.r.speed i * sp x i) • pd 1 (pd i.succ u) x) := by
    refine WPure.sum_apply (f := fun i x => (S.r.speed i * sp x i) • pd 1 (pd i.succ u) x)
      fun i _ => ?_
    have hi := (WBand.const hs (B.of_bound (hs.speed_bound i).abs)).mul (WBand.coord hs i) hs
    simpa only [one_mul, zero_add, Pi.mul_apply, Frame.Rates.weight4_one,
      Frame.Rates.weight4_succ, ← add_sub_assoc, add_sub_cancel_left] using
      hi.smul_pure ((hu.pd i.succ hs).pd 1 hs) hs
  exact (WBand.of_time hs hc).smul_pure' (((ht.add hk).add hsp).sub hr) hs

namespace Indicial

protected lemma lzero (h : Indicial B S c R A b) (hu : WPure B S A b u) :
    WPure B S A (b - 1) (lzero S.r c R u) :=
  hu.lzero h.valid h.jet_c h.jet_R

lemma mono_b {b' : Hy ℝ} (h : Indicial B S c R A b) (hbb : Ev (b ≤ b')) (hwt : b' ≲ 1) :
    Indicial B S c R A b' := by
  refine { h with wt := hwt, gap := ?_ }
  obtain ⟨ε, hp, hg⟩ := h.gap
  refine ⟨ε, hp, fun s t ht hst => (hg s t ht hst).trans (.mul ?_ .rfl)⟩
  refine .of_le (.of_forall (Real.exp_pos _).le) ?_
  filter_upwards [hst, hbb, h.valid.valid] with _ hst hb hv
  exact Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hb hv.κ.le) _)
    (sub_nonneg.mpr hst))

end Indicial

/-! ## Inversion -/

class IndicialAPI : Prop where
  solve {ι : Type} [Fintype ι] [DecidableEq ι]
      {B : Budget} {S : Hy Sector} {c : Hy (ℝ → ℝ)} {R : Hy (ℝ → Matrix ι ι ℝ)}
      {A : Hy (ℝ → ℝ)} {b : Hy ℝ} {f : Hy (V 4 → ι → ℝ)}
      (h : Indicial B S c R A b) (hf : WPure B S A (b - 1) f) :
      WPure B S A b (S.lift0 c R f) ∧
      Ev (EqOn (lzero S.r c R (S.lift0 c R f)) f S.domain)
  unique {ι : Type} [Fintype ι] [DecidableEq ι]
      {B : Budget} {S : Hy Sector} {c : Hy (ℝ → ℝ)} {R : Hy (ℝ → Matrix ι ι ℝ)}
      {A : Hy (ℝ → ℝ)} {b : Hy ℝ} {u v : Hy (V 4 → ι → ℝ)}
      (h : Indicial B S c R A b)
      (hu : WPure B S A b u) (hv : WPure B S A b v)
      (e : Ev (EqOn (lzero S.r c R u) (lzero S.r c R v) S.domain)) :
      Ev (EqOn u v S.domain)

namespace Indicial

export IndicialAPI (solve unique)

variable [IndicialAPI]

lemma lift0 (h : Indicial B S c R A b) (hf : WPure B S A (b - 1) f) :
    WPure B S A b (S.lift0 c R f) :=
  (h.solve hf).1

lemma lzero_lift0 (h : Indicial B S c R A b) (hf : WPure B S A (b - 1) f) :
    Ev (EqOn (lzero S.r c R (S.lift0 c R f)) f S.domain) :=
  (h.solve hf).2

lemma eq_lift0 (h : Indicial B S c R A b) (hu : WPure B S A b u)
    (e : Ev (EqOn (lzero S.r c R u) f S.domain)) :
    Ev (EqOn u (S.lift0 c R f) S.domain) := by
  have hf := (h.lzero hu).congr h.valid (e.mono fun e => e.symm)
  apply h.unique hu (h.lift0 hf)
  filter_upwards [e, h.lzero_lift0 hf] with _ e he using e.trans he.symm

lemma lift0_lzero (h : Indicial B S c R A b) (hu : WPure B S A b u) :
    Ev (EqOn (S.lift0 c R (lzero S.r c R u)) u S.domain) :=
  h.unique (h.lift0 (h.lzero hu)) hu (h.lzero_lift0 (h.lzero hu))

/-- Transfer improved source weight. Uses the fact that the inverse
formula is independent of the weight. -/
lemma gain {b' : Hy ℝ} (h : Indicial B S c R A b) (hu : WPure B S A b u)
    (hbb : Ev (b ≤ b')) (hwt : b' ≲ 1)
    (hf : WPure B S A (b' - 1) (lzero S.r c R u)) :
    WPure B S A b' u :=
  ((h.mono_b hbb hwt).lift0 hf).congr h.valid ((h.lift0_lzero hu).mono fun e => e.symm)

end Indicial

/-! ## Localized bound with auxiliary parameters

A single-point version of the forward estimate. The derivative cost holds
even with joint dependence on arbitrary auxiliary parameters.
-/

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Hy P} {x : Hy (V 4)} {a : Hy ℝ}

lemma pd_band_pair {g : Hy (P → V 4 → E)}
    (hs : WValid S) (hx : Ev (x ∈ S.band)) (i : Fin 4)
    (hg : AllJetAt B a (fun z : P × V 4 => g z.1 (S.zoom x z.2)) (p, 0)) :
    AllJetAt B (a / S.ρ (sp x) ^ S.r.weight4 i)
      (fun z : P × V 4 => pd i (g z.1) (S.zoom x z.2)) (p, 0) := by
  have h := (hg.fderiv.clm_apply_const (c := (0, Pi.single i 1)) (.const _)).const_smul
    (c := (S.ρ (sp x) ^ S.r.weight4 i)⁻¹) .rfl
  simp only [one_mul, ← div_eq_inv_mul] at h
  apply h.congr
  filter_upwards [hs.valid, hx, (hg 1).cd] with _ hs hx hc
  filter_upwards [hc.eventually (by simp)] with z hz
  have hd := (hz.differentiableAt (by simp)).hasFDerivAt.comp (f := fun y => (z.1, y)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hd₀ : DifferentiableAt ℝ (g z.1 ∘ S.zoom x) (S.unzoom x (S.zoom x z.2)) := by
    rw [hs.unzoom_zoom hx]
    exact hd.differentiableAt
  have hd₁ : DifferentiableAt ℝ (g z.1) (S.zoom x z.2) := by
    simpa only [Function.comp_def, hs.zoom_unzoom hx] using hd₀.comp _
      ((S.contDiff_unzoom x).differentiable (n := 1) one_ne_zero _)
  have hp : pd i (g z.1 ∘ S.zoom x) z.2 =
      fderiv ℝ (fun z : P × V 4 => g z.1 (S.zoom x z.2)) z (0, Pi.single i 1) :=
    DFunLike.congr_fun hd.fderiv _
  rw [← hp, Sector.pd_zoom i hd₁, inv_smul_smul₀ (Real.rpow_pos_of_pos (hs.ρ_pos hx) _).ne']

lemma time_band_pair {g : Hy (P → ℝ → E)}
    (hg : AllJetAt B a (Function.uncurry g) (p, x 0)) :
    AllJetAt B a (fun z : P × V 4 => g z.1 (S.zoom x z.2 0)) (p, 0) := by
  simp only [Sector.zoom, Pi.add_apply, Pi.mul_apply, Frame.Rates.scale4_zero, one_mul]
  let φ : Hy (P × V 4 → P × ℝ) := fun z => (z.1, x 0 + z.2 0)
  refine AllJetAt.comp_centered (g := Function.uncurry g) (f := φ)
    (by simpa [φ] using hg) ?_
  have hid : AllJetAt B 1 (fun z => z - (p, (0 : V 4))) (p, 0) := by
    simpa only [neg_add_cancel, sub_eq_neg_add] using
      AllJetAt.comp_add_left (b := B) (x := (p, (0 : V 4))) (-(p, 0))
        (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))
  simpa [φ] using hid.fst.prodMk (hid.snd.apply 0)

omit [DecidableEq ι] in
lemma lzero_band_pair
    {u : Hy (P → V 4 → ι → ℝ)} {c : Hy (P → ℝ → ℝ)}
    {R : Hy (P → ℝ → Matrix ι ι ℝ)}
    (hs : WValid S) (hx : Ev (x ∈ S.band))
    (hc : AllJetAt B 1 (Function.uncurry c) (p, x 0))
    (hR : AllJetAt B 1 (Function.uncurry R) (p, x 0))
    (hu : AllJetAt B a (fun z : P × V 4 => u z.1 (S.zoom x z.2)) (p, 0)) :
    AllJetAt B (a / S.ρ (sp x))
      (fun z : P × V 4 => lzero S.r (c z.1) (R z.1) (u z.1) (S.zoom x z.2)) (p, 0) := by
  have hv := pd_band_pair hs hx 1 hu
  have h2 i := pd_band_pair hs hx 1 (g := fun z => pd i (u z)) (pd_band_pair hs hx i hu)
  simp only [Frame.Rates.weight4_one, Real.rpow_one] at hv h2
  have ht := h2 0
  simp only [Frame.Rates.weight4_zero, Real.rpow_zero, div_one] at ht
  have hk := hv.const_smul (B.of_bound hs.κ.1)
  have hr := (time_band_pair (S := S) hR).bilinear mulVecB hv
  simp only [one_mul, mulVecB_apply] at hk hr
  let term : Hy (Fin 3 → P × V 4 → ι → ℝ) := fun i z =>
    (S.r.speed i * sp (S.zoom x z.2) i) • pd 1 (pd i.succ (u z.1)) (S.zoom x z.2)
  have hsp : AllJetAt B (a / S.ρ (sp x)) (fun z => ∑ i, term i z) (p, 0) := by
    have hj : AllJetAt B 1 Prod.snd (p, (0 : V 4)) :=
      AllJetAt.of_clm (L := .snd ℝ P (V 4)) (.const _) (.const ‖(0 : V 4)‖)
    refine AllJetAt.sum (f := term) fun i _ => ?_
    have hi := (hj.comp_left (WBand.coord hs i x hx)).const_smul
      (B.of_bound (hs.speed_bound i))
    simp only [Pi.one_apply, one_mul] at hi
    refine (hi.smul (h2 i.succ)).mono (.of_abs_le ?_)
    filter_upwards [hs.valid, hx] with _ hs hx
    rw [Frame.Rates.weight4_succ, ← mul_div_assoc, mul_div_cancel₀
      _ (Real.rpow_pos_of_pos (hs.ρ_pos hx) _).ne']
  simpa only [one_mul] using!
    (time_band_pair hc).smul (((ht.add hk).add hsp).sub hr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

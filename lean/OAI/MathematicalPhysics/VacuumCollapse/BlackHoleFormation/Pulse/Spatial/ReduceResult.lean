module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce.Sources
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Box
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLinearity
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.StretchSpeed
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.ThinBox
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# AP reduction and wing estimate

Couple the reduced system to the entropy estimate: subtract
the background and write equations for weighted errors with
bounded regular coefficients. Boundary transfer (including a
restart version) and geometric consequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

noncomputable section

open AP Set Filter SmoothBranching.Ultra
open Entropy hiding V
open AP.KP.Rad
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Reduce
open scoped AP.Reg SmoothBranching.Ultra.Grow

/-!
## Equations for the remainder relative to an approximate solution

Treat the chosen background and its residual as external fields.
Couplings come from varying the connection in the Bianchi and radial
coefficients; these differences act on background curvature and
derivatives carrying **another** 16 weights.

With this cancellation of weights the error system has bounded regular
coefficients all the way to x = 0, and is of exactly the characteristic
type of `Entropy`.

Here all manipulations are exact; beyond smoothness and homogeneity
properties there are no assumptions about the chosen fields. We use
divided differences smooth near the diagonal.
-/

section Secant
open SmoothBranching

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem patch_spec (f : E → F) (x y : E) :
    ∃ L : E →L[ℝ] F, L (x - y) = f x - f y ∧
      (chord f (x, y) (x - y) = f x - f y → L = chord f (x, y)) := by
  by_cases h : chord f (x, y) (x - y) = f x - f y
  · exact ⟨_, h, fun _ => rfl⟩
  have hn : ‖x - y‖ ≠ 0 := norm_sub_eq_zero_iff.not.mpr (by rintro rfl; simp at h)
  obtain ⟨L, -, hL⟩ := exists_dual_vector ℝ (x - y) hn
  refine ⟨L.smulRight (‖x - y‖⁻¹ • (f x - f y)), ?_, fun e => (h e).elim⟩
  rw [ContinuousLinearMap.smulRight_apply, hL]
  exact smul_inv_smul₀ hn _

def patch (f : E → F) (p : E × E) := (patch_spec f p.1 p.2).choose

theorem cd_patch [CompleteSpace F] {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (patch f) (x, x) := by
  have h : ∀ z ∈ segment ℝ x x, ContDiffAt ℝ ∞ f z := by simpa using hf
  refine (contDiffAt_chord (n := ∞) (by simpa using h) (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_chord_apply_sub (fun z hz => (h z hz).of_le (by simp))] with p hp
  exact (patch_spec f p.1 p.2).choose_spec.2 hp

theorem patch_apply (f : E → F) (x y : E) :
    patch f (x, y) (x - y) = f x - f y :=
  (patch_spec f x y).choose_spec.1

end Secant

section

/-- External fields: weights, connection background deviation, curvature-background jet
with a σ⁻¹⁵ factor. -/
abbrev External := (ℝ × ℝ) × Conn × J
abbrev InputVars := ℝ × Conn × External

variable (w : Wing)

def InputVars.wt (y : InputVars) : ℝ := y.2.2.1.1
def InputVars.gap (y : InputVars) : ℝ := y.2.2.1.2
def InputVars.jet (y : InputVars) : J := y.2.2.2.2

def bg (y : InputVars) : Args := (y.1, mink + y.2.2.2.1)

def args (y : InputVars) : Args := (y.1, (bg y).2 + y.wt • y.2.1)

/-- Coupling with the error in connection. The operator `g` reads a
curvature jet with coefficients depending on the connection. Take a
divided difference of that coefficient, then feed it a background jet.
Use a patched chord to allow exact identities even far from the diagonal,
retaining smoothness where needed. -/
def couple {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Args → J →L[ℝ] F) (y : InputVars) : Conn →L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ F y.jet).comp
    ((patch g (args y, bg y)).comp (ContinuousLinearMap.inr ℝ _ _))

def rJet (z : Args) : J →L[ℝ] Conn :=
  (rad z).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Entropy system for the error. -/
def system : Entropy.System Conn External where
  wing := w
  mat y := mat (args y)
  c₁ y := coeff 1 (args y)
  c₂ y := coeff 2 (args y)
  vv y := rhs w.κ (args y)
  vu y := -couple bia y
  uv y := InputVars.gap y • clip (args y)
  uu y := InputVars.gap y • couple rJet y

theorem pitches (w : Wing) : w.κ = w.h + 15 := by cases w <;> rfl

theorem args_base (x : ℝ) : args (x, 0, 0) = (x, mink) := by
  simp [args, bg]

theorem cd_bg {y} : ContDiffAt ℝ ∞ bg y := by unfold bg; ap_reg
theorem cd_args {y} : ContDiffAt ℝ ∞ args y := by unfold args InputVars.wt; ap_reg [cd_bg]
theorem reg_args (x : ℝ) : Reg (args (x, 0, 0)) := args_base x ▸ reg_mink x

theorem cd_couple {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Args → J →L[ℝ] F} {x : ℝ}
    (hg : ContDiffAt ℝ ∞ g (x, mink)) :
    ContDiffAt ℝ ∞ (couple g) (x, 0, 0) := by
  unfold couple InputVars.jet
  ap_reg [cd_bg, cd_args]
  simp only [args_base, bg, Prod.snd_zero, Prod.fst_zero, add_zero]
  exact cd_patch hg

theorem system_ok : (system w).Ok := by
  unfold system
  constructor
  case principal =>
    exact fun y => ⟨admissible_mat _, admissible_coeff _ _, admissible_coeff _ _⟩
  case mat_base =>
    intro x _
    dsimp only
    rw [args_base, mat_mink]
  case damp =>
    intro v
    dsimp only
    rw [args_base, damp_mink]
    rfl
  all_goals
    intro x _
    dsimp only [rhs, InputVars.gap]
    ap_reg [cd_args, cd_couple, cd_mat, cd_coeff, cd_low, cd_clip, cd_bia]
  all_goals
    first
    | exact reg_args x
    | exact reg_mink _
    | exact cd_rad.clm_comp contDiffAt_const

/-! ### Error fields and identities -/

variable (l : ℝ)

section Fields
variable (c₀ : Pt → Conn) (v₀ : Pt → W) (c : Pt → Conn) (v : Pt → W)

def fields : Fields Conn External where
  u p := (weight l w.h p)⁻¹ • (c p - c₀ p)
  v p := (weight l w.κ p)⁻¹ • (v p - v₀ p)
  z p := ((weight l w.h p, weight 0 15 p), c₀ p - mink, (weight 0 15 p)⁻¹ • jet v₀ p)
  ru p := (weight l w.h p)⁻¹ • -rRes c₀ v₀ p
  rv p := (weight l w.κ p)⁻¹ • -bRes c₀ v₀ p

end Fields

theorem couple_rescale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Args → J →L[ℝ] F) (y : InputVars) :
    y.wt • couple g y y.2.1 =
      (g (args y) - g (bg y)) y.jet := by
  change _ • patch g (args y, bg y) (0, y.2.1) y.jet = _
  rw [← smul_apply, ← map_smul,
    show y.wt • (0, y.2.1) = args y - bg y by simp [args, bg], patch_apply]

variable {c₀ : Pt → Conn} {v₀ : Pt → W} {c : Pt → Conn} {v : Pt → W}

/-- Subtract the equations for (c₀,v₀) from those for (c,v);
the weight ratios and divided differences in `system` are chosen to
give exactly the equations of `System.Law`. -/
theorem fields_law (w : Wing) (l : ℝ) {p : Pt} (h₀ : SmoothPair c₀ v₀ p)
    (h : SmoothPair c v p) (hz : Reg (p.x, c₀ p))
    (hr : rRes c v p = 0) (hb : bRes c v p = 0) :
    (system w).Law (fields w l c₀ v₀ c v) p := by
  let f := fields w l c₀ v₀ c v
  have di (u) (n) := (cd_weight (p := p) u n).inv (weight_ne _ _ _)
  have du : ContDiffAt ℝ ∞ f.u p := (di _ w.h).smul (h.conn.sub h₀.conn)
  have dv : ContDiffAt ℝ ∞ f.v p := (di _ w.κ).smul (h.curv.sub h₀.curv)
  have h1 : (∞ : ℕ∞ω) ≠ 0 := by simp

  -- Identities for the chosen fields and the weights.
  let y : InputVars := f.point p
  let wh := weight l w.h
  let wk := weight l w.κ
  let b := weight 0 15 p
  have pitch : wk p = wh p * b := by unfold wk; rw [pitches]; exact weight_add ..
  have hu (q) : c q = c₀ q + wh q • f.u q :=
    sub_eq_iff_eq_add'.mp (smul_inv_smul₀ (weight_ne _ _ _) _).symm
  have hv (q) : v q = v₀ q + wk q • f.v q :=
    sub_eq_iff_eq_add'.mp (smul_inv_smul₀ (weight_ne _ _ _) _).symm
  have ru : wh p • f.ru p = -rRes c₀ v₀ p := smul_inv_smul₀ (weight_ne _ _ _) _
  have rv : wk p • f.rv p = -bRes c₀ v₀ p := smul_inv_smul₀ (weight_ne _ _ _) _
  have hy_bg : bg y = (p.x, c₀ p) := Prod.ext rfl (add_sub_cancel ..)
  have hy : args y = (p.x, c p) := by rw [args, hy_bg, hu p]; rfl
  have hy_jet : b • y.jet = jet v₀ p := smul_inv_smul₀ (weight_ne _ _ _) _

  -- Key cancellation: multiplying a coupling term by wk = wh * b
  -- restores the whole coefficient-difference action on background jets.
  have correction {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (g : Args → J →L[ℝ] F) :
      wk p • couple g y (f.u p) = g (p.x, c p) (jet v₀ p) - g (p.x, c₀ p) (jet v₀ p) := by
    rw [pitch, mul_comm, mul_smul, show wh p = y.wt from rfl, show f.u p = y.2.1 from rfl,
      couple_rescale, hy, hy_bg, ← map_smul, hy_jet]
    rfl

  change (system w).Law f p
  refine ⟨du, dv, ?_, (di _ _).smul (cd_rRes h₀.conn h₀.curv).neg,
    (di _ _).smul (cd_bRes h₀.conn h₀.curv hz).neg,
    ?_, ?_, ?_, ?_⟩
  · exact ((cd_weight _ _).prodMk (cd_weight _ _)).prodMk
      ((h₀.conn.sub contDiffAt_const).prodMk ((di _ _).smul (cd_jet h₀.curv)))
  · intro r hr
    simp only [f, fields, h.degC r hr, h₀.degC r hr]; rfl
  · intro r hr
    simp only [f, fields, h.degV r hr, h₀.degV r hr]; rfl

  · -- Radial equation. Expand hr using hu, hv; multiply goal by wh.
    have dx_c : dx c p = dx c₀ p + wh p • dx f.u p := by
      have d := du.differentiableAt h1
      have d' : DifferentiableAt ℝ (fun q => wh q • f.u q) p :=
        ((cd_weight _ _).differentiableAt h1).fun_smul d
      rw [funext hu, ← dx_weight _ _ d, dx, fderiv_fun_add (h₀.conn.differentiableAt h1) d']
      rfl
    rw [rRes, dx_c, hv, map_add, map_smul] at hr
    have rcorr : wk p • couple rJet y (f.u p) = rad (p.x, c p) (v₀ p) - rad (p.x, c₀ p) (v₀ p) :=
      correction rJet
    simp only [system, smul_apply, show f.point p = y from rfl, show y.gap = b from rfl]
    apply (smul_right_inj (show wh p ≠ 0 from weight_ne _ _ _)).mp
    rw [smul_add, smul_add, hy, clip_apply (p.x, c p), ← mul_smul, ← mul_smul, ← pitch, rcorr,
      ru, rRes, eq_sub_iff_add_eq'.mpr (sub_eq_zero.mp hr)]
    abel

  · -- Bianchi. Expand hb using hv; multiply goal by wk.
    have d := dv.differentiableAt h1
    have d' : DifferentiableAt ℝ (fun q => wk q • f.v q) p :=
      ((cd_weight _ _).differentiableAt h1).fun_smul d
    rw [funext hv, bRes, jet_add (h₀.curv.differentiableAt h1) d', map_add, bia_weight _ _ d,
      bia_apply _ (jet f.v p)] at hb
    simp only [system, neg_apply, show f.point p = y from rfl]
    rw [add_assoc _ _ (f.rv p), ← sub_eq_iff_eq_add']
    apply (smul_right_inj (show wk p ≠ 0 from weight_ne _ _ _)).mp
    rw [hy, rhs, sub_apply, smul_apply, sub_sub_eq_add_sub,
      smul_add (wk p) _ (f.rv p), rv, smul_neg, correction, neg_sub, bRes,
      show ∀ a b : W, a - b + -a = -b by intros; abel]
    exact eq_neg_of_add_eq_zero_right hb

end

/-! ### Specializing to our background -/

section

def errors (w : Wing) (l : ℝ) (a : SmoothBranching.V 3) (H : Crit) (s : Raw) :=
  fields w l (cone a) (wave a H) (cylC s) (cylW s)

variable {p : Pt} {H : Crit} [KP.ModelTheory] (a : SmoothBranching.V 3)

theorem errors_law (w : Wing) (l : ℝ) {P : Pt → Prop} {s : Raw} (hs : Works P s)
    (hg : H.Good) (hm : P p) (hp : p.Work) :
    (system w).Law (errors w l a H s) p := by
  have hc := (hs.cd p hm).self_of_nhds
  have h := residual_zero hc (hs.full p hm)
  exact fields_law w l (smooth_bg a hg hp) (smooth_cyl hc (hs.equiv p hm))
    (reg_cone a p) h.1 h.2

end

section
variable {a : Hy (SmoothBranching.V 3)} {l α : Hy ℝ} {p : Hy Pt} {z : AP.Pt}
  {k : ℕ} {H : Hy (Bool → Crit)} {d : Hy ℝ}

/-- Returning the source estimates in error-system weights. -/
theorem sources [KP.ModelTheory] (w : Wing) (s : Hy (Bool → Raw))
    (h : Pose l p z) (hα : α ≲ 1) (hs : ‖a‖ ^ 2 ≲ α)
    (hg : Ev (∀ i, (H i).Good)) (ht : Twin d (k + 1) α H p) :
    Twin d k (σ l) (fun i => (errors w l a (H i) (s i)).z) p ∧
    Twin d k (α * σ l * σ p.t) (fun i => (errors w l a (H i) (s i)).ru) p ∧
    Twin d k (α * σ l * σ p.t) (fun i => (errors w l a (H i) (s i)).rv) p := by
  have ha := spin_finite hα hs
  obtain ⟨jet_wave, radial_twin, bianchi_twin⟩ := background_estimates h hα hs hg ht
  have external :
      Twin d k (σ l) (fun i => (errors w l a (H i) (s i)).z) p := by
    apply Twin.mono _ h.scale
    have ht := tiny h.far_t
    refine Twin.prodMk (.prodMk ((Twin.single (jet_weight l w.h)).mono
        (h.shifted (by cases w <;> decide)))
        ((Twin.single (jet_weight_zero 15)).mono (by ugrow [ht]))) ?_
    apply Twin.prodMk ((Twin.single (h.model ha h.visible.fst.snd).2.1).mono (by ugrow [ht]))
    exact ((Twin.single (jet_weight_inv 0 15)).smul jet_wave).mono
      (by simp only [weight_zero]; ugrow [])

  exact ⟨external,
    unweight_gain l w.h (radial_twin.neg.mono (.mul .rfl (h.decay (by cases w <;> decide)))),
    unweight_gain l w.κ (bianchi_twin.neg.mono (.mul .rfl (h.decay (by cases w <;> decide))))⟩

end

/-!
## Wing estimate in finite boxes

Feeds the a priori estimate for the characteristic system. The same lemma
also applies when restarting later in the past wing to get persistence of
higher order bounds: we then have a *lateral* cost at the left, not
necessarily small, but have the interior estimate at lower order.
-/

/-- Shared qualitative input on a box, including when restarting. -/
structure Setup (w : Wing) (A : ℝ) (e : Bool → Seed) (b : Box) (s : Bool → Raw) : Prop where
  box : b.Ok w
  sub {p} : b.Within w p → w.domain A p
  good (i) : (e i).crit.Good
  works (i) : Works (b.Within w) (s i)
  foot (i) (p) : b.Within w p → p.x = w.base → s i p.ap = (e i).foot w p.ap

/-- Marginally more input regularity than in entropy (to take one
derivative of the critical profile). -/
structure Start (w : Wing) (A : Hy ℝ) (a : Hy (SmoothBranching.V 3)) (d α : Hy ℝ) (k : ℕ)
    (e : Hy (Bool → Seed)) (b : Hy Box) (s : Hy (Bool → Raw)) : Prop where
  setup : Ev (Setup w A e b s)
  far : Near atTop b.lo
  pair : Ev (0 < d ∧ d ≤ 1)
  pos : Ev (0 < α)
  money : α ≲ 1
  spin : ‖a‖ ^ 2 ≲ α
  seed : Estimate.O α (seedCost w A a d (k + 36) e)

/-! ### Boundary transfer geometry -/

theorem work {w : Wing} {b : Box} {p : Pt} (h : b.Ok w) (hp : b.Within w p) :
    p.Work := ⟨h.depth_mem hp.1, hp.2.2⟩

theorem freeze_region {w : Wing} {b : Box} {p : Pt} (h : b.Ok w)
    (hp : b.Within w p) :
    ∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, b.Within w (p.freeze y) :=
  rectangle (Ioo _ _) univ isOpen_Ioo isOpen_univ
    (by rw [closure_Ioo (h.right_gt hp.1).ne]; exact hp.2.1)
    (subset_closure (mem_univ _)) hp.2.2
    (fun _ ht _ hq => ⟨hp.1, Ioo_subset_Icc_self ht, hq⟩)

theorem left_band {A : ℝ} {b : Box} {p : Pt} (ha : 0 < A)
    (lo : b.lo = Real.log A) (ok : b.Ok Wing.past) (hp : b.Within Wing.past p)
    (ht : p.t = b.lo) : Wing.past.band A p := by
  refine ⟨hp.domain ok ha lo, ?_⟩
  change Real.exp p.t ≤ 2 * A
  rw [ht, lo, Real.exp_log ha]
  linarith

theorem zoom_region {A : ℝ} {b : Box} {p : Pt} (ha : 0 < A)
    (lo : b.lo = Real.log A) (ok : b.Ok Wing.past) (hp : b.Within Wing.past p)
    (ht : p.t = b.lo) :
    ∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, b.Within Wing.past (p.zoom y) ∧ Wing.past.band A (p.zoom y) := by
  let u := min (b.right Wing.past p.x) (Real.log (2 * A))
  have lt : b.lo < u :=
    lt_min (ok.right_gt hp.1) (lo.trans_lt (Real.log_lt_log ha (by linarith)))
  have lx : p.x - 1 < p.x := sub_lt_self _ zero_lt_one
  refine rectangle (Ioo b.lo u) (Ioo (p.x - 1) p.x) isOpen_Ioo isOpen_Ioo
    (by rw [closure_Ioo lt.ne, ht]; exact left_mem_Icc.mpr lt.le)
    (by rw [closure_Ioo lx.ne]; exact right_mem_Icc.mpr lx.le)
    hp.2.2 ?_
  rintro y ⟨lo', hi⟩ ⟨xl, xr⟩ hq
  have hx : (p.zoom y).x ∈ b.depths Wing.past := by
    have px : p.x ∈ b.depths Wing.past := hp.1
    rw [ok.past_depths] at *
    constructor
    · exact mul_nonneg px.1 (by linarith)
    · exact (mul_le_of_le_one_right px.1 (by linarith)).trans px.2
  have hw : b.Within Wing.past (p.zoom y) :=
    ⟨hx, ⟨lo'.le, hi.le.trans (min_le_left ..)⟩, hq⟩
  exact ⟨hw, hw.domain ok ha lo,
    (Real.le_log_iff_exp_le (by positivity)).mp (hi.le.trans (min_le_right ..))⟩

/-! ### Error differentiability -/

theorem cd_err [KP.ModelTheory] {p : Pt} {a : SmoothBranching.V 3} {H : Crit} {s : Raw}
    (hc : ContDiffAt ℝ ∞ s p.ap) (hg : H.Good) (hp : p.Work) :
    ContDiffAt ℝ ∞ (connErr a s) p ∧ ContDiffAt ℝ ∞ (weylErr a H s) p := by
  have h := smooth_bg a hg hp
  refine ⟨(cd_cylC hc).sub h.conn, ?_⟩
  rw [← funext (error_curv a H s)]
  exact (cd_cylW hc).sub h.curv

theorem cd_here (p : Pt) : ContDiffAt ℝ ∞ p.zoom p :=
  contDiff_zoom.contDiffAt.comp p (f := fun y => (p, y)) (contDiffAt_const.prodMk contDiffAt_id)

theorem cd_freeze (p : Pt) : ContDiffAt ℝ ∞ p.freeze p :=
  (contDiffAt_fst.fst.prodMk contDiffAt_const).prodMk contDiffAt_snd

theorem split_v (w : Wing) (l : ℝ) (a : SmoothBranching.V 3) (H : Crit) (s : Raw) (p : Pt) :
    (errors w l a H s).v p =
      (weight l w.κ p)⁻¹ • weylErr a H s p := by rw [← error_curv]; rfl

namespace Start

variable {w : Wing} {A : Hy ℝ} {a : Hy (SmoothBranching.V 3)} {d α : Hy ℝ} {k : ℕ}
  {e : Hy (Bool → Seed)} {b : Hy Box} {s : Hy (Bool → Raw)} {p : Hy Pt}

theorem bounds_iff :
    Estimate.O α (interiorCost w (b.Within w) a d k (fun i => (e i).crit) s) ↔
    Bounds w b (fun i => errors w b.lo a (e i).crit (s i)) d (α * σ b.lo) k := by
  simp only [interiorCost_iff, Bounds, ev_and, and_imp, split_v]
  refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => and_congr (unweight _ _) ?_
  let z : Hy ℝ := p.x ^ w.maxVPower
  have hz : (α * (σ p.t ^ w.κ * z) : Hy ℝ) = (α * z * σ p.t ^ w.κ : Hy ℝ) :=
    funext fun _ => by rw [← mul_assoc, mul_right_comm]
  have hz' : (α * σ b.lo * z : Hy ℝ) = (α * z * σ b.lo : Hy ℝ) :=
    funext fun _ => mul_right_comm ..
  rw [hz, hz']
  exact unweight _ _

variable [KP.ModelTheory] (h : Start w A a d α k e b s)
include h

theorem foot (hp : Ev (b.Within w p)) (hr : Ev p.Regular) (hx : Ev (p.x = w.base)) :
    Twin d (k + 32) (α * σ p.t ^ (w.h + 1)) (fun i y => connErr a (s i) (p.freeze y)) p ∧
    Twin d (k + 32) (α * σ p.t ^ (w.κ + 1))
      (fun i y => control w (weylErr a (e i).crit (s i) (p.freeze y))) p := by
  have hh : Ev (w.domain A p) := (h.setup.and hp).mono fun t => t.1.sub t.2
  obtain ⟨jc, jv⟩ := (seedCost_iff.mp h.seed).2.1 p hh hr hx
  have cd := (h.setup.and hp).mono fun t i =>
    cd_err (a := a) ((t.1.works i).cd p t.2).self_of_nhds (t.1.good i) (work t.1.box t.2)
  have eq : Ev (∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, ∀ i,
      s i (p.freeze y).ap = (e i).foot w (p.freeze y).ap) := by
    filter_upwards [h.setup, hp, hx] with _ hh hp hx
    exact (freeze_region hh.box hp).mono fun z hz => hz.mono fun y hy i =>
      hh.foot i (p.freeze y) hy hx
  have le : ((k + 32 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨AuxJet.transfer_twin (jc.of_le (by omega)) ?_ ?_,
    AuxJet.transfer_twin (jv.of_le (by omega)) ?_ ?_⟩
  · exact cd.mono fun t i => ((t i).1.comp p (f := p.freeze) (cd_freeze p)).of_le le
  · exact eq.mono fun t => t.mono fun _ t => t.mono fun _ t i => by
      unfold connErr cyl; rw [t i]
  · exact cd.mono fun t i =>
      ((control w).contDiff.contDiffAt.comp p ((t i).2.comp p (f := p.freeze) (cd_freeze p))).of_le le
  · exact eq.mono fun t => t.mono fun _ t => t.mono fun _ t i => by
      unfold weylErr cyl; rw [t i]

/-- Box estimate with separate lateral cost. -/
theorem core [Theory] {M : Hy ℝ} (hm : Ev (α ≤ M))
    (left : w = .past → ∀ p : Hy Pt, Ev (b.Within w p) → Ev p.Regular →
      Ev (p.t = b.lo) → Twin d (k + 32) (M * σ p.t ^ w.κ)
        (fun i y => weylErr a (e i).crit (s i) (p.zoom y)) p)
    (low : Ev (M = α) ∨ (w = .past ∧
      Estimate.O α (interiorCost w (b.Within w) a d ((k + 32) / 2 + 1) (fun i => (e i).crit) s))) :
    Estimate.O M (interiorCost w (b.Within w) a d k (fun i => (e i).crit) s) := by
  have tiny := tiny h.far
  apply bounds_iff.mpr
  refine Theory.estimate (n := k + 32) (S := system w) (A := α * σ b.lo) (η := σ b.lo)
    ?_ (by omega) (by omega)
  refine ⟨system_ok w, ?_, h.pair.mono (fun t => t.1.ne'), ?_, ?_, tiny, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.setup.mono fun t => t.box).and (h.far.ev (eventually_ge_atTop 0))
  · exact h.pos.mono fun t => mul_pos t (Real.exp_pos _)
  · simpa only [one_mul] using h.money.mul_strict tiny (.of_forall one_ne_zero)
  · exact h.setup.mono fun t i p hp =>
      errors_law a w _ (t.works i) (t.good i) hp (work t.box hp)
  · intro p hp
    obtain ⟨hm, hr⟩ := ev_and.mp hp
    have hw := (h.setup.and hm).mono fun t => work t.1.box t.2
    obtain ⟨z, hz⟩ := pose_exists h.far (hm.mono fun t => t.2.1.1) hw hr
    exact sources w s hz h.money h.spin (h.setup.mono fun t => t.good)
      ((critCost_iff.mp (seedCost_iff.mp h.seed).1 p hw hr).of_le (by omega))
  · intro p hp
    obtain ⟨jc, jv⟩ := h.foot (hp.mono fun t => t.1) (hp.mono fun t => t.2.1)
      (hp.mono fun t => t.2.2)
    refine ⟨unweight_gain _ _ jc, ?_⟩
    simp only [split_v, map_smul]
    exact unweight_gain _ _ jv
  · intro hw p hp
    simp only [split_v]
    exact (unweight b.lo w.κ).mp (left hw p (hp.mono fun t => t.1)
      (hp.mono fun t => t.2.1) (hp.mono fun t => t.2.2))
  · exact hm.mono fun h => mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  · exact low.imp (fun h => h.mono fun e => congrArg (· * _) e)
      fun h => ⟨h.1, bounds_iff.mp h.2⟩

/-- From a past collar, the lateral cost is just the seed price. -/
theorem with_collar [Theory] (ha : Ev (0 < A))
    (parts : Ev (∀ i, Partial w A (e i) b (s i))) :
    Estimate.O α (interiorCost w (b.Within w) a d k (fun i => (e i).crit) s) := by
  refine h.core (.of_forall le_rfl) ?_ (Or.inl (.of_forall rfl))
  rintro rfl p hp hr ht
  have band : Ev (Wing.past.band A p) := by
    filter_upwards [parts, ha, hp, ht] with _ t a p h
    exact left_band a (t false).lo (t false).box p h
  have jv := ((seedCost_iff.mp h.seed).2.2 p rfl band hr).2
  apply AuxJet.transfer_twin (jv.of_le (by omega))
  · filter_upwards [h.setup, hp] with _ t hp
    intro i
    refine ContDiffAt.of_le
      (ContDiffAt.comp p (g := weylErr a (e i).crit (s i)) ?_ (cd_here p))
      (show ((k + 32 : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    rw [zoom_self]
    exact (cd_err ((t.works i).cd p hp).self_of_nhds (t.good i) (work t.box hp)).2
  · filter_upwards [parts, ha, hp, ht] with _ t a hp ht
    exact (zoom_region a (t false).lo (t false).box hp ht).mono fun _ g =>
      g.mono fun y hy i => by
        unfold weylErr cyl
        rw [(t i).band _ hy.1 hy.2]

end Start

/-!
## Closing the finite-box estimate

The characteristic speed needed for continuation and uniqueness on thinner
sets retains an x at scri. At each point the normalized connection is
asymptotically the Minkowski one; this gives all the needed safety.
-/

def Clear (p : Pt) (s : Raw) : Prop :=
  let u := State.ofConn (cylC s p) 0
  1 / 2 ≤ u.det p.x ∧ -(3 / 4) ≤ u.depthRate p.x 1

theorem safe_of_clear {w : Wing} {b : Box} {s : Raw}
    (ok : b.Ok w) (hs : Works (b.Within w) s)
    (h : ∀ p, b.Within w p → p.Regular → Clear p s) :
    Safe (b.Within w) s := by
  intro p hp
  have c : Clear p s := by
    let r := ‖p.q‖⁻¹
    have n := norm_pos_iff.mpr hp.2.2
    have nr : 0 < r := inv_pos.mpr n
    have hc := h (p.1, r • p.q) ⟨hp.1, hp.2.1, smul_ne_zero nr.ne' hp.2.2⟩ (by
      change ‖r • p.q‖ ∈ Icc (1 / 2 : ℝ) 2
      rw [norm_smul, Real.norm_of_nonneg nr.le, show r * ‖p.q‖ = 1 from inv_mul_cancel₀ n.ne']
      constructor <;> norm_num)
    unfold Clear cylC at hc
    rw [deg_cyl (hs.equiv p hp) _ nr] at hc
    exact hc
  have same : SameFrame (cyl s p) (State.ofConn (cylC s p) 0) := rfl
  have d : 1 / 2 ≤ (cyl s p).det p.x := by rw [same.det]; exact c.1
  have v : -(3 / 4) * p.x ≤ (cyl s p).speed p.x 1 := by
    rw [same.speed, State.speed_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left c.2 (work ok hp).1.1
  have t := Real.exp_pos p.t
  have e : (Real.exp p.t)⁻¹ * p.x = p.ap.w := by rw [← Real.exp_neg, mul_comm]; rfl
  rw [cyl, State.zoom_det t.ne', e] at d
  rw [cyl, State.zoom_speed t.ne', e] at v
  refine ⟨d, ?_⟩
  rw [neg_mul (2 : ℝ), Real.exp_neg, two_mul, Real.exp_add, ← sq, ← div_eq_mul_inv]
  exact (div_le_iff₀' (pow_pos t _)).mpr v

theorem clear_near {s : Hy Raw} {p : Hy Pt} {x : ℝ} (hx : x ≤ 7 / 5)
    (hn : Near (𝓝 x) p.x) (hc : Near (𝓝 mink) (cylC s p)) : Ev (Clear p s) := by
  have n : Near (𝓝 (State.ofConn mink 0)) (State.ofConn (cylC s p) 0) :=
    hc.prodMk (.const _)
  have cd : ContinuousAt (fun z : State × ℝ => z.1.det z.2) (.ofConn mink 0, x) := by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
    ap_reg
  have d := (n.prodMk hn).map_nhds cd
  have v := (n.prodMk (hn.prodMk (.const 1))).map_nhds
    (State.continuousAt_depthRate (reg_mink x))
  have e : (State.ofConn mink 0).depthRate x 1 = -x / 2 := by
    simp [State.depthRate, mink_Yw, mink_Zw]
  rw [e] at v
  rw [mink_det] at d
  exact (d.ev (le_mem_nhds (by norm_num))).and (v.ev (le_mem_nhds (by linarith)))

theorem side {w : Wing} {b : Box} {p : Pt} (ok : b.Ok w) (hp : b.Within w p) :
    p.x = w.base ∨ 0 < p.x := by
  cases w with
  | past => exact (work ok hp).1.1.eq_or_lt.imp_left Eq.symm
  | future =>
    have h := hp.1
    rw [uIcc_of_ge ((show b.stop < Wing.future.base from ok.2.2.1 rfl).le)] at h
    exact Or.inr (ok.1.trans_le h.1)

variable [KP.ModelTheory]
  {w : Wing} {A : Hy ℝ} {a : Hy (SmoothBranching.V 3)} {d α : Hy ℝ} {k : ℕ}
  {e : Hy (Bool → Seed)} {b : Hy Box} {s : Hy (Bool → Raw)}

theorem safe (h : Start w A a d α k e b s)
    (est : Estimate.O α (interiorCost w (b.Within w) a d k (fun i => (e i).crit) s))
    (i : Bool) :
    Ev (Safe (b.Within w) (s i)) := by
  suffices hh : Ev (∀ p, b.Within w p → p.Regular → Clear p (s i)) from
    (h.setup.and hh).mono fun t => safe_of_clear t.1.box (t.1.works i) t.2
  simp only [ev_forall, ev_imp]
  intro p hp hr
  obtain ⟨z, hz⟩ := pose_exists h.far (hp.mono fun t => t.2.1.1)
    ((h.setup.and hp).mono fun t => work t.1.box t.2) hr
  have tinyPow (n : ℕ) (hn : 1 ≤ n) : α * σ p.t ^ n ≺ 1 := by
    ugrow [h.money, hz.small hn]
  have size : ‖connErr a (s i) p‖ ≺ 1 := by
    rcases ev_or.mp ((h.setup.and hp).mono fun t => side t.1.box t.2) with foot | bulk
    · have t := ((h.foot hp hr foot).1.member i).val
      simp only [show ∀ y : Pt, y.freeze y = y from fun _ => rfl] at t
      exact (Budget.bound_base.mp t).trans_strict (tinyPow _ (Nat.succ_pos _))
    · have t := ((interiorCost_iff.mp est p hp hr bulk).1.member i).val
      simp only [zoom_self] at t
      exact (Budget.bound_base.mp t).trans_strict (tinyPow _ (by cases w <;> decide))

  apply clear_near (s := s i) (p := p) hz.depth.2 hz.near.fst.snd
  have n : Near (𝓝 0) (cylC (s i) p - cone a p) := by
    rw [near_nhds_iff]
    simp only [dist_zero_right, error_conn]
    exact size
  have m : Near (𝓝 mink) (cone a p) :=
    (hz.args (k := 0) (spin_finite h.money h.spin)).snd.near
  simpa only [zero_add, sub_add_cancel] using n.add m

omit [KP.ModelTheory] in
theorem far (w : Wing) (ha : Near atTop A)
    (lo : Ev (b.lo = Real.log (w.start A))) : Near atTop b.lo := by
  have t : Near atTop (w.start A) := by
    cases w
    · exact ha
    · exact ha.tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  exact (t.map Real.tendsto_log_atTop).congr (lo.mono Eq.symm)

theorem finite_boxes [Entropy.Theory] : WingTheory where
  estimate {w A a d α} base {k e} ok seed {b s} parts := by
    have ha : Ev (0 < A) := base.large.ev (eventually_gt_atTop 0)
    have start : Start w A a d α k e b s := by
      refine ⟨?_, far w base.large (parts.mono fun t => (t false).lo),
        base.pair, base.pos, base.small.bound, base.spin, seed⟩
      filter_upwards [ok, parts, ha] with _ ok parts ha
      exact ⟨(parts false).box, fun hp => hp.domain (parts false).box ha (parts false).lo,
        fun i => (ok i).good, fun i => (parts i).works, fun i => (parts i).foot⟩
    have est := start.with_collar ha parts
    exact ⟨((safe start est false).and (safe start est true)).mono fun t => by
      rintro (_|_)
      · exact t.1
      · exact t.2, est⟩

end Reduce

/-!
## AP reduction and wing estimate: result

Besides the small-data estimate in finite boxes we prove persistence of
all orders in a fixed smooth past wing where the estimate holds at a fixed,
sufficiently high order.

Restart the box at any sufficiently late time. Up to the restart, including
therefore at the new left boundary, we have estimates at the higher
order by compactness, at *some* price. The persistence variant of the
entropy estimate then maintains this price going forward. In the proof,
the restart time is infinite; so is possibly the price. A bound for a
standard object over its whole ultrapower domain, at any fixed hyperreal
price, already gives a standard bound.
-/

public theorem wingProvider [AP.KP.ModelTheory] [Entropy.Theory] : WingTheory :=
  Reduce.finite_boxes

@[expose] public def PastCost (A : ℝ) (a : SmoothBranching.V 3) (e : Seed) (s : Raw) (k : ℕ) : Prop :=
  Estimate.O 1 (interiorCost .past (Wing.past.domain A) a 1 k
    (fun _ => e.crit) (fun _ => s))

section
open Reduce

theorem forget {M : Hy ℝ} {e : Estimate} (h : Estimate.O M e) : Estimate.O 1 e := by
  obtain ⟨C, H⟩ := h
  obtain ⟨i, h⟩ := H.exists
  refine ⟨C*|@M i|, .of_forall ?_⟩
  intro _
  rw [abs_one, mul_one]
  exact h

theorem enlarge {e : Hy Estimate} (h : Ev (∃ B, e.holds B)) :
    ∃ M : Hy ℝ, Ev (1 ≤ M) ∧ Estimate.O M e := by
  obtain ⟨B, hB⟩ := ev_exists.mp h
  refine ⟨max B 1, .of_forall (le_max_right ..), 1, ?_⟩
  filter_upwards [hB] with _ hb
  rw [one_mul]
  exact e.mono ((le_max_left ..).trans (le_abs_self _)) hb

def early (A : ℝ) (a : SmoothBranching.V 3) (e : Seed) (s : Raw) (r : ℝ) (k : ℕ) : Estimate :=
  .all (fun p : Pt => Wing.past.domain A p ∧ p.Regular ∧ p.t ≤ r) fun p =>
    .both (.jet 1 k (σ p.t ^ Wing.past.h) (fun _ y => connErr a s (p.zoom y)) p)
      (.jet 1 k (σ p.t ^ Wing.past.κ) (fun _ y => weylErr a e.crit s (p.zoom y)) p)

variable {A : ℝ} {a : SmoothBranching.V 3} {e : Seed} {s : Raw} {k : ℕ}

theorem early_iff {r M : Hy ℝ} :
    Estimate.O M (early A a e s r k) ↔
      ∀ p : Hy Pt, Ev (Wing.past.domain A p) → Ev p.Regular → Ev (p.t ≤ r) →
      Twin 1 k (M * σ p.t ^ Wing.past.h) (fun _ y => connErr a s (p.zoom y)) p ∧
      Twin 1 k (M * σ p.t ^ Wing.past.κ) (fun _ y => weylErr a e.crit s (p.zoom y)) p := by
  simp only [early, Estimate.o_all, Estimate.o_both, Estimate.o_jet, ev_and, and_imp]

variable [KP.ModelTheory] (ha : 0 < A) (he : e.Ok .past A)
  (hs : Extends .past A e s)
include ha he hs

theorem early_std (r : ℝ) : ∃ B, (early A a e s r k).holds B := by
  suffices Estimate.O 1 (early A a e s r k) by
    obtain ⟨C, H⟩ := this
    exact ⟨_, ev_const.mp H⟩
  apply early_iff.mpr
  intro p hp hq hr
  have ht : Ev (p.t ∈ Icc (Real.log A) r) :=
    (hp.and hr).mono fun h => ⟨((Wing.domain_iff ha).mp h.1).1, h.2⟩
  have hx : Ev (p.x ∈ Icc (0 : ℝ) (7 / 5)) := hp.mono fun h => h.2.1
  obtain ⟨z, tI, work, hn⟩ := near_small ht hx hq
  have hz := (Wing.domain_iff (w := .past) ha).mpr ⟨tI.1, work⟩
  have cd := cd_err (a := a) (hs.works.cd _ hz).self_of_nhds he.good work
  exact ⟨(small_zoom hn (.single (.of_near (contDiffAt_infty.mp cd.1 k) hn))).mono (small_bound hn _),
    (small_zoom hn (.single (.of_near (contDiffAt_infty.mp cd.2 k) hn))).mono (small_bound hn _)⟩

omit [KP.ModelTheory] in
theorem restart {l t : ℝ} (hl : Real.log A ≤ l) (ht : l ≤ t) :
    Setup .past A (fun _ => e) ⟨l, t + 1, 7 / 5⟩ (fun _ => s) := by
  have sub (p) (hp : Box.Within .past ⟨l, t + 1, 7 / 5⟩ p) : Wing.past.domain A p := by
    refine (Wing.domain_iff ha).mpr ⟨hl.trans hp.2.1.1, ?_, hp.2.2⟩
    have h : p.x ∈ uIcc (0 : ℝ) (7 / 5) := hp.1
    rw [uIcc_of_le (by norm_num)] at h
    exact h
  refine ⟨⟨?_, fun _ => le_rfl, nofun, ?_⟩, sub _, fun _ => he.good,
    fun _ => ⟨fun p h => hs.works.cd p (sub p h),
      fun p h => hs.works.full p (sub p h), fun p h => hs.works.equiv p (sub p h)⟩,
    fun _ p h => hs.foot p (sub p h)⟩
  · show (0 : ℝ) < 7 / 5; norm_num
  · show l + 1 ≤ t + 1 + 0; linarith

omit [KP.ModelTheory] ha he hs in
theorem PastCost.lower {j : ℕ} (h : PastCost A a e s k) (hj : j ≤ k) :
    PastCost A a e s j :=
  interiorCost_iff.mpr fun p hp hr hx =>
    let g := interiorCost_iff.mp h p hp hr hx
    ⟨g.1.of_le hj, g.2.of_le hj⟩

theorem step [Entropy.Theory] (hi : PastCost A a e s ((k + 32) / 2 + 1))
    (hc : ∀ j, Estimate.O 1 (seedCost .past A a 1 j (fun _ => e))) :
    PastCost A a e s k := by
  let l : Hy ℝ := UIdx.index
  have hl : Near atTop l := (near_atTop.mpr ev_index).map tendsto_natCast_atTop_atTop
  have hstart := hl.ev (eventually_ge_atTop (Real.log A))
  have h : Ev (∃ B, (early A a e s l (k + 32)).holds B) := .of_forall (early_std ha he hs _)
  obtain ⟨M, hM, em⟩ := enlarge h
  apply forget (M := M)
  apply interiorCost_iff.mpr
  intro p hp hr hx
  rcases ev_or.mp (.of_forall (le_total p.t l) : Ev (p.t ≤ l ∨ l ≤ p.t)) with hl' | hl'
  · obtain ⟨u, v⟩ := early_iff.mp em p hp hr hl'
    simp only [Wing.maxVPower, Real.rpow_zero, mul_one]
    exact ⟨u.of_le (by omega), v.of_le (by omega)⟩

  let b : Hy Box := ⟨l, p.t + 1, 7 / 5⟩
  have hu : Start .past A a 1 1 k (fun _ => e) b (fun _ => s) :=
    ⟨(hstart.and hl').mono fun h => restart ha he hs h.1 h.2, hl,
      .of_forall ⟨zero_lt_one, le_rfl⟩, .of_forall zero_lt_one, .rfl, .const _, hc _⟩
  have sub {z : Hy Pt} (hz : Ev (b.Within .past z)) : Ev (Wing.past.domain A z) :=
    (hu.setup.and hz).mono fun h => h.1.sub h.2
  refine interiorCost_iff.mp (hu.core hM ?_ (Or.inr ⟨rfl, ?_⟩)) p ?_ hr hx
  · intro _ z hz zr zt
    exact (early_iff.mp em z (sub hz) zr (zt.mono fun h => h.le)).2
  · exact interiorCost_iff.mpr fun z hz => interiorCost_iff.mp hi z (sub hz)
  · filter_upwards [hp, hl'] with _ hp hl
    exact ⟨Icc_subset_uIcc hp.2.1, ⟨hl, show p.t ≤ p.t + 1 + 0 from by linarith⟩, hp.2.2⟩

end

/-- Smooth-data persistence on a fixed past wedge. -/
public theorem persist [AP.KP.ModelTheory] [Entropy.Theory]
    {A : ℝ} {a : SmoothBranching.V 3} {e : Seed} {s : Raw}
    (ha : 3 ≤ A) (he : e.Ok .past A) (hs : Extends .past A e s)
    (hc : ∀ k, Estimate.O 1 (seedCost .past A a 1 k (fun _ => e)))
    {k : ℕ} (hk : 64 ≤ k) (hi : PastCost A a e s k) :
    ∀ m, PastCost A a e s m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ k
    · exact hi.lower hm
    · exact step (by linarith) he hs (ih _ (by omega)) hc

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

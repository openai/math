module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APISpan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APICalibration
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Span
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot.Sec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Reading the gauge and signal

Proof of the span contract. On good pairs (tangent to retarded-time levels),
differentiate the precise metric remainder. We read off news `2 P` with
negligible calibration error; use this in the gauge and projection estimates,
then convert charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Span

open Panel Past

/-! ### Real retarded derivative -/

section

def glitch (a : Lace) (f : Rig) (c : V 4) :=
  pd 0 (a.P f) c - c 0 • pd 0 (a.Q f) c

def line (p : V 4) (t : ℝ) := p + t • (Pi.single 0 1 : V 4)

lemma tangent {p : V 4} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V 4 → E} (d : DifferentiableAt ℝ g p) :
    HasDerivAt (g ∘ line p) (pd 0 g p) 0 := by
  have h : HasDerivAt (line p) (Pi.single 0 1) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single 0 1 : V 4)).const_add p
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  simpa [line] using d.hasFDerivAt

def boostMap (p : V 4) : Mat 4 4 →ₗ[ℝ] Mat 3 3 where
  toFun := boost p
  map_add' := by
    intro h g
    ext
    simp [boost, bil, Matrix.add_mulVec]
  map_smul' := by
    intro t g
    ext
    simp [boost, bil, Matrix.smul_mulVec]

lemma sigma_deriv {l : Sleeve} {p : V 4} (a : Lace) (f : Rig)
    (hs : sp p ≠ 0) (ht : scale l p ≠ 0)
    (dP : DifferentiableAt ℝ (a.P f) (l.view p))
    (dQ : DifferentiableAt ℝ (a.Q f) (l.view p)) :
    HasDerivAt ((a.sigma f ∘ l.view) ∘ line p)
      (a.P f (l.view p) - l.view p 0 • glitch a f (l.view p)) 0 := by
  have e : a.sigma f ∘ l.view =
      fun q => scale l q • (a.P f ∘ l.view) q - (a.Q f ∘ l.view) q := by
    funext q
    simp only [Function.comp_apply, Lace.sigma, view_eq, tx_zero, inv_inv]
  rw [e]
  have dv := (cd_view l hs ht).differentiableAt one_ne_zero
  have d₁ := (diff_scale l hs).fun_smul (dP.comp p dv)
  have d₂ := dQ.comp p dv
  have h := tangent (d₁.fun_sub d₂)
  rw [pd_fun_sub d₁ d₂, pd_fun_smul (diff_scale l hs) (dP.comp p dv),
    pd_zero_scale l hs, one_smul, pd_zero_comp_view l hs ht dP,
    pd_zero_comp_view l hs ht dQ] at h
  have m : scale l p * -(l.view p 0 ^ 2) = -l.view p 0 := by
    rw [view_eq, tx_zero]
    field_simp
  rw [smul_smul, m, neg_smul, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] at h
  rw [glitch, smul_sub, smul_smul, ← pow_two, ← sub_add]
  exact h

/-- Flux identity along the line; angle and radius don't vary there. -/
lemma read_flux {l : Sleeve} {f : Rig} {p : V 4} {g : Rep}
    (hs : sp p ≠ 0) (ht : scale l p ≠ 0)
    (ho : DifferentiableAt ℝ (offset g) p)
    (hr : DifferentiableAt ℝ (remainder l f g) p)
    (dP : DifferentiableAt ℝ ((f.cal l).P f) (l.view p))
    (dQ : DifferentiableAt ℝ ((f.cal l).Q f) (l.view p)) :
    flux g p - (2 / rad (sp p)) • (f.cal l).P f (l.view p) =
      pd 0 (remainder l f g) p -
        (2 / rad (sp p)) • (l.view p 0 • glitch (f.cal l) f (l.view p)) := by
  have hd : pd 0 (offset g) p = pd 0 g p := pd_sub_const _
  have b : HasDerivAt (boost p ∘ (offset g ∘ line p)) (flux g p) 0 :=
    (boostMap p).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (hd ▸ tangent ho)
  have e : remainder l f g ∘ line p = fun t =>
      (boost p ∘ (offset g ∘ line p)) t -
      (2 / rad (sp p)) • (((f.cal l).sigma f ∘ l.view) ∘ line p) t := by
    funext t
    have h : sp (line p t) = sp p := by simp [line, sp_add, sp_smul, sp_single_zero]
    simp only [Function.comp_apply, remainder, boost, roll, angle, h]
  have h := tangent hr
  rw [e] at h
  rw [h.unique (b.fun_sub ((sigma_deriv _ _ hs ht dP dQ).fun_const_smul _)), smul_sub]
  abel

end

/-! ### Errors on lace charts -/

def errors (a : Lace) (f : Rig) (c : V 4) :=
  ((a.P f c).trace, a.P f c *ᵥ sp c, glitch a f c)

lemma errors_le {a : Lace} {f : Rig} {c : V 4} {ε : ℝ} (laws : a.Laws f c ε) :
    ‖errors a f c‖ ≤ ε := by
  rw [errors, Prod.norm_def, Prod.norm_def]
  exact max_le (by simpa only [Match, sub_zero] using laws.stfP.trace)
    (max_le (by simpa only [Match, sub_zero] using laws.stfP.radial) laws.news)

variable {m : Model} {k j : ℕ∞ω} {ρ δ : ℝ} {z : Depth} {f : Hy Rig}
    (blend : Blend m k ρ z f) (pad : m.Pad k ρ δ)
    {n : ℕ}

local notation "l" => m.sl
local notation "a" => f.cal m.sl
local notation "b" => z.cheap
local notation "R" => z.R

lemma arc_move {c d : Hy (V 4)} (arc : m.Arc δ c) (close : ‖d - c‖ ≺ 1) :
    m.Arc δ d := by
  obtain ⟨x, hx, near⟩ := arc
  refine ⟨x, hx, ?_⟩
  have bound : Ev (‖d - x‖ ≤ ‖d - c‖ + ‖c - x‖) :=
    Eventually.of_forall fun _ => norm_sub_le_norm_sub_add_norm_sub ..
  ugrow [near, close, bound]

section

variable {c : Hy (V 4)}
include blend pad

lemma negligible [ScriAPI] (arc : m.Arc δ c) :
    ‖errors a f c‖ ≺[z.large] 1 := by
  obtain ⟨ε, tiny, laws⟩ := ScriAPI.frame blend pad arc
  have bound : Ev (‖errors a f c‖ ≤ ε) := laws.mono errors_le
  ugrow [bound, tiny]

variable [CurveAPI]

lemma cost_frame (low : (↑(n + 2) : ℕ∞ω) + 2 ≤ k) (arc : m.Arc δ c) :
    JetAt b (n + 2) 1 ((a).frame f) c := by
  have h := (CurveAPI.curve blend pad arc).cost_frame _ low
  exact ⟨h.cd, h.bound _ le_rfl⟩

lemma moderate (low : (↑(n + 2) : ℕ∞ω) + 2 ≤ k) (arc : m.Arc δ c) :
    JetAt z.large (n + 1) 1 (errors a f) c := by
  refine JetAt.mono_budget ?_ (Pilot.depth_compare z)
  have tail := (cost_frame blend pad low arc).snd.snd.snd.snd
  have hp : JetAt b (n + 2) 1 ((a).P f) c := tail.fst
  have hq : JetAt b (n + 2) 1 ((a).Q f) c := tail.snd
  have weak := hp.of_le (Eventually.of_forall fun _ => Nat.le_succ (n + 1))
  obtain ⟨x, _, hx⟩ := Model.arc_iff.mp arc
  have hc : JetAt b (n + 1) 1 id c := .of_near contDiffAt_id hx
  exact (jet_trace weak).prodMk
    ((jet_mulVec weak (.of_near contDiff_sp.contDiffAt hx) (by ugrow [])).prodMk
      ((hp.pd 0).sub (jet_smul (hc.apply 0) (hq.pd 0) (by ugrow []))))

lemma sharper [ScriAPI] (low : (↑(n + 2) : ℕ∞ω) + 2 ≤ k) (arc : m.Arc δ c) :
    JetAt b n R⁻¹ (errors a f) c := by
  have h : jnorm n (errors a f) c ≺[z.large] 1 :=
    Pilot.promote
      (fun _ close => negligible blend pad (arc_move arc close))
      (fun _ close => moderate blend pad low (arc_move arc close))
  refine ⟨((moderate blend pad low arc).of_le
    (Eventually.of_forall fun _ => Nat.le_succ n)).cd, ?_⟩
  ugrow [h, Pilot.depth_mild z]

lemma firmer [CoastAPI] (firm : Firm m k ρ f)
    (low : (n : ℕ∞ω) + 2 ≤ k) (arc : m.Arc δ c) :
    ∃ A : Hy ℝ, A ≺ 1 ∧
      JetAt .base n A (fun x => (a).P f x - m.line.P m.f x) c := by
  have curve := CurveAPI.curve blend pad arc
  let A : Hy ℝ := jnorm n (fun x => (a).frame f x - m.line.frame m.f x) c
  have d : JetAt .base n A (fun x => (a).frame f x - m.line.frame m.f x) c := by
    refine ⟨?_, .rfl⟩
    filter_upwards [(curve.cost_frame _ low).cd,
      (CoastAPI.coast blend.valid).ev_arcs arc] with i cd mem
    exact cd.sub ((pad.margin mem).cd_frame mem.1 low)
  exact ⟨A, curve.firm_frame firm _ low n le_rfl, d.snd.snd.snd.snd.fst⟩

end

/-! ### Extraction on panels -/

variable {g : Hy Rep} {p : Hy (V 4)}
    (room : j + 100 ≤ k) (lane : Ev (p ∈ m.Lane (padding δ) z.R))
    (sym : Ev (∀ᶠ q in 𝓝 p, (g q).IsSymm))
    (score : Score m.sl j z f g p)

local notation "U" => scale l p
local notation "Φ" => into l R (scale l p)
local notation "x" => center R p
local notation "P" => (Lace.P a f ∘ m.sl.view)

include pad lane in
lemma range : Range l R p := by
  apply range_of_lane _ lane
  unfold padding
  linarith [pad.small]

include room in
lemma enough (low : (↑(n + 1) : ℕ∞ω) ≤ j) :
    (↑(n + 2) : ℕ∞ω) + 2 ≤ k := by
  have h : (↑(n + 2) : ℕ∞ω) ≤ j + 1 := by
    rw [Nat.cast_succ]
    gcongr
  exact ((add_le_add_left h 2).trans (by rw [add_assoc]; gcongr; decide)).trans room

lemma through (light : Light l R p) : Ev (Φ x = p) :=
  light.nz.mono fun h => into_center l h _

include blend pad lane in
lemma at_view [CoastAPI] (light : Light l R p) : m.Arc δ (m.sl.view (Φ x)) := by
  apply (CoastAPI.coast blend.valid).view_arc pad.pos pad.small
  · filter_upwards [lane, through light] with i mem e; rw [e]; exact mem.2
  · filter_upwards [light.nonzero, through light] with i hs e; rwa [e]

variable [CoastAPI] [CurveAPI] [ScriAPI]
include blend pad room lane sym score

lemma extract (near : slip p ≺ R) (low : (↑(n + 1) : ℕ∞ω) ≤ j) :
    JetAt b n (R⁻¹ ^ 2) (LR.H g ∘ Φ) x ∧
    JetAt b n R⁻¹ ((fun q => screenSignal g q - (2 : ℝ) • P q) ∘ Φ) x := by
  have light := (range pad lane).light near
  have w := light.window
  have arc := at_view blend pad lane light
  have lev := enough room low
  obtain ⟨ho, hr⟩ := score.cone near _ low
  have hs : Ev (∀ᶠ q in 𝓝 (Φ x), (g q).IsSymm) := by
    filter_upwards [through light, sym] with i e h; rwa [e]
  have view := (w.jet_view n).mono_budget (Budget.base_le b)
  have err := view.comp_left (sharper blend pad lev arc) (.const n)
  apply cone w (Pilot.depth_gap z) hs ho P _ err.fst
  · refine err.snd.fst.congr ?_
    exact Eventually.of_forall fun _ => Eventually.of_forall fun y => by
      simp only [Function.comp_apply, errors, Sleeve.view, sp_tx]
  have hrad : JetAt b n R⁻¹ ((fun q => 2 / rad (sp q)) ∘ Φ) x := by
    simp only [div_eq_mul_inv]
    exact jet_smul (jet_fixed _) ((w.jet_rad_inv n).mono_budget (Budget.base_le b)) (by ugrow [])
  have hpd := (jet_pd w hr).mono (show U⁻¹ * (U / R ^ 2) ≲[b] R⁻¹ ^ 2 by ugrow [])
  refine (hpd.sub (jet_smul hrad
    (jet_smul (view.apply 0) err.snd.snd .rfl) (by ugrow []))).congr ?_
  filter_upwards [w.clear, ev_diff w ho, ev_diff w hr,
    (cost_frame blend pad lev arc).cd, view.cd] with i c diff₁ diff₂ frame v
  filter_upwards [c.eventually, diff₁, diff₂,
    v.continuousAt.eventually (frame.eventually (by simp [-Nat.cast_add]))] with y cy h₁ h₂ h
  have d := (h.differentiableAt (by simp)).snd.snd.snd.snd
  exact read_flux (cy.space_into _) (cy.pos_into _).ne' h₁ h₂ d.fst d.snd

/-! ### Conversion to the LR panels -/

variable (band : Band)

lemma limits [Request] [Design] [Scene] (same : Ev (z.h = h)) :
    ExitBounds j band R g p := by
  have cmp : b ≤ Budget.poly 0 h⁻¹ := by
    rintro _ ⟨d, hd, he⟩
    refine ⟨d, hd, ?_⟩
    filter_upwards [he, same] with i h₁ h₂
    rwa [← h₂]
  apply bounds_iff.mpr
  intro i lo
  have hi : (i : ℕ∞ω) ≤ j := le_trans le_self_add lo
  rw [← Nat.cast_succ] at lo
  have hr := range pad lane
  by_cases near : slip p ≺ R
  · have light := hr.light near
    have gauge := (extract blend pad room lane sym score near lo).1
    exact ⟨(nav_cone band light (score.cone near _ hi).1).mono_budget cmp,
      (nav_cone band light gauge).mono_budget cmp⟩
  · have far : R ≲ slip p := not_not.mp near
    have gauge := body (Pilot.depth_gap z) (score.body far _ lo)
    exact ⟨(nav_body band hr (score.body far _ hi)).mono_budget cmp,
      (nav_body band hr gauge).mono_budget cmp⟩

lemma value (low : 32 ≤ j) (short : slip p ≲[b] 1) :
    ‖screenSignal g p - (2 : ℝ) • P p‖ ≺[b] 1 := by
  have near : slip p ≺ R := by ugrow [short, Pilot.depth_gap z]
  have light := (range pad lane).light near
  have step : (↑(0 + 1) : ℕ∞ω) ≤ j := le_trans (by decide) low
  have bound := (extract blend pad room lane sym score near step).2.val
  have e : Ev (‖screenSignal g p - (2 : ℝ) • P p‖ =
      ‖screenSignal g (Φ x) - (2 : ℝ) • P (Φ x)‖) := by
    filter_upwards [through light] with i he; rw [he]
  dsimp only [Function.comp_apply] at e bound ⊢
  ugrow [bound, Pilot.depth_gap z, e]

lemma clear (firm : Firm m k ρ f) (near : slip p ≺ R) (news : V 4 → Mat 3 3)
    (same : Ev (∀ᶠ q in 𝓝 p, news (tx (slip q) (angle q)) =
      (2 : ℝ) • m.line.P m.f (m.sl.view q))) :
    ClearSignal j band g news p := by
  apply clear_iff.mpr
  intro i lo
  have low : (i : ℕ∞ω) + 2 ≤ k :=
    (add_le_add (le_trans le_self_add lo) (by decide)).trans room
  rw [← Nat.cast_succ] at lo
  have light := (range pad lane).light near
  have arc := at_view blend pad lane light
  obtain ⟨A, hA, jet⟩ := firmer blend pad firm low arc
  have diff := (light.window.jet_view i).comp_left jet (.const i)
  let error : Hy (V 4 → Mat 3 3) := (fun q => screenSignal g q - (2 : ℝ) • P q) ∘ Φ
  have read : JetAt b i R⁻¹ error x := (extract blend pad room lane sym score near lo).2
  let B : Hy ℝ := |A| + |jnorm i error x|
  have tiny : B ≺ 1 := by
    unfold B
    ugrow [read.bound, hA, Pilot.depth_gap z]
  have small : JetAt .base i B error x :=
    ⟨read.cd, by unfold B; ugrow []⟩
  refine ⟨B, tiny, nav_cone band light ?_⟩
  refine (small.add (jet_smul (jet_fixed 2) diff (by unfold B; ugrow []))).congr ?_
  filter_upwards [same, through light] with t eq e
  filter_upwards [(continuous_into l R U).continuousAt.eventually
    (by rwa [e])] with y h
  dsimp only [error, Function.comp_apply]
  rw [smul_sub, sub_add_sub_cancel, ← h]
  rfl

end Span

public theorem makeSpan [CoastAPI] [CurveAPI] [ScriAPI] [Request] [Design] [Scene] :
    SpanAPI where
  point blend pad room low same lane sym score band :=
    { bounds := Span.limits blend pad room lane sym score band same
      signal := Span.value blend pad room lane sym score low
      clear := fun firm short =>
        Span.clear blend pad room lane sym score band firm
          (by ugrow [short, (Span.range pad lane).large]) }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.makeSpan

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

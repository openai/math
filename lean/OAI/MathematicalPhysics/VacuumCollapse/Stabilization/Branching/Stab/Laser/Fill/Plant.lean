module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Hearth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.StencilOuter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

open scoped Names

open_stabilization_methods

/-!
# The artificial background and its power source

We solve out a high-order error after gluing a reference and laser
extension in a sector near the red ray (Hn2). The required correction
is supported on the *exterior* of the refined wedge. Avoiding all
bridges, we'll work in exact stable evolution (Ha) on this support.
We set up a reference problem for that correction, with excellent
smoothness and thermal gain. The problem will also supply a model
for later nullification tests.

This file fixes the conventions, gives the high-level stability interface,
and derives elementary agreement and geometry properties.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology SmoothBranching.FastInstances

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

/-- Setup for the supported correction. -/
structure Plant (θ : Turf) where
  τ : Take θ
  R : Ref θ.a
  N : Mold
  guard : ℕ
  width : ℝ

namespace Plant

@[upar_def] def power (θ : Turf) : ℕ := θ.S + 9500 * θ.B

/-- Levels needed for stability and geometry. -/
def levels : Set ℝ := Icc (-1) 2

variable {θ : Turf} (s : Plant θ)

abbrev ref := s.R.view
abbrev P := s.τ.P

abbrev low := s.N.D s.ref (-2) (-2)
abbrev yard (u : ℝ) := wd s.N s.ref u
abbrev porch := apron s.N s.ref
abbrev b : Field4 := s.τ.u.uncurry
abbrev rule := dummy s.τ.scene s.guard

/-- Extend from the exterior of the reference inner-left wedge. -/
def coat : Field4 →ₗ[ℝ] Field4 :=
  dressOuter s.width s.P s.low

def a : Field4 := s.coat s.b

def boiler : Furnace where
  scene := s.τ.scene
  γ := s.guard
  P := s.P
  n := power θ
  web := shop (s.yard 2)
  a := s.a

def engine (t : Field4) : Machine SymIx :=
  ((mute s.τ.scene).realMach s.guard 0 0 (Ground.curry t)).free

/-! ## Inputs -/

/-- The configuration relative to the laser station; in particular
the reference metric here agrees with that of the undisturbed field
on the closed shrinking chamber (we make no assumption outside). -/
structure Root [Cusp.Engine] : Prop extends Sheltered s.R s.N where
  on : s.τ.On
  off : s.τ.k = 0
  period : s.R.P = s.P
  chamber : s.R.R = 0.133
  metric : ∀ x, sp x ∈ ki → s.R.g x = s.τ.I x
  rates : s.R.r = s.τ.rates
  frame : s.R.s = s.τ.frame
  inside : ∀ x ∈ s.τ.setup.locus, s.R.h.gap x < 0
  ready : Ready s.guard ki s.τ.u
  fit : s.N.Fit s.R s.ref s.width

structure Seam [Tracks] [Gear.Climate] : Prop where
  spect : s.τ.Ready
  heat : ∃ r, s.τ.Mellow r

/-- Current view, artificial approximate solution, and edge test.

Near the cap and outer edges the metric convergence suffices;
we ask for a more precise hypothesis only for the barrier step
infinitesimally close to the red ray. -/
structure Tested (c : Hy View) (t : Hy Field4) : Prop where
  close : Close s.R c
  poised : Ev (Poised s.R c)
  tiled : Ev (Tiled t)
  echo : Ev (Function.Periodic t (tx s.P 0))
  gap : High (power θ) pulse.σ (t - s.a)
  honed (u) (hu : u ∈ levels) (x : Hy (V 4))
      (hx : Ev (x ∈ frontier (wd s.N c u))) (ht : ‖c.coord x‖ ≺ 1) :
    Honed s.R c (met (Ground.curry t)) x

/-! ## Guarantees -/

/-- Correction-ready reference and persistence under the test,
including the mild auxiliary model with its inverse. We state the
latter for its own coefficients; agreement in the overlap with an
actual laser extension is separate. -/
structure Lit : Prop where
  hot : s.boiler.Hot
  sleeve {c : Hy View} {t : Hy Field4} :
    s.Tested c t → s.boiler.Sleeve (shop (wd s.N c 2)) t
  hearth {c : Hy View} {t : Hy Field4} :
    s.Tested c t → Hearth θ s.P s.τ.γ (s.engine t).lc.uncurry
      (s.N.cap (-1)) (wd s.N c (-1)) (s.engine t)

/-- Key stability result for the exterior chamber. The gain from
the calibrated configuration and seam decay: no bridge
orbits and no slowly growing past solutions survive on this support.
Requires the dressed exterior to be high order. -/
class API [Cusp.Engine] [Tracks] [Gear.Climate] : Prop where
  lit {θ : Turf} {s : Plant θ} : s.Root → s.Seam →
    High s.boiler.top 1 s.a → s.Lit

export API (lit)

/-! ## General chamber and field facts -/

variable {s} {u : ℝ} {x : V 4}

lemma abs_level (hu : u ∈ levels) : |u| ≤ 2 :=
  abs_le.mpr ⟨(by norm_num : (-2 : ℝ) ≤ -1).trans hu.1, hu.2⟩

lemma low_level : (-1 : ℝ) ∈ levels := by norm_num [levels]
lemma top_level : (2 : ℝ) ∈ levels := by norm_num [levels]

lemma low_abs : |(-2 : ℝ)| ≤ 2 := by norm_num

lemma width_abs : |(0 : ℝ)| ≤ 2 := by norm_num

namespace Root

variable [Cusp.Engine] (h : s.Root)
include h

lemma ok : s.R.OK := h.built.ok

lemma poised : Poised s.R s.ref := poised_ref h.ok

lemma fits : Fits s.R s.N s.ref := ⟨h.toSheltered, h.poised, _, h.fit⟩

lemma valid : θ.Valid := h.on.valid
lemma one : 1 ≤ s.P := h.on.one
lemma pos : 0 < s.P := h.on.pos

lemma mem_chamber : x ∈ s.R.chamber ↔ sp x ∈ ki := by
  simp [Ref.chamber, Geometry.shell, h.chamber, ki, rad_nonneg]

lemma cap_small (hu : |u| ≤ 2) (hx : x ∈ closure (s.N.cap u)) : sp x ∈ ki :=
  (h.small x (((h.fit.closed_cap hu x).mp hx).trans (abs_le.mp hu).2)).le.trans
    (by norm_num)

lemma wd_small {c : View} (hu : |u| ≤ 2) (hx : x ∈ closure (wd s.N c u)) :
    sp x ∈ ki :=
  h.cap_small hu (closure_mono (fun _ hx => hx.1) hx)

lemma low_sub (hu : u ∈ levels) : s.low ⊆ s.yard u :=
  wedge_mono h.poised.weights (abs_le.mp (abs_level hu)).1 (by norm_num)

lemma low_room : Roomy s.width s.low :=
  h.fit.roomy_D low_abs low_abs

lemma room (hu : u ∈ levels) : Roomy s.width (s.yard u) :=
  h.fit.roomy_D (abs_level hu) width_abs

lemma inside122 : Inside122 s.low :=
  fun y hy => (h.small y ((((h.fit.closed_D low_abs low_abs y).mp hy).1).trans
    (by norm_num))).le

lemma periodic_low : Function.Periodic (· ∈ s.low) (tx s.P 0) := by
  rw [← h.period]
  exact fun _ => propext (h.poised.wedge_periodic h.built _ _ _)

lemma periodic_porch : Function.Periodic (· ∈ s.porch) (tx s.P 0) :=
  periodic_exterior h.periodic_low

lemma closure_porch (hx : sp x ∈ ki) (hl : x ∉ s.low) : x ∈ closure s.porch :=
  h.fits.closure_apron hx hl

lemma slot_ok (t) : (s.τ.frame t).OK := h.on.reg.ok t trivial

lemma coord (x : V 4) : s.ref.coord x = (s.τ.frame (x 0)).inv (sp x) := by
  rw [← h.frame]; rfl

lemma coord_tip (t) : s.ref.coord (s.τ.tip.tip t) = 0 := by
  rw [h.coord]
  change (s.τ.frame t).inv (sp (tx t ((s.τ.frame t).X 0))) = 0
  simpa using (h.slot_ok t).inv_X 0

lemma tip_of_zero (hz : s.ref.coord x = 0) :
    sp x = (s.τ.frame (x 0)).X 0 := by
  rw [← hz, h.coord, (h.slot_ok _).X_inv]

lemma closure_of_zero (hz : s.ref.coord x = 0) : x ∈ closure s.low := by
  rw [low, h.fit.closed_D low_abs low_abs]
  refine ⟨(h.built.box_fits x (hz ▸ box_zero h.built)).2.le, ?_⟩
  simp [View.v, View.ρ, hz]

lemma covers (hx : s.R.h.gap x ≤ 0) : x ∈ closure s.low := by
  by_cases hz : s.ref.coord x = 0
  · exact h.closure_of_zero hz
  · exact subset_closure (h.built.covers x hx hz)

lemma locus : s.τ.setup.locus ⊆ s.low := by
  intro x hx
  refine h.built.covers x (h.inside x hx).le fun hz => ?_
  have foot : sp x ∈ s.τ.tip.footprint s.τ.cut (x 0) :=
    ⟨0, Metric.mem_closedBall_self h.on.reg.pos.le, (h.tip_of_zero hz).symm⟩
  exact (h.on.foot (x 0) trivial (sp x) foot).2.1 (by simpa)

lemma locus_close [MoldAPI] {c : Hy View} (hc : Close s.R c) :
    Ev (s.τ.setup.locus ⊆ s.N.D c (-2) (-2)) := by
  refine locus_persists h.built hc ?_ ?_ h.locus
  · rw [h.period]
    exact periodic_locus h.on.studio.setup.periodic
  · obtain ⟨_, _, ht⟩ := h.on.studio.setup.timed
    exact ht.isClosed_locus

lemma S : 1000000000 ≤ θ.S := by upar at h.valid.tower

lemma B : 1000000000 ≤ θ.B := by upar at h.valid.tower

lemma b_high : High (θ.S / 2) 1 s.b := by
  obtain ⟨C, g⟩ := h.on.sound
  apply High.of_iso (m := θ.sound) ⟨C, Ev.of_forall g, .const C⟩
  have := h.S; unfold Turf.sound; omega

lemma b_cd : ContDiff ℝ 3 s.b := by
  have := h.S
  exact ev_const.mp h.b_high.cd |>.of_le (by norm_cast; omega)

lemma b_echo : Function.Periodic s.b (tx s.P 0) := by
  intro y
  rw [b, time_shift]
  exact congrFun (h.on.period _) _

lemma b_tiled : Tiled s.b := by
  exact tiled_uncurry.mpr h.on.per

lemma shape (k : ℕ∞) : Shape k s.τ.scene := by
  rw [h.on.shrink]
  exact h.on.studio.setup.shape.of_le le_top

lemma silent (hx : sp x ∈ ki) (hl : x ∉ s.low) : Silent s.τ.scene x := by
  apply silent_of_locus h.on.shrink _ (fun h' => hl (h.locus h'))
  simpa only [cube, Metric.mem_closedBall, dist_zero_right] using
    (norm_le_rad _).trans (le_trans hx (by norm_num : (0.133:ℝ) ≤ 1/2))

lemma quiet_rule [ClipAPI] (k : ℕ) : s.rule.Nice s.P k :=
  dummy.nice _ (h.shape _) h.on.studio.periodic

lemma ground_eq [ClipAPI] (hx : sp x ∈ ki) (hl : x ∉ s.low) :
    s.rule.eval s.b x = 0 := by
  refine (Relay.refl (v := s.τ.u) (h.silent hx hl) (h.ready _ _ hx)).eval.trans ?_
  have e := Take.On.zero h.on (x 0) hx
  simpa [Take.F, h.off] using! e

/-! ### Exterior extension -/

variable [StencilOuterAPI]

lemma coat_eq (f : Field4) : EqOn (s.coat f) f s.porch :=
  (h.low_room.dressOuter_stats h.inside122 h.fit.pos h.pos).eqOn _

lemma coat_tiled (f : Field4) : Tiled (s.coat f) := by
  apply tiled_curry.mp
  exact fun t _ => (h.low_room.dressOuter_stats h.inside122 h.fit.pos h.pos).per _ _

lemma coat_shift (f : Field4) (x : V 4) :
    s.coat f (x + tx s.P 0) = s.coat (fun y => f (y + tx s.P 0)) x :=
  (h.low_room.dressOuter_stats h.inside122 h.fit.pos h.pos).echo h.periodic_porch _ _

lemma coat_echo {f : Field4} (hf : Function.Periodic f (tx s.P 0)) :
    Function.Periodic (s.coat f) (tx s.P 0) := by
  intro x
  rw [h.coat_shift, funext hf]

lemma coat_high {k : ℕ} {d : Hy ℝ} {f : Hy Field4}
    (hf : ∀ y : Hy (V 4), Ev (y ∈ s.porch) → JetAt .base (k+8) d f y) :
    High k d (s.coat f) :=
  fun _ => jet_dressOuter h.fit.pos h.pos (.of_forall le_rfl)
    (.of_forall h.low_room) (.of_forall h.inside122)
    (fun y hy => hf y hy.left)

/-- A baseline order of regularity from that of the original field
(we'll use the equations for the full-order input). -/
lemma a_high : High 3 1 s.a := by
  refine h.coat_high (fun y _ => (h.b_high y).of_le (.of_forall ?_))
  have := h.S; omega

lemma a_cd : ContDiff ℝ 3 s.a := ev_const.mp h.a_high.cd
lemma a_echo : Function.Periodic s.a (tx s.P 0) := h.coat_echo h.b_echo
lemma a_tiled : Tiled s.a := h.coat_tiled s.b

lemma a_eq (hx : sp x ∈ ki) (hl : x ∉ s.low) : s.a x = s.b x :=
  (h.coat_eq s.b).closure h.a_cd.continuous h.b_cd.continuous
    (h.closure_porch hx hl)

end Root

end Plant

/-! ### Exterior agreement on the closure. Safety and comparison -/

lemma eq_closure {E : Type} [TopologicalSpace E] [T2Space E] {u v : V 4 → E} {x : V 4}
    {W : Set (V 4)} (hx : x ∈ closure W) (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (he : EqOn u v W) : u x = v x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique_of_eventuallyEq (hu.mono_left nhdsWithin_le_nhds)
    (hv.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun _ h => he h)

lemma j2_closure {W : Set (V 4)} (ho : IsOpen W) {x : V 4} (hx : x ∈ closure W)
    {u v : Field4} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (he : EqOn u v W) : WJ.j2 u x = WJ.j2 v x :=
  eq_closure hx (WJ.j2_cd hu (m := 0) (by decide)).continuousAt
    (WJ.j2_cd hv (m := 0) (by decide)).continuousAt
    (fun _ hy => WJ.j2_congr ((ho.eventually_mem hy).mono fun _ h => he h))

namespace Plant
open scoped SmoothBranching.Ultra.Grow

variable [Cusp.Engine] {θ : Turf} {s : Plant θ}

namespace Root

variable [StencilOuterAPI] (h : s.Root) {x : V 4}
include h

lemma a_relay (hx : sp x ∈ ki) (hl : x ∉ s.low) :
    Relay s.τ.scene s.guard s.a s.τ.u x where
  silent := h.silent hx hl
  safe := h.a_eq hx hl ▸ h.ready _ _ hx
  jets := by
    apply j2_closure (exterior_open _) (h.closure_porch hx hl) ?_ ?_ (h.coat_eq s.b)
    · exact h.a_cd.contDiffAt.of_le (by decide)
    · exact h.b_cd.contDiffAt.of_le (by decide)

end Root

omit [Cusp.Engine] in
theorem ki_closed : IsClosed ki :=
  isClosed_le continuous_rad continuous_const

omit [Cusp.Engine] in
lemma near_small {k : ℕ} {u : Hy Field4} (hu : High k pulse.σ u) (x : Hy (V 4)) :
    Near (𝓝 0) (u x) := tiny_iff.mp (by ugrow [(hu x).val, σtiny])

/-- Even outside the *moving* inner wedge the artificial metric converges
to the reference, and clipping is inactive. This argument also applies
at points straying slightly into the reference inner wedge. -/
lemma Root.a_guard [MoldAPI] [StencilOuterAPI] [ClipAPI]
    (h : s.Root) {k : ℕ} {c : Hy View} (hc : Close s.R c)
    {t : Hy Field4} (hg : High k pulse.σ (t - s.a))
    {y : Hy (V 4)} (hy : Ev (sp y ∈ ki)) (hl : Ev (y ∉ s.N.D c (-2) (-2))) :
    Ev (Safe s.guard (t y)) ∧ Approx s.R (met (Ground.curry t)) y := by
  obtain ⟨x, e⟩ := echo_rad h.pos hy
  have hx : sp x ∈ ki := e.space.closed ki_closed hy
  have hx' : x ∉ s.low := by
    have e' := h.period ▸ e
    intro xh
    obtain ⟨_, f, g⟩ := (hl.and ((e'.persists h.built hc low_abs low_abs).1 xh)).exists
    exact f g
  have hb := e.map h.b_echo h.b_cd.continuous.continuousAt
  have hty : Near (𝓝 (s.b x)) (t y) := by
    rw [← h.a_eq hx hx']
    simpa using (near_small hg y).add (e.map h.a_echo h.a_cd.continuous.continuousAt)
  have hd : ContinuousAt Reduced.decode (s.b x) :=
    (Reduced.decode_cd (n := 0) contDiffAt_id).continuousAt
  have hy' : Near (𝓝 (Reduced.decode (s.b x))) (s.R.g y) :=
    (hb.map hd).congr (hy.mono fun hy => (h.metric y hy).symm)
  refine ⟨hty.ev ((ClipAPI.isOpen_safe _).mem_nhds (h.ready _ _ hx)),
    tiny_iff.mpr ?_, .of_forall (Reduced.decode_sym _)⟩
  simp only [met, Ground.uncurry_curry]
  simpa using (hty.map hd).sub hy'
omit [Cusp.Engine] in
lemma engine_metric (t : Field4) :
    (s.engine t).g = Reactor.optic s.guard (Ground.curry t) := rfl

omit [Cusp.Engine] in
lemma engine_lc (t : Field4) :
    (s.engine t).lc.uncurry = dummy.lc s.τ.scene s.guard t := by
  simpa only [Ground.uncurry_curry] using!
    dummy.mute_lc s.τ.scene s.guard (Ground.curry t)

end Plant

lemma lightcone [ClipAPI] {γ : ℕ} {t : Field4} {x : V 4} (h : Safe γ (t x)) :
    ∃ r : ℝ, 0 < r ∧ Reactor.optic γ (Ground.curry t) x =
      r • met (Ground.curry t) x := by
  rw [Reactor.optic, met, Ground.uncurry_curry, (ClipAPI.clips γ).eq _ h, Reduced.psym_decode]
  exact Gear.symbol_inv ((Reduced.sliced_decode _).mpr (ClipAPI.safe_good h))

lemma conformal_step {g g' : V 4 → Mat 4 4} {x : V 4} {K : Set (V 4)}
    (h : ∃ r : ℝ, 0 < r ∧ g' x = r • g x) :
    PDE.PastStep g (closure K) x → PDE.PastStep g' (closure K) x := by
  obtain ⟨r,hr,e⟩ := h
  intro hp v hv ht
  rw [e, bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at ht
  exact hp _ hv (neg_of_mul_neg_right ht hr.le)

lemma optic_step [ClipAPI] {γ : ℕ} {t : Field4} {x : V 4} {K : Set (V 4)}
    (hx : x ∈ closure K) (hp : PDE.PastStep (met (Ground.curry t)) (closure K) x)
    (hs : x ∈ frontier K → Safe γ (t x)) :
    PDE.PastStep (Reactor.optic γ (Ground.curry t)) (closure K) x := by
  by_cases hi : x ∈ interior K
  · exact .of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp hi) subset_closure)
  exact conformal_step (lightcone (hs ⟨hx, hi⟩)) hp

lemma optic_periodic (γ : ℕ) {t : Field4} (ht : Tiled t) (z) :
    Micro.TPer (fun x => Reactor.optic γ (Ground.curry t) (tx z x)) := by
  simp only [Reactor.optic, Ground.uncurry_curry]
  exact fun x i => congrArg (fun q => (Reduced.psym (clipValue γ q))⁻¹) (tiled_iff.mp ht z x i)

/-! ## The chamber edges -/

namespace Plant.Root
open scoped SmoothBranching.FilterAll

variable [Cusp.Engine] {θ : Turf} {s : Plant θ} (h : s.Root) {u : ℝ}
include h

section
variable [StencilOuterAPI] [MoldAPI] [ClipAPI]

lemma wd_step {c : Hy View} {t : Hy Field4}
    (ht : s.Tested c t) (hu : u ∈ levels) :
    Ev (∀ x ∈ closure (wd s.N c u),
      PDE.PastStep (met (Ground.curry t)) (closure (wd s.N c u)) x ∧
      PDE.PastStep (Reactor.optic s.guard (Ground.curry t)) (closure (wd s.N c u)) x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have loc (hn : Ev (x ∈ frontier (wd s.N c u))) :
      Ev (Safe s.guard (t x)) ∧ Honed s.R c (met (Ground.curry t)) x := by
    obtain ⟨ε, -, fh⟩ := h.built.fits
    have out : Ev (x ∉ s.N.D c (-2) (-2)) := by
      filter_upwards [hn, ht.poised, fh c ht.close] with _ hx p f
      intro xl
      have xd := wedge_mono p.weights (abs_le.mp (abs_level hu)).1
        (by norm_num : (-2 : ℝ) ≤ 0) xl
      exact hx.2 ((f.roomy_D (abs_level hu) width_abs).isOpen.subset_interior_iff.mpr
        (Subset.refl _) xd)
    obtain ⟨hs,ha⟩ := h.a_guard ht.close ht.gap (hx.mono (h.wd_small (abs_level hu))) out
    exact ⟨hs,ha,fun hz => (ht.honed u hu x hn hz).aligned hz⟩
  have step := h.built.step_D ht.close (.of_forall (abs_level hu)) (.of_forall width_abs)
    hx (fun hn => (loc hn).2)
  have hs : Ev (x ∈ frontier (wd s.N c u) → Safe s.guard (t x)) :=
    ev_imp.mpr fun hn => (loc hn).1
  exact filter_all _ => ⟨¡step, optic_step ¡hx ¡step ¡hs⟩

lemma cap_step {c : Hy View} {t : Hy Field4}
    (ht : s.Tested c t) (hu : u ∈ levels) :
    Ev (∀ x ∈ closure (s.N.cap u),
      PDE.PastStep (Reactor.optic s.guard (Ground.curry t)) (closure (s.N.cap u)) x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have loc (hn : Ev (x ∈ frontier (s.N.cap u))) :
      Ev (Safe s.guard (t x)) ∧ Approx s.R (met (Ground.curry t)) x := by
    refine h.a_guard ht.close ht.gap (hx.mono (h.cap_small (abs_level hu)))
      (hn.mono fun hn xl => ?_)
    apply hn.2
    rw [(h.fit.roomy_cap (abs_level hu)).isOpen.interior_eq]
    exact lt_of_lt_of_le xl.1 (abs_le.mp (abs_level hu)).1
  have step := h.built.step_cap (.of_forall (abs_level hu)) hx (fun hn => (loc hn).2)
  have hs : Ev (x ∈ frontier (s.N.cap u) → Safe s.guard (t x)) :=
    ev_imp.mpr fun hn => (loc hn).1
  exact filter_all _ => optic_step ¡hx ¡step ¡hs

end

lemma metric_high (x : Hy (V 4)) : JetAt .base (θ.a + 3) 1 s.τ.I x := by
  have le : θ.a + 3 ≤ θ.S / 2 := by upar at h.valid.tower
  have j := (h.b_high x).of_le (.of_forall le)
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp j.val)
  obtain ⟨z,hz⟩ := exists_near_of_norm_le (hC.mono fun h => (le_abs_self _).trans h)
  exact j.comp_left (JetAt.of_near (Reduced.decode_cd contDiffAt_id) hz) (.const _)

lemma tested_ref [StencilOuterAPI] [MoldAPI] : s.Tested s.ref s.a where
  close := h.ok.close
  poised := .of_forall h.poised
  tiled := .of_forall h.a_tiled
  echo := .of_forall h.a_echo
  gap := by simp only [sub_self]; exact fun _ => .zero
  honed u hu x hx _ := by
    have inK := hx.mono fun hx => h.wd_small (abs_level hu) hx.1
    have g : Ev (met (Ground.curry s.a) x = s.τ.I x) := by
      filter_upwards [hx,inK] with _ hx hi
      rw [met, Ground.uncurry_curry, h.a_eq hi]
      · rfl
      · exact fun xl => hx.2 <| mem_interior_iff_mem_nhds.mpr <|
          (h.room hu).isOpen.mem_nhds (h.low_sub hu xl)
    refine ⟨⟨tiny_iff.mpr ((Near.const _).congr ?_),.of_forall (Reduced.decode_sym _)⟩, ?_⟩
    · exact filter_all _ => by rw [h.metric _ ¡inK, ¡g, sub_self]
    · refine fun _ => ⟨s.R.s, s.τ.I, h.ok.close_slots, .of_forall EventuallyEq.rfl,
        .of_forall ?_, ?_, fun y _ => ⟨h.metric_high _, .of_forall (Reduced.decode_sym _)⟩⟩
      · simp only [ref, Ref.view, View.slot, h.frame, h.rates]
        exact (h.on.aligned.hasDerivAt _).deriv
      · exact Bound.of_abs_le (g.mono fun e => by rw [e]; simp [sq_nonneg])

lemma yard_step [StencilOuterAPI] [MoldAPI] [ClipAPI] (hu : u ∈ levels)
    {x : V 4} (hx : x ∈ closure (s.yard u)) :
    PDE.PastStep s.τ.I (closure (s.yard u)) x ∧
    PDE.PastStep (s.engine s.a).g (closure (s.yard u)) x := by
  obtain ⟨hv,hg⟩ := ev_const.mp (h.wd_step h.tested_ref hu) x hx
  refine ⟨?_,hg⟩
  by_cases hl : x ∈ s.low
  · exact .of_mem_nhds (mem_of_superset ((h.room hu).isOpen.mem_nhds
      (h.low_sub hu hl)) subset_closure)
  apply hv.congr
  rw [met, Ground.uncurry_curry, h.a_eq (h.wd_small (abs_level hu) hx) hl]
  rfl

lemma rim_efflux : Efflux s.τ.I 1 {0.133} where
  sliced y hy := (Reduced.sliced_decode _).mpr (h.on.studio.good _ _
    (mem_singleton_iff.mp hy).le)
  temporal y hy := by
    rw [one_smul]
    exact h.on.studio.out y (by rw [mem_singleton_iff.mp hy]; constructor <;> norm_num)

section
variable [StencilOuterAPI] [PanelAPI] [ClipAPI]

lemma outer_guard :
    ∃ ε > 0, ∀ v : Ground (Ten ℝ),
      (∀ t x, ‖v t x - Ground.curry s.a t x‖ < ε) →
      Efflux (Reactor.optic s.guard v) 1 {0.133} := by
  let K : Set (V 3) := {x | rad x ∈ ({0.133} : Set ℝ)}
  have cp : IsCompact K := by
    apply Gear.compact_disk.of_isClosed_subset
      (isClosed_singleton.preimage continuous_rad)
    exact fun x hx => (mem_singleton_iff.mp hx).le
  obtain ⟨ε,he,ef⟩ := PanelAPI.efflux_open isCompact_singleton
    (singleton_subset_iff.mpr (mem_Ioi.mpr (by norm_num)))
    h.b_cd.continuous h.pos h.on.period h.rim_efflux
  obtain ⟨δ,hd,rd⟩ := ClipAPI.ready_open (γ := s.guard) cp
    h.b_cd.continuous h.pos h.on.period
    (fun t x hx => h.ready t x (mem_singleton_iff.mp hx).le)
  refine ⟨_,lt_min he hd,fun v hv => ?_⟩
  have near t x (hx : x ∈ K) :
      ‖v t x - s.τ.u t x‖ < ε ∧ ‖v t x - s.τ.u t x‖ < δ := by
    have ex : rad x = 0.133 := mem_singleton_iff.mp hx
    have n : tx t x ∉ s.low := by
      intro xl
      have := h.inside122 (tx t x) (subset_closure xl)
      rw [sp_tx, ex] at this
      norm_num at this
    have heq := h.a_eq (by simpa only [sp_tx] using! ex.le) n
    change Ground.curry s.a t x = _ at heq
    simpa [heq, b, Ground.uncurry] using lt_min_iff.mp (hv t x)
  exact PanelAPI.efflux_panel (rd v fun t x hx => (near t x hx).2)
    (ef v fun t x hx => (near t x hx).1)

lemma efflux : Efflux (s.engine s.a).g 1 {0.133} := by
  rw [engine_metric]
  obtain ⟨_,he,g⟩ := h.outer_guard
  exact g _ (fun _ _ => by simpa using he)

lemma robust (D : Set (V 4)) :
    Reactor.Robust s.guard (shop D) (Ground.curry s.a) := by
  obtain ⟨ε,he,g⟩ := h.outer_guard
  refine ⟨_,he,fun v p hv => PanelAPI.past_ball (by norm_num) (by norm_num) ?_ (g v hv)⟩
  simpa only [Ground.curry_uncurry] using optic_periodic s.guard (tiled_uncurry.mpr p)

lemma outer_past {c : Hy View} {t : Hy Field4} (ht : s.Tested c t) :
    Ev (Shop.Past (s.engine t).g univ (fun _ => ball 0.133)) := by
  obtain ⟨ε, he,g⟩ := h.robust s.low
  have near : Ev (∀ z x, ‖Ground.curry t z x - Ground.curry s.a z x‖ < ε) := by
    refine ev_forall.mpr fun z => ev_forall.mpr fun x => ?_
    exact (near_small ht.gap (tx z x)).ev
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using he)))
  simp only [engine_metric]
  exact filter_all _ => g _ (tiled_curry.mpr ¡ht.tiled) ¡near
end

end Plant.Root

/-! ## Shops of the wedges -/

lemma replicate_periodic {D : Set (V 4)} {P : ℝ}
    (h : Function.Periodic (· ∈ D) (tx P 0)) : (shop D).Periodic P := by
  intro t
  ext x
  show x ∈ replicate D (t+P) ↔ x ∈ replicate D t
  rw [mem_replicate, mem_replicate]
  exact exists_congr fun i => by
    simpa only [← tx_add, add_zero] using Iff.of_eq (h (tx t (x + Micro.grid i)))

lemma shop_good [PanelAPI] [MoldStencilAPI] {D : Set (V 4)} {ε : ℝ}
    (he : 0 < ε) (hr : Roomy ε D) (hs : ∀ x ∈ D, rad (sp x) < 0.133) :
    (shop D).Good where
  out := PanelAPI.goodI.out
  inner t :=
    let ⟨_, _, _, i⟩ := exists_roomy_stencil he zero_lt_one
    ⟨_,i D hr t⟩
  sub t := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_replicate.mp hx
    exact ⟨i, by simpa using! hs _ hi⟩

lemma inner_shop {D : Set (V 4)} {x : V 4} :
    x ∈ inner (shop D) ↔ ∃ i, x + shift i ∈ D := by
  change sp x ∈ replicate D (x 0) ↔ _
  rw [mem_replicate]
  exact exists_congr fun i => by
    have e : tx (x 0) (sp x + Micro.grid i) = x + shift i := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [shift, sp_apply]
    rw [e]

lemma inner_subset {D : Set (V 4)} : D ⊆ inner (shop D) :=
  fun _ hx => inner_shop.mpr ⟨0, by
    have hz : shift 0 = 0 := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [shift, Micro.grid]
    simpa [hz]⟩

lemma inner_open {D : Set (V 4)} (h : IsOpen D) : IsOpen (inner (shop D)) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨i,hi⟩ := inner_shop.mp hx
  exact ⟨_, fun _ hy => inner_shop.mpr ⟨i,hy⟩,
    h.preimage (continuous_add_const (shift i)), hi⟩

lemma inner_eq {f : Field4} (ht : Tiled f) {D : Set (V 4)} (h : EqOn f 0 D) :
    EqOn f 0 (inner (shop D)) := by
  intro x hx
  obtain ⟨i,hi⟩ := inner_shop.mp hx
  rw [← ht i x]
  exact h hi

lemma erase_shop (D D' : Set (V 4)) : (shop D).erase = (shop D').erase := rfl

namespace Plant.Root
open SmoothBranching.Extensions

variable [Cusp.Engine] {θ : Turf} {s : Plant θ} (h : s.Root)
    {c : Hy View} {t : Hy Field4} {u : ℝ}
include h

lemma bend [MoldAPI] (hc : Close s.R c) (hu : u ∈ levels) :
    Reactor.Bend s.P (shop (s.yard u)) (shop (wd s.N c u)) where
  erase := .of_forall (erase_shop _ _)
  inside x hx y hy n := by
    obtain ⟨i,hi⟩ := mem_replicate.mp hx
    have e : Echo s.R.P (tx (n * s.P) (y + Micro.grid i)) (tx 0 (x + Micro.grid i)) := by
      rw [h.period]
      refine ⟨-n,?_⟩
      simp only [← tx_shift, tx_zero, sp_tx]
      simp only [neg_smul, zsmul_eq_mul, add_neg_cancel]
      exact hy.map_nhds (continuous_const.tx (continuous_add_const _)).continuousAt
    exact ((e.persists h.built hc (abs_level hu) width_abs).1 hi).mono
      fun hy => mem_replicate.mpr ⟨i,hy⟩

variable [PanelAPI] [MoldStencilAPI] [StencilOuterAPI] [MoldAPI] [ClipAPI]

structure Runs (s : Plant θ) (u : ℝ) (c : View) (t : Field4) : Prop where
  periodic : (shop (wd s.N c u)).Periodic s.P
  good : (shop (wd s.N c u)).Good
  open_ : IsOpen (inner (shop (wd s.N c u)))
  out : Shop.Past (s.engine t).g univ (fun _ => ball 0.133)
  past : Shop.Past (s.engine t).g univ (shop (wd s.N c u)).inner

lemma runs (ht : s.Tested c t) (hu : u ∈ levels) : Ev (Runs s u c t) := by
  obtain ⟨ε,he,b⟩ := h.built.fits
  filter_upwards [ht.poised, ht.tiled, h.outer_past ht, h.wd_step ht hu,
    b c ht.close] with _ p tt out step fit
  have r := fit.roomy_D (abs_level hu) width_abs
  refine ⟨replicate_periodic ?_, shop_good he r ?_, inner_open r.isOpen, out, ?_⟩
  · rw [← h.period]
    exact fun _ => propext (p.wedge_periodic h.built _ _ _)
  · intro x hx
    exact (h.small x ((le_of_lt hx.1).trans hu.2)).trans (by norm_num)
  · rw [engine_metric]
    exact r.past he (fun _ _ => optic_periodic _ tt _) (fun _ hx _ => (step _ hx).2)

lemma runs_ref (hu : u ∈ levels) : Runs s u s.ref s.a :=
  ev_const.mp (h.runs h.tested_ref hu)

lemma sleeve (ht : s.Tested c t) : s.boiler.Sleeve (shop (wd s.N c 2)) t :=
  let r := h.runs ht top_level
  ⟨h.bend ht.close top_level, r.mono Runs.good, r.mono Runs.periodic,
    r.mono Runs.open_, r.mono (fun v => v.past)⟩

omit [PanelAPI] in
lemma past_cap (ht : s.Tested c t) (hu : u ∈ levels) :
    Ev (Shop.Past (s.engine t).g univ (replicate (s.N.cap u))) := by
  filter_upwards [h.cap_step ht hu, ht.tiled] with _ step tt
  rw [engine_metric]
  exact (h.fit.roomy_cap (abs_level hu)).past h.fit.pos
    (fun _ _ => optic_periodic _ tt _) (fun _ hx _ => step _ hx)

end Plant.Root

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

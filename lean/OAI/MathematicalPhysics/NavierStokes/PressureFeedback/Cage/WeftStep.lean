module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Measure
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Loom
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RegularityCalculusForRawFields
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.BiotTransfer.SmoothTransfer
import OAI.Analysis.PotentialTheory.BiotSavart.Ball
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Chart
import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The weave (III RW, RZ.n1)

Complete the raw paste. Everything rests on two alignments
of **already constructed** fields: the vorticity sheet agrees
smoothly with the Col field, and the nominal wall blend agrees
smoothly with the protected Col flow. Neither construction depends
on these agreements!

The steps here secure

* Castle (vorticity) and its Biot field, good also in raw variables.
* Wall geometry data and residual estimates for any weight assignment.
* Consequently, suitability upon the solver stitching its camera
  with this weave.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Cage

open Set Filter Analysis.AsymptoticField HarmonicTransfer ChamberPackets Inventory Backstage IV
open PhysicalCascade
open scoped ContDiff Topology FastCol FastVector

/-!
## Descent through the read window

A common pattern for vorticity and placements:
build a field on the target, as a local correction to a known representative.
The correction lives strictly within the chart. Thus to show alignment
of the result, we just read on that chart (i.e., compose with the
nominal shot); off it, the correction must have vanished.

For the inside test we use a slightly smaller window than the original aperture,
so that the real identities on the spare collar always apply.
-/

section

variable [Scale] [Inventory]

abbrev window := aperture 0.66

lemma window_outer : window ⊆ Backstage.outer :=
  fun _ hx => lt_trans hx (by norm_num)

variable [Params] [PhysicalCascade.Almanac] [ReelClock] [RawSet] [Released]

lemma read_spare {X : RepresentativeSequence R3}
    {x : AsymptoticVector3} (hx : VRep X x) (hw : x ∈ window) :
    Ev i, X i ∈ (bale i).spare :=
  (mark_model.repOn trivial hx).lt (Represents.ofScientific ..) hw

variable [ReelClock.OK] [Inventory.OK] [Castle] [Supply]

lemma Date.rehouse {T t} (d : Date T t) {S : Set AsymptoticVector3}
    {g : AsymptoticVector3 → AsymptoticVector3}
    {G Base K : RepresentativeSequence (R3 → R3)}
    (outside : SMVOn Base g (S \ (project t '' window)))
    (patch : SMVOn K (g ∘ project t) Backstage.outer)
    (matchup : Ev i, EqOn (G i ∘ (bale i).y (T i)) (K i) (bale i).spare)
    (loc : Ev i, ∀ z, ¬ G i =ᶠ[𝓝 z] Base i →
      z ∈ (bale i).y (T i) '' (bale i).lip) :
    SMVOn G g S := by
  have op : IsOpen window := open_aperture _
  have inside : SMVOn G g (project t '' window) := by
    have ud : UniqueDiffOn 𝓡 window := op.uniqueDiffOn
    refine (d.model.mono window_outer).left_of_comp ud ?_ ?_
    · intro x hx
      change Function.Injective (fderivWithin 𝓡 (project t) window x)
      rw [fderivWithin_of_isOpen op hx]
      exact project_immersion d.mem x (window_outer hx)
    · refine (patch.mono window_outer).congr_represents ?_
      intro X x hw hx
      filter_upwards [Supply.measured, matchup, read_spare hx hw] with i h eq here
      exact eq.eventuallyEq_of_mem (h.isOpen.mem_nhds here)
  -- Outside, any detectable change would produce a point of
  -- the (even smaller) patch collar here; impossible.
  refine inside.cover (outside.congr_represents ?_)
  intro Z z off hz
  by_contra n
  obtain ⟨X, h⟩ := ((loc.and (holds_not.mpr n)).mono fun _ hi => hi.1 _ hi.2).choice
  obtain ⟨x, w, hx⟩ := capture_aperture (b := 0.66) (h.mono fun _ hi => hi.1)
    (Represents.ofScientific ..) (by norm_num) (by norm_num)
  exact off.2 ⟨x, w, (d.model.repOn (window_outer w) hx).eq_of_eq hz (h.mono fun _ hi => hi.2)⟩

end

/-!
## Castle bills

On the sheet, the pushed representative aligns by the formula on
spare, so is a smooth representative there by descent. This takes care
of all points where its support could be seen and where Col vorticity
may be nonzero.

* Vorticity jets now follow from Sail; support means we only test
  at points in the moderate universe.
* Velocity by Biot-Savart. Core speed follows by alignment; for global
  jets (including nonmoderate points), use the real kernel estimate.
-/

section
wvariable Supply

lemma secure :
    Ev i, ∀ t ∈ play i, ∀ x ∈ tsupport (Castle.ω i t),
      ‖x‖ ≤ cash 420 i ∧ 0.98 ≤ PhysicalCascade.D i t x := by
  filter_upwards [Supply.measured, Supply.sheet] with i h s t ht x hx
  obtain ⟨_, h', rfl⟩ := s.support ht hx
  exact (h.cue ht).home (h.inner_spare h')

wvariable ReelClock.OK

/-- Any property of the vorticity field itself (or functions of the field)
can be checked at dates in play. -/
lemma through {P : ℕ → (R3 → R3) → Prop}
    (h : ∀ {T t}, Date T t → Ev i, P i (Castle.ω i (T i))) :
    Ev i, ∀ t, P i (Castle.ω i t) := by
  refine holds_all.mpr fun T => ?_
  obtain ⟨t, d⟩ := date (T := fun i => (bale i).center (T i))
    (Supply.measured.mono fun _ m => clip_mem m.plays.le _)
  filter_upwards [Supply.sheet, h d] with i s hp using s.fixed (T i) ▸ hp

lemma bounded :
    Ev i, ∀ t, Function.support (Castle.ω i t) ⊆ Metric.closedBall 0 (cash 420 i) := by
  apply through (P := fun i f => Function.support f ⊆ _)
  intro T t d
  filter_upwards [secure, d.plays] with i h ht x hx
    using mem_closedBall_zero_iff.mpr (h _ ht x (subset_tsupport _ hx)).1

end

section

wvariable Display Inventory.OK

lemma outside {t} (ht : t ∈ ReelClock.span) :
    EqOn (Basin.ω t) 0 (univ \ (project t '' window)) := by
  intro z hz
  by_contra n
  obtain ⟨x, -, live, rfl⟩ := Display.lift ht n
  have m := OK.ready.patch.screen
  have low : s.C x ≤ -0.9 := by
    rcases OK.ready.launch.live (x, 0) live with g | g
    · exact (m.a (g.le.trans (by norm_num))).1
    · exact (m.b (g.le.trans (by norm_num))).1
  exact hz.2 ⟨x, low.trans_lt (by norm_num), rfl⟩

wvariable Supply Released ReelClock.OK

lemma Date.vorticity {T t} (d : Date T t) :
    SMVOn (fun i => Castle.ω i (T i)) (Basin.ω t) univ := by
  have op := open_aperture 0.7
  have det {x} (hx : x ∈ Backstage.outer) :
      (jacobianWithin univ (project t) x).det = 1 :=
    det_projection d.mem 0 hx
  have volume := (volume_model d.model op).inv (fun _ hx => (det hx).symm ▸ one_ne_zero)
  have ud : UniqueDiffOn 𝓡 Backstage.outer := op.uniqueDiffOn
  have η := d.model.dirDerivWithin_field ud (d.zero.eta.mono (subset_univ _))
  refine d.rehouse (SMRepOn.zero.congr (outside d.mem)) ((volume.smul η).congr ?_) ?_ ?_
  · intro x hx
    change Basin.ω t (project t x) = (jacobianWithin univ (project t) x).det⁻¹ •
      dirDerivWithin Backstage.outer (l.η (x, 0)) (project t) x
    erw [det hx, inv_one, one_smul, ← jacobianWithin_mulVec,
      jacobianWithin_of_mem_nhds (op.mem_nhds hx)]
    exact Display.omega d.mem (outer_sub hx)
  · filter_upwards [Supply.sheet, d.plays] with i h ht x hx using h.push ht hx
  · filter_upwards [Supply.measured, Supply.sheet, d.plays] with i m h ht z n
    obtain ⟨x, hx, rfl⟩ := h.support ht
      (of_not_not fun e => n (notMem_tsupport_iff_eventuallyEq.mp e))
    exact ⟨x, m.core_lip (m.inner_core hx), rfl⟩

lemma Date.wind [NearlyInternal.ColKernelTheory] [KernelTheory] {T t} (d : Date T t) :
    SMVOn (fun i => Castle.wind i (T i)) (Basin.wind t) univ := by
  have data : Ev i, NearlyInternal.BiotTransfer.Data (fun _ => Castle.ω i (T i)) (cash 420 i) := by
    filter_upwards [bounded, Supply.sheet] with i h s
    exact ⟨(s.smooth _).comp contDiff_snd, fun _ => h _⟩
  have v := NearlyInternal.BiotTransfer.smooth (v := fun _ => Basin.ω t) (S := univ)
    (d.vorticity.comp_univ SMRepOn.id.snd) data
  exact v.comp (SMRepOn.zero.prodMk SMRepOn.id) (fun _ _ => ⟨trivial, trivial⟩)

wvariable FarApart

lemma speed [NearlyInternal.ColKernelTheory] [KernelTheory] [Guard.Rooms] [Winds] :
    Ev i, ∀ t x, ‖x‖ ≤ big 285 i → ‖Castle.wind i t x‖ ≤ big 300 i := by
  apply through (P := fun i f => ∀ x, ‖x‖ ≤ big 285 i → ‖biotSavart 0 f x‖ ≤ big 300 i)
  intro T t d
  nonstandard
  intro X hx
  obtain ⟨x, hx⟩ := VRep.of_poly (Growth.of_le_scalePower hx).polyGrowth
  exact (Quote.cost _).vector (d.wind.repOn trivial hx) ((Winds.bound d.mem x).trans_lt (by tfast))

wvariable Sail Jib

lemma budget :
    Ev i, ∀ t x, ‖Castle.ω i t x‖ ≤ big 700 i ^ (1.10 : ℝ) ∧
      JetBoundAt 800 1 1 (Castle.ω i t) x (big 879 i) := by
  apply through (P := fun i f => ∀ x, ‖f x‖ ≤ big 700 i ^ (1.10 : ℝ) ∧
    JetBoundAt 800 1 1 f x (big 879 i))
  intro T t d
  refine holds_all.mpr fun X => ?_
  by_cases h : Ev i, X i ∈ tsupport (Castle.ω i (T i))
  · have b : Ev i, ‖X i‖ ≤ cash 420 i := by
      filter_upwards [secure, d.plays, h] with i s ht hx using (s _ ht _ hx).1
    obtain ⟨x, hx⟩ := VRep.of_poly (Growth.of_le_scalePower b).polyGrowth
    exact (((Quote.cost 700).rpow _).vector (d.vorticity.repOn trivial hx)
      ((Jib.amplitude d.mem x).trans_lt (by tfast))).and
      (Quote.atOne d.vorticity isOpen_univ trivial hx (Quote.cost _)
        (Sail.jet d.mem x).bound ⟨by tfast, by tfast, by tfast⟩)
  · filter_upwards [holds_not.mpr h] with i hx
    have e := notMem_tsupport_iff_eventuallyEq.mp hx
    exact ⟨by rw [e.self_of_nhds, Pi.zero_apply, norm_zero]
              exact Real.rpow_nonneg (scalePower_pos ..).le _,
      (JetBoundAt.zero.congr e).weaken (scalePower_pos ..).le⟩

end

lemma kernel [KernelTheory] (p : CostBounds) [p.Ready]
    (n : newtonC ≤ p.low 420) (c : kernelCost newtonC ≤ p.low 420)
    {f : R3 → R3} (h : JetBoundOn 800 1 1 f univ (p.a 879))
    (supp : Function.support f ⊆ Metric.closedBall 0 (p.low 420)) :
    JetBoundOn 700 1 1 (biotSavart 0 f) univ (p.a 881) := by
  intro x _
  have j := bsKernel_bound.ball_decay supp (by spend []) h x
  refine (j.mono (by decide) le_rfl (by spend [])).weaken ?_
  spend [n, c, newtonC_pos, kernelCost_pos (C := newtonC)]

lemma sprouts [Scale] {F f} (h : SMVOn F f univ) : Sprouts F f :=
  CEu.toVc_smooth.comp_univ (h.comp_univ CEu.ofVc_smooth)

public theorem fortified [NearlyInternal.ColKernelTheory] [KernelTheory] :
    WStep (FarApart ReelClock.OK Inventory.OK Inventory.Released Display
      Supply Jib Sail Winds) (: Fortified) := by
  filter_upwards with p
  intros
  refine ⟨?_, fun ht pt => sprouts (Date.vorticity ⟨ht, pt⟩),
    fun ht pt => sprouts (Date.wind ⟨ht, pt⟩)⟩
  have late := holds_le_scalePower (p.S_pos 420)
  filter_upwards [Supply.measured, Supply.sheet, secure, bounded, speed, budget,
    late newtonC, late (kernelCost newtonC)] with i m h s supp v b n c
  have : (bills i).Ready := m.ready
  have j t : JetBoundOn 800 1 1 (Castle.ω i t) univ (big 879 i) := fun x _ => (b t x).2
  refine ⟨h.smooth, h.closed, supp, fun ht hx => (s _ ht _ (subset_tsupport _ hx)).2,
    fun t x => (b t x).1, fun t => (j t).weaken (scalePower_mono (by tfast) _),
    ?_, fun t {_} => v t _, fun t => kernel (bills i) n c (j t) (supp t)⟩
  exact fun t => contDiff_biotSavart (h.smooth t) (.inr
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (supp t)))

/-!
## Aligning the wall blend

At full shot offset zero:

* Workspace-flow and flat placement agree on spare in Col
  (trajectory uniqueness). Tangent agrees likewise.
* Thus the blend, a priori only a raw formula, represents the
  workspace flow (with tangent) throughout the high region.
  As with vorticity, descend on the chart through everything
  touched by the edge taper.
-/

open ReelClock

section
wvariable Slots Forecast Security Display Inventory.OK

lemma arc {x} (hx : x ∈ Ω) {J : Set 𝓡} (h : J ⊆ span) :
    CTraj u (fun t => project t x) J := by
  have r := OK.ready
  have g := r.look.Y.reg
  have maps : MapsTo (fun t => (t, x, (0 : VR.Ang))) J (VR.scope I Ω) :=
    fun _ ht => ⟨OK.inside (h ht), hx, trivial⟩
  refine ⟨(g.comp (RegularOn.id.prod (.const _)) maps).ni, ?_⟩
  intro t ht
  rw [← Display.run (h ht) hx]
  have here := g.regAt ((VR.scope_open r.isOpen r.patch.isOpen).mem_nhds (maps ht))
  exact (hasDerivAt_dirDerivWithin_left here.diff).hasDerivWithinAt

end

section
wvariable ReelClock.OK Inventory.OK Released Supply

set_option backward.isDefEq.respectTransparency false in
/-- Both terms being blended agree over the entrance in Col;
the blend represents either. -/
lemma overlay {S : Set AsymptoticVector3} {f : AsymptoticVector3 → AsymptoticVector3}
    {F G : RepresentativeSequence (R3 → R3)}
    (base : SMVOn F f S) (patch : SMVOn G (f ∘ project ent) Backstage.outer)
    (maps : MapsTo (project ent) Backstage.outer S) :
    SMVOn (fun i => (bale i).overlay (F i) (G i)) f S := by
  have b := base.comp Date.start.model maps
  have k := b.add (((cut_model 8).mono (subset_univ _)).smul (patch.sub b))
  refine Date.start.rehouse (base.mono sdiff_subset) (k.congr ?_) ?_ ?_
  · intro x _
    simp
  · filter_upwards [Supply.measured] with i c x hx using c.read _ _ hx
  · filter_upwards [Supply.measured] with i c z n
    exact c.hem (of_not_not fun e => n (Bale.outside _ _ _ e))

wvariable Slots Forecast Security Display Tickets East

lemma Date.align {T t} (d : Date T t) :
    SMVOn (fun i => (bale i).wall (Ship.post i) (T i)) (cflow u ent t) (high ent) ∧
    SMVOn (fun i => (bale i).tangent (Ship.post i) (T i)) (follow u ent t) (high ent) := by
  have a := Date.start.mem
  have maps : MapsTo (project ent) Backstage.outer (high ent) := by
    intro x hx
    have b := (Display.place a (outer_sub hx)).inside (Slots.span_d a)
    exact lt_of_lt_of_le (by norm_num) b.2
  have eq : EqOn (cflow u ent t ∘ project ent) (project t) Backstage.outer := by
    intro x hx
    exact ((East.post a d.mem).2.good (maps hx) |>.unique t right_mem_uIcc _
      (arc (outer_sub hx) (ordConnected_Icc.uIcc_subset a d.mem)) rfl).symm
  have b := Tickets.post.track a d.mem Date.start.rep d.rep
  have g := (Tickets.post.field d.mem d.rep).comp b (mapsTo_univ _ _)
  have vel : EqOn (follow u ent t ∘ project ent) (fun x => y.dot (t, x, 0)) Backstage.outer :=
    fun _ hx => (congrArg (u t) (eq hx)).trans (Display.run d.mem (outer_sub hx)).symm
  have p := overlay b (d.model.congr eq) maps
  have q := overlay g (d.zero.dot.congr vel) maps
  exact ⟨p, q⟩

end

/-!
## The central panel

At full shot offset zero:

* The work ball realizes a subset of the high sector, by Handoff.
  These trajectories remain sufficiently far inside by preservation,
  so that we can read the raw velocity from Cloud and Castle.
* Workspace jets are unscaled, by East.
* Strain by differentiation of the flow tangent identity.
-/

section

open Guard
open scoped Matrix Matrix.Norms.Elementwise

section

wvariable Handoff PhysicalCascade.Echo ReelClock.OK

lemma workplace {X} (h : Ev i, ‖X i‖ ≤ 1.8 * dRad i) :
    ∃ x : AsymptoticVector3, VRep X x ∧ 0.2 ≤ Rooms.d ent x := by
  have g : PolyGrowth dRad := polyGrowth_scalePower _
  obtain ⟨x, hx⟩ := VRep.of_poly (x := X) (((PolyGrowth.const 1.8).mul g).mono
    (h.mono fun _ hi => hi.trans (le_abs_self _)))
  refine ⟨x, hx, (Represents.ofScientific ..).le (Echo.d Date.start.rep hx Date.start.wakes) ?_⟩
  filter_upwards [Handoff.shape, h] with i s n
  rw [s.2]
  have low : ‖X i‖ / dRad i ≤ 1.8 := (div_le_iff₀ (scalePower_pos ..)).mpr n
  exact le_max_of_le_right (le_min (by norm_num) (by linarith only [low]))

end

wvariable Slots Forecast Security Display Tickets East
wvariable ReelClock.OK Inventory.OK Released Supply
wvariable FarApart Handoff PhysicalCascade.Echo Jib Atmosphere Fortified

lemma wall_prices :
    Ev i, ∀ t ∈ play i, ∀ x ∈ (bale i).work,
      (bale i).WallPrice (Ship.post i) (Cloud.sky i + Castle.wind i) t x := by
  nonstandard
  intro T hT X hX
  obtain ⟨t, d⟩ := date hT
  obtain ⟨x, hx, start⟩ := workplace (hX.mono fun _ h => mem_closedBall_zero_iff.mp h)
  have s := (East.post Date.start.mem d.mem).2
  have here : x ∈ high ent := lt_of_lt_of_le (by norm_num) start
  obtain ⟨m, v⟩ := d.align
  let y := cflow u ent t x
  have r : VRep _ y := m.repOn here hx

  -- Location: permits reading velocity.
  have endpt : 0.17 < Rooms.d t y :=
    lt_trans (by norm_num) (beacon_lower (s.holds here) start (by norm_num) (by norm_num))
  have a := (Represents.ofScientific ..).lt (Echo.d d.rep r d.wakes) endpt
  have sky := Atmosphere.rep d.rep d.wakes r (lt_trans (by norm_num) endpt)
  have wind : VRep _ (Basin.wind t y) := (Fortified.wind d.rep d.plays).repOn trivial r
  have fee : Quote (fun i => ((bills i).big 5000)⁻¹) _ :=
    Quote.inv (D := fun i => (bills i).big 5000) ⟨_, rfl, rfl⟩
  have tang : VRep _ (u t y) := v.repOn here hx
  have sum : VRep _ (u t y) := sky.add wind
  have speed := fee.vector (sum.sub tang) (by rw [sub_self, norm_zero]; exact fee.positive)

  -- Orders zero through 800.
  have cheap : 0 < coreWidth ∧ coreWidth ≤ 1 ∧
      large 877.7 < VR.bill 879 / coreWidth⁻¹ ^ 800 := ⟨by tfast, by tfast, by tfast⟩
  have q := Quote.cost 879
  obtain ⟨j, k⟩ := s.jet here
  have f := Quote.atOne m s.openS here hx q j.bound cheap
  have g := Quote.atOne v s.openS here hx q k.bound cheap
  have det := discrepancy m s.openS here hx (fun _ => s.det) fee 800

  -- Inverse and strain.
  let F := jacobianWithin Set.univ (cflow u ent t) x
  have unit : F.det = 1 := s.det here
  have nz : F.det ≠ 0 := unit.symm ▸ one_ne_zero
  have inv := (m.fderiv s.openS here hx).inverse nz
  have low := norm_inv_matrix_unit (A := F) (by simp [unit]) (s.jac here)
  have bill := q.matrix inv (low.trans_lt (by tfast))
  have small : ‖jacobianWithin Set.univ (follow u ent t) x * F⁻¹‖ ≤ stretch := by
    rw [follow, jacobianWithin_comp (Jib.jet d.mem y).reg.diff j.reg.diff, mul_assoc,
      Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr nz), mul_one]
    exact (VGap.iff_zero.mp (Jib.rough d.mem y)).2
  have strain := ((Quote.cost 700).rpow 1.10).matrix
    ((v.fderiv s.openS here hx).comp inv) (small.trans_lt (by tfast))

  internal i [a, speed, f, g, det, bill, strain]
  exact ⟨a.le, speed, f, g, det, bill, strain⟩

end

/-! ## Weaving

Feed the estimates to Loom; get the solver's wall geometry,
including comparison with the Eulerian fields for the true zero offset.
Weight choice remains arbitrary. -/

section

variable [Scale] [Params] [ReelClock] [RawSet] [Almanac] [Castle] [Cloud] [Ship]

def loom (i : ℕ) (w : Fin 6 → Weight) (r : ℝ → ℝ) : Loom :=
  ⟨bale i, Ship.post i, Cloud.sky i + Castle.wind i, Castle.ω i, w, r⟩

lemma suitable {i w r} (h : (loom i w r).Stock) :
    Suitable i (loom i w r).c (loom i w r).f where
  radius := rfl
  work ht hx := (h.work ht hx).1
  core ht hx := h.core_inside ht hx
  vorticity := h.carry_eq
  initial := rfl
  det t _ hx := (h.charge t hx).det.norm_le
  speed ht hx := (h.work ht hx).2

end

public theorem weave :
    WStep (FarApart Slots Forecast Security Handoff PhysicalCascade.Echo
      ReelClock.OK Inventory.OK Inventory.Released Display Supply
      Jib Sail Tickets East Atmosphere Fortified)
      (Weft Threads : Dress) := by
  filter_upwards
  intros
  have k : Ev i, ∀ w r, (loom i w r).Stock := by
    filter_upwards [Supply.measured, Supply.sheet, budget, Tickets.post.smooth, wall_prices]
      with i m sh j u p
    exact fun _ _ => ⟨m, sh, fun x _ => (j _ x).2, u.1, u.2.1, u.2.2, fun ht hx => p _ ht _ hx⟩
  let : Weft := ⟨fun i => (loom i 0 0).fabric⟩
  exact ⟨this, ⟨k.mono fun _ h w r => (h w r).woven⟩,
    ⟨k.mono fun _ h w r => suitable (h w r)⟩⟩

public theorem issue : WStep (Dress Scenery.Stitched) (: Portico) := by
  filter_upwards with p
  intros
  constructor
  filter_upwards [Dress.fits] with i hi
  rw [Scenery.Stitched.camera, Scenery.Stitched.staff]
  exact hi ..

end PressureFeedback.Cage

end

end OAI.MathematicalPhysics.NavierStokes

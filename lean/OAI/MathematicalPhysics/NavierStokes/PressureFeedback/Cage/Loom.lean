module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Bale
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.Analysis.Calculus.JetBounds.Inverse
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow

/-!
# Assembly of the weave (III RW, RZ.n1)

Ordinary analysis over the reals. Put both wall pastes and the nominal
launch together in the requested packet format, using exactly the same
fields regardless of weight choices.

* Complete the wall price book. Angular changes or muting
  affect only a sharp region where one reads via the flat shot.
* Uniform immersion: on work by prices; outside work
  the map is a workspace flow (identity near infinity).
* The same chart sees launch and Eulerian vorticity.
  Thus exact transport as 2-forms.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology FastVector

namespace PressureFeedback.Cage

open ChamberPackets Bale

/-! ## Real weave -/

/-- Raw data including arbitrary weights `w` and scalar schedule `r`.
`U`: workspace fallback, compact in spacetime; `v`: nominal velocity
(not necessarily compact). Wall prices already compare the paste velocity
to `v` at paste positions. `ω`: vorticity sheet; launch with its entrance slice. -/
structure Loom where
  s : Bale
  U : ℝ → R3 → R3
  v : ℝ → R3 → R3
  «ω» : ℝ → R3 → R3
  w : Fin 6 → Weight
  r : ℝ → ℝ

namespace Loom

variable (l : Loom)

def c := l.s.camera l.w

abbrev Y (z) := l.s.paste l.U z ∘ l.s.center
abbrev Yt (z) := l.s.pasteDot l.U z ∘ l.s.center

/-- Payload; this **doesn't** depend on the weight or schedule. -/
def fabric : Fabric where
  e := l.s.e
  h := l.s.back
  edge := l.s.edge
  Y := l.Y l.s.v.full
  Yt := l.Yt l.s.v.full
  Yo := l.Y l.s.v.mute
  Yot := l.Yt l.s.v.mute
  launch := l.ω l.s.a

def f := l.s.v.staff l.s.a l.s.b l.fabric.Y l.fabric.Yt
  l.fabric.Yo l.fabric.Yot l.fabric.launch l.r

abbrev view (z : VR.Shot) := z.view l.s.a l.s.b (l.Y z) (l.Yt z)

local notation "Dx" => fderiv ℝ

/-- Raw-stack budget: once this holds the weave needs no more input. -/
structure Stock : Prop where
  m : l.s.Measured
  sheet : l.s.Sheet l.ω
  launch : JetBoundOn 800 1 1 (l.ω l.s.a) univ (l.s.p.a 879)
  smooth : ContDiff ℝ ∞ (uncurry l.U)
  compact : HasCompactSupport (uncurry l.U)
  vc : CompleteVelocity ∞ l.U univ
  price {t x} : t ∈ l.s.play → x ∈ l.s.work → l.s.WallPrice l.U l.v t x

namespace Stock

variable {l} (h : l.Stock)
include h

lemma ticks (t) : l.s.center t ∈ l.s.play := clip_mem h.m.plays.le t

lemma charge (t) {x} (hx : x ∈ l.s.work) :
    l.s.WallPrice l.U l.v (l.s.center t) x := h.price (h.ticks t) hx

lemma slate : l.f.Slate l.c := h.m.ok.slate ..

lemma chart : l.c.ChartOk := h.m.chart l.w

end Stock

/-! ## Both views feel angles only over the footprint -/

/-- Where the angular offset can matter, in entrance labels. -/
abbrev footprint := l.s.e '' l.s.v.A.zone 0

/-- Credentials for a shot, the analogous true shot serving as a reference. -/
structure View (z : VR.Shot) : Prop where
  ok : z.Ok
  cycle (t) : Cyclic ((l.view z).y t)
  match_y (t) {x} : x ∉ l.c.A 0 → ∀ b, (l.view z).y t (x, b) = l.f.y t (x, 0)
  match_t (t) {x} : x ∉ l.c.A 0 → ∀ b, (l.view z).yt t (x, b) = l.f.yt t (x, 0)
  live : Lives z.η (l.s.live 0)
  price (t b) {x} : x ∈ l.s.v.C.zone 1000 → l.s.Price z (l.s.center t) b x

namespace Stock

variable {l} (h : l.Stock)
include h

lemma full : l.View l.s.v.full where
  ok := h.m.ok.full
  cycle := h.slate.y.rich.cyclic
  match_y t _ hx b := h.slate.y.rich.zoned t _ hx b 0
  match_t t _ hx b := h.slate.yt.rich.zoned t _ hx b 0
  live := h.slate.live
  price t b _ hx := ((h.m.cue (h.ticks t)).frame b (h.m.core_spare hx)).full

lemma mute : l.View l.s.v.mute where
  ok := h.m.ok.mute
  cycle := h.slate.y.thin.cyclic
  match_y t _ hx b := h.slate.y.same_off t hx b 0
  match_t t _ hx b := h.slate.yt.same_off t hx b 0
  live x hx b :=
    (h.slate.eta.same_off 0 (fun a => hx (.inl a)) b b).trans (h.slate.live x hx b)
  price t b _ hx := ((h.m.cue (h.ticks t)).frame b (h.m.core_spare hx)).mute

lemma match_off (base) {p q : R3 → R3} (he : ∀ {x}, x ∉ l.c.A 0 → p x = q x)
    {x} (hx : x ∉ l.footprint) :
    l.s.overlay base p x = l.s.overlay base q x := by
  unfold overlay
  by_cases n : l.s.edge x = 0
  · simp [n]
  · rw [he (x := l.s.back x) (fun a => hx ⟨_, a, h.chart.right n⟩)]

variable {z : VR.Shot}

/-- Off that one footprint this is just the nominal wall. -/
lemma off (g : l.View z) (t b) {x} (hx : x ∉ l.footprint) :
    l.Y z t (x, b) = l.f.Y₀ t x :=
  h.match_off _ (p := slice ((l.view z).y t) b) (q := slice (l.f.y t) 0)
    (fun ha => g.match_y t ha b) hx

lemma off_t (g : l.View z) (t b) {x} (hx : x ∉ l.footprint) :
    l.Yt z t (x, b) = l.f.Yt₀ t x :=
  h.match_off _ (p := slice ((l.view z).yt t) b) (q := slice (l.f.yt t) 0)
    (fun ha => g.match_t t ha b) hx

lemma closed : IsClosed l.footprint :=
  (h.m.inner_compact.of_isClosed_subset
      ((h.m.ok.window.flat 0 0 0 0 0).A.closed 0) subset_union_left |>.image
    h.chart.e.continuous).isClosed

/-! ## Chart reading -/

lemma flat (z t b) {x} (hx : x ∈ l.s.v.C.zone 1000) :
    slice (l.Y z t) b ∘ l.s.y l.s.a =ᶠ[𝓝 x] still z.Y (l.s.center t) b :=
  h.m.through (flow l.U l.s.a (l.s.center t)) (still z.Y (l.s.center t) b) hx

lemma flat_t (z t b) {x} (hx : x ∈ l.s.v.C.zone 1000) :
    slice (l.Yt z t) b ∘ l.s.y l.s.a =ᶠ[𝓝 x] still z.dot (l.s.center t) b :=
  h.m.through (l.U (l.s.center t) ∘ flow l.U l.s.a (l.s.center t)) (still z.dot (l.s.center t) b) hx

/-! ## Smooth motion, with time clipped -/

lemma travel : ContDiff ℝ ∞ (uncurry (flow l.U l.s.a)) :=
  (h.vc.flow_joint_univ h.smooth).comp (contDiff_const.prodMk contDiff_id)

lemma blend {F} (hf : ContDiff ℝ ∞ (uncurry F)) {p} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (uncurry (l.s.blend F p)) := by
  have b : ContDiff ℝ ∞ (fun x : ℝ × World => F x.1 x.2.1) :=
    hf.comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact b.add ((h.chart.edge.comp contDiff_snd.fst).smul
    ((hp.comp (contDiff_fst.prodMk
      ((h.chart.h.comp contDiff_snd.fst).prodMk contDiff_snd.snd))).sub b))

lemma clipped {p : ℝ → World → R3} (hp : ContDiff ℝ ∞ (uncurry p)) :
    Good (p ∘ l.s.center) :=
  .of_cxOn (cxOn_of_contDiff hp) isCompact_Icc
    (continuousOnR_of_continuousOn continuous_clip.continuousOn) h.ticks

lemma good (g : l.View z) : Good (l.Y z) :=
  h.clipped (h.blend h.travel g.ok.smooth)

lemma tangent (g : l.View z) : ContDiff ℝ ∞ (uncurry (l.s.pasteDot l.U z)) :=
  h.blend (F := fun t => l.U t ∘ flow l.U l.s.a t)
    (h.smooth.comp (contDiff_fst.prodMk h.travel)) g.ok.smooth_dot

/-- Within the play we can forget clipping while differentiating. -/
lemma deriv (g : l.View z) (x : World) {t} (ht : t ∈ l.s.play) :
    HasDerivWithinAt (fun r => l.Y z r x) (l.Yt z t x) l.s.play t := by
  change HasDerivWithinAt _ (l.s.pasteDot l.U z (clip _ _ t) x) _ _
  rw [clip_eq ht]
  have hf := (h.vc.flow_deriv (mem_univ l.s.a) (mem_univ t) x.1).hasDerivAt univ_mem
  have hp := g.ok.time t (l.s.back x.1, x.2)
  have q : HasDerivAt (fun r => l.s.paste l.U z r x) (l.s.pasteDot l.U z t x) t :=
    hf.add ((hp.sub hf).const_smul (l.s.edge x.1))
  exact q.hasDerivWithinAt.congr_of_mem
    (fun _ hr => congrArg (fun u => l.s.paste l.U z u x) (clip_eq hr)) ht

lemma frozen (F : ℝ → World → R3) : l.f.Frozen (F ∘ l.s.center) :=
  fun t => congrArg F (clip_eq (h.ticks t))

lemma diff (g : l.View z) (t b) : Differentiable ℝ (slice (l.Y z t) b) :=
  (h.good g).diff t |>.comp (differentiable_id.prodMk (differentiable_const _))

lemma chain (g : l.View z) (t b) {x} (hx : x ∈ l.s.v.C.zone 1000) :
    Dx (still z.Y (l.s.center t) b) x =
    Dx (slice (l.Y z t) b) (l.s.y l.s.a x) * Dx (l.s.y l.s.a) x :=
  (h.flat z t b hx).symm.fderiv_eq.trans (fderiv_comp _ (h.diff g t b _)
    ((h.m.smooth _).differentiable (by simp) _))

/-! ## Workspace exterior -/

lemma exterior (z t b) {x} (hx : x ∉ l.s.work) :
    slice (l.Y z t) b =ᶠ[𝓝 x] flow l.U l.s.a (l.s.center t) := by
  refine l.s.outside _ (still z.Y (l.s.center t) b) fun hx' => hx ?_
  obtain ⟨a, ha, rfl⟩ := h.m.hem hx'
  exact mem_closedBall_zero_iff.mpr (((h.m.entrance.home (lip_spare ha)).1.trans h.m.radius.1).trans
    (le_mul_of_one_le_left (zero_le_one.trans h.chart.radius.1) (by norm_num)))

lemma far : ∃ r : ℝ, ∀ t x, r < ‖x‖ → flow l.U l.s.a t x = x := by
  obtain ⟨r, hr⟩ := h.compact.exists_bound_of_continuousOn continuousOn_snd
  exact ⟨r, fun _ x hx => h.vc.flow_fixed trivial trivial fun t _ =>
    by_contra fun ne => hx.not_ge (hr (t, x) (subset_closure ne))⟩

lemma outer (z) : ∃ r : ℝ, ∀ t x b, r < ‖x‖ → l.Y z t (x, b) = x := by
  obtain ⟨r, hr⟩ := h.far
  refine ⟨max (1.8 * l.s.r) r, fun t x b hx => ?_⟩
  obtain ⟨e, n⟩ := max_lt_iff.mp hx
  exact (h.exterior z t b (mt mem_closedBall_zero_iff.mp e.not_ge)).eq_of_nhds.trans (hr _ x n)

/-- A uniform lower bound outside, by compactness and Liouville.
Need not be quantitative: it will only go into the auxiliary regularity
for the raw solver. -/
lemma flow_bound : ∃ ε, 0 < ε ∧ ∀ t ∈ l.s.play, ∀ x, ε ≤ (Dx (flow l.U l.s.a t) x).det := by
  obtain ⟨r, hr⟩ := h.far
  have c : ContinuousOn (fun q => (Dx (flow l.U l.s.a q.1) q.2).det)
      (l.s.play ×ˢ Metric.closedBall 0 r) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (((h.vc.flow_cx trivial).continuousOn_fderiv h.vc.one).mono
        (prod_mono (subset_univ _) (subset_univ _)))
  obtain ⟨ε, e, b⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_forall_le' c
    (a := 0) fun _ _ => by rw [CompleteVelocity.flow_det h.vc trivial trivial]; exact Real.exp_pos _
  refine ⟨min ε 1, lt_min e zero_lt_one, fun t ht x => ?_⟩
  rcases le_or_gt ‖x‖ r with hx | hx
  · exact (min_le_left ..).trans (b (t, x) ⟨ht, mem_closedBall_zero_iff.mpr hx⟩)
  · have he : flow l.U l.s.a t =ᶠ[𝓝 x] id :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono (hr t)
    rw [he.fderiv_eq, fderiv_id]
    exact (min_le_right ..).trans mat_det_one.ge

/-! ## Prices for both views -/

lemma trim (g : l.View z) : (l.view z).Trim l.c := by
  let := h.m.ready
  have slope {p : R3 → R3} {x} (j : JetBoundAt 801 1 1 p x l.s.baseCost) :
      JetBoundAt 800 1 1 (Dx p) x (l.s.p.a 879) := by
    refine (j.fderiv zero_lt_one).weaken ?_
    simp only [max_self, Real.rpow_one]
    spend []
  refine
    { active := fun t b _ hx =>
        slope ((g.price t b (h.m.outer_core hx)).active hx).1
      active_t := fun t b _ hx =>
        slope ((g.price t b (h.m.outer_core hx)).active hx).2.1
      eta := ?_
      inv := fun t _ hx => (g.price t _ hx).inv.trans (by spend [])
      det := fun t _ hx => le_trans (by norm_num) (g.price t _ hx).det
      speed := fun t _ hx => (g.price t _ hx).strain
      vorticity := fun t _ hx => (g.price t _ hx).vorticity }
  intro b x _
  by_cases hx : x ∈ l.s.live 0
  · exact ((((g.price 0 b (h.m.inner_core hx)).active (h.m.inner_outer hx)).2.2).order
      (by decide)).weaken (by spend [])
  · refine (JetBoundAt.zero.congr ?_).weaken (by spend [])
    exact (h.m.inner_compact.isClosed.isOpen_compl.eventually_mem hx).mono
      fun x hx => g.live x hx b

/-- Extending wall prices to the full offset family in both views.
Crucial that angles are confined to a sharp region for *both*
sources: today's flat shot and the true zero-angle entrance
parametrizing these wall labels. In that region use the chart,
which by design gives a single entrance image covering all changes
introduced by angles and muting. -/
lemma bounds (g : l.View z) (t b) {x} (hx : x ∈ l.s.work) :
    JetBoundAt 800 1 1 (slice (l.Y z t) b) x (l.s.p.a 879) ∧
    JetBoundAt 800 1 1 (slice (l.Yt z t) b) x (l.s.p.a 879) ∧
    ‖(Dx (slice (l.Y z t) b) x).inverse‖ ≤ l.s.p.a 879 ∧
    0.5 ≤ (Dx (slice (l.Y z t) b) x).det := by
  let := h.m.ready
  by_cases a : x ∈ l.footprint
  case neg =>
    -- This is still just the nominal wall price.
    have eb := h.closed.isOpen_compl.eventually_mem a
    have e : slice (l.Y z t) b =ᶠ[𝓝 x] l.f.Y₀ t := eb.mono (fun _ => h.off g t b)
    have e' : slice (l.Yt z t) b =ᶠ[𝓝 x] l.f.Yt₀ t := eb.mono (fun _ => h.off_t g t b)
    have p := h.charge t hx
    rw [e.fderiv_eq]
    refine ⟨p.position.congr e, p.tangent.congr e', p.inv, ?_⟩
    have r : -0.5 ≤ (Dx (l.f.Y₀ t) x).det - 1 :=
      (abs_le.mp (p.det.norm_le.trans (by spend []))).1
    linarith only [r]
  -- At an angular label: change coordinates from the flat estimate.
  obtain ⟨y, hy, rfl⟩ := a
  have c := h.m.inner_core (.inl hy)
  rw [(h.m.core_eq c).eq_of_nhds]
  have old := h.m.entrance.frame 0 (h.m.core_spare c)
  have new := g.price t b c
  have active := h.m.inner_outer (.inl hy)
  have descend {F : R3 → R3}
      (j : JetBoundAt 801 1 1 (F ∘ l.s.y l.s.a) y l.s.baseCost) :
      JetBoundAt 800 1 1 F (l.s.y l.s.a y) (l.s.p.a 879) :=
    ((JetBoundAt.left_of_comp (by decide) (old.full.active active).1
      (h.m.entrance.iso (h.m.core_spare c)) old.full.inv (by spend []) j).order
      (by decide)).weaken (by spend [])
  refine ⟨descend ((new.active active).1.congr (h.flat z t b c)),
    descend ((new.active active).2.1.congr (h.flat_t z t b c)), ?_⟩
  -- The remaining first-order estimates use the explicit factorization.
  let X := Dx (l.s.y l.s.a) y
  let F := Dx (still z.Y (l.s.center t) b) y
  let W := Dx (slice (l.Y z t) b) (l.s.y l.s.a y)
  have f : F = W * X := h.chain g t b c
  have d : 0 < X.det := lt_of_lt_of_le (by norm_num) old.full.det
  constructor
  · have i : X * F.inverse = W.inverse := by
      rw [f, mat_inverse_mul_rev, ← mul_assoc, mat_mul_inverse d.ne', one_mul]
    change ‖W.inverse‖ ≤ _
    rw [← i]
    exact ((norm_mul_le ..).trans (mul_le_mul old.full.jac new.inv
      (norm_nonneg _) (by spend []))).trans (by spend [])
  · have e : X.det - 1 ≤ 0.2 := (abs_le.mp old.det.norm_le).2.trans (by spend [])
    change _ ≤ W.det
    apply le_of_mul_le_mul_right _ d
    rw [← mat_det_mul, ← f]
    exact le_trans (by linarith only [e]) new.det

lemma panel (g : l.View z) : l.f.Panel l.c (l.view z) := by
  have pos : ∃ ε, 0 < ε ∧ ∀ t x b, ε ≤ (Dx (slice (l.Y z t) b) x).det := by
    obtain ⟨ε, e, hb⟩ := h.flow_bound
    refine ⟨min ε 0.5, lt_min e (by norm_num), fun t x b => ?_⟩
    by_cases hx : x ∈ l.s.work
    · exact (min_le_right ..).trans (h.bounds g t b hx).2.2.2
    · rw [(h.exterior z t b hx).fderiv_eq]
      exact (min_le_left ..).trans (hb _ (h.ticks t) x)
  refine
    { good := h.good g
      outer := h.outer z
      pos := pos
      moves := Moves.slice (h.good g) (h.outer z) pos
      cyclic := ?_
      zoned := fun t _ hx b b' => (h.off g t b hx).trans (h.off g t b' hx).symm
      frozen := h.frozen (l.s.paste l.U z)
      jet := fun t b _ hx => (h.bounds g t b hx).1
      inv := fun t b _ hx => (h.bounds g t b hx).2.2.1
      good_t := h.clipped (h.tangent g)
      cont_t := (h.tangent g).continuous.comp
        ((continuous_clip.comp continuous_fst).prodMk continuous_snd)
      frozen_t := h.frozen (l.s.pasteDot l.U z)
      jet_t := fun t b _ hx => (h.bounds g t b hx).2.1
      deriv := h.deriv g
      trim := h.trim g
      flat := fun t b _ hx => ((h.m.core_eq hx).fun_comp _).trans (h.flat z t b hx)
      flat_t := fun t b _ hx => ((h.m.core_eq hx).fun_comp _).trans (h.flat_t z t b hx) }
  intro t x b b' e
  have c := congrArg (fun p => l.s.overlay (flow l.U l.s.a (l.s.center t)) p x)
    (funext fun y => g.cycle t y b b' e)
  exact c

/-! ## Launch -/

lemma initial : l.f.Y₀ l.f.a = id := by
  change l.s.overlay (flow l.U l.s.a (clip l.s.a l.s.b l.s.a))
    (l.s.y (clip l.s.a l.s.b l.s.a)) = id
  rw [clip_eq h.m.begin_play, flow_self]
  exact h.m.initial

lemma supported : support l.f.launch ⊆ l.c.e '' (l.s.live 0) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := h.sheet.support h.m.begin_play (subset_closure hx)
  exact ⟨p, hp, (h.m.core_eq (h.m.inner_core hp)).eq_of_nhds⟩

lemma woven : l.f.Woven l.c := by
  let := h.m.ready
  refine
    { start := h.m.start.le
      duration := h.m.plays
      stop := h.m.stop.le
      chart := h.chart
      panel := h.panel h.full
      muted := h.panel h.mute
      launch := h.sheet.smooth _
      closed := h.sheet.closed _
      support := h.supported
      jet := h.launch
      pull := ?_
      initial := h.initial
      same := fun t b _ hx => (h.off h.full t b hx).trans (h.off h.mute t b hx).symm
      det := fun t _ hx => (h.charge t hx).det.weaken (by spend [])
      flat_det := fun t b _ hx => ((h.m.cue (h.ticks t)).frame b (h.m.core_spare hx)).det
      speed := fun t _ hx => (h.charge t hx).strain }
  · intro x hx
    -- Pulling through e gives back the flat launch, even on a neighborhood.
    filter_upwards [h.m.isOpen.eventually_mem (h.m.core_spare hx),
      (h.m.core_eq hx).eventually_nhds] with y hy e
    change pullTwo l.s.e (l.ω l.s.a) y = _
    change l.s.e =ᶠ[𝓝 y] l.s.y l.s.a at e
    refine pullTwo_of_push ?_ ?_
    · rw [e.fderiv_eq]; exact (h.m.entrance.price hy).det_ne
    · rw [e.fderiv_eq, e.eq_of_nhds]
      exact h.sheet.push h.m.begin_play hy

/-! ## Comparison with Eulerian fields -/

lemma meets (t) {y} (hy : y ∈ l.s.v.C.zone 1000) :
    l.f.Y₀ t (l.s.y l.s.a y) = l.s.y (l.s.center t) y :=
  (h.flat _ _ _ hy).eq_of_nhds

/-- Sheet for all times, including the clamped ends. -/
lemma carry_eq (t) : carry (l.f.Y₀ t) l.f.launch = l.ω t := by
  have m : Moves l.f.Y₀ := h.woven.panel.moves 0
  rw [← h.sheet.fixed t]
  funext x
  obtain ⟨p, rfl⟩ := (m.bijective t).surjective x
  rw [m.carry_apply]
  by_cases hp : p ∈ l.s.y l.s.a '' l.s.live 0
  · -- Read both pushes at this label.
    obtain ⟨y, hy, rfl⟩ := hp
    have c := h.m.inner_core hy
    have s := h.m.core_spare c
    have e : Dx (l.s.y (l.s.center t)) y = Dx (l.f.Y₀ t) _ * Dx (l.s.y l.s.a) y :=
      h.chain h.full t 0 c
    rw [h.meets t c, h.sheet.push (h.ticks t) s, show l.f.launch = l.ω l.s.a from rfl,
      h.sheet.push h.m.begin_play s, e, mat_det_mul, mul_inv, map_smul, smul_smul]
    rfl
  · -- Both vanish, by support and wall univalence.
    rw [show l.f.launch p = 0 from by_contra fun n =>
      hp (h.sheet.support h.m.begin_play (subset_closure n)), map_zero, smul_zero]
    symm
    by_contra n
    obtain ⟨y, hy, e⟩ := h.sheet.support (h.ticks t) (subset_closure n)
    exact hp ⟨y, hy, (m.bijective t).injective ((h.meets t (h.m.inner_core hy)).trans e)⟩

/-- On the play itself, we have location and residual control. -/
lemma work {t x} (ht : t ∈ l.s.play) (hx : x ∈ l.s.work) :
    0.17 ≤ l.s.D t (l.f.Y₀ t x) ∧
    ‖l.v t (l.f.Y₀ t x) - l.f.Yt₀ t x‖ ≤ (l.s.p.big 5000)⁻¹ := by
  have p := h.charge t hx
  have e : l.s.center t = t := clip_eq ht
  exact ⟨p.inside.trans (congrArg (fun r => l.s.D r (l.f.Y₀ t x)) e).le,
    by rw [← congrArg l.v e]; exact p.residual⟩

lemma core_inside {t x} (ht : t ∈ l.s.play) (hx : x ∈ l.s.v.C.zone 1000) :
    0.98 ≤ l.s.D t (l.f.Y₀ t (l.s.e x)) := by
  rw [(h.m.core_eq hx).eq_of_nhds, h.meets t hx, show l.s.center t = t from clip_eq ht]
  exact ((h.m.cue ht).home (h.m.core_spare hx)).2

end Stock
end Loom

end PressureFeedback.Cage

end

end OAI.MathematicalPhysics.NavierStokes

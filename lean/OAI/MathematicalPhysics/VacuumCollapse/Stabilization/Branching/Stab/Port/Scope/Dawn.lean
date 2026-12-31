module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Fees
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Carrying a dark field (Hj1)

A dark vector generates a shade. To do the two-beam calculation and
rigidity we need more: a persistent shade (`Day`). Thus the shade has
to sit in grids of dark fields obeying estimates, over the perturbed
stations of the beat experiment.

To achieve this, choose a station minimizing the dimension of darkness
(`Best`). The rows defining darkness are sky tests at eligible points
(more precisely in O); for grids, we test in the distribution sense
to capture mixed estimates. If the rows persist along a family of
stations, linear algebra gives upper semicontinuity of the dimension,
and at a minimizer we can persistently select dark vectors.

We apply this argument in two settings:

* any nudge, for the receive test only, to persist passing stations
  and dark minimizers;
* grids of deformations as in beat experiments, to continue darkness
  with mixed estimates.

The continuation also crosses repeats (exact echo; `Calibration`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Stab.Port.Beat SmoothBranching.Bichar SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped SendFast _root_.ContDiff _root_.Matrix
open SmoothBranching.Generic (poly)
open SmoothBranching.Stab.Port.Grid (axes)

/-!
## Moderate grids of fields (Hj1)

Continuing darkness requires mixed estimates on grids of fields in
the two PBH tests. On the receive side we have pointwise estimates (in
particular on y by low-jet compactification; `Gleam`, `Eclipse`). On the send side,
we already have bounds for the tester (`Fees`); we need to pass to the
field and sky components. The sky component is defined by integrating
up to an exterior point on a ray; instead of differencing those
integrals we just apply transport (`Breeze`) on a slightly shortened
segment. This way we never leave a tiny neighborhood of the heart
(where the grids have strong estimates), and only need distributional
zero on a small exterior patch.
-/

section Moderate
open scoped SmoothBranching.FastInstances.Normed

local notation "G" => Ten ℝ

lemma analytic_sm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x}
    (h : ContDiffAt ℝ ω f x) : Sm f x :=
  (h.eventually (by simp)).mono fun _ k => k.of_le le_top

lemma fst_near_sky {z : Sky} : CNear Prod.fst Prod.fst z :=
  (analytic_sm contDiffAt_fst).cnear

def forceRead (L : Sky →L[ℝ] ℝ) : V 3 :=
  fun i => L (tx 0 (Pi.single i 1), 0)

lemma force_read_sm {L} : Sm forceRead L :=
  analytic_sm (contDiffAt_pi.mpr fun _ => contDiffAt_id.clm_apply contDiffAt_const)

lemma gen_read {g : Met} {z} (h : Sm (skyRoot g) z) :
    z.rayGen g = (tang (g z.1) z.2, forceRead (fderiv ℝ (skyRoot g) z)) := by
  refine Prod.ext (Sky.fst_rayGen ..) ?_
  rw [Sky.snd_rayGen]
  funext i
  change _ = fderiv ℝ (skyRoot g) z _
  rw [← dotProduct_single_one (force g z.1 z.2) i, force_dot]
  have d := (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have q := (h.diff.hasFDerivAt.comp z.1 d).neg
  rw [show -(skyRoot g ∘ (fun x => (id x, z.2))) = (fun x => ham (g x) z.2) from
    funext fun _ => neg_neg _] at q
  rw [q.fderiv, neg_apply, neg_neg]
  rfl

def skyGain (p : Mat 4 4 × V 3) : G := Sky.src (fun _ => p.1) (0, p.2)

lemma gain_sm {m : Mat 4 4} {q : V 3} (h : Sliced m) (ne : q ≠ 0) :
    Sm skyGain (m, q) := by
  have v := ((contDiffAt_fst.matrix_inv h.det_ne).matrix_mulVec (cd_wav (n := ω) h ne)).neg
  have pos := Sky.nullVec_pos (z := (0, q)) (g := fun _ => m) h ne
  have c := contDiffAt_pi.mp v
  exact analytic_sm
    (((contDiffAt_const.mul (c 0)).inv (mul_ne_zero two_ne_zero pos.ne')).smul
      (dualTen.contDiff.comp_contDiffAt _ (contDiffAt_matrix.mpr fun i j => (c i).mul (c j))))

def emitter (p : V 4 × G) : G →L[ℝ] G :=
  Real.exp (2 * p.1 0) • mulVecB ((Reduced.normE p.2)⁻¹)ᵀ

lemma emitter_sm {x k} (h : Reduced.Good k) : Sm emitter (x, k) := by
  refine analytic_sm (((contDiffAt_const.mul (contDiffAt_pi.mp contDiffAt_fst _)).exp).smul ?_)
  exact mulVecB.contDiff.comp_contDiffAt _
    (((Reduced.normE_cd (x := (x, k)) (n := ω) contDiffAt_snd h).matrix_inv h.normE_det).matrix_transpose)

/-! ## Where station grids are moderate -/

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

def shelter (b : Scope e n) (σ : Hy (Grid (Scope e n))) : Set (V 4) :=
  {x ∈ b.warm | Soft (fun i j => (σ i j).g) x}

variable [Cal.SiteCore] [Tracks] [Stage] [Cusp.Engine] {x : V 4} {z : Sky}

def Tuned (side : Side) (σ : Hy (Grid (Scope e n))) : Prop :=
  Ev (∀ i j, side = .send → (σ i j).Listen)

namespace Weave

variable {σ : Hy (Grid (Scope e n))} (h : Weave b σ)
include h

lemma open_shelter : IsOpen (b.shelter σ) :=
  isOpen_iff_mem_nhds.mpr fun _ m => (h.pod.geom.warm_open.eventually_mem m.1).and m.2.eventually

lemma heart_shelter : b.heart ⊆ b.shelter σ :=
  fun _ m => ⟨h.pod.geom.heart_warm m, h.deform.soft _ m.1 m.2⟩

lemma metric (m : x ∈ b.shelter σ) :
    Rooted (fun i j => (σ i j).g) b.g x :=
  m.2.rooted (h.base.mono fun q => congrArg Scope.g q) m.1.2.2.1

lemma sliced (m : x ∈ b.shelter σ) : Sliced (b.g x) :=
  (h.pod.hut.regular m.1.2.1).sliced

lemma rooted_u (m : x ∈ b.shelter σ) :
    Rooted (fun i j => (σ i j).τ.u.uncurry) b.τ.u.uncurry x := by
  refine Soft.rooted ?_ (h.base.mono fun q =>
    congrArg (fun c : Scope e n => c.τ.u.uncurry) q) m.1.2.2.2
  have enc := (h.metric m).map (analytic_sm (Reduced.encode_cd contDiffAt_id
    (h.sliced m)))
  refine enc.soft.congr fun y ny => ev_all fun i => ev_all fun j => ?_
  filter_upwards [(h.refit i j).pod', ny (room_open.mem_nhds m.1.2.1)] with _ p hy
  exact (p.encode_room hy).symm

lemma warm (m : x ∈ b.shelter σ) {y : Hy (V 4)} (n : Near (𝓝 x) y) (i j) :
    Ev (y ∈ (σ i j).warm) := by
  filter_upwards [(h.refit i j).punctured m.1.1 n, n (room_open.mem_nhds m.1.2.1),
    m.2.ev_sm n, (h.rooted_u m).soft.ev_sm n] with _ a b c d
  exact ⟨a, b, c i j, d i j⟩

lemma post_soft (m : x ∈ b.shelter σ) :
    Soft (fun i j => (σ i j).post) x :=
  (((Rooted.const (analytic_sm contDiffAt_id).cnear).prodMk (h.rooted_u m)).map
    (emitter_sm (h.pod.good (warm_ki m.1)))).soft

lemma media (m : z.1 ∈ b.shelter σ) :
    Rooted (fun i j (w : Sky) => ((σ i j).g w.1, w.2)) (fun w => (b.g w.1, w.2)) z :=
  ((h.metric m).pull fst_near_sky).prodMk (.const (analytic_sm contDiffAt_snd).cnear)

lemma origin (m : z.1 ∈ b.shelter σ) (ne : z.2 ≠ 0) :
    Rooted (fun i j => skyRoot (σ i j).g) (skyRoot b.g) z :=
  (h.media m).map (analytic_sm (cd_ham (h.sliced m) ne).neg)

lemma gain (m : z.1 ∈ b.shelter σ) (ne : z.2 ≠ 0) :
    Soft (fun i j => Sky.src (σ i j).g) z :=
  ((h.media m).map (gain_sm (h.sliced m) ne)).soft

lemma gen (m : z.1 ∈ b.shelter σ) (ne : z.2 ≠ 0) :
    Rooted (fun i j => Sky.rayGen (σ i j).g) (Sky.rayGen b.g) z := by
  refine Soft.rooted ?_ (h.base.mono fun q =>
    congrArg (fun c : Scope e n => Sky.rayGen c.g) q)
    (Sky.sm_rayGen m.1.2.2.1 (h.pod.hut.regular m.1.2.1).sliced_near ne)
  have spot := h.origin m ne
  exact (((h.media m).map (analytic_sm (cd_tang (h.sliced m) ne))).prodMk
    (spot.fderiv.map force_read_sm)).soft.congr fun _ nw =>
      (spot.soft.ev_sm nw).mono fun p i j => gen_read (p i j)

variable {side : Side} {v : V n} {u : Hy (Grid (V n))}

lemma heart (m : z ∈ b.region side) : z.1 ∈ b.shelter σ := by
  cases side
  · exact h.heart_shelter (h.pod.geom.inside_heart m.1)
  · exact h.heart_shelter m.2

lemma reach (hz : z ∈ b.reachSky side) (m : z.1 ∈ b.shelter σ)
    {y : Hy Sky} (ny : Near (𝓝 z) y) (i j) :
    Ev (y ∈ (σ i j).reachSky side) := by
  cases side
  · exact (h.refit i j).recv hz ny
  · exact ((h.refit i j).send hz.1 ny).and (h.warm m (ny.map continuousAt_fst) i j)

lemma road (hz : z ∈ b.region .send) :
    ∃ t, z.t < t ∧ z.ThroughTo b.g (b.shelter σ) t ∧ (z.atTime b.g t).1 ∈ b.exterior := by
  obtain ⟨s, hs, thru, out⟩ := send_iff.mp hz.1
  obtain ⟨r, hr, c⟩ := h.pod.hut.crossing hz.2.1 thru.livesTo hs out
  have m := thru.sub (mem_uIcc_of_le c.le hr.le)
  exact (c.extends h.open_shelter fun q le =>
    h.heart_shelter ⟨c.before le, (m.raw.mem q le).1⟩).exists

variable [DawnAPI]

lemma good (ready : Tuned side σ) (hz : z ∈ b.reachSky side) (m : z.1 ∈ b.shelter σ) :
    Nearby z (fun t => ∀ i j, (shades side σ u i j).Good t) :=
  .of_ev fun _ ny => ev_all fun i => ev_all fun j =>
    (((h.refit i j).ok'.and ready).and (h.reach hz m ny i j)).mono fun p =>
      DawnAPI.good p.1.1 (p.1.2 i j) p.2 _

section Send
variable [Calculus]

lemma exterior (hz : z ∈ b.send) (out : z.1 ∈ b.exterior) :
    Nearby z (fun t => ∀ i j, (σ i j).ySend (u i j) =ᵈ[t] 0) := by
  refine .of_ev fun _ ny => ev_all fun i => ev_all fun j => ?_
  have p := h.refit i j
  filter_upwards [p.ok', p.send hz ny, p.exterior out (ny.map continuousAt_fst)]
    with _ ok w ext
  exact (DawnAPI.signal ok).y_zero w (not_le.mpr (show (0 : ℝ) < _ from ext)) _

lemma mild_exterior (hz : z ∈ b.send) (out : z.1 ∈ b.exterior) :
    Mild (fun i j => (σ i j).ySend (u i j)) z :=
  .of_same (fun i j => .of_ev fun _ ny =>
    ((h.exterior hz out).ev ny).mono fun p => p i j) (.const .zero)

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [Ground.RegAPI] [MotionAPI]

lemma mild_hSend (m : x ∈ b.shelter σ) (tame : Filament v u) :
    Mild (fun i j => (σ i j).hSend (u i j)) x :=
  ((h.tester tame x).clm_apply (h.post_soft m) :)

variable (ready : Tuned .send σ)
include ready

lemma mild_across (hz : z ∈ b.reachSky .send) (m : z.1 ∈ b.shelter σ)
    (tame : Filament v u) :
    Mild (across (fun i j => Sky.rayGen (σ i j).g)
      (fun i j => (σ i j).ySend (u i j))) z := by
  have sur : Function.Surjective (fderiv ℝ Prod.fst z) := by
    rw [fderiv_fst]
    exact fun y => ⟨(y, 0), rfl⟩
  have rhs := ((h.mild_hSend m tame).pull fst_near_sky sur).bilinear
    (h.gain m (sky_ne hz)) (-dotDual.toContinuousLinearMap)
  exact rhs.of_same fun i j => .of_ev fun _ ny =>
    ((h.good (u := u) ready hz m).ev ny).mono fun p => (p i j).transport

lemma mild_ySend [Operations] (hz : z ∈ b.region .send) (tame : Filament v u) :
    Mild (fun i j => (σ i j).ySend (u i j)) z := by
  obtain ⟨t, lt, thru, out⟩ := h.road hz
  have seg := segment_iff.mpr ⟨lt, thru.mono (fun _ m => m.1), out⟩
  have sub r (le : r ∈ Icc z.t t) := thru.sub (by rwa [uIcc_of_le lt.le] : r ∈ _)
  have reach r (le : r ∈ Icc z.t t) : z.atTime b.g r ∈ b.reachSky .send :=
    ⟨seg.send_along le, (sub r le).finish.1⟩
  have g r le := h.gen (sub r le).finish (sky_ne (reach r le))
  have bzz : Breeze (fun i j => Sky.rayGen (σ i j).g) (Sky.rayGen b.g)
      (z.atTime b.g) (Icc z.t t) t :=
    ⟨right_mem_Icc.mpr lt.le, isPreconnected_Icc, fun r le => (sub r le).livesTo.deriv,
      fun r le => (g r le).soft, fun r le => (g r le).soft.vertex_near (g r le).limit⟩
  rw [← Sky.atTime_self b.g z]
  refine bzz.mild ⟨h.mild_exterior (reach _ bzz.start).1 out, fun r le i j => ?_,
    fun r le => h.mild_across ready (reach r le) (sub r le).finish tame⟩
    (left_mem_Icc.mpr lt.le)
  exact .of_ev fun _ ny => ((h.good (u := u) ready (reach r le) (sub r le).finish).ev ny).mono
    fun p => (p i j).weak_y

end Send

section Receive

open MeasureTheory in
omit h [Cal.SiteCore] [Tracks] [Stage] [Cusp.Engine] [DawnAPI] in
lemma mild_regular {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]
    {q : Hy (Grid (E → F))} {p}
    (sm : ∀ y : Hy E, Near (𝓝 p) y → Ev (∀ i j, Sm (q i j) y))
    (reg : ∀ᶠ w in 𝓝 p, ∀ y : Hy E, Near (𝓝 w) y → ∀ i j,
      Generic.Regular axes (Grid.cube i j q y)) :
    Mild (fun i j => q i j) p := by
  refine .of_point fun s le i j => .of_values (.of_ev fun y ny => ?_)
    (reg.mono fun _ a y ny => a y ny i j s le)
  exact (sm y ny).mono fun a => (Sm.pi fun k => .pi (a k)).clm
    (Grid.coefL s i j).toContinuousLinearMap

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]

omit [DawnAPI] in
lemma regular_u (tame : Filament v u) {y : Hy (V 4)} (ny : Near (𝓝 x) y) (i j) :
    Generic.Regular axes (((Grid.cube i j σ).mode (Grid.cube i j u)).u.uncurry y) := by
  obtain ⟨m, g⟩ := (h.gentle i j (tame.reg i j) tame.base (x 0 + 1)).exists
  refine (tc_grid (by unfold level; omega) (g.u (by simp))
    ((node_reg m).pair (.of_modest (poly.of_bound (real_cost ny.norm))))
    ((node_near m ∅).prodMk ny)).congr ?_
  exact .of_forall fun le =>
    congrArg (fun r : Body e.θ => r.u.uncurry y)
      (painted m ((Grid.cube i j σ).mode (Grid.cube i j u)).body le)

lemma mild_u (hz : z ∈ b.recv) (tame : Filament v u) :
    Mild (fun i j => ((σ i j).mode (u i j)).u.uncurry) z.1 := by
  refine mild_regular (fun y ny => ev_all fun i => ev_all fun j => ?_)
    (.of_forall fun _ _ n => h.regular_u tame n)
  have w : Near (𝓝 z) (y, z.2) := ny.prodMk (.const _)
  filter_upwards [(h.refit i j).ok', (h.refit i j).recv hz w] with _ ok r
  have s := DawnAPI.signal ok
  exact (s.macros.mode _).field (s.geom.inside_heart r.1)

lemma mild_hRecv (hz : z ∈ b.recv) (tame : Filament v u) :
    Mild (fun i j => (σ i j).hRecv (u i j)) z.1 := by
  have sm : Sm (fderiv ℝ Reduced.decode) (b.τ.u.uncurry z.1) :=
    .of_forall fun _ => cd_decode _
  exact ((h.mild_u hz tame).clm_apply ((h.rooted_u (h.heart (side := .receive) hz)).map sm).soft).clm
    ten

variable [LawAPI] [Frame.InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI] [Frame.ZoomAPI]

lemma mild_yRecv (hz : z ∈ b.recv) (tame : Filament v u) :
    Mild (fun i j => (σ i j).yRecv (u i j)) z :=
  mild_regular (fun _ ny => ev_all fun i => ev_all fun j =>
    (((h.refit i j).ok').and ((h.refit i j).recv hz ny)).mono fun p =>
      (DawnAPI.signal p.1).recv_sm p.2 _)
    ((h.pod.geom.recv.isOpen.eventually_mem hz).mono fun _ m _ n i j =>
      h.regular_y tame m i j n)

end Receive

/-! ## Continuation, given polynomial continuation of darkness -/

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [Ground.RegAPI] [MotionAPI]
    [TransportAPI] [LawAPI] [Frame.InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI] [Frame.ZoomAPI]
    [Calculus] [Operations]

lemma fine (ready : Tuned side σ) (hz : z ∈ b.region side) (tame : Filament v u) :
    Fine (shades side σ u) z where
  good := h.good ready (h.pod.geom.region_sky hz) (h.heart hz)
  soft := by cases side <;> exact (h.heart hz).2
  mild_w := by
    cases side
    · exact h.mild_hRecv hz tame
    · exact h.mild_hSend (h.heart hz) tame
  mild_y := by
    cases side
    · exact h.mild_yRecv hz tame
    · exact h.mild_ySend ready hz tame

lemma continued (ready : Tuned side σ) (tame : Filament v u)
    (dark : Ev (∀ i j, (σ i j).Dark side (u i j))) :
    Continued b side (b.shade side v) (siteGrid (shows σ)) (shades side σ u) where
  base := (h.base.and tame.base).mono fun p =>
    show (Grid.base σ).shade side (Grid.base u) = _ by rw [p.1, p.2]
  metric := by cases side <;> exact .of_forall rfl
  fine hz := h.fine ready hz tame
  black hz el := by
    refine Nearby.of_ev fun y ny => ev_all fun i => ev_all fun j => ?_
    filter_upwards [dark, h.oks, (h.refit i j).eligible el ny,
      h.reach (h.pod.geom.region_sky hz) (h.heart hz) ny i j] with _ d ok a b
    exact (DawnAPI.signal (ok i j)).dark_shade (d i j) b a
  exterior := by
    rintro rfl z hz out
    exact h.exterior hz (show 0 < b.sheet.gap z.1 from not_le.mp out)
  fades := by
    rintro rfl _ hz _ neg q _ s
    exact h.fades tame hz neg q s

end Weave
end Moderate

/-!
## Rank argument

Generic rank trick. If the kernel at base lies in p, a chosen complement
to p is already detected. Complete the detecting rows to an invertible
system, in fact the identity matrix at base (`latch`).

At a nearby point with perturbed rows, the completed system still
injects kernel there into p (`steady_rank`: p the kernel at base).
Thus nullity can only fall; and if nullity is unchanged, applying
the inverse matrix transports kernel to kernel.

For a grid of deformations we'll have detecting rows whose mixed
coefficients cost only polynomially. Thus transporting by the inverse
also costs polynomially.
-/

/-- Complete persistent rows into a full-rank matrix problem. -/
lemma latch {X : Type} {n : ℕ} (b : X) (p : Submodule ℝ (V n))
    (R : Submodule ℝ (X → V n))
    (sep : ∀ v, (∀ r ∈ R, r b ⬝ᵥ v = 0) → v ∈ p) :
    ∃ P : Mat n n, (∀ v, P *ᵥ v ∈ p) ∧ ∃ d : X → Mat n n, d b = 1 ∧
      ∀ i, (fun x => (d x - P) i) ∈ R := by
  let cov := dotProductEquiv ℝ (Fin n)
  let W := R.map (cov.toLinearMap.comp (LinearMap.proj b))
  have le : W.dualCoannihilator ≤ p :=
    fun v m => sep v fun r hr => Submodule.mem_dualCoannihilator v |>.mp m _ ⟨r, hr, rfl⟩

  obtain ⟨q, c⟩ := p.exists_isCompl
  let P := LinearMap.toMatrix' (p.subtype.comp (p.projectionOnto q c))
  have proj (v) (m : v ∈ p) : P *ᵥ v = v := by
    rw [LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left c ⟨v, m⟩)
  refine ⟨P, fun v => ?_, ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact (p.projectionOnto q c v).property
  have row i : ∃ r ∈ R, r b = (1 - P) i := by
    have m : cov ((1 - P) i) ∈ W := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
      refine (Submodule.mem_dualAnnihilator _).mpr fun v m => ?_
      change ((1 - P) *ᵥ v) i = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, proj v (le m), sub_self]
      rfl
    obtain ⟨r, h, e⟩ := m
    exact ⟨r, h, cov.injective e⟩
  choose r hr eq using row
  refine ⟨fun x => Matrix.of (fun i => r i x) + P, eq_sub_iff_add_eq.mp ?_, fun i => ?_⟩
  · ext i j
    exact congrFun (eq i) j
  · simp only [add_sub_cancel_right]
    exact hr _

section
variable {n : ℕ} {X : Type} (K : X → Submodule ℝ (V n))

def steadyRows (b : X) (c : Hy X) : Submodule ℝ (X → V n) where
  carrier := {r | (Near (𝓝 (r b)) (r c)) ∧ Ev (∀ v ∈ K c, r c ⬝ᵥ v = 0)}
  zero_mem' := ⟨.const _, .of_forall fun _ _ => zero_dotProduct _⟩
  add_mem' r s := ⟨r.1.add s.1, (r.2.and s.2).mono fun p v m =>
    (add_dotProduct ..).trans (by rw [p.1 v m, p.2 v m, add_zero])⟩
  smul_mem' u s r := ⟨(Near.const u).smul r.1, r.2.mono fun p v m =>
    (smul_dotProduct u (s c) v).trans (by rw [p v m, smul_zero])⟩

lemma steady_rank {b : X} {c : Hy X} {P : Mat n n} {d : X → Mat n n}
    (p : ∀ v, P *ᵥ v ∈ K b) (base : d b = 1)
    (rows : ∀ i, (fun x => (d x - P) i) ∈ steadyRows K b c) :
    Ev (Module.finrank ℝ (K c) ≤ Module.finrank ℝ (K b) ∧
      (Module.finrank ℝ (K b) ≤ Module.finrank ℝ (K c) →
        ∀ v ∈ K b, (d c)⁻¹ *ᵥ v ∈ K c)) := by
  have n : Near (𝓝 (d b - P)) (d c - P) :=
    near_pi.mpr fun i => (rows i).1
  have m := n.add (.const P)
  simp only [sub_add_cancel] at m
  filter_upwards [apart (m.map continuous_id'.matrix_det.continuousAt) (.const 0) (by simp [base]),
    ev_all fun i => (rows i).2] with _ ne h

  have into v (hv : v ∈ K c) : d c *ᵥ v ∈ K b := by
    have z : (d c - P) *ᵥ v = 0 := funext fun i => h i v hv
    rw [Matrix.sub_mulVec, sub_eq_zero] at z
    exact z.symm ▸ p v
  have undo v : (d c)⁻¹ *ᵥ d c *ᵥ v = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ne),
      Matrix.one_mulVec]
  let f := (d c).mulVecLin.restrict into
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (Function.LeftInverse.injective undo (congrArg Subtype.val e))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨le, fun ge v m => ?_⟩
  obtain ⟨w, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le.antisymm ge)).mp inj ⟨v, m⟩
  rw [← show d c *ᵥ w.val = v from congrArg Subtype.val e, undo]
  exact w.property
end

/-! ## Receive upper semicontinuity -/

lemma near_hessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Sky → E)} {g z} (h : TC four f g z) (i j) :
    Near (𝓝 (vh i j g z)) (vh i j f z) := by
  have a : TC 1 (vertical j f) (vertical j g) z :=
    (h.fderiv_right (by decide)).clm_apply contDiffAt_const.tendsCAt
  have d : TC 0 (vh i j f) (vh i j g) z :=
    (a.fderiv_right (by decide)).clm_apply contDiffAt_const.tendsCAt
  exact d.near (.const _)

section
variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
  [Cal.SiteCore] [Tracks] [Stage] [Cusp.Engine]

omit [Cal.SiteCore] [Stage] [Cusp.Engine] in
lemma listen_rank :
    b.Listen ↔ Module.finrank ℝ (b.darkSpace .receive) = 0 := by
  rw [Submodule.finrank_eq_zero, ← le_bot_iff, darkSpace, Submodule.span_le]
  exact ⟨fun h v => h v, fun h _ d => h d⟩

namespace Refit

variable {c : Hy (Scope e n)} (h : Refit b c)
include h

lemma root {z} (hz : z ∈ b.recv) : TC four (skyRoot c.g) (skyRoot b.g) z := by
  have m := (h.pod.geom.heart_warm (h.pod.geom.inside_heart hz.1)).2.1
  have g : TC four c.g b.g z.1 :=
    (h.nudge.west _ m).of_le (by norm_cast; unfold four; omega)
  have p := contDiffAt_fst.tendsCAt.andThen (x := z) g
  exact (p.prodMk contDiffAt_snd.tendsCAt).andThen (cd_ham
    (h.pod.hut.regular m).sliced (sky_ne (side := .receive) hz)).neg.tendsCAt

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]
    [LawAPI] [Frame.InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI] [Frame.ZoomAPI]

lemma sweep {z} (hz : z ∈ b.recv) (a) :
    Near (𝓝 (b.sweepRow .receive a z)) (c.sweepRow .receive a z) := by
  have w : TC four (c.panel .receive) (b.panel .receive) z :=
    TendsCAt.pi fun _ => h.yRecv_tc _ hz
  have v := near_hessian (h.root hz)
  exact ((v ..).smul (near_hessian w ..)).sub ((v ..).smul (near_hessian w ..))

variable [DawnAPI] [Calculus]

lemma upper : Ev (Module.finrank ℝ (c.darkSpace .receive) ≤
    Module.finrank ℝ (b.darkSpace .receive)) := by
  have sig := DawnAPI.signal h.ok
  let K (d : Scope e n) := d.darkSpace .receive
  have sep v (hv : ∀ r ∈ steadyRows K b c, r b ⬝ᵥ v = 0) : v ∈ K b := by
    refine sig.dark_space.mp (sig.dark_rows.mpr fun z hz a =>
      hv (fun d => d.sweepRow .receive a z) ⟨h.sweep (sig.geom.O_recv hz) a, ?_⟩)
    filter_upwards [h.ok', h.O hz (.const _)] with _ ok m
    have p := DawnAPI.signal ok
    exact fun w mw => p.dark_rows.mp (p.dark_space.mpr mw) z m a
  obtain ⟨_, into, _, mat, rows⟩ := latch _ _ _ sep
  exact (steady_rank K into mat rows).mono And.left

lemma best (p : b.Best .receive) : Ev (c.Best .receive) := by
  filter_upwards [h.ok', h.upper] with _ ok rank
  exact ⟨ok, by simp, fun d q g => rank.trans (p.min d q g)⟩

lemma listen (l : b.Listen) : Ev c.Listen :=
  h.upper.mono fun le => listen_rank.mpr (Nat.eq_zero_of_le_zero
    (le.trans (listen_rank.mp l).le))

end Refit

end

/-! ## Continuing along a grid -/

lemma reg_pi {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    {f : HC (I → E)} (p : ∀ i, Generic.Regular axes (f i)) :
    Generic.Regular axes f := by
  classical
  have s (t : Finset I) : Generic.Regular axes (∑ i ∈ t, Pi.single i (f i)) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const _
    | insert i t m h =>
      simp only [Finset.sum_insert m]
      exact ((p i).map (ContinuousLinearMap.single ℝ (fun _ => E) i)).add h
  simpa only [Finset.univ_sum_single] using s Finset.univ

lemma Filament.near {n : ℕ} {v : V n} {w} (h : Filament v w) (k l) :
    Near (𝓝 v) (w k l) := by
  have n i j d (m : d ⊆ axes) : Near (𝓝 v) (Ultra.vertex d (Grid.cube i j w)) := by
    rw [near_nhds_iff]
    simp only [dist_eq_norm]
    exact Budget.StrictBound.strict
      (((h.reg i j).close_vertex m).trans (.of_ev h.base))
  rcases k with _|i <;> rcases l with _|j
  · exact (n true true ∅ (by decide) :)
  · exact (n true j {1} (by decide) :)
  · exact (n i true {0} (by decide) :)
  · exact (n i j axes (by decide) :)

section
variable {X : Type} {n : ℕ} (K : X → Submodule ℝ (V n))

def driven (σ : Hy (Grid X)) : Submodule ℝ (X → V n) where
  carrier := {r | (∀ i j, Generic.Regular axes (r (Grid.cube i j σ))) ∧
    ∀ i j, Ev (∀ v ∈ K (σ i j), r (σ i j) ⬝ᵥ v = 0)}
  zero_mem' := ⟨fun _ _ => .const _, fun _ _ => .of_forall fun _ _ => zero_dotProduct _⟩
  add_mem' r s := ⟨fun i j => (r.1 i j).add (s.1 i j), fun i j =>
    ((r.2 i j).and (s.2 i j)).mono fun p v m =>
      (add_dotProduct ..).trans (by rw [p.1 v m, p.2 v m, add_zero])⟩
  smul_mem' u r h := ⟨fun i j => .smul (.const _) (h.1 i j), fun i j =>
    (h.2 i j).mono fun p v m =>
      (smul_dotProduct u (r (σ i j)) v).trans (by rw [p v m, smul_zero])⟩

lemma continue_rows {b : X} {σ : Hy (Grid X)} (h : Ev (Grid.base σ = b))
    (sep : ∀ v, (∀ r ∈ driven K σ, r b ⬝ᵥ v = 0) → v ∈ K b)
    (ge : ∀ i j, Ev (Module.finrank ℝ (K b) ≤ Module.finrank ℝ (K (σ i j))))
    {v} (m : v ∈ K b) :
    ∃ w : Hy (Grid (V n)), Filament v w ∧ Ev (∀ i j, w i j ∈ K (σ i j)) := by
  obtain ⟨P, p, d, db, rows⟩ := latch _ _ _ sep
  refine ⟨fun i j => (d (σ i j))⁻¹ *ᵥ v, ⟨h.mono fun e => ?_, fun i j => ?_⟩,
    ev_all fun i => ev_all fun j => ?_⟩
  · change (d (Grid.base σ))⁻¹ *ᵥ v = v
    rw [e, db]
    simp
  · have r : Generic.Regular axes (d (Grid.cube i j σ) - P) :=
      reg_pi fun k => (rows k).1 i j
    have a := r.add (.const P)
    simp only [sub_add_cancel] at a
    exact (a.smooth (f := fun M => M⁻¹ *ᵥ v) (.of_ev (h.mono fun e => (congrArg d e).trans db))
      ((contDiffAt_id.matrix_inv (by simp)).matrix_mulVec contDiffAt_const) :)
  · have le : driven K σ ≤ steadyRows K b (σ i j) := by
      intro r hr
      have f : Filament (r b) (fun k l => r (σ k l)) :=
        ⟨h.mono fun e => congrArg r e, hr.1⟩
      exact ⟨f.near i j, hr.2 i j⟩
    exact ((steady_rank K p db (fun k => le (rows k))).and (ge i j)).mono fun u =>
      u.1.2 u.2 v m
end

/-! ## The persistent rows, by distribution testing -/

local notation "mult" => ContinuousLinearMap.mul ℝ ℝ

lemma mild_scan [Operations] {g : Hy (Grid Met)} {u : Hy (Grid (Sq (Sky → ℝ)))} {z}
    (h : Soft (fun i j => skyRoot (g i j)) z) (m : Mild u z) (a) :
    Mild (fun i j => scan a (g i j) (u i j)) z := by
  let d (i : Fin 3) := ContinuousLinearMap.apply ℝ ℝ ((0, Pi.single i 1) : Sky)
  have v i j := (h.fderiv.clm (d j)).fderiv.clm (d i)
  have w i j := (m.fderiv.clm (d j)).fderiv.clm (d i)
  rcases a with ⟨i, j, k, l⟩
  exact (((w k l).bilinear (v i j) mult).sub ((w i j).bilinear (v k l) mult) :)

lemma Filament.const {n : ℕ} (v : V n) : Filament v (fun _ _ => v) :=
  ⟨.of_forall rfl, fun _ _ => .const _⟩

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {z : Sky}

lemma Zones.O_region (p : b.Zones) (side : Side) : b.O ⊆ b.region side := by
  cases side
  · exact p.O_recv
  · exact fun _ m => ⟨p.O_send m, p.inside_heart (p.O_recv m).1⟩

variable [Tracks]

def photon (b : Scope e n) (side : Side) (a : Cam) (v : V n) (z : Sky) :=
  b.sweepRow side a z ⬝ᵥ v

def shutter (b : Scope e n) (side : Side) (a : Cam) (φ : Sky → ℝ →L[ℝ] ℝ) : V n :=
  fun i => pair (b.photon side a (Pi.single i 1)) φ

variable [Cal.SiteCore] [Cusp.Engine]

namespace Terminal

variable [Calculus] (p : b.Terminal)
include p

lemma tone_same (hz : z ∈ b.O) (side v) :
    b.testTone side v =ᵈ[z] tint side * (b.shade side v).y :=
  (Same.of_eq ((p.tone_value hz side v).mono fun _ e => e)).trans
    (((p.smooth_O hz side v).same.symm.clm_apply ((tint_sm side).clm mult)) :)

lemma photon_same (hz : z ∈ b.O) (side a v) :
    b.photon side a v =ᵈ[z] scan a b.g (b.testTone side v) :=
  .of_eq ((p.geom.O.isOpen.eventually_mem hz).mono fun _ m =>
    (tone_scan (p.panel_sm _ m) a v).symm)

lemma photon_weak (hz : z ∈ b.O) (side a v) : Weak (b.photon side a v) z :=
  ((p.sweep_sm hz side a).clm (((dotDual (I := Fin n)).toContinuousLinearMap).flip v)).weak

variable {φ : Sky → ℝ →L[ℝ] ℝ}

lemma shutter_dot (t : Test φ b.O) (side a v) :
    b.shutter side a φ ⬝ᵥ v = pair (b.photon side a v) φ := by
  let f : V n →ₗ[ℝ] onAir ℝ b.O := {
    toFun v := ⟨fun _ => b.photon side a v, fun _ m => p.photon_weak m side a v⟩
    map_add' u v := Subtype.ext (funext fun _ => funext fun z =>
      dotProduct_add (b.sweepRow side a z) u v)
    map_smul' c u := Subtype.ext (funext fun _ => funext fun z =>
      dotProduct_smul c (b.sweepRow side a z) u)
  }
  exact DFunLike.congr_fun ((dotProductEquiv ℝ (Fin n)).apply_symm_apply
    ((chargeTest t).comp f)) v

lemma shutter_zero (t : Test φ b.O) (side a v) (m : v ∈ b.darkSpace side) :
    b.shutter side a φ ⬝ᵥ v = 0 := by
  rw [p.shutter_dot t]
  exact pair_eq_zero (fun _ hz => .of_eq ((p.geom.O.isOpen.eventually_mem hz).mono
    fun z h => p.dark_rows.mp (p.dark_space.mpr m) z h a)) t

end Terminal

variable [Stage] [DawnAPI] {side : Side}

section

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [Ground.RegAPI] [MotionAPI]
    [TransportAPI] [LawAPI] [Frame.InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI] [Frame.ZoomAPI]
    [Calculus] [Operations]

namespace Weave

variable {σ : Hy (Grid (Scope e n))} (h : Weave b σ)
include h

lemma mild_photon (ready : Tuned side σ) (hz : z ∈ b.O) (a v) :
    Mild (fun i j => (σ i j).photon side a v) z := by
  have m := h.pod.geom.O_region side hz
  have o := h.origin (h.heart m) (sky_ne (h.pod.geom.O_sky side hz))
  have y := (h.fine ready m (.const v)).mild_y
  have w := y.bilinear (Rooted.const (tint_sm side).cnear).soft mult
  have tone : Mild (fun i j => (σ i j).testTone side v) z :=
    w.of_same fun i j => .of_ev fun _ ny =>
      ((h.refit i j).ok'.and ((h.refit i j).O hz ny)).mono fun p =>
        (DawnAPI.signal p.1).tone_same p.2 side v
  exact (mild_scan o.soft tone a).of_same fun i j => .of_ev fun _ ny =>
    ((h.refit i j).ok'.and ((h.refit i j).O hz ny)).mono fun p =>
      (DawnAPI.signal p.1).photon_same p.2 side a v

lemma sep (ready : Tuned side σ) (v)
    (hv : ∀ r ∈ driven (fun c => c.darkSpace side) σ, r b ⬝ᵥ v = 0) :
    v ∈ b.darkSpace side := by
  have p := DawnAPI.signal h.ok
  refine p.dark_space.mp (p.dark_rows.mpr fun z hz a => ?_)
  have near : Nearby z (fun t => ∀ i j, t ∈ (σ i j).O) :=
    .of_ev fun _ n => ev_all fun i => ev_all fun j => (h.refit i j).O hz n
  obtain ⟨s, m, e⟩ := near
  have row : b.photon side a v =ᵈ[z] 0 := by
    refine .of_pair_eq_zero (inter_mem m (p.geom.O.isOpen.mem_nhds hz))
      (p.photon_weak hz side a v) fun φ t => ?_
    rw [← p.shutter_dot (t.mono inter_subset_right)]
    refine hv (fun c => c.shutter side a φ) ⟨fun i j => reg_pi fun l => ?_, fun i j => ?_⟩
    · exact (regular_fee (fun _ g => h.mild_photon ready g.2 a (Pi.single l 1))
        ((h.oks.and e).mono fun q i j x g =>
          (DawnAPI.signal (q.1 i j)).photon_weak (q.2 x g.1 i j) _ _ _) t i j :)
    · exact (h.oks.and e).mono fun q => (DawnAPI.signal (q.1 i j)).shutter_zero
        (t.mono fun x g => q.2 x g.1 i j) side a
  exact row.eq

lemma persist (best : b.Best side) {v} (d : b.Dark side v) :
    ∃ γ : Hy (Grid Shade), Continued b side (b.shade side v) (siteGrid (shows σ)) γ := by
  have ready : Tuned side σ := by
    cases side with
    | receive => exact .of_forall fun _ _ => by simp
    | send =>
      exact ev_all fun i => ev_all fun j =>
        ((h.refit i j).listen (best.listen rfl)).mono fun p _ => p
  obtain ⟨w, f, g⟩ := continue_rows (fun c : Scope e n => c.darkSpace side) h.base
    (h.sep ready) (fun i j => (h.oks.and ready).mono fun p => best.min _ (p.1 i j) (p.2 i j))
    ((DawnAPI.signal h.ok).dark_space.mp d)
  exact ⟨_, h.continued ready f ((h.oks.and g).mono fun p i j =>
    (DawnAPI.signal (p.1 i j)).dark_space.mpr (p.2 i j))⟩

end Weave

/-! ## Persistence -/

public theorem daylight [Gear.Climate] [Wedge.StageAPI] [Wedge.RegularityAPI]
    [Wedge.StationTailAPI] [Geometry.Sheet.ZoomGentleAPI] [Geometry.Sheet.LabelAPI]
    [Geometry.Sheet.RayAPI] [Frame.ComoveAPI] [Wedge.MoldAPI]
    [Cal.SiteData] [StoryAPI] [LatchAPI] [PaletteAPI] [GeometryAPI] [HutAPI]
    [Cal.HeaderFace] [Cal.HeaderStrong] [Geometry.Sheet.GentleHighAPI]
    [Cal.BeamAPI] [Cal.HeaderWeak] [Cal.PortAPI] [Take.LoomRepeat] [RepriseAPI] [SupportAPI] :
    DayAPI where
  nudge h g := ((h.ok.helm.fit g).best h).mono fun p => ⟨_, rfl, p⟩
  shade {e n b side} h v d := by
    have p := DawnAPI.signal h.ok
    refine {
      ok := h.ok
      g := shade_g ..
      vacuum := fun {x} m => DawnAPI.vacuum h.ok h.listen (p.geom.area_reach m) v
      good := fun {z} m => DawnAPI.good h.ok h.listen (p.geom.region_sky m) v
      clear := fun {z} m => p.clear (p.geom.region_sky m) v
      dark := fun {z} m => p.dark_shade d (p.geom.region_sky m)
      exterior := ?_
      exterior_w := ?_
      continueGrid := ?_ }
    · rintro rfl z m out; exact p.y_zero m out v
    · rintro rfl x m
      exact (p.geom.warm_open.eventually_mem (p.geom.heart_warm m)).mono fun _ a out =>
        p.testing.h_exterior a out v
    · intro m σ pos _ g
      have e := h.ok.echoes pos
      have best := e.best (h.ok.echo_ok pos) h
      obtain ⟨γ, w⟩ := (best.ok.helm.lace (g := σ) g).persist best (v := v) (by rwa [e.dark])
      rw [e.shade] at w
      exact ⟨γ, (w.of_echo :)⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Scope.daylight

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

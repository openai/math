module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea.FifthFarCruise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea.FifthFarTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBootstrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DuctRegions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Duct ride (Far.3)

Along a leg, bootstrap in duct coordinates (using Transport):

* `Trip.Ride`: If close to going with the current (a fixed target wave),
  we stay close; the duct residual is almost conserved.
* `tracks`: Propagation of small harmonic residuals.
* `trap`: After launch we remain on track; bounded duration.
* `backward`: On a thick wire, preserve small residuals back through
  skimming kicks (“reel” argument).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea

set_option autoImplicit false

open StableAttractors.Extensions
open scoped EvRW Price VDom

open Purify FarGeo Far _root_.Filter Topology Kit
open scoped Accelerate

variable {b c : ℝ}

section Interval

open Set

variable {E : Type} [NormedAddCommGroup E] {u v : ℋ ℝ} {f : ℋ (ℝ → E)}

abbrev From (u v t : ℋ ℝ) := Ev (t ∈ uIcc u v)

lemma From.left (u v : ℋ ℝ) : From u v u := Ev.all left_mem_uIcc

lemma From.right (u v : ℋ ℝ) : From u v v := Ev.all right_mem_uIcc

lemma From.sub {t r : ℋ ℝ} (h : From u v t) (a : From u t r) : From u v r := by
  evt [h, a]
  exact uIcc_subset_uIcc left_mem_uIcc h a

/-- Keep a signal small if, whenever it has stayed within a looser power budget,
we can tighten its bound. Use continuity (so no Gronwall needed). -/
lemma bootstrap (cont : ∀ t : ℋ ℝ, From u v t → Ev (ContinuousAt f t))
    (start : K.Bd b (f u)) (lt : b < c)
    (improve : ∀ t : ℋ ℝ, From u v t →
      (∀ s : ℋ ℝ, From u t s → K.Bd c (f s)) → K.Bd b (f t)) :
    ∀ t : ℋ ℝ, From u v t → K.Bd b (f t) := by
  have init : Ev (‖f u‖ < K.val ^ c) := by vdom [start, lt]
  have step : Ev (∀ t ∈ uIcc u v, (∀ s ∈ uIcc u t, ‖f s‖ ≤ K.val ^ c) →
      ‖f t‖ < K.val ^ c) := by
    refine Ev.forall_imp.mpr fun t ht => Ev.imp_iff.mpr fun h => ?_
    have y := improve t ht fun s hs => by vdom [Ev.forall_imp.mp h s hs]
    vdom [y, lt]
  have co : Ev (∀ t ∈ uIcc u v, ContinuousAt f t) :=
    Ev.forall_imp.mpr cont
  have z : Ev (∀ t ∈ uIcc u v, ‖f t‖ < K.val ^ c) := by
    evt [co, init, step]
    exact bootstrap_uIcc (fun t ht => (co t ht).norm.continuousWithinAt) init.le step
  exact fun t ht => improve t ht fun s hs =>
    by vdom [Ev.forall_imp.mp z s (ht.sub hs)]

variable [Epoch] [Ladder] [Match]

lemma Trip.between (L : Trip) (hu : L.In u) (hv : L.In v)
    {t : ℋ ℝ} (ht : From u v t) : L.In t := by
  evt [hu, hv, ht]
  exact ordConnected_Icc.uIcc_subset hu hv ht

end Interval

variable [Epoch]

/-! ## Margins -/

/-- Tiny slack compared even with gate margin. -/
@[price_unfold]
abbrev dust := 0.000001 * a

lemma plus_dust (b : ℝ) : b < b + dust := by price only [a_pos]

/-- Label exponent for the thick aperture in the reel argument. -/
@[price_unfold]
abbrev aperture := -0.85 * a

lemma aperture_width : -a ≤ aperture := by price only [a_pos]
lemma aperture_neg : aperture < 0 := by price only [a_pos]

/-! ## Change in frame -/

variable {d : ℋ Duct} {x y : Vec} {t R : ℝ}

lemma back_variation (dist : K.Bd b (y - x))
    (h : ∀ r : Vec, K.Bd b (r - x) →
      Duct.Inside d r ∧ Duct.Sound d g (d.back r) t c) :
    K.Bd (b + t) (jac d.back y - jac d.back x) := by
  refine (dist.wander_lip (a := 0) (d := t) ?_).mono (by price only)
  intro r m
  obtain ⟨i, s⟩ := h r m
  have j := s.jac_back
  evrw [i.eq] at j
  simpa using j.drift

lemma world_delta (k : Scene d y)
    (j : K.Bd b (jac d.back y - jac d.back x))
    {v w : Vec} (bd : K.Bd R v) :
    K.Bd (R + b) (world d w y - world d v x) ↔ K.Bd (R + b) (w - v) := by
  have p := j.tp.mv bd
  simp only [Mat.tp_sub, Mat.sub_mv] at p
  change K.Bd _ (world d v y - world d v x) at p
  have cost := k.world_cost (w - v)
  evrw [show Ev (world d (w - v) y = world d w y - world d v y)
    from .all (Mat.mv_sub ..)] at cost
  constructor <;> intro m <;> vdom [m, cost, p]

/-- Preserve residuals to a given accuracy in world coordinates iff
in duct chart, provided its Jacobian is stable enough. -/
lemma chart_delta (h : Scene d x) (k : Scene d y)
    (j : K.Bd b (jac d.back y - jac d.back x))
    {v w : Vec} (bd : K.Bd R v) :
    K.Bd (R + b) (w - v) ↔ K.Bd (R + b) (chart d w y - chart d v x) := by
  have a : K.Bd R (chart d v x) := h.jac_emb.tp.mv₀ bd
  have e := world_delta (w := chart d w y) k j a
  evrw [h.world_chart v, k.world_chart w] at e
  exact e

/-! ## Footing

At admissible widths, equivalent to a distance bound (`gap` to the central ray), convenient for
continuity arguments. In our propagation region the duct's far end isn't
binding. So to get tighter footing it suffices to improve the label bound
and check that we aren't too early in (world) time.
-/

variable {P : ℋ Port} {I : ℋ ℤ}

/-- World time at the center at birth clock reading. -/
def birthTime (d : Duct) := d.cyl (X.cons d.birth 0)

/-- On a fiber the clock runs at unit (exponent zero) rate relative to
world time; so we can test `Before` in either time. -/
lemma clock_before (hd : Duct.Clear d g z z)
    {u v : ℋ ℝ} (hu : Duct.Here d (X.cons u 0)) (hv : Duct.Here d (X.cons v 0)) :
    Before b (d.cyl (X.cons u 0)) (d.cyl (X.cons v 0)) ↔ Before b u v := by
  let F : ℋ (ℝ → ℝ) := fun t => d.cyl (X.cons t 0)
  let G : ℋ (ℝ → ℝ) := fun t => d.speed (X.cons t 0)
  have on (t : ℋ ℝ) (ht : From v u t) := hd.sound
    (show Duct.Here d (X.cons t 0) by simpa using hv.time_between hu ht)
  have diff : Ev (∀ t ∈ Set.uIcc v u, HasDerivAt F (G t) t) :=
    Ev.forall_imp.mpr fun t ht =>
      ((on t ht).emb.diff le_top).mono fun h =>
        hasDerivAt_pi.mp h.along_time 0
  have test : Ev (∃ t ∈ Set.uIcc v u, F u - F v = G t * (u - v)) :=
    diff.mono mvt_uIcc
  obtain ⟨t, ht, e⟩ := Ev.exists_and.mp test
  have pos : Ev (0 < G t) := (on t ht).works.mono fun w => w.speed
  unfold Before
  change K.Bd b (max 0 (F u - F v)) ↔ _
  evrw [e, pos.mono fun h => show max 0 (G t * (u - v)) = G t * max 0 (u - v) by
    rw [mul_max_of_nonneg _ _ h.le, mul_zero]]
  have m : K.Mag 0 (G t) := (on t ht).speed
  constructor <;> intro h <;> vdom [h, m]

section Foot

open Placement

def gap [Cur] (d : Duct) (x : X 4) := Metric.infDist x (ray d)

variable [Incidence]

lemma footing (h : Foot b P I x) : K.Bd b (gap (duct P I) x) := h.ray.distance

lemma foot_of (hp : Ev (board.HasOut P)) (rad : K.Lo b (duct P I).radius)
    (bd : K.Bd b (gap (duct P I) x)) : Foot b P I x := by
  exact (around (ray_nonempty I hp) bd).foot hp rad

lemma foot_move (h : Foot b P I x) (rad : K.Lo b (duct P I).radius)
    (d : K.Bd b (y - x)) : Foot b P I y := by
  exact (h.ray.move d).foot h.valid rad

lemma birth_clock (h : Strip b P I x) :
    Before b (birthTime (duct P I)) (x 0) ↔ Before b (duct P I).birth ((duct P I).time x) := by
  let d : ℋ Duct := duct P I
  let r : Vec := X.cons (d.time x) 0
  have hr : Duct.Here d r :=
    ⟨h.inside.here.time, by simp only [r, X.tail_cons]; vdom []⟩
  have k : K.Bd b (d.back x - r) := split_back.mpr ⟨by vdom [], h.labels⟩
  have hd : Duct.Clear d g z z := clear I h.valid
  have close : K.Bd b (x - d.emb r) := by
    vdom! [k, hd.lip hr h.inside.here, h.inside.eq]
  rw [← clock_before hd (times_here h.valid (birth_times I h.valid)) hr]
  exact ⟨fun h => h.trans (.close (close.coord 0)),
    fun h => h.trans (.close (close.sub_flip.coord 0))⟩

lemma foot_time (h : Foot b P I x) : Before b (birthTime (duct P I)) (x 0) :=
  (birth_clock h.toStrip).mpr h.birth

end Foot

lemma sharpen [Ladder] [Match] (s : State) (h : Foot c P I s.x) (neg : c < 0)
    (label : K.Bd b ((duct P I).labels s.x))
    (after : Before b (birthTime (duct P I)) (s.x 0)) :
    Foot b P I s.x := by
  have work : Ev (s.x ∈ work 49) := enlarge (by norm_num) s.region
  have f : Strip b P I s.x := ⟨h.valid, h.inside, label⟩
  refine ⟨f, (birth_clock f).mp after, Before.le ?_⟩
  evt [(h.early neg work).1, cut_pos] with e p
  exact le_trans e.le (le_add_of_nonneg_right p.le)

/-! ## Virtual harmonic recognition -/

lemma course_unique [Routing] {Q : ℋ Port} {J : ℋ ℤ} (f : Strip b P I x) (g : Strip b Q J y)
    (lo : -a ≤ b) (neg : b < 0) (d : K.Bd b (x - y))
    (ang : ¬ K.Lo 0 (course P I x - course Q J y)) :
    Ev (P = Q) ∧ Ev (I = J) := by
  rcases evsplit ((P, I) = (Q, J)) with e | ne
  · apply Ev.and_iff.mp; evt [e]; simpa using e
  exact (ang (Routing.contact f.valid f.inside g.valid g.inside ne lo neg
    f.labels g.labels d).1).elim

variable [Ladder] [Match]
variable {s : State} {w : ℋ ℝ} {j : ℝ}

lemma harmonic_unique {n m : ℋ ℤ}
    (f : Strip b P I s.x)
    (a : ¬ K.Lo 1 (s.off (duct P I) (freq n)))
    (d : ¬ K.Lo 1 (s.off (duct P I) (freq m))) :
    Ev (n = m) := by
  refine (evsplit _).resolve_right fun ne => ?_
  have e := tone_lo (n := n - m) (ne.mono sub_ne_zero.mpr)
  have h : ¬ K.Lo 1 ((freq n - freq m) • (duct P I).cov s.x) := by
    simp only [sub_smul]; unfold State.off at a d; vdom [a, d]
  unfold freq at h
  simp only [← sub_mul] at h
  simp only [Int.cast_sub] at e
  vdom [e, f.cov, h]

/-- In fine mode, if the residual to a harmonic is tiny, we are
in its frame locally — even for a virtual harmonic (no hypothesis
on n; may be outside the usual beam footprint or even time range).
Indeed, by angular separation, if the distinguished charge is on
a wave, that's this track. Then use discreteness. -/
lemma virtual {n : ℋ ℤ} (f : Strip b P I s.x) (w : -a ≤ b) (neg : b < 0)
    (fine : mode = .fine)
    (e : ¬ K.Lo 1 (s.off (duct P I) (freq n))) :
    Ev (carrier.grad s.q =ᶠ[𝓝 s.x] fun y => freq n • (duct P I).cov y) := by
  have u : ¬ K.Lo 1 (s.r s.q) := by evrw [s.own]; vdom [s.fine fine]
  obtain ⟨m, germ⟩ : ∃ m : ℋ ℤ,
      Ev (carrier.grad s.q =ᶠ[𝓝 s.x] fun y => freq m • (duct P I).cov y) := by
    rcases s.openQ.nearest u with h | ⟨Q, J, m, k⟩
    · refine ⟨0, ?_⟩
      evt [h]; simp only [h, freq, grad_lf, Int.cast_zero, zero_mul, zero_smul]; rfl
    have same := course_unique f (k.foot.toStrip.mono w) w neg (by vdom [])
      ((course_along f).oriented (c := freq n) k.along
        (by unfold State.off at e; unfold State.r at u; vdom [e, u]) (by vdom []))
    use m
    evrw [same.1, same.2]
    exact wave_germ k.foot k.tone.tight k.eq
  unfold State.r at u
  evrw [germ.mono Filter.EventuallyEq.eq_of_nhds] at u
  evt [harmonic_unique f e u, germ] with eq germ
  rwa [eq]

lemma valid_off (m : ℋ ℤ) (f : Strip b P I s.x) (w : -a ≤ b) (neg : b < 0) :
    s.Valid (s.off (duct P I) (freq m)) := by
  intro fine e
  evt [virtual f w neg fine e] with g
  simp only [State.off, State.F, g.eq_of_nhds, add_sub_cancel_right]

/-! ## Riding with the current -/

/-- Target signed frequency w (level j). Seek to preserve the duct residual at
scale R. Need a margin beating transverse derivative cost c, a floor on R,
and w near a harmonic (to catch the frame). -/
structure Aim (w : ℋ ℝ) (j R c : ℝ) : Prop where
  size : K.Mag j w
  level : j ≤ 1
  floor : mode.target - 0.003 ≤ R
  cost : 0 ≤ c
  slow : c ≤ 0.001
  gain : R + c + 4 * dust ≤ j
  align : ∃ n : ℋ ℤ, (¬ K.Lo 1 (w - freq n)) ∧ K.Bd (R + 0.002) (w - freq n)

lemma Aim.gap (h : Aim w j R c) : R + dust < j := by price only [h.gain, h.cost]

lemma Follows.bias (h : Follows P I w R b s) : K.Bd R (s.bias (duct P I) w) :=
  (scenes h.foot.toStrip).bias_bd.mpr h.off

lemma Follows.level (h : Follows P I w R b s) (size : K.Mag j w) (lt : R < j) :
    s.level = j := by
  have off := h.off
  unfold State.off at off
  vdom [s.mag, off, size, h.foot.toStrip.cov, lt]

namespace Trip

variable {L : Trip} {v u : ℋ ℝ}

/-- The inputs held fixed as we bootstrap across larger subintervals. -/
structure Ride (L : Trip) (u : ℋ ℝ) (P : ℋ Port) (I : ℋ ℤ) (w : ℋ ℝ)
    (j R b c : ℝ) : Prop extends Aim w j R c where
  width : -a ≤ b
  neg : b + dust < 0
  start : L.In u
  init : Follows P I w R b (L.here start)
  sound {r : ℋ ℝ} : L.In r → Foot (b + dust) P I (L.x r) →
    ∃ t, Duct.Sound (duct P I) g ((duct P I).back (L.x r)) t c

namespace Ride

variable (h : Ride L u P I w j R b c)
include h

/-- Alignment lets us identify the distinguished frame, even in bootstrap range.
Consequently we may use the sharper of the path controls (`Trip.drift`). -/
lemma frame (hv : L.In v) (f : Follows P I w (R + dust) (b + dust) (L.here hv)) :
    ∃ shift : ℋ ℝ, Ev (carrier.grad L.q =ᶠ[𝓝 (L.x v)] fun y => shift • (duct P I).cov y)
      ∧ K.Bd (R + mode.d - 0.004) (w - shift) := by
  rcases mode_cases with e | e
  · refine ⟨0, ?_, ?_⟩
    · have g : Ev (L.q = .lf) := (L.here hv).lf e
      evt [g]; simp only [g, grad_lf, zero_smul]; rfl
    · have a := h.floor
      simp only [e, Test.target] at a
      simp only [e, Test.d]
      vdom [a, h.level, h.size]
  obtain ⟨n, lo, r⟩ := h.align
  have c : ¬ K.Lo 1 ((w - freq n) • (duct P I).cov (L.here hv).x) := by
    vdom [lo, f.foot.toStrip.cov]
  simp only [sub_smul] at c
  refine ⟨freq n, virtual (s := L.here hv) (n := n) f.foot.toStrip
    (h.width.trans (plus_dust b).le) h.neg e ?_,
    by vdom [r, d_lb]⟩
  have u := f.off
  unfold State.off at u ⊢
  vdom [u, c, h.gap, h.level]

lemma zero (hv : L.In v) (a : Follows P I w (R + dust) (b + dust) (L.here hv)) :
    K.Bd (R - dust) (L.bias (duct P I) w v 0) :=
  ((scenes a.foot.toStrip).clock h.size a.bias).mono
    (by price only [h.gain, h.cost])

lemma drift (hv : L.In v) (a : Follows P I w (R + dust) (b + dust) (L.here hv))
    {i : Fin 4} (hi : i ≠ 0) :
    ∃ d : ℋ ℝ, Ev (HasDerivAt (fun t => L.bias (duct P I) w t i) d v) ∧
      K.Bd (R - dust) d := by
  obtain ⟨shift, g, r⟩ := h.frame hv a
  have scene := scenes a.foot.toStrip
  obtain ⟨_, sound⟩ := h.sound hv a.foot
  have e := L.drift hv scene g sound h.cost (w := w)
    (R := R + dust) a.bias (by price only [d_lb]) r hi
  rw [a.level h.size h.gap] at e
  refine ⟨_, (L.bias_diff hv scene w).mono (fun k => hasDerivAt_pi.mp k.hasDerivAt i), e.mono ?_⟩
  price only [h.slow, h.gain]

/-- If footing is given (as later at gates), just bootstrap the
residual. Even at slightly inflated size one has a power improvement
for its change: algebraic for the clock component, by derivative for
the rest. -/
lemma inner (hv : L.In v) (along : ∀ r : ℋ ℝ, From u v r → Foot (b + dust) P I (L.x r)) :
    Follows P I w R (b + dust) (L.here hv) ∧
      K.Bd (R - dust) (L.bias (duct P I) w v - L.bias (duct P I) w u) := by
  have init : K.Bd R (L.bias (duct P I) w u) := h.init.bias
  suffices delta : K.Bd (R - dust) (L.bias (duct P I) w v - L.bias (duct P I) w u) by
    have bd : K.Bd R (L.bias (duct P I) w v) := by vdom [init, delta]
    have a := along v (.right ..)
    exact ⟨⟨a, (scenes a.toStrip).bias_bd.mp bd⟩, delta⟩

  have lt : R - dust < R + dust := by price only
  refine bootstrap (f := fun r => L.bias (duct P I) w r - L.bias (duct P I) w u)
    ?_ (by vdom []) lt ?_ v (From.right u v)
  · intro r m
    evt [L.bias_diff (L.between h.start hv m) (scenes (along _ m).toStrip) w] with k
    exact k.continuousAt.sub continuousAt_const
  intro y n ok
  have f (r : ℋ ℝ) (m : From u y r) :
      Follows P I w (R + dust) (b + dust) (L.here (L.between h.start hv (n.sub m))) :=
    let a := along _ (n.sub m)
    have bd : K.Bd (R + dust) (L.bias (duct P I) w r) := by vdom [init, ok _ m]
    ⟨a, (scenes a.toStrip).bias_bd.mp bd⟩
  apply Scale.Bd.pi
  intro i
  by_cases hi : i = 0
  · subst i
    exact (h.zero _ (f _ (.right ..))).sub (h.zero _ (f _ (.left ..)))
  have span := (L.span h.start (L.between h.start hv n)).bd
  have e := span.mvt_gap (fun _ m => h.drift _ (f _ m) hi)
  rw [zero_add] at e
  exact e

/-- Thus label speed controlled at the exact (not inflated) rate,
allowing us to tighten footing. -/
lemma improve (hv : L.In v) (along : ∀ r : ℋ ℝ, From u v r → Foot (b + dust) P I (L.x r))
    (cost : R - j ≤ b)
    (after : Before b (birthTime (duct P I)) (L.x v 0)) :
    Foot b P I (L.x v) := by
  refine sharpen (L.here hv) (along _ (.right ..)) h.neg ?_ after
  have init : K.Bd b ((duct P I).labels (L.x u)) := h.init.foot.labels
  suffices K.Bd (0 + b) ((duct P I).labels (L.x v) - (duct P I).labels (L.x u)) by
    change K.Bd b ((duct P I).labels (L.x v)); vdom [init, this]

  refine (L.span h.start hv).bd.mvt_gap (f := (duct P I).labels ∘ L.x) ?_
  intro r m
  have hr := L.between h.start hv m
  have f := (h.inner hr (fun _ n => along _ (From.sub m n))).1
  refine L.labels_bd hr (scenes f.foot.toStrip) f.off ?_
  rw [f.level h.size ((plus_dust R).trans h.gap)]
  exact max_le cost (by price only [h.width, d_lb])

/-- With enough width to accommodate label drift, bootstrap
footing and thus obtain residual transport. Can be used either
forwards or backwards, provided we aren't too early in time. -/
lemma run (hv : L.In v) (cost : R - j ≤ b)
    (rad : K.Lo (b + dust) (duct P I).radius)
    (after : Before b (birthTime (duct P I)) L.first.time) :
    Follows P I w R b (L.here hv) ∧
      K.Bd (R - dust) (L.bias (duct P I) w v - L.bias (duct P I) w u) := by
  have bd : ∀ r : ℋ ℝ, From u v r → K.Bd b (gap (duct P I) (L.x r)) := by
    refine bootstrap (f := gap (duct P I) ∘ L.x) ?_ (footing h.init.foot) (plus_dust b) ?_
    · intro r m
      evt [L.dx (L.between h.start hv m)] with x
      exact (Metric.continuous_infDist_pt _).continuousAt.comp x.continuousAt
    intro r m a
    have hr := L.between h.start hv m
    refine footing (h.improve hr (fun _ n => foot_of h.init.foot.valid rad (a _ n))
      cost (after.trans (.le ?_)))
    change Ev ((L.here L.left).time ≤ (L.here hr).time)
    evrw [L.time hr, L.time L.left]
    exact L.before hr
  have along (r : ℋ ℝ) (m : From u v r) :=
    foot_of h.init.foot.valid (rad.mono (plus_dust b).le) (bd _ m)
  obtain ⟨a, delta⟩ := h.inner hv (fun _ m => (along _ m).mono (plus_dust b).le)
  exact ⟨⟨along v (.right ..), a.off⟩, delta⟩

end Ride
end Trip

/-! ## Ordinary width, forward -/

lemma narrow_trip (L : Trip) (a0 : Aim w j R z)
    (h : Follows P I w R (-a) L.first) :
    Follows P I w R (-a) L.last ∧
      K.Bd (R - dust) (L.last.bias (duct P I) w - L.first.bias (duct P I) w) := by
  have r : L.Ride L.a P I w j R (-a) z :=
    ⟨a0, le_rfl, by price only, L.left, h, fun _ f => ⟨_, f.toStrip.sound⟩⟩
  have cost : R - j ≤ -a := by price only [a0.gain]
  exact r.run L.right cost ((rad I h.foot.valid).mono (by price only))
    (foot_time h.foot)

lemma harmonic_aim {n : ℋ ℤ} (h : K.Mag 1 (freq n))
    (floor : mode.target - 0.001 ≤ R)
    (cost : 0 ≤ c) (slow : c ≤ 0.001)
    (gain : R + c + 4 * dust ≤ 1) :
    Aim (freq n) 1 R c :=
  ⟨h, le_rfl, by price only [floor], cost, slow, gain, n, by vdom [], by vdom []⟩

/-- Propagation of small harmonic residuals. -/
theorem tracks : Tracks := by
  intro L q P I n R f floor top bd
  have sm : Small n := f.tone.tight
  have a0 : Aim (freq n) 1 R z :=
    harmonic_aim (freq_mag f.tone) floor
      (by price) (by price) (by price only [top])
  evrw [wave_off f.foot sm f.eq] at bd
  obtain ⟨h, b⟩ := narrow_trip L a0 ⟨f.foot, bd⟩
  evrw [wave_off f.foot sm f.eq, wave_off h.foot sm f.eq]
  have o : Open q L.last.x := by unfold Open; evrw [f.eq]; exact h.foot.harmonic sm
  refine ⟨o, h.off, ?_⟩
  rw [← (scenes f.foot.toStrip).bias_lo, ← (scenes h.foot.toStrip).bias_lo]
  intro lo
  vdom [b, lo]

/-! ## Two auxiliaries: track duration, and frame stability under kicks -/

/-- Bounded duration on returning to the same track, by duct duration. -/
lemma track_time (r : State) (f : Foot (-a) P I s.x) (d : Foot (-a) P I r.x)
    (sp : Span s.time r.time) : r.T - s.T ≤ 2.05 * Ep.b + 2 := by
  have c := clear I f.valid
  have gap : Ev (r.x 0 - s.x 0 ≤ (duct P I).stop - (duct P I).birth + 1) := by
    vdom [c.clock f.inside, c.clock d.inside, f.birth, d.stop, Cell.cut_mag]
  apply sp.le
  evt [gap, DuctRegions.duration I f.valid, K.large_log 1] with k h l
  refine k.trans ?_
  price only [h, l]

variable {r : State}

lemma Rock.shift (k : Rock s r) (f : Strip b P I s.x) :
    K.Bd (-mode.d + 0.001) (jac (duct P I).back r.x - jac (duct P I).back s.x) := by
  refine (back_variation (d := duct P I) (t := z) (c := z) k.pt ?_).mono (by price)
  intro x m
  have g := (scenes f).clear
  have h := g.inside_add (y' := x) f.inside (by vdom [m, d_lb, rad I f.valid])
  exact ⟨h, g.sound h.here⟩

lemma Rock.cov (k : Rock s r) (f : Strip b P I s.x) :
    K.Bd (-mode.d + 0.001) ((duct P I).cov r.x - (duct P I).cov s.x) :=
  (k.shift f).coord 3

/-! ## Staying in tow -/

namespace Tow

variable {z : ℋ ℝ} {ℓ : ℝ} (h : Tow z ℓ)

lemma foot (f : Funnel P I z ℓ s) : Foot (-a) P I s.x := by
  obtain ⟨_, _, f⟩ := f
  exact f.foot

include h

lemma trip (L : Trip) (f : Funnel P I z ℓ L.first) : Funnel P I z ℓ L.last := by
  obtain ⟨n, m, f⟩ := f
  obtain ⟨j, lo, hi, w⟩ : ∃ j, ℓ ≤ j ∧ j ≤ 1 ∧ K.Mag j (freq n + z) := by
    rcases evsplit (n = 0) with e | ne
    · have a : Ev (freq n = 0) := by evt [e]; simp [e, freq]
      exact ⟨ℓ, le_rfl, h.lt.le, by vdom [a, h.size]⟩
    exact ⟨1, h.lt.le, le_rfl, by vdom [freq_mag (n := n) ⟨ne, m⟩, h.lt, h.size]⟩
  have a0 : Aim (freq n + z) j (ℓ - 0.002) Ep.z :=
    ⟨w, hi, by price only [h.low], by price, by price,
      by price only [lo],
      n, by vdom [h.size, h.lt], by vdom [h.size]⟩
  exact ⟨n, m, (narrow_trip L a0 f).1⟩

/-- Any opening achieving the desired residual must be on this track
(by the three-wave test with the offset frequency z). -/
lemma attach {q : Q} (o : Open q s.x) (f : Foot (-a) P I s.x)
    (e : K.Bd (ℓ - 0.002) (s.r q - z • (duct P I).cov s.x)) :
    Funnel P I z ℓ s := by
  have v := course_along f.toStrip
  have b : K.Bd ℓ (s.r q) := by vdom [e, h.size, v.mag]
  rcases o.nearest (by vdom [b, h.lt]) with eq | ⟨Q, J, n, g⟩
  · refine ⟨0, small_zero, f, ?_⟩
    evrw [eq, s.zero] at e
    simpa [State.off, freq] using e
  have w : Along s.x (z • (duct P I).cov s.x) (course P I s.x) ℓ :=
    v.smul (by simpa using h.size) (.all rfl)
  have angle := (g.along.three w s.along.null (k := -0.001) h.lt.le
    (by norm_num) (by vdom []) (e.mono (by price only))).1
  have eq := course_unique g.foot.toStrip f.toStrip le_rfl (by price)
    (by vdom []) (by vdom [angle])
  refine ⟨n, g.tone.tight, f, ?_⟩
  unfold State.r at e
  evrw [g.grad, eq.1, eq.2] at e
  simpa only [State.off, add_smul, sub_sub] using e

/-- Transferring the open harmonic across a kick, the residual is still
close to z times the current phase gradient; use `attach`. -/
lemma kick (k : Rock s r) (f : Funnel P I z ℓ s) : Funnel P I z ℓ r := by
  obtain ⟨n, m, l⟩ := f
  have o : Open (.harmonic P n) s.x := l.foot.harmonic m
  have e : K.Bd (ℓ - 0.002) (s.r (.harmonic P n) - z • (duct P I).cov s.x) := by
    evrw [wave_off (s := s) (q := .harmonic P n) l.foot m (.all rfl)]
    simp only [State.off, sub_sub, ← add_smul]
    exact l.off
  obtain ⟨q, p, b⟩ := k.transfer o (by vdom [e, h.size, l.foot.toStrip.cov]) h.low
  have g := foot_move l.foot ((rad I l.foot.valid).mono (by price)) (k.move.mono (by price))
  apply h.attach p g
  have c := h.size.1.smul (k.cov l.foot.toStrip)
  simp only [smul_sub] at c
  vdom [e, c, b, d_lb]

lemma path (p : Path s r) (f : Funnel P I z ℓ s) : Funnel P I z ℓ r := by
  induction p with
  | idle => exact f
  | tail _ k _ ih =>
    cases k with
    | trip L => exact h.trip L ih
    | move k => exact h.kick k ih

end Tow

/-- Any continuation after launch is trapped. -/
theorem trap : Stops Launched := by
  refine ⟨2.05 * Ep.b + 2, ?_⟩
  rintro s r ⟨⟨_, _, _, _, h, f⟩, p⟩
  exact track_time r (Tow.foot f) (Tow.foot (h.path p f)) p.later.span

/-! ## Backward transport through thick wires -/

/-- Conditions for reeling in a small signal along a thick wire.
Across kicks we will allow changing (virtual) harmonic number
while preserving the duct residual. -/
structure Reel (P : ℋ Port) (R : ℝ) : Prop where
  wire : Ev (board.IsWire P ∧ board.thick P)
  floor : mode.target - 0.001 ≤ R
  small : R ≤ 1 - 0.85 * a

/-- The signal: harmonic residual in duct frame. -/
def note (s : State) [Cur] (P : Port) (I n : ℤ) := s.bias (duct P I) (freq n)

/-- Invariant capturing proximity to a harmonic in the thick aperture. -/
abbrev Echo (s : State) (P : ℋ Port) (I : ℋ ℤ) (R : ℝ) (n : ℋ ℤ) :=
  Follows P I (freq n) R aperture s

variable {n m : ℋ ℤ}

namespace Reel

variable (h : Reel P R)
include h

lemma valid : Ev (board.HasOut P) := h.wire.mono fun g => g.1.1
lemma lt : R < 1 := by price only [h.small]

lemma size (f : Echo s P I R n) (l : s.level = 1) : K.Mag 1 (freq n) := by
  have e := f.off
  unfold State.off at e
  vdom [f.foot.toStrip.cov, s.mag, e, h.lt, l]

lemma radius : K.Lo (aperture + dust) (duct P I).radius := by
  have a : Ev ((duct P I).radius = H.val ^ (-0.805 : ℝ)) := by
    evt [(GoodDucts.good I h.valid).radius, h.wire] with x y
    rw [x, ductRadius, ite_eq_left y.1, ite_eq_left y.2]
  evrw [a]
  vdom []

lemma trip (L : Trip)
    (f : Echo L.last P I R n) (l : L.last.level = 1)
    (after : Before aperture (birthTime (duct P I)) L.first.time) :
    Echo L.first P I R n ∧
      K.Bd (R - dust) (note L.first P I n - note L.last P I n) := by
  have aim : Aim (freq n) 1 R (0.81 * a) :=
    harmonic_aim (h.size f l) h.floor
      (by price) (by price) (by price only [h.small])
  have ride : L.Ride L.b P I (freq n) 1 R aperture (0.81 * a) :=
    ⟨aim, aperture_width, by price only, L.right, f, fun _ g =>
      ⟨_, ((GoodDucts.good I h.valid).thick h.wire).sound g.inside.here⟩⟩
  exact ride.run L.left (by price only [h.small]) h.radius after

/-- The harmonic witnessing skimming, if not low, must belong to our track.
Thus we get a rough match to a harmonic. -/
lemma shift (k : Skim s r) (lr : r.level = 1) (f : Echo r P I R n) :
    ∃ j : ℋ ℤ, Rough r.F (s.off (duct P I) (freq j)) := by
  rcases k.witness with u | ⟨q, Q, J, m, u, w⟩
  · use 0
    simpa [State.off, State.r, freq, grad_lf] using u.rough
  have ang := (u.angle k.symm lr.le w.along).1
  have angle : ¬ K.Lo 0 (course P I r.x - r.dir) :=
    (course_along f.foot.toStrip).oriented (c := freq n) r.along (by
      change ¬ K.Lo _ (r.off (duct P I) (freq n)); vdom [f.off, lr, h.lt]) (by vdom [])
  have same := course_unique (w.foot.toStrip.mono aperture_width) f.foot.toStrip
    aperture_width aperture_neg (k.symm.move.mono (by price))
    (by vdom [ang, angle])
  have g := u.rough
  unfold Rough State.r at g
  evrw [w.grad, same.1, same.2] at g
  exact ⟨m, g⟩

/-- Subtract our existing harmonic to get the desired rough match;
use the relative upgrade even though the harmonics may be virtual. -/
lemma kick (k : Skim s r) (lr : r.level = 1)
    (f : Echo r P I R n) :
    ∃ m : ℋ ℤ, Echo s P I R m ∧ K.Bd (R - dust) (note s P I m - note r P I n) := by
  have g := foot_move f.foot (h.radius.mono (plus_dust _).le)
    (k.symm.move.mono (by price))
  obtain ⟨j, full⟩ := h.shift k lr f
  have rough : Rough (r.off (duct P I) (freq n)) (s.off (duct P I) (freq (j + n))) := by
    apply full.shift
    · vdom [f.off, r.mag, lr, h.lt]
    · have c := (h.size f lr).bd.smul (k.symm.cov f.foot.toStrip)
      simp only [smul_sub] at c
      unfold State.off
      evrw [show Ev (freq (j + n) = freq j + freq n) by evt []; simp [freq, add_mul]]
      simp only [add_smul]
      vdom [c]
  have y := k.symm.pay rough (valid_off n f.foot.toStrip aperture_width aperture_neg)
    (valid_off _ g.toStrip aperture_width aperture_neg) f.off h.floor
  refine ⟨j + n, ⟨g, by vdom [y, f.off]⟩, ?_⟩
  exact (chart_delta (b := -dust) (scenes f.foot.toStrip) (scenes g.toStrip)
    ((k.symm.shift f.foot.toStrip).mono (by price only [d_lb])) f.off).mp
    (y.mono (by price))

lemma drift (p : Drift s r) (after : Before aperture (birthTime (duct P I)) s.time)
    (f : Echo r P I R n) :
    ∃ m : ℋ ℤ, Echo s P I R m ∧ K.Bd (R - dust) (note s P I m - note r P I n) := by
  induction p generalizing n with
  | idle => exact ⟨n, f, by vdom []⟩
  | @tail u v p e y ih =>
    obtain ⟨m, g, k⟩ : ∃ m : ℋ ℤ, Echo u P I R m ∧
        K.Bd (R - dust) (note u P I m - note v P I n) := by
      cases e with
      | trip L =>
        have b := (Drift.surf p).before.mono aperture_width
        exact ⟨n, h.trip L f y.level (after.trans b)⟩
      | move k => exact h.kick k y.level f
    obtain ⟨l, i, a⟩ := ih g
    exact ⟨l, i, by vdom [a, k]⟩

end Reel

/-- Along a drift with both ends on a thick wire track and pointing
at harmonics, a sufficiently small final residual gets transported
back (in duct coordinates). -/
lemma backward (wire : Ev (board.IsWire P ∧ board.thick P))
    (floor : mode.target - 0.001 ≤ R) (hi : R ≤ 1 - 0.85 * a)
    (p : Drift s r) (fs : Foot (-a) P I s.x) (fr : Foot (-a) P I r.x)
    (a : ¬ K.Lo 1 (s.off (duct P I) (freq m))) (b : K.Bd R (r.off (duct P I) (freq n))) :
    K.Bd (R - dust) (note s P I m - note r P I n) := by
  have h : Reel P R := ⟨wire, floor, hi⟩
  obtain ⟨k, g, y⟩ := h.drift p ((foot_time fs).mono aperture_width) ⟨fr.mono aperture_width, b⟩
  have eq := harmonic_unique fs.toStrip a (by vdom [g.off, h.lt]) (m := k)
  evrw [eq]
  exact y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea

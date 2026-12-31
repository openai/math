module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Basis
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Stumpff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Gravity

/-!
# The early dynamics

In our free-clock chart we identify an equation amenable to normalization.
This yields our section and early propagation. The result here is `early`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
    OAI.MathematicalPhysics.NewtonianGravity.FastNormed OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
## The early energy section

Outer clock `t = 1/(6μ³)`. In variables scaled at `μ` this is the
fixed outer clock `1/6`. We solve for inner anomaly so the two clocks
give the prescribed delay, then solve for outer speed on the energy
level. This is analytic at the corner in scaled variables even at
`μ=0`. We also expand the exterior potential on the section:
up to a term depending only on spin and scale, it is order `μ⁵`
(i.e., order `μ²` before multiplication by the overall `μ³`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple Symp

namespace Early

/-- IFT wrapper at solve-variable value 1. -/
structure Root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞ω) (F : E × ℝ → ℝ) (u : E → ℝ) : Prop where
  center : u 0 = 1
  smooth : ContDiffAt ℝ k u 0
  sat : ∀ᶠ x in 𝓝 0, F (x, u x) = 0
  unique : ∀ᶠ p in 𝓝 (0, 1), F p = 0 ↔ u p.1 = p.2

namespace Root

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {F : E × ℝ → ℝ} {u : E → ℝ}

lemma tends (h : Root k F u) : Tendsto u (𝓝 0) (𝓝 1) :=
  cdtendsto h.smooth h.center

lemma even (h : Root k F u) {s : E → E} (hs : Tendsto s (𝓝 0) (𝓝 0))
    (hsym : ∀ᶠ x in 𝓝 0, ∀ r, F (s x, r) = F (x, r)) :
    ∀ᶠ x in 𝓝 0, u (s x) = u x := by
  filter_upwards [h.sat, hsym, (hs.prodMk_nhds h.tends).eventually h.unique] with x a b c
  exact c.mp ((b _).trans a)

lemma solve [CompleteSpace E] (hk : k ≠ 0) (d : ContDiffAt ℝ k F (0, 1))
    (h : F (0, 1) = 0) (r : deriv (fun y => F (0, y)) 1 ≠ 0) :
    ∃ u, Root k F u := by
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_implicit d hk h (fderiv_isInvertible_real r)
  exact ⟨u, h1, h2, h3, h4⟩

end Root

/-! ### Inner anchor -/

def el (z : Z) : Elem := (z.1, z.2.2)

lemma maps_el (z : Z) : Elem.Maps (flipAxis 2 1) (el z) (el (reflect z)) :=
  Elem.maps_flip ..

lemma center :
    (el 0).time 1 = 1 / 6 ∧ (el 0).rad 1 = 1 / 2 ∧
    (el 0).pair 1 = ((1 / 2 : ℝ) • axis 2 0, (2 : ℝ) • axis 2 0) := by
  norm_num [el, Elem.time, Elem.rad, Elem.pos, Elem.pair, Elem.energy, Elem.twist, Elem.axis, dir_zero,
    Kepler.time, Kepler.rad, Kepler.peri, Kepler.gamma, Kepler.pos, Kepler.vel, Kepler.dpos,
    Kepler.C_zero_energy, Nat.factorial]

lemma regular : (el 0).Regular 1 :=
  ⟨Elem.valid_zero, by rw [center.2.1]; norm_num⟩

def gap (p : Z × ℝ) : ℝ := (el p.1).time p.2 - (1 / 6 + p.1.2.1)

lemma exists_w : ∃ w, Root ω gap w := by
  apply Root.solve (by decide)
  · unfold gap el
    cd [regular.valid.cd_time 1]
    rfl
  · simp [gap, center.1]
  · simp only [gap]
    rw [deriv_sub_const, ((el 0).deriv_time 1).deriv]
    exact regular.rad.ne'

def w := exists_w.choose

lemma root_w : Root ω gap w := exists_w.choose_spec

def inn (z : Z) : Pair := (el z).pair (w z)

lemma w_flip : ∀ᶠ z in 𝓝 0, w (reflect z) = w z := by
  refine root_w.even (by simpa [ContinuousAt] using reflect.continuous.continuousAt (x := 0))
    (.of_forall fun z r => ?_)
  rw [gap, gap, (maps_el z).time]; rfl

lemma inn_flip : ∀ᶠ z in 𝓝 0, inn (reflect z) = mapPair (flipAxis 2 1) (inn z) := by
  filter_upwards [w_flip] with z h
  rw [inn, h, (maps_el z).pair]; rfl

lemma cd_inn : ContDiffAt ℝ ω inn 0 := by
  unfold inn el
  cd [root_w.smooth, regular.cd_pair]
  rw [root_w.center]; rfl

lemma time_w : ∀ᶠ z in 𝓝 0, (el z).time (w z) = 1 / 6 + z.2.1 :=
  root_w.sat.mono fun _ h => sub_eq_zero.mp h

lemma pull_inn (u v : Z) :
    pull (canon (V 2)) (fderiv ℝ inn 0) u v = Ω u v := by
  have h : (el 0).Regular (w 0) := by rw [root_w.center]; exact regular
  unfold inn
  rw [Elem.pull_pair (B := el) (s := w) (by unfold el; cd) (by cd [root_w.smooth]) h, Ω_apply]
  have eq : (fun z => (el z).time (w z)) =ᶠ[𝓝 0] (fun z => 1 / 6 + z.2.1) := time_w
  rw [eq.fderiv_eq]
  unfold el
  fd

lemma trace_inn : ∃ i : ℝ × ℝ → Z, Tendsto i (𝓝 (1 / 2, 2)) (𝓝 0) ∧
    ∀ᶠ p in 𝓝 (1 / 2, 2), reflect (i p) = i p ∧
      inn (i p) = (p.1 • axis 2 0, p.2 • axis 2 0) := by
  have h : Preserves Ω (canon (V 2)) (fderiv ℝ inn 0) := pull_inn
  obtain ⟨j, jo, dj, hj, hj'⟩ := (ContDiffAt.cAt cd_inn (by decide)).exists_inverse (by decide)
    (h.isInvertible_of_finrank_eq symp (by simp [Z, V, Module.finrank_prod]))
  let L (p : ℝ × ℝ) := (p.1 • axis 2 0, p.2 • axis 2 0)
  have l : Tendsto L (𝓝 (1 / 2, 2)) (𝓝 (inn 0)) := by
    rw [inn, root_w.center, center.2.2]
    exact (show Continuous L from by unfold L; fun_prop).continuousAt
  have t := (cdtendsto dj.contDiffAt jo).comp l
  refine ⟨j ∘ L, t, ?_⟩
  have r : Tendsto reflect (𝓝 0) (𝓝 0) := by simpa using reflect.continuous.tendsto 0
  filter_upwards [l.eventually hj, (r.comp t).eventually hj', t.eventually inn_flip] with p a b c
  refine ⟨b.symm.trans ?_, a⟩
  rw [Function.comp_apply, c]
  simp [a, mapPair, L]

/-! ### The section -/

structure Anchored (a : Event) : Prop where
  regular : (a.2.elem 0).Regular (w a.z)
  clock : a.2.clock (w a.z) = 1 / 6
  smooth : ContDiffAt ℝ ω w a.z

lemma anchored : ∀ᶠ a in 𝓝 0, Anchored a := by
  have z : Tendsto Event.z (𝓝 0) (𝓝 0) := continuous_snd.snd.continuousAt
  have b : Tendsto el (𝓝 0) (𝓝 (el 0)) :=
    (show Continuous el from by unfold el; fun_prop).continuousAt
  filter_upwards [z.eventually time_w, ((b.prodMk_nhds root_w.tends).comp z).eventually
    regular.eventually, z.eventually (root_w.smooth.eventually (by decide))] with a t r d
  have e : a.2.elem 0 = el a.z := Coords.elem_zero _
  refine ⟨by rw [e]; exact r, ?_, d⟩
  rw [Coords.clock, e, t]
  exact add_sub_cancel_right ..

def raw (a : Event) (u : ℝ) : Pt 2 :=
  launch a.μ 0 u (w a.z) a.2

def outerPair (u i : ℝ) : Pair :=
  free 0 u (1 / 6) i

def loc (a : Event) (u : ℝ) : Q 2 :=
  ((outerPair u (a.2.impact a.μ)).1, (inn a.z).1)

lemma raw_eq {a : Event} (h : Anchored a) (u : ℝ) :
    raw a u = state a.μ (outerPair u (a.2.impact a.μ)) (inn a.z) := by
  rw [raw, launch, h.clock, Coords.elem_zero]; rfl

lemma outer_ne : (outerPair 1 0).1 ≠ 0 := by
  rw [← norm_ne_zero_iff]
  simp [outerPair, free, norm_smul, norm_dir]

lemma outer_neg (u i : ℝ) :
    outerPair u (-i) = mapPair (flipAxis 2 1) (outerPair u i) := by
  simpa [outerPair] using free_flip 0 u (1 / 6) i

lemma cd_outer :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ => outerPair p.1 p.2) (1, 0) := by
  unfold outerPair
  cd [cd_free 0 (1 / 6) 0 one_ne_zero]

lemma impact_zero : (0 : Coords).impact 0 = 0 := by
  simp [Coords.impact, Coords.j]

lemma cd_loc :
    ContDiffAt ℝ ω (fun p : Event × ℝ => loc p.1 p.2) (0, 1) := by
  unfold loc Coords.impact Coords.j Coords.l Coords.z Event.μ Event.z
  cd [cd_outer, cd_inn]
  all_goals simp

lemma flip_loc : ∀ᶠ a in 𝓝 0, ∀ u, loc (flipE a) u = mapQ (flipAxis 2 1) (loc a u) := by
  have z : Tendsto Event.z (𝓝 0) (𝓝 0) := continuous_snd.snd.continuousAt
  filter_upwards [z.eventually inn_flip] with a h
  intro u
  unfold loc
  change ((outerPair u ((reflectAll a.2).impact a.μ)).1, (inn (reflect a.z)).1) = _
  rw [Coords.impact_reflect, outer_neg, h]; rfl

variable (m : Model)

def exterior (a : Event) (u : ℝ) : ℝ := m.pot a.μ (loc a u)

lemma safe : m.Safe 0 (loc 0 1) := by
  apply m.safe_zero
  change (outerPair 1 ((0 : Coords).impact 0)).1 ≠ 0
  rw [impact_zero]; exact outer_ne

lemma cd_exterior :
    ContDiffAt ℝ ω (fun p : Event × ℝ => exterior m p.1 p.2) (0, 1) := by
  unfold exterior Event.μ
  cd [(safe m).cd_pot, cd_loc]
  rfl

lemma flip_exterior : ∀ᶠ a in 𝓝 0, ∀ u, exterior m (flipE a) u = exterior m a u := by
  filter_upwards [flip_loc] with a h
  intro u
  rw [exterior, h, m.pot_map (isOrth_flipAxis _ _)]; rfl

abbrev Slice := ℝ × Event

def balance (p : Slice) (u : ℝ) : ℝ :=
  let a := p.2
  u ^ 2 / 2 - a.μ ^ 2 * a.2.f / 2 - a.μ ^ 3 * exterior m a u - (1 / 2 + p.1)

lemma raw_energy {a : Event} (ha : 0 < a.μ) (h : Anchored a) (r u : ℝ) :
    m.s.H m.m (raw a u) = (1 / 2 + r) + balance m (r, a) u := by
  rw [raw, launch, h.clock, m.H_state ha, norm_free_snd, sq_abs, h.regular.energy,
    Coords.elem_zero]
  change _ + a.μ ^ 2 * (-a.2.f / 2) - a.μ ^ 3 * exterior m a u = _
  unfold balance; dsimp only; ring

lemma balance_zero : balance m 0 = fun u => u ^ 2 / 2 - 1 / 2 := by
  funext u; simp [balance, Event.μ]

lemma exists_speed :
    ∃ u, Root ω (fun p : Slice × ℝ => balance m p.1 p.2) u := by
  apply Root.solve (by decide)
  · unfold balance Event.μ Coords.f Coords.z
    cd [cd_exterior m]
    rfl
  · simp [balance_zero]
  · change deriv (balance m 0) 1 ≠ 0
    rw [balance_zero]
    have d : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - 1 / 2) 1 1 := by cd; norm_num
    rw [d.deriv]; exact one_ne_zero

def speed : Slice → ℝ := (exists_speed m).choose

lemma root_speed : Root ω (fun p : Slice × ℝ => balance m p.1 p.2) (speed m) :=
  (exists_speed m).choose_spec

def shot (p : Slice) : Pt 2 := raw p.2 (speed m p)

def profile (p : Slice) : ℝ := exterior m p.2 (speed m p)

lemma cd_profile : ContDiffAt ℝ ω (profile m) 0 := by
  unfold profile
  cd [cd_exterior m, (root_speed m).smooth]
  rw [(root_speed m).center]; rfl

lemma flip_speed : ∀ᶠ p : Slice in 𝓝 0, speed m (p.1, flipE p.2) = speed m p := by
  refine (root_speed m).even (s := fun p => (p.1, flipE p.2)) ?_ ?_
  · have : Tendsto flipE (𝓝 0) (𝓝 0) := by simpa using flipE.continuous.tendsto 0
    exact continuous_fst.continuousAt.prodMk_nhds (this.comp continuous_snd.continuousAt)
  · filter_upwards [continuous_snd.continuousAt.eventually (flip_exterior m)] with p h
    intro u
    simp only [balance, h]; rfl

lemma flip_shot : ∀ᶠ p : Slice in 𝓝 0,
    shot m (p.1, flipE p.2) = mapPt (flipAxis 2 1) (shot m p) := by
  have z : Tendsto (fun p : Slice => p.2.z) (𝓝 0) (𝓝 0) :=
    continuous_snd.snd.snd.continuousAt
  filter_upwards [flip_speed m, z.eventually w_flip] with p h k
  rw [shot, h, raw]
  change launch p.2.μ 0 _ (w (reflect p.2.z)) (reflectAll p.2.2) = _
  rw [k, launch_flip]; rfl

lemma flip_profile : ∀ᶠ p : Slice in 𝓝 0,
    profile m (p.1, flipE p.2) = profile m p := by
  filter_upwards [flip_speed m, continuous_snd.continuousAt.eventually (flip_exterior m)] with p h k
  simp only [profile, h, k]

def excess (p : Slice) : ℝ := p.1 + p.2.μ ^ 3 * profile m p

lemma cd_excess : ContDiffAt ℝ ω (excess m) 0 := by
  unfold excess Event.μ
  cd [cd_profile m]

lemma excess_pos : ∀ᶠ p in 𝓝 0, 0 < fderiv ℝ (excess m) p (1, 0) := by
  have d : ContDiffAt ℝ ω (fun p => fderiv ℝ (excess m) p (1, 0)) 0 := by cd [cd_excess m]
  refine d.continuousAt.eventually (lt_mem_nhds ?_)
  unfold excess Event.μ
  fd [cd_profile m]
  simp

structure At (p : Slice) : Prop where
  anchor : Anchored p.2
  pos : 0 < speed m p
  safe : m.Safe p.2.μ (loc p.2 (speed m p))
  sat : balance m p (speed m p) = 0
  slope : 0 < fderiv ℝ (excess m) p (1, 0)
  dexcess : ContDiffAt ℝ ω (excess m) p
  dspeed : ContDiffAt ℝ ω (speed m) p

lemma tends_loc : Tendsto (fun p : Slice => (p.2.μ, loc p.2 (speed m p))) (𝓝 0) (𝓝 (0, loc 0 1)) := by
  refine cdtendsto (k := ω) ?_ ?_
  · unfold Event.μ
    cd [cd_loc, (root_speed m).smooth]
    rw [(root_speed m).center]; rfl
  · rw [(root_speed m).center]; rfl

lemma eventual_at : ∀ᶠ p in 𝓝 0, At m p := by
  have a := root_speed m
  filter_upwards [continuous_snd.continuousAt.eventually anchored,
    a.tends.eventually (lt_mem_nhds one_pos), (tends_loc m).eventually (safe m).eventually,
    a.sat, excess_pos m, (cd_excess m).eventually (by decide), a.smooth.eventually (by decide)]
  exact fun _ => At.mk

namespace At

variable {m : Model} {p : Slice} (h : At m p)
include h

lemma energy (ha : 0 < p.2.μ) :
    m.s.H m.m (shot m p) = 1 / 2 + p.1 := by
  rw [shot, raw_energy m ha h.anchor p.1, Prod.mk.eta, h.sat, add_zero]

lemma mem (ha : 0 < p.2.μ) : shot m p ∈ m.s.dom m.m := by
  rw [shot, raw, launch, h.anchor.clock]
  refine Model.mem_state ha ?_ h.anchor.regular.pos_ne
  rw [Coords.elem_zero]
  exact h.safe

lemma speed_sq : speed m p ^ 2 = 1 + p.2.μ ^ 2 * p.2.2.f + 2 * excess m p := by
  have b := h.sat
  unfold balance at b; dsimp only at b
  unfold excess profile; vector [b]

omit h in
lemma speed_sq_zero {a : Event} (h : At m (0, a)) :
    speed m (0, a) ^ 2 = 1 + a.μ ^ 2 * (a.2.f + 2 * a.μ * profile m (0, a)) := by
  rw [h.speed_sq]
  simp only [excess]; ring

end At

/-! ### Removing the monopole -/

lemma diff_factored {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y d : E → F} {z : F} {c : E → ℝ} {f : F → ℝ}
    (df : ContDiffAt ℝ ω f z)
    (dx : ContDiffAt ℝ ω x 0) (dy : ContDiffAt ℝ ω y 0)
    (x0 : x 0 = z) (y0 : y 0 = z) (dd : ContDiffAt ℝ ω d 0)
    (h : ∀ᶠ a in 𝓝 0, y a - x a = c a • d a) :
    ∃ g, ContDiffAt ℝ ω g 0 ∧ ∀ᶠ a in 𝓝 0, f (y a) = f (x a) + c a * g a := by
  refine ⟨fun a => secantL f (x a) (y a) (d a), ?_, ?_⟩
  · cd [(ContDiffAt.secantL (m := ω) df) le_top, dx, dy, dd]
    rw [x0, y0]
  · filter_upwards [h, ((cdtendsto dx x0).prodMk_nhds (cdtendsto dy y0)).eventually
      (ContDiffAt.eventually_secantL_apply df (by decide))] with a ha e
    rw [ha, map_smul, smul_eq_mul] at e
    vector [e]

def baseMono (j : ℝ) := m.mono (outerPair 1 j).1

lemma tends_slice : Tendsto (fun a => ((0 : ℝ), a) : Event → Slice) (𝓝 0) (𝓝 0) :=
  (continuous_const.prodMk continuous_id').continuousAt

lemma split_mono :
    ∃ g : Event → ℝ, ContDiffAt ℝ ω g 0 ∧
      ∀ᶠ a in 𝓝 0, m.mono (loc a (speed m (0, a))).1 = baseMono m a.j + a.μ ^ 2 * g a := by
  have u0 : speed m (0, 0) = 1 := (root_speed m).center
  let d (a : Event) : ℝ × ℝ :=
    ((a.2.f + 2 * a.μ * profile m (0, a)) / (speed m (0, a) + 1), -a.2.l)
  refine diff_factored
    (x := fun a => (1, a.j)) (y := fun a => (speed m (0, a), a.2.impact a.μ))
    (z := (1, 0)) (d := d) (f := fun p => m.mono (outerPair p.1 p.2).1)
    (c := fun a => a.μ ^ 2) ?_ ?_ ?_ rfl ?_ ?_ ?_
  · cd [m.cd_mono outer_ne, cd_outer]
  · unfold Event.j; cd
  · unfold Coords.impact Coords.j Coords.l Coords.z Event.μ
    cd [(root_speed m).smooth]
    rfl
  · rw [u0]; exact Prod.ext rfl impact_zero
  · unfold d Event.μ Coords.f Coords.l Coords.z
    cd [cd_profile m, (root_speed m).smooth]
    all_goals first | rfl | norm_num [u0]
  · filter_upwards [tends_slice.eventually (eventual_at m)] with a h
    unfold d Coords.impact Coords.j Event.j
    vector [add_pos h.pos one_pos, h.speed_sq_zero]

lemma split_profile :
    ∃ g : Event → ℝ, ContDiffAt ℝ ω g 0 ∧
      ∀ᶠ a in 𝓝 0, profile m (0, a) = baseMono m a.j + a.μ ^ 2 * g a := by
  obtain ⟨g, d, h⟩ := split_mono m
  refine ⟨fun a => g a + m.tide a.μ (loc a (speed m (0, a))), ?_, ?_⟩
  · unfold Event.μ
    have u0 : speed m (0, 0) = 1 := (root_speed m).center
    cd [d, (safe m).cd_tide, cd_loc, (root_speed m).smooth]
    all_goals first | rfl | rw [u0] <;> rfl
  · filter_upwards [tends_slice.eventually (eventual_at m), h] with a ha i
    have e : m.Safe a.μ (loc a (speed m (0, a))) := ha.safe
    simp only [profile, exterior]
    rw [e.expand, i]; ring

structure SplitExcess (h : Event → ℝ) : Prop where
  smooth : ContDiffAt ℝ ω h 0
  even : ∀ a, h (flipE a) = h a
  eqn : ∀ᶠ a in 𝓝 0,
    excess m (0, a) = a.μ ^ 3 * baseMono m a.j + 2 * a.μ ^ 5 * h a

lemma baseMono_neg (j : ℝ) : baseMono m (-j) = baseMono m j := by
  rw [baseMono, outer_neg, Model.mono, mapPair, (isOrth_flipAxis _ _).norm_map]
  rfl

lemma split_excess : ∃ h, SplitExcess m h := by
  have t : Tendsto flipE (𝓝 0) (𝓝 0) := by simpa using flipE.continuous.tendsto 0
  obtain ⟨g, d, i⟩ := split_profile m
  refine ⟨fun a => (g a + g (flipE a)) / 4, ?_, fun a => ?_, ?_⟩
  · cd [d]
    exact map_zero _
  · rw [flipE_invol, add_comm]
  · filter_upwards [i, t.eventually i, tends_slice.eventually (flip_profile m)] with a x y e
    change profile m (0, flipE a) = baseMono m (-a.j) + a.μ ^ 2 * g (flipE a) at y
    change profile m (0, flipE a) = profile m (0, a) at e
    rw [e, baseMono_neg] at y
    simp only [excess]
    vector [x, y]

/-! ### Coverage of the collinear trace -/

abbrev Trace := ℝ × ℝ × ℝ × ℝ

def focus : Trace := (0, 1, 1 / 2, 2)

def target (b : Trace) : Pt 2 :=
  line (b.2.1 * 1 / (6 * b.1 ^ 3)) (b.2.2.1 / b.1 ^ 2) b.2.1 (b.1 * b.2.2.2)

lemma raw_target (b : Trace) (x : Coords)
    (h : Anchored (b.1, x))
    (e : inn x.z = (b.2.2.1 • axis 2 0, b.2.2.2 • axis 2 0))
    (r : reflectAll x = x) :
    raw (b.1, x) b.2.1 = target b := by
  have l : x.impact b.1 = 0 := by
    have i := x.impact_reflect b.1
    rw [r] at i
    exact eq_zero_of_neg_eq i.symm
  rw [raw_eq h]
  simp only [target, Event.z, Event.μ, e, l, state, outerPair, free, dir_zero, line]
  vector

lemma trace_shot :
    ∃ x : Trace → Coords, Tendsto (fun b => (b.1, x b)) (𝓝 focus) (𝓝 0) ∧
      ∀ᶠ b in 𝓝 focus, 0 < b.1 → m.s.H m.m (target b) = 1 / 2 →
        reflectAll (x b) = x b ∧ shot m (0, b.1, x b) = target b := by
  obtain ⟨i, t, h⟩ := trace_inn
  let x (b : Trace) : Coords := (0, i b.2.2)
  have s : Tendsto (fun b => b.2.2) (𝓝 focus) (𝓝 (1 / 2, 2)) := continuous_snd.snd.continuousAt
  have t : Tendsto (fun b => (b.1, x b)) (𝓝 focus) (𝓝 0) :=
    continuous_fst.continuousAt.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (t.comp s))
  refine ⟨x, t, ?_⟩
  filter_upwards [s.eventually h, t.eventually anchored,
    ((tends_slice.comp t).prodMk_nhds continuous_snd.fst.continuousAt).eventually
      (root_speed m).unique] with b hb a un
  intro pos H
  have r : reflectAll (x b) = x b := by simp [x, reflectAll_apply, hb.1]
  have eq := raw_target b _ a hb.2 r
  rw [← eq, raw_energy m pos a 0, add_zero] at H
  have u : speed m (0, b.1, x b) = b.2.1 := un.mp (by simpa using H)
  exact ⟨r, by rw [shot, u]; exact eq⟩

end Early

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## Hamiltonian reconstruction on the early chart

The scaled outer clock `t=1/6` means physical outer clock `t=μ⁻³/6`.
We include section parameter, angle and energy. The resulting
eight-dimensional chart is a local diffeomorphism, with a simple formula for
the pulled-back form coming from osculating elements. Pulling back also
the energy differential, we see that, at fixed spin, physical evolution
amounts to Hamilton's equations on `Z` in independent variable `μ`.
The reduced Hamiltonian has the good form for our normalization
(`NormalSpec`), thanks to the extra μ² in the exterior potential after
subtracting a function of spin and μ.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple Symp

namespace Early

/-! ### Moving sections -/

/-- Data for reconstruction of the physical trajectory. -/
structure Carrier where
  /-- Reconstruction map from angle and reduced coordinates. -/
  point : ℝ × Event → Pt 2
  /-- Angle derivative w.r.t. μ. -/
  angular : Event → ℝ
  /-- Derivative of physical time w.r.t. μ. -/
  rate : Event → ℝ

structure Carries (m : Model) (c : Carrier) (p : Event) (V : Z) : Prop where
  cd : ContDiffAt ℝ 15 c.point (0, p)
  regular : ContDiffAt ℝ 1 c.angular p ∧ ContDiffAt ℝ 1 c.rate p
  feasible (φ : ℝ) : m.Feasible (c.point (φ, p))
  spin : J (c.point (0, p)) 0 = p.j
  rotate (φ : ℝ) : c.point (φ, p) = mapPt (azimuth 2 φ) (c.point (0, p))
  flip : c.point (0, flipE p) = mapPt (flipAxis 2 1) (c.point (0, p))
  neg : c.rate p < 0
  form (u v : Z) : pull (Triple.form 2) (fderiv ℝ c.point (0, p))
      (0, Event.vert u) (0, Event.vert v) = Ω u v
  dx (φ : ℝ) : Dx (φ, p) (c.angular p, 1, 0, V) c.point
      (c.rate p • m.s.vec m.m (c.point (φ, p)))

def dropLog (p : Res) : Event := (p.μ, p.2.2)

lemma cd_drop : ContDiff ℝ ω dropLog := by unfold dropLog Res.μ; cd

def scaled (p : Event) : Event := dropLog (graph p)

lemma tends_scaled : Tendsto scaled edge (𝓝 0) :=
  (cdtendsto cd_drop.contDiffAt rfl).comp tendsto_graph

lemma scaled_flip (p : Event) : scaled (flipE p) = flipE (scaled p) := by
  unfold scaled; rw [graph_flip]; rfl

lemma cd_scaled {p : Event} (hp : p.μ ≠ 0) : ContDiffAt ℝ ω scaled p :=
  cd_drop.comp_contDiffAt p (contDiffAt_graph hp)

namespace Chart

/-! ### Eight-dimensional chart -/

abbrev Full := ℝ × Slice

def t (μ : ℝ) : ℝ := 1 / (6 * μ ^ 3)

def t' (μ : ℝ) : ℝ := -1 / (2 * μ ^ 4)

lemma neg_t' {μ : ℝ} (h : 0 < μ) : t' μ < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (by positivity)

lemma deriv_t {μ : ℝ} (h : 0 < μ) : HasDerivAt t (t' μ) μ := by
  unfold t
  cd
  · positivity
  · unfold t'; vector [h]

variable (m : Model)

def R (p : Slice) : ℝ := excess m (p.1, scaled p.2)

def U (p : Slice) : ℝ := speed m (p.1, scaled p.2)

def P (q : Full) : Pt 2 :=
  mapPt (azimuth 2 q.1) (shot m (q.2.1, scaled q.2.2))

def W (p : Slice) : ℝ := w (scaled p.2).z / p.2.μ

def T (p : Slice) : ℝ := t p.2.μ

def L (p : Slice) : ℝ := p.2.j - p.2.2.l

def B (q : Full) : Elem := q.2.2.2.elem q.1

def X (q : Full) : Pair := free q.1 (U m q.2) (T q.2) (L q.2)

def Y (q : Full) : Pair := (B q).pair (W q.2)

lemma cd_L : ContDiff ℝ ω L := by unfold L Event.j Coords.l Coords.z; cd

lemma cd_B : ContDiff ℝ ω B := by
  unfold B Coords.elem Coords.θ Coords.l Coords.f Coords.z
  cd

structure Here (p : Slice) : Prop where
  pos : 0 < p.2.μ
  sectionAt : At m (p.1, scaled p.2)

variable {m}

namespace Here

variable {p : Slice} (h : Here m p)
include h

lemma cd_U : ContDiffAt ℝ ω (U m) p := by
  unfold U
  cd [h.sectionAt.dspeed, cd_scaled h.pos.ne']

lemma cd_R : ContDiffAt ℝ ω (R m) p := by
  unfold R
  cd [h.sectionAt.dexcess, cd_scaled h.pos.ne']

lemma cd_W : ContDiffAt ℝ ω W p := by
  unfold W Event.z Event.μ
  cd [h.sectionAt.anchor.smooth, cd_scaled h.pos.ne']
  exact h.pos.ne'

lemma cd_T : ContDiffAt ℝ ω T p := by
  have : 0 < p.2.1 := h.pos
  unfold T t Event.μ
  cd
  positivity

lemma slope : 0 < fderiv ℝ (R m) p (1, 0) := by
  unfold R
  fd [h.sectionAt.dexcess, cd_scaled h.pos.ne']
  simpa using h.sectionAt.slope

lemma u_ne : U m p ≠ 0 := h.sectionAt.pos.ne'

lemma kinetic : U m p ^ 2 = 1 + p.2.2.f + 2 * R m p := by
  unfold U R
  rw [h.sectionAt.speed_sq]
  change 1 + p.2.μ ^ 2 * ((p.2.μ ^ 2)⁻¹ * p.2.2.f) + _ = _
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ h.pos.ne')]

lemma anomaly : w (scaled p.2).z = p.2.μ * W p :=
  (mul_div_cancel₀ _ h.pos.ne').symm

lemma clock : p.2.2.clock (W p) = T p := by
  have i : (δ p.2.μ p.2.2).clock (w (scaled p.2).z) = 1 / 6 :=
    h.sectionAt.anchor.clock
  rw [h.anomaly, Coords.clock_scale h.pos.ne'] at i
  unfold T t
  vector [h.pos, i]

lemma reg : (p.2.2.elem 0).Regular (W p) := by
  have i : ((δ p.2.μ p.2.2).elem 0).Regular (w (scaled p.2).z) :=
    h.sectionAt.anchor.regular
  rwa [h.anomaly, Coords.elem_scale, Elem.regular_dil h.pos.ne'] at i

end Here

namespace Here

variable {q : Full} (h : Here m q.2)
include h

lemma regular : (B q).Regular (W q.2) :=
  (Coords.elem_regular ..).mpr h.reg

lemma elapsed : (B q).time (W q.2) = T q.2 + q.2.2.2.τ := by
  rw [B, (Coords.maps_rot ..).time, ← h.clock, Coords.clock]
  ring

lemma mem : P m q ∈ m.s.dom m.m :=
  (m.s.mapPt_mem_dom _ (orth_rot _)).mpr (h.sectionAt.mem h.pos)

lemma energy : m.s.H m.m (P m q) = 1 / 2 + q.2.1 := by
  rw [P, m.s.H_mapPt _ (orth_rot _)]
  exact h.sectionAt.energy h.pos

lemma physical : P m q = state 1 (X m q) (Y q) := by
  have imp : q.2.2.2.impact 1 = L q.2 := by simp [Coords.impact, L, Coords.j, Event.j]
  calc
    _ = launch q.2.2.μ q.1 (U m q.2) (w (scaled q.2.2).z) (δ q.2.2.μ q.2.2.2) := by
      rw [launch_rotate]; rfl
    _ = launch 1 q.1 (U m q.2) (W q.2) q.2.2.2 := by
      rw [h.anomaly, ← launch_scale h.pos _ _ _ (W q.2) _, mul_one]
    _ = _ := by rw [launch, h.clock, imp]; rfl

lemma spin : J (P m q) 0 = q.2.2.j := by
  rw [h.physical]
  simp only [J, state, one_pow, inv_one, one_smul]
  rw [X, wedge_free _ _ _ h.u_ne, Y, h.regular.valid.wedge]
  change ((q.2.2.j - q.2.2.2.l) • north 2 + q.2.2.2.l • north 2) 0 = _
  rw [sub_smul, sub_add_cancel]
  simp

lemma cd_X : ContDiffAt ℝ ω (X m) q := by
  unfold X
  cd [cd_free q.1 (T q.2) (L q.2) h.u_ne, h.cd_U, h.cd_T, cd_L]

lemma cd_Y : ContDiffAt ℝ ω Y q := by
  unfold Y
  cd [h.regular.cd_pair, h.cd_W, cd_B]

end Here

def Near (m : Model) (p : Slice) : Prop := ∀ᶠ p' in 𝓝 p, Here m p'

lemma Near.here {p : Slice} (h : Near m p) : Here m p := h.self_of_nhds

namespace Near

variable {q : Full} (h : Near m q.2)
include h

lemma neighborhood : ∀ᶠ q' in 𝓝 q, Here m q'.2 :=
  continuous_snd.continuousAt.eventually h

lemma physical : P m =ᶠ[𝓝 q] fun y => state 1 (X m y) (Y y) :=
  h.neighborhood.mono fun _ hy => hy.physical

lemma smooth : ContDiffAt ℝ ω (P m) q := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ h.physical
  unfold state
  cd [h.here.cd_X, h.here.cd_Y]

lemma speed_deriv (v : Full) :
    U m q.2 * fderiv ℝ (fun y : Full => U m y.2) q v =
      v.2.2.2.f / 2 + fderiv ℝ (R m) q.2 v.2 := by
  have i : (fun y : Full => U m y.2 ^ 2) =ᶠ[𝓝 q] (fun y => 1 + y.2.2.2.f + 2 * R m y.2) :=
    h.neighborhood.mono fun _ hy => hy.kinetic
  have d := DFunLike.congr_fun (i.fderiv_eq (𝕜 := ℝ)) v
  unfold Coords.f Coords.z at d ⊢
  fd [h.here.cd_U, h.here.cd_R] at d
  fd lhs [h.here.cd_U]
  vector [d]

lemma pull_chart (v w : Full) :
    pull (form 2) (fderiv ℝ (P m) q) v w =
      t' q.2.2.μ *
        (v.2.2.μ * fderiv ℝ (R m) q.2 w.2 - w.2.2.μ * fderiv ℝ (R m) q.2 v.2) +
      (v.1 * w.2.2.j - w.1 * v.2.2.j) + Ω v.2.2.z w.2.2.z := by
  have tm : (fun y => (B y).time (W y.2)) =ᶠ[𝓝 q] (fun y => T y.2 + y.2.2.2.τ) :=
    h.neighborhood.mono fun _ hy => hy.elapsed
  have i := h.here
  have k := pull_state one_pos (i.cd_X.differentiableAt (by decide)) (i.cd_Y.differentiableAt
    (by decide)) v w
  rw [one_pow, one_mul, one_pow, one_mul] at k
  rw [h.physical.fderiv_eq, k]
  unfold X Y
  rw [pull_free (u := fun y : Full => U m y.2)
    differentiableAt_fst (by cd [i.cd_U]) (by cd [i.cd_T]) (by cd [cd_L]) i.u_ne,
    Elem.pull_pair (s := fun y : Full => W y.2) (by cd [cd_B]) (by cd [i.cd_W]) i.regular,
    h.speed_deriv, h.speed_deriv, tm.fderiv_eq, Ω_apply]
  unfold B Coords.elem T L Event.μ Event.j Coords.θ Coords.l Coords.τ Coords.f Coords.z Event.z
  fd lhs [deriv_t i.pos, i.cd_R]
  unfold Event.μ
  vector

end Near

/-! ### Linear algebra of this form -/

def bil (d : ℝ) (D : Slice →L[ℝ] ℝ) (v w : Full) : ℝ :=
  d * (v.2.2.μ * D w.2 - w.2.2.μ * D v.2) +
    (v.1 * w.2.2.j - w.1 * v.2.2.j) + Ω v.2.2.z w.2.2.z

lemma ker_bil {d : ℝ} {D : Slice →L[ℝ] ℝ}
    (hd : d ≠ 0) (hr : D (1, 0) ≠ 0) {v : Full} (h : ∀ w, bil d D v w = 0) :
    v = 0 := by
  simp only [bil, Ω_apply, Event.μ, Event.j, Event.z] at h
  vector [hd, hr, h (1, 0), h (0, 1, 0), h (0, 0, 1, 0), h (0, 0, 0, 1, 0),
    h (0, 0, 0, 0, (1, 0), 0), h (0, 0, 0, 0, (0, 1), 0),
    h (0, 0, 0, 0, 0, 1, 0), h (0, 0, 0, 0, 0, 0, 1)]

lemma contraction {d : ℝ} {D : Slice →L[ℝ] ℝ}
    (z : Z) (hz : ∀ y, Ω z y = -d * D (0, Event.vert y)) (w : Full) :
    bil d D (-d * D (0, 0, 1, 0), 0, 1, 0, z) w = (d * D (1, 0)) * w.2.1 := by
  simp only [Event.vert_apply] at hz
  unfold bil Event.μ Event.j Event.z
  vector [hz z, hz w.2.2.2.2, symp.self z]

lemma evolution {q : Full} (h : Near m q.2)
    (z : Z) (hz : ∀ y, Ω z y = -t' q.2.2.μ * fderiv ℝ (R m) q.2 (0, Event.vert y)) :
    fderiv ℝ (P m) q (-t' q.2.2.μ * fderiv ℝ (R m) q.2 (0, 0, 1, 0), 0, 1, 0, z) =
      (t' q.2.2.μ * fderiv ℝ (R m) q.2 (1, 0)) • m.s.vec m.m (P m q) := by
  have k := h.here
  conv_rhs => lhs; rw [← div_one (t' _ * _)]
  refine Model.transport m (H := fun y : Full => 1 / 2 + y.2.1) ?_ one_ne_zero
    (h.smooth.differentiableAt (by decide)) k.mem
    (h.neighborhood.mono fun _ hy => hy.energy) ?_ ?_
  · simp [Full, Slice, Event, Coords, Z, Module.finrank_prod]
  · intro v hv
    refine ker_bil (neg_t' k.pos).ne k.slope.ne' fun w => ?_
    specialize hv w
    rw [one_mul, h.pull_chart] at hv
    exact hv
  · intro w
    rw [one_mul, h.pull_chart]
    fd rhs [h.here.cd_R]
    exact contraction z hz w

def c (m : Model) : Carrier where
  point y := P m (y.1, 0, y.2)
  angular p := -t' p.μ * fderiv ℝ (R m) (0, p) (0, 0, 1, 0)
  rate p := t' p.μ * fderiv ℝ (R m) (0, p) (1, 0)

lemma point_zero (m : Model) (p : Event) :
    (c m).point (0, p) = shot m (0, scaled p) := by
  dsimp only [c, P]
  rw [azimuth_zero]; rfl

lemma carries {p : Event} (h : Near m (0, p)) (z : Z)
    (flip : shot m (0, flipE (scaled p)) = mapPt (flipAxis 2 1) (shot m (0, scaled p)))
    (hz : ∀ y, Ω z y = -t' p.μ * fderiv ℝ (R m) (0, p) (0, Event.vert y)) :
    Carries m (c m) p z := by
  have k := h.here
  have dt : ContDiffAt ℝ ω t' p.μ := by
    have hp : 0 < p.μ := k.pos
    unfold t'
    cd
    positivity
  have d (φ : ℝ) : ContDiffAt ℝ ω (P m) (φ, 0, p) := Near.smooth h
  constructor
  · dsimp only [c]
    cd [d 0]
  · dsimp only [c, Event.μ]
    constructor <;> cd [k.cd_R, dt]
  · intro φ
    have a := Here.energy (q := (φ, 0, p)) k
    exact ⟨Here.mem (q := (φ, 0, p)) k, a.trans (add_zero _)⟩
  · exact Here.spin (q := (0, 0, p)) k
  · intro φ
    rw [point_zero]; rfl
  · rw [point_zero, point_zero, scaled_flip, flip]
  · exact mul_neg_of_neg_of_pos (neg_t' k.pos) k.slope
  · intro u v
    have a := Near.pull_chart (q := (0, 0, p)) h (0, 0, Event.vert u) (0, 0, Event.vert v)
    rw [pull_apply]
    dsimp only [c]
    fd [d 0]
    simpa [pull_apply, Event.vert_apply, Event.μ, Event.j, Event.z] using a
  · intro φ
    dsimp only [c]
    cd [d φ]
    exact evolution (q := (φ, 0, p)) h z hz

lemma eventually_near (m : Model) : ∀ᶠ p in edge, Near m (0, p) := by
  filter_upwards [eventually_positive, (tends_slice.comp tends_scaled).eventually
    (eventually_eventually_nhds.2 (eventual_at m))] with p hp h
  have t : Tendsto (fun y : Slice => (y.1, scaled y.2)) (𝓝 (0, p)) (𝓝 (0, scaled p)) :=
    continuous_fst.continuousAt.prodMk_nhds
      ((cd_scaled hp.ne').continuousAt.tendsto.comp continuous_snd.continuousAt)
  filter_upwards [continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hp), t.eventually h]
  exact fun _ => Here.mk

def ham (h : Event → ℝ) (p : Event) : ℝ := p.μ * h (scaled p)

lemma reconstruct {h : Event → ℝ} (hh : SplitExcess m h) :
    ∀ᶠ p in edge, Carries m (c m) p (vx Event.vert (ham h) p) := by
  filter_upwards [eventually_near m, (tends_slice.comp tends_scaled).eventually (flip_shot m),
    tends_scaled.eventually (hh.smooth.eventually (by decide)),
    tends_scaled.eventually (eventually_eventually_nhds.2 hh.eqn)] with p k flip dh eqn
  have hp : 0 < p.μ := k.here.pos
  have ds := cd_scaled hp.ne'
  have d : ContDiffAt ℝ ω (ham h) p := by
    unfold ham Event.μ
    cd [ds, dh]
  refine carries k _ flip (fun y => ?_)
  let b := p.μ ^ 3 * baseMono m (scaled p).j
  have g : (fun z => R m (0, p.put z)) =ᶠ[𝓝 p.z]
      (fun z => b + 2 * p.μ ^ 4 * ham h (p.put z)) := by
    have t : Tendsto p.put (𝓝 p.z) (𝓝 p) :=
      (show Continuous p.put from by unfold Event.put; fun_prop).continuousAt
    filter_upwards [(ds.continuousAt.tendsto.comp t).eventually eqn] with z hz
    change R m (0, p.put z) = b + 2 * p.μ ^ 5 * h (scaled (p.put z)) at hz
    rw [hz, ham]
    change _ = b + 2 * p.μ ^ 4 * (p.μ * _)
    ring
  have i := DFunLike.congr_fun (g.fderiv_eq (𝕜 := ℝ)) y
  unfold Event.put at i
  fd [d, k.here.cd_R] at i
  rw [Ω_vx]
  rw [Event.vert_apply, i, t']
  vector [hp]

end Chart

theorem chart (n : NormalSpec) (m : Model) :
    ∃ H c, Reduces (fun _ => 0) H ∧
      (∀ᶠ p in edge, Carries m c p (vx Event.vert H p)) ∧
      ∀ p, c.point (0, p) = shot m (0, scaled p) := by
  obtain ⟨h, hh⟩ := split_excess m
  exact ⟨Chart.ham h, Chart.c m, n (fun p => h (dropLog p))
    (cdcomp hh.smooth cd_drop.contDiffAt rfl) (.of_forall fun p => hh.even (dropLog p)),
    Chart.reconstruct hh, Chart.point_zero m⟩

end Early

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## Construction of the early section

Normalize, obtaining canonical coordinates with propagation between cuts.
We then identify a cut at which the launch anomaly is exactly one in the
target scaling. Its dependence is smooth in resolved variables.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple Symp

namespace Early

/-! ### Normalization -/

def transformed (c : Carrier) (g : Event → Z) : Carrier where
  point y := c.point (y.1, onEvent g y.2)
  angular p := c.angular (onEvent g p)
  rate p := c.rate (onEvent g p)

variable {m : Model} {c : Carrier} {p : Event}

lemma carries_transformed {K H : Event → ℝ} {g : Event → Z}
    (dg : ContDiffAt ℝ 15 g p)
    (eg : g (flipE p) = reflect (g p)) (ig : Intertwines K H g p)
    (hc : Carries m c (onEvent g p) (vx Event.vert H (onEvent g p))) :
    Carries m (transformed c g) p (vx Event.vert K p) := by
  have d : ContDiffAt ℝ 15 (onEvent g) p := by
    unfold onEvent Event.put Event.μ Event.j
    cd [dg]
  constructor
  · dsimp only [transformed]
    cd [hc.cd, d]
  · dsimp only [transformed]
    constructor <;> cd [hc.regular.1, hc.regular.2, d]
  · exact hc.feasible
  · exact hc.spin
  · exact hc.rotate
  · dsimp only [transformed]
    rw [show onEvent g (flipE p) = flipE (onEvent g p) from by rw [onEvent, eg]; rfl]
    exact hc.flip
  · exact hc.neg
  · intro u v
    rw [pull_apply]
    dsimp only [transformed]
    fd [hc.cd, d]
    have e (w : Z) := (dx_onEvent (dx_fderiv dg (by decide) (Event.vert w))).eq
    rw [e, e]
    have i := hc.form (fderiv ℝ g p (Event.vert u)) (fderiv ℝ g p (Event.vert v))
    rw [pull_apply] at i
    exact i.trans (ig.canonical u v)
  · intro φ
    dsimp only [transformed]
    have e := Dx.id (φ, p) (c.angular (onEvent g p), 1, 0, vx Event.vert K p)
    have w := e.fst.prodMk (Dx.comp (f := Prod.snd) (dx_onEvent ig.deriv) e.snd)
    exact (hc.dx φ).comp (x := (φ, p)) (f := fun y : ℝ × Event => (y.1, onEvent g y.2)) w

def sec (c : Carrier) (s : ℝ) (x : Coords) : Pt 2 := c.point (0, s, x)

structure Ready (m : Model) (g : Res → Z) (c : Carrier) (r : ℝ) : Prop where
  change : IsChange 15 g
  pos : 0 < r
  good (p : Event) : Good r p.μ p.2 → Carries m c p 0
  eqn (p : Event) : 0 < p.μ →
    sec c p.μ p.2 = shot m (0, dropLog (onRes g (graph p)))

lemma ready (n : NormalSpec) (m : Model) : ∃ g c r, Ready m g c r := by
  obtain ⟨H, c, ⟨g, dg, h⟩, k, e⟩ := chart n m
  let c' := transformed c (unscale g)
  have a : ∀ᶠ p in edge, Carries m c' p 0 := by
    filter_upwards [dg.unscale_smooth (by decide), dg.unscale_equiv, h, dg.edge.eventually k]
      with p d eg i hc
    simpa only [vx_zero] using carries_transformed d eg i hc
  obtain ⟨r, hr, j⟩ := eventually_edge.mp a
  refine ⟨g, c', r, dg, hr, j, fun p hp => ?_⟩
  rw [← graph_unscale g hp.ne']
  exact e _

variable {r : ℝ} {g : Res → Z}

lemma Ready.sectionAt (e : Ready m g c r) {s : ℝ} {x : Coords} (hx : Good r s x) :
    IsSectionAt m.s m.m (sec c s) x := by
  have h := e.good (s, x) hx
  constructor
  · unfold sec
    cd [h.cd]
  · exact (h.feasible 0).1
  · exact (h.feasible 0).2
  · rw [m.unit, one_mul]; exact h.spin
  · rw [m.unit, one_smul]
    intro u v
    unfold sec
    fd [h.cd]
    have i := h.form u v
    rw [pull_apply, Event.vert_apply, Event.vert_apply] at i
    exact i
  · exact h.flip

/-! ### Physical propagation -/

lemma good_interval {s t u : ℝ} {x : Coords}
    (hs : Good r s x) (ht : Good r t x) (hu : u ∈ Icc s t) : Good r u x := by
  have vs := hs.1
  have vt := ht.1
  have vu := vs.trans_le hu.1
  refine ⟨vu, hu.2.trans_lt ht.2.1, ?_⟩
  have as := hs.2.2
  have at' := ht.2.2
  simp only [δ_apply, δZ_apply, Prod.norm_def, max_lt_iff, norm_mul, norm_pow, norm_inv,
    Real.norm_eq_abs, abs_of_pos vs, abs_of_pos vt, abs_of_pos vu] at as at' ⊢
  obtain ⟨_, _⟩ := hu
  refine ⟨lt_of_le_of_lt ?_ at'.1, ⟨as.2.1.1, lt_of_le_of_lt ?_ at'.2.1.2⟩,
    lt_of_le_of_lt ?_ at'.2.2.1, lt_of_le_of_lt ?_ as.2.2.2⟩ <;> gcongr

lemma primitive {I : Set ℝ} (hI : I.OrdConnected) {b : ℝ} (hb : b ∈ I) {f : ℝ → ℝ}
    (hf : ∀ t ∈ I, ContDiffAt ℝ 1 f t) :
    ∃ A, A b = 0 ∧ ∀ t ∈ I, HasDerivAt A (f t) t := by
  have h : ContinuousOn f I := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  refine ⟨fun t => ∫ u in b..t, f u, by simp, fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((h.mono (hI.uIcc_subset hb ht)).intervalIntegrable) ?_ (hf t ht).continuousAt⟩
  obtain ⟨s, hs, o, ts⟩ := mem_nhds_iff.mp ((hf t ht).eventually (by decide))
  change ∀ ⦃x⦄, x ∈ s → ContDiffAt ℝ 1 f x at hs
  exact ContinuousAt.stronglyMeasurableAtFilter o (fun _ u => (hs u).continuousAt) t ts

lemma Ready.reaches (e : Ready m g c r) {s t : ℝ} {x : Coords} (hst : s ≤ t)
    (hs : Good r s x) (ht : Good r t x) :
    m.Reaches (sec c t x) (sec c s x) := by
  have a := left_mem_Icc.mpr hst
  have b := right_mem_Icc.mpr hst
  have k (u) (hu : u ∈ Icc s t) := e.good (u, x) (good_interval hs ht hu)
  obtain ⟨φ, φ0, dφ⟩ := primitive (f := fun u => c.angular (u, x))
    ordConnected_Icc b (fun u hu => by cd [(k u hu).regular.1])
  obtain ⟨T, _, dT⟩ := primitive (f := fun u => c.rate (u, x))
    ordConnected_Icc b (fun u hu => by cd [(k u hu).regular.2])
  have hT : ContinuousOn T (Icc s t) := fun u hu => (dT u hu).continuousAt.continuousWithinAt
  have mono : StrictAntiOn T (Icc s t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hT fun u hu => ?_
    rw [(dT u (interior_subset hu)).deriv]
    exact (k u (interior_subset hu)).neg
  refine ⟨T s - T t, φ s, sub_nonneg.mpr (mono.antitoneOn a b hst), ?_⟩
  unfold sec
  rw [← (k s a).rotate]
  rw [show ((0, t, x) : ℝ × Event) = (φ t, t, x) from by rw [φ0]]
  refine Model.pass_regular (f := fun u => c.point (φ u, u, x)) ordConnected_Icc hT mono.injOn
    (fun u hu => (k u hu).feasible _) ?_ b a
  intro u hu
  refine ⟨_, (k u hu).neg.ne, (dT u hu).hasDerivWithinAt, ?_⟩
  have d : Dx u 1 φ (c.angular (u, x)) := by simpa using Dx.of_hasDerivAt (dφ u hu) 1
  exact (((k u hu).dx (φ u)).comp (x := u) (f := fun v => (φ v, v, x))
    (d.prodMk ((Dx.id _ _).prodMk (Dx.const _ _ _)))).hasDerivAt.hasDerivWithinAt

/-! ### Coverage -/

/-- Undo the dilation. -/
lemma undilate {a : Event} (hp : 0 < a.μ) (h : ‖a‖ < r) :
    ∃ x, Good r a.μ x ∧ δ a.μ x = a.2 := by
  refine ⟨δ a.μ⁻¹ a.2, ?_, δ_inv_cancel' hp.ne' _⟩
  rw [Good, δ_inv_cancel' hp.ne']
  change max ‖a.μ‖ ‖a.2‖ < r at h
  rw [Real.norm_of_nonneg hp.le, max_lt_iff] at h
  exact ⟨hp, h⟩

lemma Ready.cover_event (e : Ready m g c r) {r' : ℝ} (hr : 0 < r') :
    ∀ᶠ a : Event in 𝓝 0, 0 < a.μ → reflectAll a.2 = a.2 →
      ∃ τ f, Good r' a.μ (col τ f) ∧ sec c a.μ (col τ f) = shot m (0, a) := by
  obtain ⟨i, di, h⟩ := e.change.exists_inverse (by decide)
  let F (a : Event) := onRes i (cut a)
  have t : Tendsto (fun a => dropLog (F a)) (𝓝 0) (𝓝 0) :=
    (cdtendsto cd_drop.contDiffAt rfl).comp (di.tendsto.comp tendsto_cut)
  have s : ∀ᶠ a in 𝓝 0, ‖dropLog (F a)‖ < r' :=
    t.norm.eventually (gt_mem_nhds (by simpa))
  filter_upwards [s, tendsto_cut.eventually h, tendsto_cut.eventually di.equiv.lift] with a small inv flip
  intro hp fixed
  obtain ⟨x, gx, dx⟩ := undilate (a := dropLog (F a)) hp small
  change δ a.μ x = (F a).2.2 at dx
  rw [show flipR (cut a) = cut a from Prod.ext rfl (Prod.ext rfl fixed)] at flip
  have fx : reflectAll x = x := by
    rw [← δ_inv_cancel hp.ne' (reflectAll x), δ_reflectAll, dx]
    have k : reflectAll (F a).2.2 = (F a).2.2 := congrArg (fun p => p.2.2) flip.symm
    rw [k, ← dx, δ_inv_cancel hp.ne']
  obtain ⟨τ, f, rfl⟩ := reflectAll_fixed fx
  refine ⟨τ, f, gx, ?_⟩
  have graph_eq : graph (a.μ, col τ f) = F a := Prod.ext rfl (Prod.ext rfl dx)
  refine (e.eqn (a.μ, col τ f) hp).trans ?_
  rw [graph_eq, show dropLog (onRes g (F a)) = a from Prod.ext rfl (Prod.ext rfl inv)]

lemma Ready.covers (e : Ready m g c r) : Covers m.s m.m (sec c) := by
  intro r' hr
  rw [m.unit]
  obtain ⟨x, t, h⟩ := trace_shot m
  filter_upwards [h, t.eventually (e.cover_event hr)] with b a k
  intro _ _ _ pos H
  obtain ⟨f, eq⟩ := a pos H
  obtain ⟨τ, f', g', p⟩ := k pos f
  exact ⟨τ, f', g', p.trans eq⟩

/-! ### Comparison at unit anomaly -/

def dil (l : ℝ) (p : Res) : Res :=
  (l * p.μ, l * (p.v + Real.log l * p.μ), δ l p.2.2)

lemma dil_zero (l : ℝ) : dil l 0 = 0 := by
  simp [dil, Res.μ, Res.v]

lemma cd_dil :
    ContDiffAt ℝ ω (fun y : ℝ × Res => dil y.1 y.2) (1, 0) := by
  unfold dil Res.μ Res.v
  refine ContDiffAt.prodMk (by cd) (ContDiffAt.prodMk ?_
    (contDiffAt_δ (by cd) (by cd) one_ne_zero))
  cd
  norm_num

structure Ratio (g : Res → Z) (l : Res → ℝ) : Prop where
  center : l 0 = 1
  smooth : ContDiffAt ℝ 15 l 0
  eqn : ∀ᶠ p in 𝓝 0, w (g (dil (l p) p)) = l p

lemma ratio (cg : IsChange 15 g) : ∃ l, Ratio g l := by
  let F (q : Res × ℝ) := q.2 - w (g (dil q.2 q.1))
  have d : ContDiffAt ℝ 15 F (0, 1) := by
    unfold F
    cd [root_w.smooth, cg.smooth, cd_dil]
    all_goals simp [dil_zero, cg.zero]
  have e (v : ℝ) : F (0, v) = v - 1 := by simp [F, dil_zero, cg.zero, root_w.center]
  obtain ⟨l, h⟩ := Root.solve (by decide) d (by simp [e]) (by simp [e])
  exact ⟨l, h.center, h.smooth, h.sat.mono fun _ i => (sub_eq_zero.mp i).symm⟩

def dst (g : Res → Z) (l : Res → ℝ) (p : Res) : Slice :=
  (0, dropLog (onRes g (dil (l p) p)))

def spliceX (g : Res → Z) (l : Res → ℝ) (p : Res) : Coords :=
  δ (l p)⁻¹ (dst g l p).2.2

namespace Ratio

variable {l : Res → ℝ} (h : Ratio g l)
include h

lemma bounds : ∀ᶠ p in 𝓝 0, l p ∈ Ioo 0 2 :=
  (cdtendsto h.smooth h.center).eventually (Ioo_mem_nhds one_pos (by norm_num))

lemma cd_pre : ContDiffAt ℝ 15 (fun p => dil (l p) p) 0 := by
  cd [cd_dil, h.smooth]
  rw [h.center]

lemma tends : Tendsto (fun p => dil (l p) p) (𝓝 0) (𝓝 0) := cdtendsto h.cd_pre (dil_zero _)

variable (cg : IsChange 15 g)
include cg

lemma cd_dst : ContDiffAt ℝ 15 (dst g l) 0 := by
  unfold dst
  cd [cd_drop, cg.lift_cd, cd_dil, h.smooth]
  all_goals simp [dil_zero, h.center]

omit h in
lemma dst_zero : dst g l 0 = 0 := by rw [dst, dil_zero, cg.lift_zero]; rfl

lemma small_pre :
    Small 15 2 (fun p => g (dil (l p) p) - (dil (l p) p).z) := by
  let y (p : Res) := dil (l p) p
  have dy : ContDiffAt ℝ 15 y 0 := h.cd_pre
  have yo : y 0 = 0 := dil_zero _
  obtain ⟨A, B, da, db, j⟩ := cg.small
  refine ⟨fun p => l p ^ 3 • (A (y p) + Real.log (l p) • B (y p)),
    fun p => l p ^ 3 • B (y p), ?_, ?_, ?_⟩
  · cd [dy, h.smooth, da, db]
    all_goals simp [yo, h.center]
  · cd [dy, h.smooth, db]
    exact yo
  · filter_upwards [h.tends.eventually j] with p i
    refine i.trans ?_
    change (l p * p.μ) ^ 2 • ((l p * p.μ) • A (y p) +
      (l p * (p.v + Real.log (l p) * p.μ)) • B (y p)) = _
    module

lemma small : Small 15 2 (fun p => spliceX g l p - p.2.2) := by
  let I : Z →L[ℝ] Coords := .inr ℝ _ _
  obtain ⟨A, B, da, db, j⟩ := h.small_pre cg
  have n : l 0 ≠ 0 := by simp [h.center]
  have d : ContDiffAt ℝ 15 (fun p => (l p)⁻¹) 0 := by cd [h.smooth]; exact n
  refine ⟨fun p => δ (l p)⁻¹ (I (A p)), fun p => δ (l p)⁻¹ (I (B p)),
    contDiffAt_δ d (by cd [da]) (inv_ne_zero n),
    contDiffAt_δ d (by cd [db]) (inv_ne_zero n), ?_⟩
  filter_upwards [h.bounds, j] with p b i
  have eq : spliceX g l p - p.2.2 =
      δ (l p)⁻¹ (I (g (dil (l p) p) - (dil (l p) p).z)) := by
    conv_lhs => rhs; rw [← δ_inv_cancel b.1.ne' p.2.2]
    rw [spliceX, ← map_sub]
    congr 1
    exact Prod.ext (sub_self _) rfl
  rw [eq, i]
  simp only [map_add, map_smul]

lemma splice (m : Model) : Splice (spliceX g l) (fun p => speed m (dst g l p))
    (fun p => 2 * l p ^ 3 * profile m (dst g l p)) := by
  have z : dst g l 0 = 0 := dst_zero cg
  constructor
  · exact h.small cg
  · cd [h.cd_dst cg, (root_speed m).smooth]
    exact z
  · cd [h.cd_dst cg, cd_profile m, h.smooth]
    exact z
  · filter_upwards [(cdtendsto (h.cd_dst cg) z).eventually (eventual_at m)] with p a
    refine ⟨a.pos, ?_⟩
    have e := At.speed_sq_zero (a := (dst g l p).2) a
    refine e.trans ?_
    change 1 + (l p * p.μ) ^ 2 * ((dst g l p).2.2.f + 2 * (l p * p.μ) * profile m (dst g l p)) =
      1 + p.μ ^ 2 * ((((l p)⁻¹) ^ 2)⁻¹ * (dst g l p).2.2.f +
        p.μ * (2 * l p ^ 3 * profile m (dst g l p)))
    rw [inv_pow, inv_inv]; ring

end Ratio

lemma Ratio.eq_shot {l : Res → ℝ} (h : Ratio g l) (m : Model) :
    ∀ᶠ p in 𝓝 0, launch p.μ 0 (speed m (dst g l p)) 1 (spliceX g l p) = shot m (dst g l p) := by
  filter_upwards [h.bounds, h.eqn] with p b e
  rw [← launch_scale b.1, mul_one, spliceX, δ_inv_cancel' b.1.ne', shot, raw]
  rw [show w (dst g l p).2.z = l p from e]
  rfl

lemma dil_cut {l e : ℝ} (hl : 0 < l) (he : 0 < e) (x : Coords) :
    graph (l * e, x) = dil l (cut (e, δ e x)) := by
  simp only [graph, dil, cut, Event.μ, Res.μ, Res.v, δ_mul]
  rw [Real.log_mul hl.ne' he.ne']
  exact Prod.ext rfl (Prod.ext (by dsimp; ring) rfl)

lemma good_graph {p : Event} (hp : 0 < p.μ) (h : ‖graph p‖ < r) :
    Good r p.μ p.2 := by
  change max ‖p.μ‖ (max ‖p.μ * Real.log p.μ‖ ‖δ p.μ p.2‖) < r at h
  rw [Real.norm_of_nonneg hp.le, max_lt_iff, max_lt_iff] at h
  exact ⟨hp, h.1, h.2.2⟩

end Early

open Early

public theorem early (n : NormalSpec) (m : Model) : Early m := by
  obtain ⟨g, c, r, e⟩ := ready n m
  obtain ⟨l, h⟩ := ratio e.change
  refine ⟨r, sec c, e.pos, fun _ _ => e.sectionAt, e.covers,
    _, _, _, h.splice e.change m, ?_⟩
  have s : ∀ᶠ p in 𝓝 0, ‖dil (l p) p‖ < r :=
    h.tends.norm.eventually (gt_mem_nhds (by simpa using e.pos))
  have k := (cdtendsto (h.cd_dst e.change) (Ratio.dst_zero e.change)).eventually (eventual_at m)
  filter_upwards [tendsto_cut.eventually h.bounds, tendsto_cut.eventually (h.eq_shot m),
    tendsto_cut.eventually s, tendsto_cut.eventually k] with a b eq small atDst
  intro ha
  dsimp only
  rw [show a.1 = (cut a).μ from rfl, eq]
  let u := l (cut a) * a.1
  have hu : 0 < u := mul_pos b.1 ha
  refine ⟨⟨atDst.mem hu, (atDst.energy hu).trans (add_zero _)⟩, ?_⟩
  intro t x ht gx dx
  have le : u ≤ t := ((mul_lt_mul_of_pos_right b.2 ha).trans ht).le
  change δ a.1 x = a.2 at dx
  have j : graph (u, x) = dil (l (cut a)) (cut a) := by
    unfold u
    rw [dil_cut b.1 ha x, dx]
  have gu := good_graph (p := (u, x)) hu (by rw [j]; exact small)
  have same : sec c u x = shot m (dst g l (cut a)) := by
    refine (e.eqn (u, x) hu).trans ?_
    rw [j]; rfl
  rw [← same]
  exact e.reaches le gu gx

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

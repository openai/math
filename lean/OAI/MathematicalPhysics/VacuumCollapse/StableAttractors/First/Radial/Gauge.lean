module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Trail
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve

/-!
# Closing up at the cap; cylinder gauges

We construct the scalar model, cap and coordinates for our two-centered
spherical spacetime.

* `Model.build`: physics data and properties ready for geometry, in
  areal gauge, extended (without enforcing field equations) inside the cap.
* `dial`, `radius`: cylinder clocks (minus s, with s minus log areal radius)
  and cylinder radius; to realize the fixed atlas and time orientation.
* `T` and `L`: global punctured coordinates at s=0.
* `Q,P,A`: profiles for the global areal metric.

We construct these from the shooting results in `Trail`. See
[V] C5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Est Price

open Set Filter Real
open scoped Topology

open Cyl (Side)

/-! ## Model

Two `State` profiles across their respective horizons. They cover
the entire areal-gauge chart; use inner up to (not including)
the outer horizon and outer up to (not including) the inner horizon.
In particular these domains extend strictly beyond what is needed for
each cylinder.
-/

/-- Data just for the radial physics, in each y-orientation:
horizon coordinate `c`, a sufficiently deep point `base` in the flat end,
and the profile. See `Model.Laws`, `Model.Good` and `Model.Family`. -/
structure Model where
  c : Side → ℝ
  base : Side → ℝ
  st : Side → ℝ → State

/-- Sign converting the local y axis to the global one (inner orientation).
Opposite to `Side.sign`. -/
def dir : Side → ℝ
  | .inner => 1
  | .outer => -1

lemma other_other (i : Side) : i.other.other = i := by cases i <;> rfl

lemma dir_other (i : Side) : dir i.other = -dir i := by cases i <;> simp [Side.other, dir]

lemma dir_sq (i : Side) : (dir i)^2 = 1 := by cases i <;> norm_num [dir]

namespace Model
variable (m : Model)

/-- Upper endpoint of the side domain in y, i.e. location of
the opposite horizon. -/
def top (i : Side) := -m.c i.other

def rate (i : Side) := -(m.st i (m.c i)).k

/-- Data region through the outer horizon. Always imposed within
the side domain (`y < m.top i`). -/
def through (i : Side) (y : ℝ) := i = .inner ∨ m.c i ≤ y

/-- The full equations are required through the horizons;
even inside the cap we also have the signs, k definition,
gas support and positivity. -/
structure Sound (core : Prop) (c : ℝ) (f : ℝ → State) (y : ℝ) : Prop
    extends Signs c y (f y) where
  dq : HasDerivAt (fun z => (f z).q) (-(f y).k) y
  physical : (f y).Physical
  bounded : (f y).q ≤ 32
  dl : core → HasDerivAt (fun z => (f z).l) (f y).dl y
  dk : core → HasDerivAt (fun z => (f z).k) (f y).dk y
  tr : core → Transport f y 1
  exact' : core → (f y).Exact

/-- Radial physics and signs in each orientation; also the two rates. -/
structure Laws : Prop where
  first : 1 < m.c .inner
  span : m.c .inner + 1 < -m.c .outer
  base (i) : m.base i ≤ -20 ∧ m.base i < m.c i
  flat (i) {y} (hy : y ≤ m.base i) : m.st i y = flat y
  overlap {y} (hy : y ∈ Ioo (m.c .inner) (-m.c .outer)) :
    m.st .outer (-y) = (m.st .inner y).rev
  sound {i y} (hy : y < m.top i) : Sound (m.through i y) (m.c i) (m.st i) y
  small (i) : m.rate i < 1
  diagonal : m.rate .outer ∈ Ioo (0.005*m.rate .inner) (0.009*m.rate .inner)

/-- Regularity of a state family at a point including deep division of W. -/
structure High (n : ℕ) (f : ℝ → ℝ → State) (t y : ℝ) : Prop extends Reg n f t y where
  wave (v : ℝ) (j : ℕ) (hj : j ≤ 3*n) :
    Joint n (fun t (z : ℝ × ℝ) => (f t z.1).wave j z.2) t (y, v)

/-- A model on which to run the physics and geometry. -/
structure Good : Prop extends m.Laws where
  high {i y} (hy : y < m.top i) : High 10 (fun _ => m.st i) 0 y

/-- Families with joint continuity through order n (not differentiating
in the parameter). A specialization gives an individual model (`Good`),
which conversely gives a constant family at order 10. -/
structure Family (n : ℕ) (g : ℝ → Model) : Prop where
  room : 10 ≤ n
  law (t) : (g t).Laws
  c (i) : Continuous (fun t => (g t).c i)
  base (i) : Continuous (fun t => (g t).base i)
  high {t i y} (hy : y < (g t).top i) : High n (fun t => (g t).st i) t y

variable {m} {n : ℕ} {g : ℝ → Model}

lemma High.param {f : ℝ → ℝ → State} {t y} {a : ℝ → ℝ} {k : ℕ}
    (h : High n f (a t) y) (ha : Continuous a) (hk : k ≤ n) :
    High k (fun t => f (a t)) t y :=
  ⟨(h.toReg.param ha).lower (by exact_mod_cast hk),
    fun v j hj => ((h.wave v j (by omega)).param' ha).of_le (by exact_mod_cast hk)⟩

lemma Good.family (h : m.Good) : Family 10 (fun _ => m) :=
  ⟨le_rfl, fun _ => h.toLaws, fun _ => continuous_const, fun _ => continuous_const,
    fun hy => (h.high hy).param continuous_const le_rfl⟩

lemma Family.good (h : Family n g) (t) : (g t).Good :=
  ⟨h.law t, fun hy => (h.high hy).param continuous_const h.room⟩

namespace Laws

lemma gap (h : m.Laws) (i) : m.c i < m.top i := by
  cases i <;> dsimp [top, Side.other] <;> price only [h.span]

lemma base_top (h : m.Laws) (i) : m.base i < m.top i :=
  (h.base i).2.trans (h.gap i)

lemma horizon (h : m.Laws) (i) : (m.st i (m.c i)).q = 0 :=
  (h.sound (h.gap i)).zero.mpr rfl

lemma rate_pos (h : m.Laws) (i) : 0 < m.rate i :=
  neg_pos.mpr ((h.sound (h.gap i)).slope le_rfl)

/-- Nonzero gas at both horizons. -/
lemma bright (h : m.Laws) (i) : ∃ v, (m.st i (m.c i)).B v ≠ 0 := by
  have he := (h.sound (h.gap i)).exact' (.inr le_rfl)
  refine (m.st i (m.c i)).has_N.lit ?_
  have s := h.small i
  have k := he.k_eq
  unfold rate at s
  rw [State.p, h.horizon] at k
  price

end Laws

lemma both {i : Side} {y} (hy : y ∈ Ioo (m.c i) (m.top i)) :
    -y ∈ Ioo (m.c i.other) (m.top i.other) := by
  rw [top, other_other]
  exact ⟨lt_neg.mp hy.2, neg_lt_neg hy.1⟩

lemma Laws.rev (h : m.Laws) {i : Side} {y} (hy : y ∈ Ioo (m.c i) (m.top i)) :
    m.st i.other (-y) = (m.st i y).rev := by
  cases i
  · exact h.overlap hy
  · have e := h.overlap (both hy)
    rw [neg_neg] at e
    rw [e]
    exact ((h.sound (both hy).2).physical.rev_rev
      ((h.sound (both hy).2).right.mpr (both hy).1)).symm

namespace Family

lemma reg (h : Family n g) {t i y} (hy : y < (g t).top i) :
    Reg n (fun t => (g t).st i) t y := (h.high hy).toReg

lemma top (h : Family n g) (i) : Continuous (fun t => (g t).top i) := (h.c _).neg

lemma ev (h : Family n g) {t i y} (hy : y < (g t).top i) :
    ∀ᶠ z in 𝓝 (t, y), z.2 < (g z.1).top i :=
  continuousAt_snd.eventually_lt ((h.top i).comp continuous_fst).continuousAt hy

lemma rate (h : Family n g) (i) : Continuous (fun t => (g t).rate i) :=
  (continuous_iff_continuousAt.mpr fun t => (h.reg ((h.law t).gap i)).k.continuousAt.comp_of_eq
    (continuousAt_id.prodMk (h.c i).continuousAt) rfl).neg

end Family
end Model

/-! ## Rising interpolations

We repeatedly blend increasing functions in order, using an increasing
cutoff coordinate (`Rising.fade`).
-/

def Rising (f : ℝ → ℝ) (x : ℝ) := 0 < deriv f x

lemma rising {f : ℝ → ℝ} {x d} (hd : HasDerivAt f d x) (hp : 0 < d) :
    Rising f x := by unfold Rising; rwa [hd.deriv]

lemma Rising.congr {f g : ℝ → ℝ} {x} (h : Rising f x) (e : g =ᶠ[𝓝 x] f) :
    Rising g x := by unfold Rising; rwa [e.deriv_eq]

lemma Rising.has {f : ℝ → ℝ} {x} (h : Rising f x) :
    HasDerivAt f (deriv f x) x :=
  (differentiableAt_of_deriv_ne_zero (ne_of_gt h)).hasDerivAt

lemma Rising.comp {f g : ℝ → ℝ} {x} (hf : Rising f (g x)) (hg : Rising g x) :
    Rising (fun x => f (g x)) x :=
  rising (hf.has.comp x hg.has) (mul_pos hf hg)

/-- Smooth transition as t varies from 0 to 1. -/
def fade (a b t : ℝ) := a + smoothTransition t * (b-a)

lemma fade_left {a b t} (h : t ≤ 0) : fade a b t = a := by
  simp [fade, smoothTransition.zero_of_nonpos h]

lemma fade_right {a b t} (h : 1 ≤ t) : fade a b t = b := by
  simp [fade, smoothTransition.one_of_one_le h]

lemma fade_lt {a b t c} (ha : t < 1 → a < c) (hb : 0 < t → b < c) :
    fade a b t < c := by
  rcases le_or_gt t 0 with h | h
  · rw [fade_left h]; exact ha (by price)
  rcases le_or_gt 1 t with i | i
  · rw [fade_right i]; exact hb h
  unfold fade
  price only [ha i, hb h, smoothTransition.nonneg t, smoothTransition.le_one t]

lemma lt_fade {a b t c} (ha : t < 1 → c < a) (hb : 0 < t → c < b) :
    c < fade a b t := by
  rw [← neg_lt_neg_iff, show -fade a b t = fade (-a) (-b) t by unfold fade; ring]
  exact fade_lt (fun h => neg_lt_neg (ha h)) (fun h => neg_lt_neg (hb h))

@[est] lemma joint_fade {n : ℕ∞} {a b w : ℝ → ℝ → ℝ} {t y}
    (ha : Joint n a t y) (hb : Joint n b t y) (hw : Joint n w t y) :
    Joint n (fun t y => fade (a t y) (b t y) (w t y)) t y :=
  ha.add ((joint_transition hw).mul (hb.sub ha))

lemma Rising.fade {a b w : ℝ → ℝ} {y} (ha : Rising a y) (hb : Rising b y)
    (hw : Rising w y) (he : w y ∈ Icc 0 1 → a y ≤ b y) :
    Rising (fun z => fade (a z) (b z) (w z)) y := by
  rcases lt_or_ge (w y) 0 with hl | hl
  · exact ha.congr ((hw.has.continuousAt.eventually (gt_mem_nhds hl)).mono
      fun _ hz => fade_left (le_of_lt hz))
  rcases lt_or_ge 1 (w y) with hr | hr
  · exact hb.congr ((hw.has.continuousAt.eventually (lt_mem_nhds hr)).mono
      fun _ hz => fade_right (le_of_lt hz))
  have d := (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  refine rising (ha.has.add (((d _).hasDerivAt.comp y hw.has).mul (hb.has.sub ha.has))) ?_
  rw [add_left_comm]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg (le_of_lt hw))
      (sub_nonneg.mpr (he ⟨hl, hr⟩)))
    (lt_fade (fun _ => ha) (fun _ => hb))

/-! ## Cap filling

Fill in the outer profile, which so far doesn't reach to its center.
The equations are needed only through the horizon. We keep the
unmodified solution around the horizon, then:

* stretch its small further extent all the way to the center (`bend`);
* cut off the gas and then blend to flat data.

Both the stretching and the blending of q use rising interpolations
(`capSound`): we need q' positive. There's room because the outer
horizon is far into the range where flat q is strongly negative.
-/

/-- On a trail we have the equations and bounds. -/
lemma CompleteTrail.sound {s : ℝ → ℝ → State} {S} {n : ℕ} {c t y}
    {g : ℝ → State} (h : CompleteTrail n s S) (hy : (t, y) ∈ S) (hn : 2 ≤ n)
    (hs : Signs c y (s t y)) (e : g =ᶠ[𝓝 y] s t) (core) :
    Model.Sound core c g y := by
  have law (i : Probe) : HasDerivAt (fun z => i.val (g z)) (i.rhs (s t y)) y :=
    (h.der hy i).congr_of_eventuallyEq (e.mono fun _ he => congrArg i.val he)
  have tr : Transport g y 1 := by
    intro v
    rw [e.eq_of_nhds]
    refine (h.transport hy hn v).congr ?_
    filter_upwards [(continuous_fst.continuousAt (x := (y, v))).eventually e] with z hz
    exact congrFun (congrArg State.W hz) _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => tr, ?_⟩ <;> rw [e.eq_of_nhds]
  · exact hs
  · exact law .q
  · exact h.physical hy
  · exact h.bounded hy
  · exact fun _ => law .l
  · exact fun _ => law .k
  · exact fun _ => h.exact' hy

namespace Shot

variable (s : Shot)

/-- One quarter the margin between the edge of the trail and the horizon. -/
def margin := (s.edge - s.d) / 4

/-- Stretch that margin over a half-line: bend y back into the domain
of the outside profile, preserving its horizon and a neighborhood. -/
def bend (y : ℝ) :=
  fade (-s.edge + s.margin * exp (y+s.d)) y (2 + (y+s.d)/s.margin)

def sample (y : ℝ) := s.outside (s.bend y)

/-- Cut the gas off strictly before blending the metric, going
from the outer horizon to the second center. -/
def gate (y : ℝ) := smoothTransition (y+s.d+2)

def fillQ (y : ℝ) := fade (flat y).q (s.sample y).q (y+s.d+4)

/-- The profile filling in the cap on the outer side. -/
def cap (y : ℝ) : State where
  q := s.fillQ y
  l := fade (flat y).l (s.sample y).l (y+s.d+4)
  k := -deriv s.fillQ y
  B v := s.gate y * (s.sample y).B v

def model : Model where
  c
    | .inner => s.c
    | .outer => -s.d
  base
    | .inner => -20
    | .outer => -s.d-20
  st
    | .inner => s.inside
    | .outer => s.cap

variable {s} {y : ℝ}

lemma gate_q (hne : s.gate y ≠ 0) : (s.cap y).q = (s.sample y).q :=
  fade_right (by
    by_contra hh
    exact hne (smoothTransition.zero_of_nonpos (by price)))

lemma cap_wave (s : Shot) (y j v) :
    (s.cap y).wave j v = s.gate y * (s.sample y).wave j v := by
  by_cases h : s.gate y = 0
  · rw [h, zero_mul]; exact State.wave_dead _ (by simp [cap, h])
  have hz : (s.cap y).z v = (s.sample y).z v := by
    simp only [State.z, State.e, State.μ, gate_q h]
  simp only [State.wave, State.W, hz]
  dsimp [cap]; ring

lemma physical (h : (s.sample y).Physical) : (s.cap y).Physical := by
  constructor
  · exact continuous_const.mul h.cont
  · intro v hv
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hv
    rw [State.μ, gate_q h1]
    exact h.support v h2
  · intro v hv
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hv
    rw [← State.wave_zero, cap_wave, State.wave_zero]
    exact mul_pos (lt_of_le_of_ne (smoothTransition.nonneg _) h1.symm) (h.positive v h2)

lemma cap_flat (hy : y+s.d < -4) : s.cap y = flat y := by
  have e : s.fillQ =ᶠ[𝓝 y] fun z => (flat z).q := by
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually (gt_mem_nhds hy)]
      with z hz
    change z+s.d < -4 at hz
    exact fade_left (by price)
  have dg : s.gate y = 0 := smoothTransition.zero_of_nonpos (by price)
  exact State.ext e.eq_of_nhds (fade_left (by price))
    (by rw [cap, e.deriv_eq, (Flat.dq y).deriv]; simp) (by ext; simp [cap, dg, flat])

namespace Good

lemma margin_pos (h : s.Good) : 0 < s.margin := by unfold margin; price only [h.order]

lemma bend_eq (h : s.Good) (hy : -s.d - s.margin ≤ y) : s.bend y = y :=
  fade_right (by price only [hy, h.margin_pos])

lemma bend_rising (h : s.Good) (y) : Rising s.bend y := by
  have hw := h.margin_pos
  have d := (hasDerivAt_id' y).add_const s.d
  refine Rising.fade ?_ (rising (hasDerivAt_id' y) one_pos) ?_ ?_
  · exact rising ((d.exp.const_mul s.margin).const_add (-s.edge))
      (mul_pos hw (mul_pos (exp_pos _) one_pos))
  · exact rising ((d.div_const s.margin).const_add 2) (div_pos one_pos hw)
  · intro hy
    have a : exp (y+s.d) ≤ 1 := exp_le_one_iff.mpr (by price)
    price only [hw, hy, a, margin.eq_def s]

lemma bend_lt (h : s.Good) (hy : y < -s.d) : s.bend y < -s.d :=
  (strictMono_of_deriv_pos h.bend_rising hy).trans_eq
    (h.bend_eq (by price only [h.margin_pos]))

lemma bend_mem (h : s.Good) (hy : y < -s.c) :
    s.bend y ∈ Ioo (-s.edge) (-s.c) :=
  ⟨lt_fade
      (fun _ => lt_add_of_pos_right _ (mul_pos h.margin_pos (exp_pos _)))
      (fun hh => by price only [hh, h.margin_pos, margin.eq_def s]),
    (strictMono_of_deriv_pos h.bend_rising hy).trans_eq
      (h.bend_eq (by price only [h.d, h.margin_pos]))⟩

end Good

namespace Fine

variable {n : ℕ} {f : ℝ → Shot} {t : ℝ}

lemma bend_mem (h : Fine n f) (hy : y < -(f t).c) :
    (t, (f t).bend y) ∈ domOut f :=
  (h.good t).bend_mem hy

lemma through (h : Fine n f) (hy : y ∈ Ico (-(f t).d) (-(f t).c)) :
    (t, y) ∈ domOut f ∧ (f t).cap =ᶠ[𝓝 y] (f t).outside := by
  have hd : y ∈ Ioo (-(f t).edge) (-(f t).c) :=
    ⟨(neg_lt_neg (h.good t).order.2.2.2.2).trans_le hy.1, hy.2⟩
  have ev : ∀ᶠ z in 𝓝 y, 1 ≤ z+(f t).d+2 ∧ (f t).sample z = (f t).outside z := by
    filter_upwards [lt_mem_nhds
      (show -(f t).d - min 1 (f t).margin < y by price only [hy, (h.good t).margin_pos])]
      with z hz
    rw [sample, (h.good t).bend_eq (by price)]
    exact ⟨by price, rfl⟩
  have e : (f t).fillQ =ᶠ[𝓝 y] fun z => ((f t).outside z).q := by
    filter_upwards [ev] with z hz
    rw [← hz.2]; exact fade_right (by price only [hz.1])
  refine ⟨hd, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hd, ev, e, e.deriv] with z hz hu eq dk
  apply State.ext eq
  · rw [← hu.2]; exact fade_right (by price only [hu.1])
  · change -deriv _ _ = _
    rw [dk, (h.outside.dq (p := t) hz).deriv, neg_neg]
  · have g : (f t).gate z = 1 := smoothTransition.one_of_one_le hu.1
    ext; simp [cap, hu.2, g]

lemma capSound (h : Fine n f) (hy : y < -(f t).c) (hn : 2 ≤ n) :
    Model.Sound ((f t).model.through .outer y) (-(f t).d) (f t).cap y := by
  have a := h.good t
  rcases le_or_gt (-(f t).d) y with hh | hh
  · obtain ⟨hd, e⟩ := h.through ⟨hh, hy⟩
    exact h.outside.sound hd hn (a.tag_out hd).toSigns e _
  have hd := h.bend_mem hy
  have tag := a.tag_out hd
  have bent := a.bend_lt hh
  have yl : y < -2.5 := by price only [a.c, a.d, hh]
  have qf : (flat y).q < -(1/2) := by rw [Flat.q]; price only [yl]
  have dq : Rising (f t).fillQ y :=
    (rising (Flat.dq y) (by rw [Flat.k]; price only [yl])).fade
      ((rising (h.outside.dq hd) (neg_pos.mpr (tag.slope bent.le))).comp (a.bend_rising y))
      (rising (((hasDerivAt_id' y).add_const _).add_const _) one_pos)
      (fun _ => qf.le.trans tag.lower)
  have q : ((f t).cap y).q < 0 :=
    fade_lt (fun _ => by price only [qf]) (fun _ => tag.left.mpr bent)
  have l : 0 < ((f t).cap y).l :=
    lt_fade (fun _ => by rw [Flat.l]; price only [yl]) (fun _ => tag.l)
  have no : ¬(f t).model.through .outer y :=
    fun c => hh.not_ge (c.resolve_left (by decide))
  refine ⟨Signs.of_left hh q l (neg_lt_zero.mpr dq), dq.has.congr_deriv (neg_neg _).symm,
    physical (h.outside.physical hd), q.le.trans (by norm_num), ?_, ?_, ?_, ?_⟩
  all_goals exact fun e => (no e).elim

lemma inner (h : Fine n f) (t) : (f t).model.rate .inner = (f t).κ := by
  change -((f t).inside (f t).c).k = _
  rw [(h.good t).apex]; rfl

lemma outer (h : Fine n f) (t) : (f t).model.rate .outer = (f t).χ := by
  change -((f t).cap (-(f t).d)).k = _
  rw [(h.through ⟨le_rfl, by price only [(h.good t).d]⟩).2.eq_of_nhds, (h.good t).second]
  rfl

private lemma in_mem (hy : y < (f t).model.top .inner) : (t, y) ∈ domIn f :=
  lt_of_lt_of_eq hy (neg_neg _)

lemma laws (h : Fine n f) (hn : 2 ≤ n) (t) : (f t).model.Laws where
  first := (h.good t).c
  span := by dsimp [model]; price only [(h.good t).d]
  base i := by
    cases i <;> dsimp [model] <;> price only [(h.good t).c, (h.good t).d]
  flat i y hy := by
    cases i <;> dsimp [model] at hy
    · exact (h.good t).past (by price)
    · exact cap_flat (by price)
  overlap {_} hy := by
    dsimp [model] at hy; rw [neg_neg] at hy
    exact (h.through ⟨neg_le_neg hy.2.le, neg_lt_neg hy.1⟩).2.eq_of_nhds.trans (h.overlap hy)
  sound {i} _ hy := by
    cases i
    · have hd := in_mem hy
      exact h.inside.sound hd hn ((h.good t).tag_in hd).toSigns .rfl _
    · exact h.capSound hy hn
  small i := by
    have hk : (f t).κ < 1 := by price only [(h.good t).rate, (f t).t.bounds]
    cases i
    · rw [h.inner]; exact hk
    · rw [h.outer]; price only [hk, (h.good t).diagonal]
  diagonal := by rw [h.outer, h.inner]; exact (h.good t).diagonal

lemma bend (h : Fine n f) (k : ℕ∞) (t y) : Joint k (fun t => (f t).bend) t y := by
  have m : Continuous (fun t => (f t).margin) := (h.edge.sub h.d).div_const _
  have j : Joint k (fun t y => y + (f t).d) t y := joint_id.add (JointEst.param h.d)
  exact joint_fade
    ((JointEst.param h.edge).neg.add ((JointEst.param m).mul (JointEst.exp j)))
    joint_id
    (joint_const.add (JointEst.div j (JointEst.param m) (h.good t).margin_pos.ne'))

lemma capHigh (h : Fine (4*n) f) (hn : 10 ≤ n) (hy : y < -(f t).c) :
    Model.High n (fun t => (f t).cap) t y := by
  have hd := h.bend_mem hy
  have s1 : Reg (n+1) (fun t => (f t).sample) t y := by
    exact_mod_cast (h.outside.reg hd (n := n+1) (by omega)).comp (h.bend _ t y)
  have s := s1.lower le_self_add
  have z (k : ℕ∞) (a : ℝ) : Joint k (fun t y => y + (f t).d + a) t y :=
    (joint_id.add (JointEst.param h.d)).add joint_const
  have q : Joint (n+1) (fun t => (f t).fillQ) t y :=
    joint_fade (by dsimp [flat]; est; norm_num) s1.q (z _ _)
  have l : Joint n (fun _ y => (flat y).l) t y :=
    JointEst.div joint_const joint_id (by price only [hy, (h.good t).c])
  have g (v) : Joint n (fun t (z : ℝ × ℝ) => (f t).gate z.1) t (y, v) :=
    (joint_transition (z n 2)).comp joint_id.fst
  refine {
    q := q.of_le le_self_add
    l := joint_fade l s.l (z _ _)
    k := (JointEst.deriv q).neg
    field := fun v => (g v).mul (s.field v)
    wave := fun v j hj => ?_
  }
  have b : Joint n (fun t (z : ℝ × ℝ) => ((f t).bend z.1, z.2)) t (y, v) :=
    ((h.bend _ t y).comp joint_id.fst).prodMk joint_id.snd
  have w := (h.outside.wave hd (j := j) (by omega) (by omega) v).comp b
  exact ((g v).mul w).congr (.of_forall fun _ => cap_wave ..)

lemma model (h : Fine (4*n) f) (hn : 10 ≤ n) :
    Model.Family n (fun t => (f t).model) where
  room := hn
  law := h.laws (by omega)
  c i := by
    cases i
    · exact h.c
    · exact h.d.neg
  base i := by
    cases i
    · exact continuous_const
    · exact h.d.neg.sub continuous_const
  high {_ i} _ hy := by
    cases i
    · have hd := in_mem hy
      exact ⟨h.inside.reg hd (by omega), fun _ _ _ => h.inside.wave hd (by omega) (by omega) _⟩
    · exact h.capHigh hn hy

end Fine
end Shot

namespace Model
variable {n : ℕ}

/-- Two-horizon, two-center models in continuous families, with arbitrarily small
horizon rates and arbitrarily high finite regularity. -/
theorem build (hn : 10 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Family n g ∧
      (∀ t, (g t).rate .inner < ε) ∧ ∀ δ > 0, ∃ t, (g t).rate .inner < δ := by
  obtain ⟨_, h, b, i⟩ := Shot.build_fine (4*n) hε
  exact ⟨_, h.model hn, by simpa only [h.inner] using And.intro b i⟩

/-! ## Clocks and cylinder radius

We need to fit our metric to the two cylinders and punctured space.

* In areal gauge, first take the outgoing null coordinates
  `s + height_i(y)`, with s minus log areal radius and y the side
  radial coordinate (see `Implementation`).
* Tilt them to temporal clocks
  `s + clock_i(y) = s + height_i(y) + lag_i(y)`.
  The cylinder times are these clocks times dir, increasing into the future.
* Extend both clocks (`dial`) over **both** cylinders (except their axes),
  such that the difference of the two clocks goes from 0 to 1.5,
  with positive derivative in the inner orientation.
  Use this as the radius. This will give precisely the prescribed
  cylinder transition. Also normalize: radius 0.25 at each horizon
  in that cylinder's coordinates; Minkowski near the centers.

### Clocks
-/

def tilt (q : ℝ) :=
  let r := sqr (1-2*q)
  (r + r^2)⁻¹

lemma tilt_pos (q) : 0 < tilt q := by
  unfold tilt; dsimp only; rw [inv_pos]
  exact add_pos_of_pos_of_nonneg (sqr_pos _) (sq_nonneg _)

lemma tilt_spacelike (q) : 0 < 1 + q * tilt q := by
  rcases le_total 0 q with h | h
  · price only [h, tilt_pos q]
  · dsimp [tilt]
    have rp : 0 < sqr (1-2*q) + sqr (1-2*q)^2 := by price only [sqr_pos (1-2*q)]
    rw [← div_eq_mul_inv, add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ rp]
    price only [sqr_pos (1-2*q), sqr_sq (show 1 ≤ 1-2*q by price)]

lemma tilt_flat {y} (hy : y ≤ -20) :
    (flat y).l + tilt (flat y).q = -(y+1)⁻¹ := by
  have sq : sqr (1-2*(flat y).q) = -(y+1) := by
    price only [hy, Flat.q y, sqr_pos (1-2*(flat y).q),
      sqr_sq (show 1 ≤ 1-2*(flat y).q by rw [Flat.q]; price)]
  dsimp only [tilt]
  rw [sq, Flat.l]
  price +ideal

lemma joint_tilt {f : ℝ → ℝ → ℝ} {k : ℕ∞} {t y}
    (hf : Joint k f t y) :
    Joint k (fun t y => tilt (f t y)) t y := by
  dsimp [tilt]
  est_core
  exact ne_of_gt (add_pos_of_pos_of_nonneg (sqr_pos _) (sq_nonneg _))

variable (m : Model)

def speed (i : Side) (y : ℝ) := (m.st i y).l + tilt (m.st i y).q

/-- Outgoing null coordinate minus s. -/
def height (i : Side) (y : ℝ) :=
  -log (-(m.base i + 1)) + ∫ z in m.base i..y, (m.st i z).l

def lag (i : Side) (y : ℝ) := ∫ z in m.base i..y, tilt (m.st i z).q

/-- Clock minus s. -/
def clock (i : Side) (y : ℝ) := m.height i y + m.lag i y

def offset : Side → ℝ
  | .inner => 0
  | .outer => 1.5

def jump (i : Side) (y : ℝ) := offset i + (m.clock i y - m.clock i.other (-y))

lemma jump_other (i y) : m.jump i.other (-y) = 1.5 - m.jump i y := by
  rw [jump, jump, neg_neg, other_other]
  cases i <;> dsimp only [offset, Side.other] <;> ring

variable {m} {g : ℝ → Model} {i : Side} {y t : ℝ}

namespace Family

private lemma primitive (h : Family n g) {f : ℝ → ℝ → ℝ}
    (hy : y < (g t).top i) (hf : ∀ z < (g t).top i, Joint n f t z) :
    Joint n (fun t y => ∫ z in (g t).base i..y, f t z) t y ∧
      HasDerivAt (fun y => ∫ z in (g t).base i..y, f t z) (f t y) y := by
  have hs : uIcc ((g t).base i) y ⊆ Iio ((g t).top i) := fun z hz => by
    price only [hy, (h.law t).base_top i, between hz]
  have c : ContinuousOn (f t) (Iio ((g t).top i)) := fun z hz =>
    (hf z hz).contDiffAt.continuousAt.continuousWithinAt
  exact ⟨JointEst.integral (JointEst.param (h.base i)) joint_id
      (fun z hz => (hf z (hs hz)).comp joint_id.snd),
    intervalIntegral.integral_hasDerivAt_right ((c.mono hs).intervalIntegrable)
      (c.stronglyMeasurableAtFilter isOpen_Iio y hy) (c.continuousAt (gt_mem_nhds hy))⟩

lemma height (h : Family n g) (hy : y < (g t).top i) :
    Joint n (fun t => (g t).height i) t y ∧
      HasDerivAt ((g t).height i) ((g t).st i y).l y :=
  let a := h.primitive hy (fun _ hz => (h.reg hz).l)
  ⟨((JointEst.log ((JointEst.param (h.base i)).add joint_const).neg
    (by price only [(h.law t).base i])).neg).add a.1, a.2.const_add _⟩

lemma lag (h : Family n g) (hy : y < (g t).top i) :
    Joint n (fun t => (g t).lag i) t y ∧
      HasDerivAt ((g t).lag i) (tilt ((g t).st i y).q) y :=
  h.primitive hy (fun _ hz => joint_tilt (h.reg hz).q)

lemma clock (h : Family n g) (hy : y < (g t).top i) :
    Joint n (fun t => (g t).clock i) t y :=
  (h.height hy).1.add (h.lag hy).1

lemma jump (h : Family n g) (hy : y ∈ Ioo ((g t).c i) ((g t).top i)) :
    Joint n (fun t => (g t).jump i) t y :=
  joint_const.add ((h.clock hy.2).sub ((h.clock (both hy).2).comp joint_id.neg))

end Family

namespace Good

lemma dclock (h : m.Good) (hy : y < m.top i) :
    HasDerivAt (m.clock i) (m.speed i y) y :=
  (h.family.height (t := 0) hy).2.add (h.family.lag (t := 0) hy).2

lemma clock_base (h : m.Good) (hy : y ≤ m.base i) :
    m.clock i y = -log (-(y+1)) := by
  refine sub_eq_zero.mp (transport_zero
    (f := fun z => m.clock i z - -log (-(z+1))) (a := m.base i)
    (by simp [Model.clock, height, lag]) (fun z hz => ?_))
  rw [uIcc_of_ge hy] at hz
  have zc := hz.2.trans_lt (h.base_top i)
  have zl := hz.2.trans (h.base i).1
  have d := (((hasDerivAt_id' z).add_const 1).neg.log (by dsimp; price only [zl])).neg
  refine ((h.dclock zc).sub d).congr_deriv ?_
  rw [speed, h.flat i hz.2, tilt_flat zl, Pi.neg_apply, neg_div_neg_eq, one_div, sub_self]

lemma djump (h : m.Good) (hy : y ∈ Ioo (m.c i) (m.top i)) :
    HasDerivAt (m.jump i) ((m.st i y).q⁻¹ + 2*tilt (m.st i y).q) y := by
  refine (((h.dclock hy.2).sub
    ((h.dclock (both hy).2).comp y (hasDerivAt_id' y).neg)).const_add _).congr_deriv ?_
  unfold speed
  rw [h.rev hy, State.rev_q, State.rev_l, State.p]
  price +ideal only [(h.sound hy.2).right.mpr hy.1]

lemma jump_rising (h : m.Good) (hy : y ∈ Ioo (m.c i) (m.top i)) :
    Rising (m.jump i) y := by
  refine rising (h.djump hy) ?_
  price only [(h.sound hy.2).right.mpr hy.1, tilt_pos (m.st i y).q]

lemma jump_strict (h : m.Good) (i) :
    StrictMonoOn (m.jump i) (Ioo (m.c i) (m.top i)) :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ hy => (h.djump hy).continuousAt.continuousWithinAt)
    (fun _ hy => h.jump_rising (interior_subset hy))

/-- Clock difference has (at least) logarithmic blowup as we approach
the horizon. -/
lemma jump_low (h : m.Good) (i) (b : ℝ) :
    ∃ z ∈ Ioo (m.c i) (m.top i), m.jump i z < b := by
  have ev : ∀ᶠ z in 𝓝 (m.c i), z < m.top i ∧ -(m.st i z).k < 1 :=
    (eventually_lt_nhds (h.gap i)).and
      ((h.high (h.gap i)).k.contDiffAt.continuousAt.neg.eventually (gt_mem_nhds (h.small i)))
  obtain ⟨l, u, mem, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds ev
  let F z := m.jump i z - log (m.st i z).q
  have eq : ∀ᶠ z in 𝓝 (m.c i), (m.st i z).q < exp (b-F u) :=
    ((h.sound (h.gap i)).dq).continuousAt.eventually
      (gt_mem_nhds (by dsimp; rw [h.horizon]; exact exp_pos _))
  obtain ⟨z, hz, hzu, hq⟩ :=
    ((frequently_gt_nhds _).and_eventually ((eventually_mem_set.mpr hn).and eq)).exists
  have sm : F z ≤ F u := by
    apply advance hzu.2
    intro x hx
    obtain ⟨ht, hk⟩ := hs ⟨hzu.1.trans hx.1, hx.2⟩
    have hm : x ∈ Ioo (m.c i) (m.top i) := ⟨hz.trans_le hx.1, ht⟩
    have hp := (h.sound hm.2).right.mpr hm.1
    refine ⟨_, (h.djump hm).sub ((h.sound hm.2).dq.log hp.ne'), ?_⟩
    price only [hp, hk, tilt_pos (m.st i x).q]
  have hz' : z ∈ Ioo (m.c i) (m.top i) := ⟨hz, (hs hzu).1⟩
  have ql := (log_lt_iff_lt_exp ((h.sound hz'.2).right.mpr hz)).mpr hq
  exact ⟨z, hz', by unfold F at ql sm; price only [ql, sm]⟩

end Good

/-! ### The bed

A backup radius for use towards each center. Made by blending two
increasing affine functions for (negative) inverse radius; stays below
0.3 throughout the side domain.
-/

variable (m)

def runway (i : Side) (y : ℝ) :=
  fade (y+1) (-4 + (y - m.c i)/(2*(m.top i - m.base i + 1))) (y - m.base i + 1)

def bed (i : Side) (y : ℝ) := (-m.runway i y)⁻¹

variable {m}

namespace Laws

lemma runway_top (h : m.Laws) (hy : y < m.top i) :
    m.runway i y < -3.5 := by
  apply fade_lt <;> intro hz <;> price only [h.gap i, h.base i, hy, hz]

lemma bed_range (h : m.Laws) (hy : y < m.top i) :
    m.bed i y ∈ Ioo 0 0.3 := by
  unfold bed
  price only [h.runway_top hy]

lemma runway_rising (h : m.Laws) (i y) : Rising (m.runway i) y := by
  have d := hasDerivAt_id' y
  refine (rising (d.add_const 1) one_pos).fade ?_
    (rising ((d.sub_const _).add_const _) one_pos) ?_
  · exact rising (((d.sub_const _).div_const _).const_add _) (by price only [h.base_top i])
  · intro hw
    trans -5
    · price only [h.base i, hw]
    · price only [h.gap i, h.base_top i, hw]

lemma bed_rising (h : m.Laws) (hy : y < m.top i) : Rising (m.bed i) y := by
  have a := h.runway_rising i y
  have b := h.runway_top hy
  refine rising (a.has.neg.inv (by dsimp; price)) ?_
  rw [neg_neg, Pi.neg_apply]
  exact div_pos a (by price)

end Laws

lemma Family.bed (h : Family n g) (hy : y < (g t).top i) :
    Joint n (fun t => (g t).bed i) t y := by
  apply JointEst.inv _ (by price only [(h.law t).runway_top hy])
  unfold runway
  have hb := h.base i
  have hc := h.c i
  have hd := h.top i
  have hne : 2*((g t).top i - (g t).base i + 1) ≠ 0 := by price only [(h.law t).base_top i]
  est_core <;> assumption

/-! ### Clock extension

We keep the clocks side-by-side over the cylinder overlap; there
the radius is their difference plus offset (`jump`). Towards either
side we are free to discard/replace the opposite clock, and to
prescribe the radius independently instead.

The radius plan on a side is:

* `bed`, from that center through and just beyond the horizon;
* rise up to `jump` as jump crosses 0.3–0.4;
* `jump` itself for larger jump.

Thus going into that end we use radius equal to plan, keep our
clock, and infer the extended opposite clock via the radius relation.

In the code, directly define both extended clocks that way, then
radius by the relation. The plan is followed on a side from its center
through jump=1.1 (`follow`), i.e., in particular, anywhere we need that
cylinder (`Laws.near`). This gives us local formulas to prove regularity
and monotonicity of the radius (`Family.gauge`).
-/

variable (m)

/-- Radius plan as a function of bed and jump, past our horizon. -/
def ramp (b j : ℝ) := fade b j (10*j - 3)

def plan (i : Side) (y : ℝ) :=
  if m.c i < y then ramp (m.bed i y) (m.jump i y) else m.bed i y

/-- Extended clocks (still omitting s). Beyond our horizon simply
read our clock using the opposite side's radius plan. -/
def dial (i : Side) (y : ℝ) :=
  if m.c i < y then offset i.other + m.clock i.other (-y) - m.plan i.other (-y)
  else m.clock i y

/-- Actual radial coordinate: clock difference plus offset. -/
def radius (i : Side) (y : ℝ) := offset i + (m.dial i y - m.dial i.other (-y))

lemma radius_other (i y) : m.radius i.other (-y) = 1.5 - m.radius i y := by
  rw [radius, radius, neg_neg, other_other]
  cases i <;> dsimp only [offset, Side.other] <;> ring

variable {m}

/-- The plan is followed on this side. -/
lemma follow (hy : y < m.top i) (hs : m.c i < y → m.jump i y ≤ 1.1) :
    m.dial i y = m.clock i y ∧ m.radius i y = m.plan i y := by
  have hn : m.c i.other < -y := lt_neg.mp hy
  have e : m.dial i y = m.clock i y := by
    unfold dial
    split
    next hc =>
      have j := hs hc
      rw [plan, ite_eq_left hn, ramp, fade_right (by rw [jump_other]; price),
        jump, other_other, neg_neg]
      ring
    · rfl
  refine ⟨e, ?_⟩
  rw [radius, e, dial, ite_eq_left hn, other_other, neg_neg]
  ring

lemma bed_zone (hy : y < m.top i) (hs : m.c i < y → m.jump i y ≤ 0.3) :
    m.dial i y = m.clock i y ∧ m.radius i y = m.bed i y := by
  obtain ⟨e, e'⟩ := follow hy (fun hc => (hs hc).trans (by norm_num))
  rw [e', plan]
  exact ⟨e, ite_eq_right_iff.mpr (fun hc => fade_left (by price only [hs hc]))⟩

namespace Laws

lemma left_radius (h : m.Laws) (hy : y ≤ m.c i) : m.radius i y = m.bed i y :=
  (bed_zone (hy.trans_lt (h.gap _)) (fun hc => (hc.not_ge hy).elim)).2

lemma large (h : m.Laws) (hy : y < m.top i) (hr : 0.4 < m.radius i y) :
    m.c i < y ∧ 0.4 < m.jump i y := by
  have b : m.bed i y < 0.4 := (h.bed_range hy).2.trans (by norm_num)
  rcases le_or_gt y (m.c i) with hl | hl
  · rw [h.left_radius hl] at hr; exact (hr.not_ge b.le).elim
  refine ⟨hl, ?_⟩
  by_contra! hj
  have e := follow hy (fun _ => hj.trans (by norm_num))
  rw [e.2, plan, ite_eq_left hl] at hr
  exact (lt_irrefl _ (fade_lt (fun _ => b.trans hr) (fun _ => hj.trans_lt hr)))

/-- Our clock is used through cylinder radius 1.1 (excluded). -/
lemma near (h : m.Laws) (hr : m.radius i y < 1.1) :
    y < m.top i ∧ m.dial i y = m.clock i y := by
  rcases le_or_gt y (m.c i) with hy | hy
  · exact ⟨hy.trans_lt (h.gap _), ite_eq_right hy.not_gt⟩
  · obtain ⟨hx, hj⟩ := h.large (y := -y) (i := i.other)
      (by rw [top, other_other]; exact neg_lt_neg hy)
      (by rw [radius_other]; price)
    rw [jump_other] at hj
    have ht : y < m.top i := lt_neg.mp hx
    exact ⟨ht, (follow ht (fun _ => by price)).1⟩

lemma radius_h (h : m.Laws) (i) : m.radius i (m.c i) = 0.25 := by
  rw [h.left_radius le_rfl, bed, runway, fade_right (by price only [h.base i])]
  norm_num

lemma radius_base (h : m.Laws) (hy : y ≤ m.base i - 1) :
    m.radius i y = (-(y+1))⁻¹ := by
  rw [h.left_radius (by price only [hy, h.base i]), bed, runway, fade_left (by price)]

end Laws

/-- Global radial coordinate is increasing; clocks are smooth. -/
structure Gauge (n : ℕ) (g : ℝ → Model) (i : Side) (t y : ℝ) : Prop where
  dial : Joint n (fun t => (g t).dial i) t y
  radius : Joint n (fun t => (g t).radius i) t y
  rising : Rising ((g t).radius i) y

lemma Gauge.reflect (h : Gauge n g i.other t (-y)) : Gauge n g i t y := by
  have e : (fun t => (g t).radius i) = fun t z => 1.5 - (g t).radius i.other (-z) := by
    funext t z
    rw [radius_other, sub_sub_cancel]
  have r : Joint n (fun t => (g t).radius i) t y := by
    rw [e]; exact joint_const.sub (h.radius.comp joint_id.neg)
  refine ⟨?_, r, ?_⟩
  · refine ((r.sub (joint_const (y := offset i))).add (h.dial.comp joint_id.neg)).congr
      (.of_forall fun _ => ?_)
    simp only [Function.uncurry, Model.radius]
    ring
  · rw [congrFun e t]
    refine Radial.rising ((h.rising.has.comp y (hasDerivAt_id' y).neg).const_sub 1.5) ?_
    rw [mul_neg_one, neg_neg]; exact h.rising

namespace Family

/-- Use our clock and a local radius formula. -/
private lemma working (h : Family n g) (hy : y < (g t).top i) {r : ℝ → ℝ → ℝ}
    (hj : Joint n r t y) (hr : Rising (r t) y)
    (he : ∀ᶠ z in 𝓝 (t, y), (g z.1).dial i z.2 = (g z.1).clock i z.2 ∧
      (g z.1).radius i z.2 = r z.1 z.2) : Gauge n g i t y :=
  ⟨(h.clock hy).congr (he.mono fun _ => And.left), hj.congr (he.mono fun _ => And.right),
    hr.congr (((continuousAt_const.prodMk continuousAt_id).eventually he).mono fun _ => And.right)⟩

private lemma ev_jump (h : Family n g) (hy : y ∈ Ioo ((g t).c i) ((g t).top i))
    {a : ℝ} (hj : (g t).jump i y < a) :
    ∀ᶠ z in 𝓝 (t, y),
      z.2 ∈ Ioo ((g z.1).c i) ((g z.1).top i) ∧ (g z.1).jump i z.2 < a :=
  have c : ContinuousAt (fun z => (g z.1).c i) (t, y) :=
    ((h.c i).comp continuous_fst).continuousAt
  ((c.eventually_lt continuousAt_snd hy.1).and (h.ev hy.2)).and
    ((h.jump hy).continuousAt.eventually (gt_mem_nhds hj))

/-- At or below our horizon, `bed` works locally; the key point is uniformity
in nearby parameters. Use strict monotonicity and low jumps. -/
lemma gauge_left (h : Family n g) (hy : y ≤ (g t).c i) : Gauge n g i t y := by
  have hr := hy.trans_lt ((h.law t).gap i)
  refine h.working hr (h.bed hr) ((h.law t).bed_rising hr) ?_
  obtain ⟨x, hx, hj⟩ := (h.good t).jump_low i 0.3
  have a : ContinuousAt (fun z : ℝ × ℝ => (z.1, x)) (t, y) :=
    continuousAt_fst.prodMk continuousAt_const
  filter_upwards [a.eventually (h.ev_jump hx hj),
    continuousAt_snd.eventually (gt_mem_nhds (hy.trans_lt hx.1))] with z hz hl
  have ht := hl.trans hz.1.2
  exact bed_zone ht (fun hc => (((h.good _).jump_strict i ⟨hc, ht⟩ hz.1 hl).trans hz.2).le)

lemma gauge_mid (h : Family n g) (hy : y ∈ Ioo ((g t).c i) ((g t).top i))
    (hj : (g t).jump i y < 1.1) : Gauge n g i t y := by
  refine h.working hy.2 (r := fun t y => ramp ((g t).bed i y) ((g t).jump i y)) ?_ ?_ ?_
  · exact joint_fade (h.bed hy.2) (h.jump hy) ((joint_const.mul (h.jump hy)).sub joint_const)
  · have j := (h.good t).jump_rising hy
    exact ((h.law t).bed_rising hy.2).fade j
      (rising ((j.has.const_mul _).sub_const _) (mul_pos (by norm_num) j))
      (fun hz => by price only [hz, (h.law t).bed_range hy.2])
  · filter_upwards [h.ev_jump hy hj] with z hz
    have e := follow hz.1.2 (fun _ => hz.2.le)
    rwa [plan, ite_eq_left hz.1.1] at e

lemma gauge (h : Family n g) (i t y) : Gauge n g i t y := by
  rcases le_or_gt y ((g t).c i) with l | l
  · exact h.gauge_left l
  rcases le_or_gt ((g t).top i) y with u | u
  · exact (h.gauge_left (neg_le.mp u)).reflect
  rcases lt_or_ge ((g t).jump i y) 1.1 with j | j
  · exact h.gauge_mid ⟨l, u⟩ j
  · exact (h.gauge_mid (both ⟨l, u⟩) (by rw [jump_other]; price)).reflect

end Family

lemma Good.radius_strict (h : m.Good) (i) : StrictMono (m.radius i) :=
  strictMono_of_deriv_pos fun y => (h.family.gauge i 0 y).rising

lemma Good.radius_range (h : m.Good) (i y) : m.radius i y ∈ Ioo 0 1.5 := by
  have pos (i y) : 0 < m.radius i y := by
    refine lt_of_lt_of_le ?_ ((h.radius_strict i).monotone (min_le_left _ (m.c i)))
    rw [h.left_radius (min_le_right ..)]
    exact (h.bed_range ((min_le_right ..).trans_lt (h.gap _))).1
  exact ⟨pos i y, sub_pos.mp (by rw [← radius_other]; apply pos)⟩

/-! ## Punctured coordinates

Use inner orientations as global ones.
At s=0, record the global punctured coordinates (time T and radius L)
as functions of y. Their ratio is an alternative coordinate for y.
-/

variable (m)

/-- Convert between local and global y axes. -/
def axis (i : Side) (y : ℝ) := dir i * y

@[simp] lemma axis_inner (y) : axis .inner y = y := one_mul _
@[simp] lemma axis_outer (y) : axis .outer y = -y := neg_one_mul _
@[simp] lemma axis_axis (i y) : axis i (axis i y) = y := by cases i <;> simp
lemma axis_other (i y) : axis i.other y = -(axis i y) := by rw [axis, dir_other, neg_mul]; rfl

lemma axis_der (i y) : HasDerivAt (axis i) (dir i) y :=
  ((hasDerivAt_id' y).const_mul _).congr_deriv (mul_one _)

lemma axis_smooth (k) (i) : ContDiff ℝ k (axis i) :=
  contDiff_const.mul contDiff_id

lemma radius_outer (y) : m.radius .inner (-y) = 1.5 - m.radius .outer y :=
  m.radius_other .outer y

lemma dial_outer (y) : m.dial .inner (-y) = m.dial .outer y + (1.5 - m.radius .outer y) := by
  rw [radius, offset, Side.other]
  ring

def T (y : ℝ) := exp (-m.dial .inner y) * pt (m.radius .inner y)

def L (y : ℝ) := exp (-m.dial .inner y) * pr (m.radius .inner y)

def slope (y : ℝ) := m.T y / m.L y

lemma slope_eq : m.slope = fun y => ratio (m.radius .inner y) :=
  funext fun _ => mul_div_mul_left _ _ (exp_pos _).ne'

variable {m}

lemma Family.T (h : Family n g) (t y) : Joint n (fun t => (g t).T) t y :=
  let a := h.gauge .inner t y
  (JointEst.exp a.dial.neg).mul (a.radius.post (pt_cAt _ _))

lemma Family.L (h : Family n g) (t y) : Joint n (fun t => (g t).L) t y :=
  let a := h.gauge .inner t y
  (JointEst.exp a.dial.neg).mul (a.radius.post (pr_cAt _ _))

namespace Good

lemma L_pos (h : m.Good) (x) : 0 < m.L x :=
  let a := h.radius_range .inner x
  mul_pos (exp_pos _) (pr_pos a.1 a.2)

lemma slope_rising (h : m.Good) (x) : Rising m.slope x := by
  rw [slope_eq]
  have a := h.radius_range .inner x
  exact Rising.comp (ratio_deriv_pos a.1 a.2) (h.family.gauge .inner 0 x).rising

lemma slope_strict (h : m.Good) : StrictMono m.slope :=
  strictMono_of_deriv_pos h.slope_rising

lemma central (h : m.Good) (hr : m.radius i y ≤ 0.6) :
    m.T (axis i y) = -dir i * exp (-m.clock i y) ∧
    m.L (axis i y) = m.radius i y * exp (-m.clock i y) := by
  rw [Model.T, Model.L, ← (h.near (hr.trans_lt (by norm_num))).2]
  cases i
  · rw [axis_inner, dir, (polarLow hr).1, (polarLow hr).2]
    exact ⟨mul_comm .., mul_comm ..⟩
  · have a : 0.9 ≤ 1.5 - m.radius .outer y := by price
    rw [axis_outer, radius_outer, dial_outer, dir, (polarUp a).1, (polarUp a).2, ← mul_assoc,
      ← exp_add, sub_sub_cancel, neg_neg, one_mul, neg_add_rev, add_right_comm, neg_add_cancel,
      zero_add]
    exact ⟨rfl, mul_comm ..⟩

lemma slope_h (h : m.Good) (i) : m.slope (axis i (m.c i)) = -dir i * 4 := by
  obtain ⟨t, l⟩ := h.central (i := i) (by rw [h.radius_h]; norm_num)
  rw [Model.slope, t, l, h.radius_h]
  price +ideal only [exp_pos (-m.clock i (m.c i))]

lemma flat_TL (h : m.Good) (hy : y ≤ m.base i - 1) :
    m.T (axis i y) = axis i (y+1) ∧ m.L (axis i y) = 1 := by
  have b := h.base i
  have r := h.radius_base hy
  obtain ⟨t, l⟩ := h.central (i := i) (y := y) (by price)
  rw [t, l, r, h.clock_base (by price), neg_neg, exp_log (by price), axis]
  price +ideal

lemma slope_base (h : m.Good) (hy : y ≤ m.base i - 1) :
    m.slope (axis i y) = axis i (y+1) := by
  rw [Model.slope, (h.flat_TL hy).1, (h.flat_TL hy).2, div_one]

lemma slope_surj (h : m.Good) : Function.Surjective m.slope := by
  intro r
  let a := min (m.base .inner - 1) (r-1)
  let b := min (m.base .outer - 1) (-r-1)
  have c : Continuous m.slope := continuous_iff_continuousAt.mpr fun _ =>
    (Rising.has (h.slope_rising _)).continuousAt
  apply intermediate_value_univ (axis .inner a) (axis .outer b) c
  rw [h.slope_base (min_le_left ..), h.slope_base (min_le_left ..), axis_inner, axis_outer]
  price

end Good

def locate (m : Model) := Function.invFun m.slope

lemma Good.locate_slope (h : m.Good) (x) : m.locate (m.slope x) = x :=
  Function.leftInverse_invFun h.slope_strict.injective x

lemma Good.slope_locate (h : m.Good) (r) : m.slope (m.locate r) = r :=
  Function.rightInverse_invFun h.slope_surj r

lemma Family.slope (h : Family n g) (t y) : Joint n (fun t => (g t).slope) t y :=
  JointEst.div (h.T t y) (h.L t y) ((h.good t).L_pos y).ne'

lemma Family.locate (h : Family n g) (t r) : Joint n (fun t => (g t).locate) t r := by
  obtain ⟨x, rfl⟩ := (h.good t).slope_surj r
  obtain ⟨a, j, _, inv⟩ := (h.slope t x).inverse
    (by exact_mod_cast le_trans (by decide) h.room)
    (invertible_real (ne_of_gt ((h.good t).slope_rising x)))
  exact j.congr (inv.mono fun z hz =>
    ((h.good z.1).slope_strict.injective (((h.good _).slope_locate z.2).trans hz.symm)))

/-- Local y as a function of local radius. -/
def yAt (m : Model) : Side → ℝ → ℝ
  | .inner, r => m.locate (ratio r)
  | .outer, r => -m.locate (ratio (1.5-r))

namespace Good

variable {r : ℝ}

lemma radius_yAt (h : m.Good) (i) (hr : r ∈ Ioo 0 1.5) : m.radius i (m.yAt i r) = r := by
  have read (z) (hz : z ∈ Ioo 0 1.5) : m.radius .inner (m.locate (ratio z)) = z := by
    have e := h.slope_locate (ratio z)
    rw [slope_eq] at e
    exact strict_ratio.injOn (h.radius_range ..) hz e
  cases i
  · exact read r hr
  · rw [yAt, show Side.outer = Side.inner.other from rfl,
      radius_other, read _ (by price), sub_sub_cancel]

lemma yAt_radius (h : m.Good) (i y) : m.yAt i (m.radius i y) = y :=
  (h.radius_strict i).injective (h.radius_yAt i (h.radius_range i y))

lemma yAt (h : m.Good) (i) (hr : r ∈ Ioo 0 1.5) : CAt 3 (m.yAt i) r := by
  have j (x) : CAt 3 m.locate x :=
    ((h.family.locate 0 x).of_le (by norm_num)).contDiffAt
  cases i
  · exact (j _).comp _ (ratio_cAt _ hr)
  · exact ((j _).comp _ ((ratio_cAt (r := 1.5-r) _ (by price)).comp _
      (contDiffAt_const.sub contDiffAt_id))).neg

lemma yAt_rising (h : m.Good) (i) (hr : r ∈ Ioo 0 1.5) : Rising (m.yAt i) r :=
  let a := (h.family.gauge i 0 (m.yAt i r)).rising
  rising (HasDerivAt.of_local_left_inverse (h.yAt i hr).continuousAt a.has (ne_of_gt a)
    ((isOpen_Ioo.eventually_mem hr).mono fun _ => h.radius_yAt i)) (inv_pos.mpr a)

end Good

/-- Polar Jacobian scalar. -/
def delta (m : Model) (x : ℝ) := m.L x * deriv m.T x - m.T x * deriv m.L x

namespace Good

lemma delta_pos (h : m.Good) (x) : 0 < m.delta x := by
  have dt := ((h.family.T 0 x).contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have dl := ((h.family.L 0 x).contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have e : deriv m.slope x = m.delta x / m.L x ^ 2 := by
    rw [delta, mul_comm (m.L x)]
    exact (dt.div dl (h.L_pos x).ne').deriv
  exact (div_pos_iff_of_pos_right (pow_pos (h.L_pos x) 2)).mp (e ▸ h.slope_rising x)

lemma launch (h : m.Good) :
    m.locate 0 ∈ Ioo (m.c .inner) (-m.c .outer) ∧ m.T (m.locate 0) = 0 := by
  have hl := h.slope_h .inner
  have hr := h.slope_h .outer
  rw [axis_inner, dir] at hl
  rw [axis_outer, dir] at hr
  have z := h.slope_locate 0
  refine ⟨⟨h.slope_strict.lt_iff_lt.mp (by price),
    h.slope_strict.lt_iff_lt.mp (by price)⟩, ?_⟩
  rw [Model.slope] at z
  price only [z, h.L_pos (m.locate 0)]

end Good

/-! ## Scalar coefficients

Profiles for the global areal metric
`2Q ds² + 2(1-2P) ds dy - 2A dy² + dn²` (up to conformal factor).
On each side, Q=q, A=pl, and P=p or 1−p depending on orientation.

We can write the two null vectors as
`(-A,P)` and `(1,B)`, with `P B = Q` and `A B = 1 - P`.
Since A stays positive we just patch P,A first and define B,Q via
these relations.
-/

variable (m)

/-- Which side's domain to work on; here and later
we check independence of choice. -/
def pick (y : ℝ) : Side := if y < m.top .inner then .inner else .outer

def flip : Side → ℝ → ℝ
  | .inner, v => v
  | .outer, v => 1-v

def P (x : ℝ) :=
  let i := m.pick x
  flip i (m.st i (axis i x)).p

def A (x : ℝ) :=
  let i := m.pick x
  let s := m.st i (axis i x)
  s.p * s.l

def B (x : ℝ) := (1-m.P x)/m.A x

def Q (x : ℝ) := m.P x * m.B x

variable {m}

namespace Laws

lemma pick (h : m.Laws) (x) : axis (m.pick x) x < m.top (m.pick x) := by
  unfold Model.pick
  split
  · rwa [axis_inner]
  next hx =>
    rw [axis_outer]
    exact (neg_le.mp (not_lt.mp hx)).trans_lt (h.gap _)

lemma cover (h : m.Laws) (x) : ∃ i y, y < m.top i ∧ axis i y = x :=
  ⟨_, _, h.pick _, axis_axis ..⟩

lemma coeff (h : m.Laws) (hy : y < m.top i) :
    m.P (axis i y) = flip i (m.st i y).p ∧
    m.A (axis i y) = (m.st i y).p * (m.st i y).l := by
  dsimp only [P, A, Model.pick]
  cases i
  · rw [axis_inner, ite_eq_left hy, axis_inner]; exact ⟨rfl, rfl⟩
  rw [axis_outer]
  split
  next hz =>
    have hx : -y ∈ Ioo (m.c .inner) (m.top .inner) := ⟨lt_neg.mp hy, hz⟩
    have e : m.st .outer y = (m.st .inner (-y)).rev := by
      simpa only [neg_neg] using h.overlap hx
    have q := (h.sound hx.2).right.mpr hx.1
    rw [axis_inner, e, State.rev_l, State.rev_p q, State.p]
    dsimp only [flip]; price +ideal only [q]
  · rw [axis_outer, neg_neg]; exact ⟨rfl, rfl⟩

lemma A_pos (h : m.Laws) (x) : 0 < m.A x := by
  obtain ⟨i, y, hy, rfl⟩ := h.cover x
  rw [(h.coeff hy).2]
  exact mul_pos (h.sound hy).p (h.sound hy).l

lemma ab (h : m.Laws) (x) : m.A x * m.B x = 1 - m.P x :=
  mul_div_cancel₀ _ (h.A_pos x).ne'

lemma Q (h : m.Laws) (hy : y < m.top i) : m.Q (axis i y) = (m.st i y).q := by
  apply mul_left_cancel₀ (h.A_pos (axis i y)).ne'
  rw [Model.Q, mul_left_comm, h.ab, (h.coeff hy).1, (h.coeff hy).2, State.p]
  cases i <;> dsimp only [flip] <;> ring

lemma signs (h : m.Laws) (x) :
    ((0 < m.P x ↔ x < -m.c .outer) ∧ (m.P x = 0 ↔ x = -m.c .outer)) ∧
    ((0 < m.B x ↔ m.c .inner < x) ∧ (m.B x = 0 ↔ x = m.c .inner)) := by
  rw [B, div_pos_iff_of_pos_right (h.A_pos x), div_eq_zero_iff, or_iff_left (h.A_pos x).ne']
  obtain ⟨i, y, hy, rfl⟩ := h.cover x
  rw [(h.coeff hy).1]
  have s := h.sound hy
  have a := And.intro (iff_of_true s.p hy) (iff_of_false s.p.ne' hy.ne)
  have b : (0 < 1 - (m.st i y).p ↔ m.c i < y) ∧
      (1 - (m.st i y).p = 0 ↔ y = m.c i) := by
    rw [State.p, sub_sub_cancel, mul_pos_iff_of_pos_right s.l, mul_eq_zero, or_iff_left s.l.ne']
    exact ⟨s.right, s.zero⟩
  cases i
  · rw [axis_inner]; exact ⟨a, b⟩
  · rw [flip, sub_sub_cancel, axis_outer, neg_lt_neg_iff, neg_inj, lt_neg, neg_eq_iff_eq_neg]
    exact ⟨b, a⟩

lemma dq_side (h : m.Laws) (hy : y < m.top i) :
    HasDerivAt (fun z => m.Q (axis i z)) (-(m.st i y).k) y :=
  (h.sound hy).dq.congr_of_eventuallyEq ((eventually_lt_nhds hy).mono fun _ hz => h.Q hz)

lemma dq_axis (h : m.Laws) (hy : y < m.top i) :
    HasDerivAt m.Q (-(m.st i y).k * dir i) (axis i y) := by
  have q := h.dq_side hy
  rw [← axis_axis i y] at q
  simpa only [Function.comp_def, axis_axis] using q.comp (axis i y) (axis_der i (axis i y))

lemma deriv_Q_left (h : m.Laws) (hy : y ≤ m.c .inner) : 0 < deriv m.Q y := by
  have hx := hy.trans_lt (h.gap _)
  have e := (h.dq_axis hx).deriv
  rw [axis_inner, dir, mul_one] at e
  rw [e]
  exact neg_pos.mpr ((h.sound hx).slope hy)

lemma deriv_Q_horizon (h : m.Laws) (i) :
    deriv m.Q (axis i (m.c i)) = m.rate i * dir i :=
  (h.dq_axis (h.gap i)).deriv

lemma curvature (h : m.Laws) (hy : y < m.top .inner) :
    -4 ≤ deriv (deriv (fun x => -2*m.Q x)) y := by
  have e : deriv (fun x => -2*m.Q x) =ᶠ[𝓝 y] fun x => 2 * (m.st .inner x).k := by
    filter_upwards [gt_mem_nhds hy] with x hx
    have q := ((h.dq_axis hx).const_mul (-2)).deriv
    simpa only [axis_inner, dir, mul_one, neg_mul_neg] using q
  have ev := h.sound hy
  have ex := ev.exact' (.inl rfl)
  rw [e.deriv_eq, ((ev.dk (.inl rfl)).const_mul 2).deriv, ex.dk_eq]
  price only [ev.p, ev.l, ev.physical.c_nonneg]

end Laws

namespace Family

lemma coeff (h : Family n g) (t x) :
    Joint n (fun t => (g t).P) t x ∧ Joint n (fun t => (g t).A) t x := by
  let i := (g t).pick x
  have hx : axis i x < (g t).top i := (h.law t).pick x
  have ev : ∀ᶠ z in 𝓝 (t, x),
      let s := (g z.1).st i (axis i z.2)
      (g z.1).P z.2 = flip i s.p ∧ (g z.1).A z.2 = s.p * s.l := by
    filter_upwards [(continuousAt_fst.prodMk
      ((axis_der i x).continuousAt.comp continuousAt_snd)).eventually (h.ev hx)] with z hz
    simpa only [axis_axis] using (h.law z.1).coeff (y := axis i z.2) hz
  have r := (h.reg hx).comp (joint_const_param (axis_smooth _ i).contDiffAt)
  have c : ContDiff ℝ (n : ℕ∞) (flip i) := by
    cases i
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  exact ⟨(r.p.post' c).congr (ev.mono fun _ => And.left),
    (r.p.mul r.l).congr (ev.mono fun _ => And.right)⟩

lemma B (h : Family n g) (t x) : Joint n (fun t => (g t).B) t x :=
  let c := h.coeff t x
  JointEst.div (joint_const.sub c.1) c.2 ((h.law t).A_pos x).ne'

lemma Q (h : Family n g) (t x) : Joint n (fun t => (g t).Q) t x :=
  (h.coeff t x).1.mul (h.B t x)

end Family
end Model

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

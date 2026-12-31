module

public import OAI.MathematicalPhysics.NewtonianGravity.One.SD.Rays
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Free flight up to a stop (Paper I SD.2)

We'll work on the interval [τ,T] in a shifted time coordinate, τ
being the launch time. We assume we've stopped if a site distance
has come down to a threshold d. More precisely: up to the candidate
stop we assume all distances ≥ d and the binary separation ≤ d/4.

Here we get small velocity errors, protect the sibling and outsider
edges and the binary, and reduce to proving there is no stop on a
cross edge. The fixed context for this is a `Stage`.

In the second part of this file we look at how angular momentum
transfers, and reduce to a specific `Scenario` (two adjacent hits).
This is to be ruled out, in `Impulse`.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SD

open Set Ul Scale
open scoped Gauge
open Site (A B C D)

/-- Unordered endpoints of a cross edge. -/
def Ends (i : Edge) (a b : Vertex) : Prop :=
  a = i.src ∧ b = i.dst ∨ a = i.dst ∧ b = i.src

class Stage [World] [Scale] where
  ι : Type
  [finite : Fintype ι]
  m : Mass ι
  s : Sites m Bool
  arc : UArc m 3
  energy : arc.energy ≺ 1
  τ : K
  T : K
  H : K
  d : K
  start : Launch g L s (arc.q τ) (arc.v τ) τ H
  order : τ ≤ T
  duration : T - τ ≤ H
  valid : Icc τ T ⊆ arc.I
  small : d ≺ τ
  certified : Certificate (ray s (arc.q τ) (arc.v τ)) τ⁻¹ (coef s) d
  within (t) : t ∈ Icc τ T → s.Margin d (arc.q t) (· ≤ ·)

namespace Stage
attribute [implicit_reducible] finite
attribute [scoped instance] finite

section
variable [World] [Scale] [Stage]

abbrev I := Icc τ T

def side (a b : Vertex) (t : K) := s.uedge a b (arc.q t)

def R : Edge → Ray := ray s (arc.q τ) (arc.v τ)

def y (i : Edge) (t : K) := side i.src i.dst t

def dy (i : Edge) (t : K) := disp s (arc.v t) i

def ddy (i : Edge) (t : K) := disp s (m.ua (arc.q t)) i

def e := τ⁻¹

/-! ## Basic bounds -/

variable {t : K}

lemma cert : Certificate R e (coef s) d := certified

lemma positive : 0 < d := cert.pos
lemma high : 1 ≺ d := cert.large

lemma first : τ ∈ I := ⟨le_rfl, order⟩
lemma last : T ∈ I := ⟨order, le_rfl⟩

lemma pos (ht : t ∈ I) : 0 < t := start.pos.trans_le ht.1
lemma lower (ht : t ∈ I) : τ ≼ t := g.of_le start.pos.le ht.1
lemma large (ht : t ∈ I) : 1 ≺ t := start.large.trans_le (lower ht)

lemma upper (ht : t ∈ I) : t ≼ L := by
  trop [start.upper, start.horizon, duration, order, ht.2, pos ht]

lemma side_lb (ht : t ∈ I) {a b : Vertex} (hne : a ≠ b) :
    d ≤ un (side a b t) :=
  (within _ ht).2 _ _ hne

lemma earlier_event (ht : t ∈ I) {u : K} (hu : u ∈ Icc τ t) : u ∈ I :=
  ⟨hu.1, hu.2.trans ht.2⟩

lemma clear (ht : t ∈ I) : s.Clear (arc.q t) :=
  (within t ht).clear arc (valid ht)

lemma drift (ht : t ∈ I) (a) : un (s.upos a (arc.v t) - s.upos a (arc.v τ)) ≺ 1 := by
  have h (u) (hu : u ∈ uIcc τ t) := within u (by
    rw [uIcc_of_le ht.1] at hu
    exact earlier_event ht hu)
  trop [s.variation arc (valid first) (valid ht) positive h a, high]

lemma drift_side (ht : t ∈ I) (a b) :
    un (s.uedge a b (arc.v t) - s.uedge a b (arc.v τ)) ≺ 1 := by
  vtrop <Sites.uedge> [drift ht a, drift ht b]

private lemma binary_fine (ht : t ∈ I) :
    un (s.ux (arc.q t)) ≼₀ 1 / (un (s.uY (arc.v τ)))^2 := by
  utrop <Sites.uY> [energy, start.speed, drift_side ht A B, s.uY_bound (arc.v t),
    (clear ht).speed_arc arc (valid ht)]

lemma binary (ht : t ∈ I) : un (s.ux (arc.q t)) ≼ 1 := by
  trop [binary_fine ht, start.speed]

lemma linear_error (ht : t ∈ I) (a b) :
    ∃ u ∈ Icc τ t,
      un (side a b t - side a b τ - (t - τ) • s.uedge a b (arc.v τ))
        ≼ t * un (s.uedge a b (arc.v u) - s.uedge a b (arc.v τ)) := by
  obtain ⟨u, hu, h⟩ := umvt_sub (side a b) (s.uedge a b (arc.v τ)) ht.1
  specialize h ((arc.deriv_q (valid (earlier_event ht hu))).uedge s a b)
  exact ⟨u, hu, by trop [h, lower ht]⟩

lemma linear (ht : t ∈ I) (a b) :
    un (side a b t - side a b τ - (t - τ) • s.uedge a b (arc.v τ)) ≺ t := by
  obtain ⟨u, hu, h⟩ := linear_error ht a b
  trop [h, drift_side (earlier_event ht hu) a b, pos ht]

private lemma ab_fine (ht : t ∈ I) :
    un (side A B t) ≍₀ t * un (s.uY (arc.v τ)) := by
  vtrop <Sites.uY, side> [linear ht A B, start.align, start.speed, large ht]
    via [t • s.uY (arc.v τ)]

lemma ab (ht : t ∈ I) : un (side A B t) ≍* t := by
  trop [ab_fine ht, start.speed]

lemma cd (ht : t ∈ I) : un (side C D t) ≍* L := by
  have miss := start.miss (t - τ) ⟨sub_nonneg.mpr ht.1,
    (sub_le_sub_right ht.2 _).trans duration⟩
  vtrop <side> [linear ht C D, upper ht, miss]

lemma safe : Safe g s (arc.q τ) (arc.v τ) (arc.q T) where
  far a b h := by
    have hn : a ≠ b := mt (congrArg _) h
    utrop <side> [side_lb last hn, high, positive]
  gap := by
    utrop <side, Sites.uY> [ab_fine first, ab_fine last, order, start.pos]
  bin := binary_fine last

private lemma improve (hy : ∀ i, d < un (y i T)) :
    s.Margin d (arc.q T) (· < ·) := by
  refine ⟨by trop [binary last, high, positive],
    pairs (fun a b => d < un (side a b T)) ?_ ?_ ?_ hy⟩
  · intro a b
    unfold side
    rw [s.uedge_swap _ a b, un_neg]
    exact id
  · trop [ab last, lower last, small]
  · trop [cd last, start.upper, small]

/-!
# Close passages and angular momentum transfer (Paper I SD.2–3)

Within our stage:

* Relative to its ray each cross edge has small error compared to
  clock time.
* A **hit** on an edge means its size is negligible on this same
  scale. There's no need to find a minimizing time. Fast edges at
  hit are coming through longitudinally; hit times are essentially
  unique for these edges. Adjacent hits must be well-separated,
  and the earlier one fast.
* We use an auxiliary charge (change of parameter) that lets us
  account for integration over any interval by a single time
  (Cauchy mean value theorem). Effectively we only have to bound a
  derivative at this time times a width. And width is controlled
  **both** by clock time and **by distance on any fast edge**, all
  up to gauge factors.
* Now if a hit edge has had significant change of angular momentum,
  we can charge this to one adjacent hit. As in the paper, it is
  important here to control the full angular momentum to avoid
  internal torques.
* With the width certificate at our threshold d, we can now
  classify would-be stops (`Scenario`). If stopping on j, charge
  back to a hit on i. Both must be among the (at most) two small
  edges: otherwise the transfer would be too small to explain
  the lost angular momentum on j.
* Define time U cutting just after i's hit. Up to U, little
  interference with i's angular momentum; after U, little with j's.
  So it remains to compute the impulse on j through time U.
  And we also get that the two widths have small product, putting us
  in precisely the regime for the certificate's prediction margin.

This uses one global choice of stopping threshold between certain
scales of the ray data. It allows us to look at the stopping edge
directly, as opposed to analyzing and ordering all possible hits.
-/

variable {u : K} {i j : Edge}

/-! ## Basic motion of cross edges -/

lemma deriv_y (ht : t ∈ I) (i) : UDeriv (y i) (dy i t) t :=
  (arc.deriv_q (valid ht)).uedge s _ _

lemma deriv_dy (ht : t ∈ I) (i) : UDeriv (dy i) (ddy i t) t :=
  (arc.deriv_v (valid ht)).uedge s _ _

lemma dy_first (i) : dy i τ = (R i).v := rfl

lemma radius (i) : τ ≼ (R i).r := start.radius _

lemma radius_pos (i) : 0 < (R i).r := by
  trop [radius i, start.pos, (R i).r_nonneg]

lemma n_unit (i) : un (R i).n = 1 := (R i).un_n (radius_pos i)

lemma v_bound (i) : un (R i).v ≼ 1 := start.velocity i

lemma dy_change (ht : t ∈ I) (i) : un (dy i t - (R i).v) ≺ 1 :=
  drift_side ht _ _

lemma dy_bound (ht : t ∈ I) (i) : un (dy i t) ≼ 1 := by
  trop [dy_change ht i, v_bound i]

lemma y_lower (ht : t ∈ I) (i) : d ≤ un (y i t) := side_lb ht i.ne

lemma y_large (ht : t ∈ I) (i) : 1 ≺ un (y i t) := by
  trop [y_lower ht i, high, positive]

lemma initial (i) : un (y i τ - ((R i).x + τ • (R i).v)) ≼ 1 :=
  start.error i

lemma straight (ht : t ∈ I) (i) : un (y i t - ((R i).x + t • (R i).v)) ≺ t := by
  have h : un (y i t - y i τ - (t - τ) • (R i).v) ≺ t := linear ht _ _
  vtrop [initial i, h, large ht]

lemma y_upper (ht : t ∈ I) (i) : un (y i t) ≼ (R i).r + t := by
  trop [straight ht i, pos ht, (R i).un_x, v_bound i]

lemma radius_upper (i) : (R i).r ≼ Scale.L :=
  ((start.length i).1.mono bot_le).trans (start.bound i)

/-! ## Hit geometry -/

structure Hit (i : Edge) (t : K) : Prop where
  mem : t ∈ I
  tiny : un (y i t) ≺ t

def Fast (i : Edge) : Prop := 1 ≼ un (R i).v

lemma Hit.pred (hi : Hit i t) : un ((R i).x + t • (R i).v) ≺ t := by
  trop [hi.tiny, straight hi.mem i]

lemma Hit.time (hi : Hit i t) (hf : Fast i) : t ≍* (R i).r := by
  utrop <Fast> [hi.pred, hf, v_bound i, (R i).un_x]

lemma Hit.unique (hi : Hit i t) (hf : Fast i) (hj : Hit i u) : u - t ≺ t := by
  vtrop <Fast> [hi.pred, hj.pred, hi.time hf, hj.time hf, hf] via [(u - t) • (R i).v]

lemma Hit.through (hi : Hit i t) : (R i).r + t * (R i).l ≺ t := by
  have proj : (R i).r + t * (R i).l = inn (R i).n ((R i).x + t • (R i).v) := by
    rw [← (R i).smul_n]
    unfold Ray.l
    uvector [(R i).inn_n (radius_pos i)]
  trop [proj, n_unit i, hi.pred]

lemma Hit.inbound (hi : Hit i t) (hf : Fast i) : (R i).l < 0 ∧ (R i).l ≍* 1 := by
  trop [hi.through, hi.time hf, pos hi.mem, radius_pos i]

private lemma left_le (ht : t ∈ I) {a b : Bool} (hne : a ≠ b) :
    t ≼ un (side (.inl a) (.inl b) t) := by
  cases a <;> cases b
  · exact (hne rfl).elim
  · exact (ab ht).2
  · unfold side; rw [s.uedge_swap, un_neg]; exact (ab ht).2
  · exact (hne rfl).elim

private lemma right_le (ht : t ∈ I) {a b : Bool} (hne : a ≠ b) :
    t ≼ un (side (.inr a) (.inr b) t) := by
  have le := (upper ht).trans (cd ht).2
  cases a <;> cases b
  · exact (hne rfl).elim
  · exact le
  · unfold side; rw [s.uedge_swap, un_neg]; exact le
  · exact (hne rfl).elim

private lemma adjacent_sep (adj : Adj i j) (ht : t ∈ I) :
    t ≼ un (y i t - y j t) := by
  unfold y side Sites.uedge
  rcases adj with ⟨e, hn⟩ | ⟨hn, e⟩
  · rw [e, sub_sub_sub_cancel_right]
    exact right_le ht (mt (congrArg Sum.inr) hn.symm)
  · rw [e, sub_sub_sub_cancel_left]
    exact left_le ht (mt (congrArg Sum.inl) hn)

/-- Adjacent hits. We don't need a literal ordering of times: if the
times are comparable, this applies both ways. -/
lemma adjacent (adj : Adj i j) (hi : Hit i t) (hj : Hit j u) (h : t ≼ u) :
    Fast i ∧ t ≼ (R j).r ∧ u ≼ u - t := by
  -- i's ray nearly passes through zero at t but can't do so at u.
  have far : u ≼ un ((R i).x + u • (R i).v) := by
    trop [adjacent_sep adj hj.mem, hj.tiny, straight hj.mem i]
  have both : Fast i ∧ u ≼ u - t := by
    vtrop <Fast> [hi.pred, h, far, v_bound i] via [(u - t) • (R i).v]
  -- Conversely j's ray can't nearly vanish at t; so it must
  -- start at distance at least on the scale of t.
  have other : t ≼ un ((R j).x + t • (R j).v) := by
    trop [adjacent_sep adj hi.mem, hi.tiny, straight hi.mem j]
  exact ⟨both.1, by trop [other, h, hj.pred, (R j).un_x], both.2⟩

/-- Any small side comes from a hit cross edge. -/
lemma small_side (ht : t ∈ I) {a b : Vertex} (hne : a ≠ b)
    (h : un (side a b t) ≺ t) :
    ∃ i, Ends i a b ∧
      un (side a b t) = un (y i t) ∧ Hit i t := by
  rcases a with a | a <;> rcases b with b | b
  · exact (h.not_ge (left_le ht (mt (congrArg Sum.inl) hne))).elim
  · exact ⟨(a, b), .inl ⟨rfl, rfl⟩, rfl, ht, h⟩
  · have e : un (side (.inr a) (.inl b) t) = un (y (b, a) t) := by
      unfold side
      rw [s.uedge_swap, un_neg]
      rfl
    rw [e] at h
    exact ⟨(b, a), .inr ⟨rfl, rfl⟩, e, ht, h⟩
  · exact (h.not_ge (right_le ht (mt (congrArg Sum.inr) hne))).elim

/-! ## The charge -/

private def arsinh (x : K) := std Real.arsinh x

omit [Stage] in
private lemma arsinh_bound {x : K} (h : x ≼ Scale.L) : arsinh x ≼ 1 := by
  have upper {y : K} (hy : y ≼ Scale.L) : arsinh y ≤ 2 * log Scale.L := by
    have e : exp (arsinh y) = y + sqrt (1 + y^2) := by
      unfold arsinh; transfer; exact Real.exp_arsinh _
    have le : exp (arsinh y) ≤ (Scale.L)^2 := by trop [e, hy, Scale.large]
    transfer [le]
    intro le
    have hl := Real.log_le_log (Real.exp_pos _) le
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl
  have neg : arsinh (-x) = -arsinh x := by
    unfold arsinh; transfer; exact Real.arsinh_neg _
  trop [upper h, upper (show -x ≼ Scale.L by trop [h]), neg, Scale.log_le]

omit [Stage] [Scale] in
private lemma deriv_arsinh (x : K) :
    UDeriv arsinh (sqrt (1 + x^2))⁻¹ x := by
  unfold arsinh
  transfer
  exact ⟨trivial, Real.hasDerivAt_arsinh _⟩

private structure Controls (p r : K → K) (edges : Set Edge) (t : K) : Prop where
  deriv : UDeriv p (r t) t
  bound : p t ≼ 1
  pos : 0 < r t
  time : (r t)⁻¹ ≼ t
  fast (i : Edge) : i ∈ edges → (r t)⁻¹ ≼ un (y i t)

/-- Add the arsinh of the displacement projected against an initial
velocity. On a fast edge the speed in this projection stays of order
one, so the derivative contributes at least inverse distance. -/
private lemma control (edges : Set Edge) (fast : ∀ i ∈ edges, Fast i) :
    ∃ r p, ∀ t ∈ I, Controls p r edges t := by
  induction edges, edges.toFinite using Set.Finite.induction_on with
  | empty =>
    refine ⟨fun t => (sqrt (1 + t^2))⁻¹, arsinh, fun t ht =>
      ⟨deriv_arsinh _, arsinh_bound (upper ht), by trop, by trop [large ht], by simp⟩⟩
  | @insert i edges _ _ ih =>
    obtain ⟨r, p, hr⟩ := ih fun k hk => fast k (.inr hk)
    let x (t) := inn (R i).v (y i t)
    let z (t) := inn (R i).v (dy i t)
    let r' (t) := r t + z t * (sqrt (1 + (x t)^2))⁻¹
    refine ⟨r', fun t => p t + arsinh (x t), fun t ht => ?_⟩
    have h := hr t ht
    have dx : UDeriv x (z t) t := by
      apply ((UDeriv.const (R i).v).inn (deriv_y ht i)).congr
      unfold z
      uvector
    have ax : arsinh (x t) ≼ 1 := by
      apply arsinh_bound
      utrop [v_bound i, y_upper ht i, radius_upper i, upper ht]
    have dz : z t - (un (R i).v)^2 = inn (R i).v (dy i t - (R i).v) := by
      unfold z
      uvector [inn_self (R i).v]
    have vz : 0 < z t ∧ 1 ≼ z t := by
      utrop <Fast> [dz, fast i (by simp), dy_change ht i]
    have inc : 0 < r' t ∧ (r' t)⁻¹ ≼ (r t)⁻¹ ∧ (r' t)⁻¹ ≼ sqrt (1 + (x t)^2) := by
      unfold r'
      trop [vz, h.pos]
    refine ⟨h.deriv.add ((deriv_arsinh _).comp dx), h.bound.add ax,
      inc.1, inc.2.1.trans h.time, ?_⟩
    intro k hk
    rcases hk with rfl | hk
    · exact inc.2.2.trans (by utrop [v_bound k, y_large ht k])
    · exact inc.2.1.trans (h.fast k hk)

private lemma control_all : ∃ r p, ∀ t ∈ I, Controls p r {i | Fast i} t :=
  control _ fun _ h => h

/-- The width at t for mean-value estimates. -/
@[no_expose] def width (t : K) : K := (control_all.choose t)⁻¹

lemma width_time (ht : t ∈ I) : width t ≼ t :=
  (control_all.choose_spec.choose_spec _ ht).time

lemma width_dist (ht : t ∈ I) (hf : Fast i) : width t ≼ un (y i t) :=
  (control_all.choose_spec.choose_spec _ ht).fast _ hf

/-- Mean value with our chosen charge parameter. -/
lemma charge (F : K → E) {a b} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ v, UDeriv F v t → un (F b - F a) ≼ width t * un v := by
  obtain ⟨p, h⟩ := control_all.choose_spec
  obtain ⟨t, ht, mv⟩ := umvt F p hab
  refine ⟨t, ht, fun v hv => ?_⟩
  have c := h t (Icc_subset_Icc ha.1 hb.2 ht)
  unfold width
  trop [mv hv c.deriv, c.pos, (h _ ha).bound, (h _ hb).bound]

/-! ## Angular momentum -/

/-- Orbital angular momentum divided by reduced mass and root length. -/
def ℓ (i : Edge) (t : K) := (R i).r⁻¹ • (y i t ×ₚ dy i t)

lemma ℓ_bound (ht : t ∈ I) (i) : un (ℓ i t) ≼ un (y i t) / (R i).r := by
  utrop <ℓ> [dy_bound ht i]

lemma ℓ_initial (i) : un (ℓ i τ - (R i).J) ≼ e := by
  have eq : ℓ i τ - (R i).J =
      (R i).r⁻¹ • ((y i τ - ((R i).x + τ • (R i).v)) ×ₚ (R i).v) := by
    rw [ℓ, Ray.J, dy_first, ← (R i).smul_n]
    uvector [radius_pos i, @wedge_swap 3]
  rw [eq]
  utrop <e> [initial i, v_bound i, radius i, start.pos]

/-- Full version. -/
private def full (i : Edge) (t : K) : E :=
  (R i).r⁻¹ • s.moment i.src i.dst (arc.z t)

private lemma spin (ht : t ∈ I) (i) : un (full i t - ℓ i t) ≼ e := by
  have correction : un (s.moment i.src i.dst (arc.z t) - y i t ×ₚ dy i t) ≼₀
      un (s.ux (arc.q t)) * un (s.ux (arc.v t)) := s.moment_sub i.ne _
  rw [full, ℓ, ← smul_sub]
  utrop <e> [correction, (clear ht).speed_arc arc (valid ht), s.ux_bound (arc.v t),
    energy, binary ht, radius i, start.pos]

private lemma full_diff_bound (i) {a b} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∃ v k, (v = i.src ∨ v = i.dst) ∧ i.src ≠ k ∧ i.dst ≠ k ∧
      un (full i b - full i a) ≼
        width t * un (y i t) / ((R i).r * (un (side v k t))^2) := by
  obtain ⟨t, ht, mv⟩ := charge (full i) ha hb hab
  have mem := Icc_subset_Icc ha.1 hb.2 ht
  have h := mv _ ((s.deriv_moment arc (valid mem) _ _).const_smul _)
  obtain ⟨v, k, hv, hn, hn', cost⟩ := (clear mem).torque_bound i.ne
  refine ⟨t, ht, v, k, hv, hn, hn', ?_⟩
  utrop <y, side> [cost, h]

omit [World] [Scale] [Stage] in
private lemma adj_of_side {v k : Vertex} (hv : v = i.src ∨ v = i.dst)
    (hne : i.src ≠ k) (hne' : i.dst ≠ k)
    (hj : Ends j v k) :
    Adj i j := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with h | h
  · exact .inl ⟨h.symm, hne'⟩
  · cases h
  · cases h
  · exact .inr ⟨hne, h.symm⟩

/-- Angular momentum change on an edge that gets a hit. Applies all
the way from launch to hit and even a little beyond.

If the change on a subinterval is significant, there's an adjacent hit
within the subinterval, with the change bounded by inverse distance there. -/
lemma transfer_hit (hi : Hit i u) {a b} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) (hbu : b ≼ u)
    (big : e ≺ un (ℓ i b - ℓ i a)) :
    ∃ t ∈ Icc a b, ∃ j, Adj i j ∧ Hit j t ∧
      un (ℓ i b - ℓ i a) ≼ (un (y j t))⁻¹ := by
  have full_ge : un (ℓ i b - ℓ i a) ≼ un (full i b - full i a) := by
    vtrop [spin ha i, spin hb i, big]
  obtain ⟨t, ht, v, k, hv, hn, hn', cost⟩ := full_diff_bound i ha hb hab
  have mem := Icc_subset_Icc ha.1 hb.2 ht
  have short : un (side v k t) ≺ t := by
    utrop <e> [big.trans_le (full_ge.trans cost), width_time mem, y_upper mem i,
      lower mem, radius i, start.pos]
  have ne : v ≠ k := hv.elim (fun h => h.symm ▸ hn) (fun h => h.symm ▸ hn')
  obtain ⟨j, vertices, dist, hj⟩ := small_side mem ne short
  have adj := adj_of_side hv hn hn' vertices
  obtain ⟨fast, le, -⟩ := adjacent adj.symm hj hi ((Scale.g.of_le (pos mem).le ht.2).trans hbu)
  exact ⟨t, ht, j, adj, hj, by
    trop [full_ge.trans cost, dist, width_dist mem fast, y_upper mem i, le]⟩

/-! ## Reduction to a single deflection -/

/-- Error scale for coarse torque transfer. -/
def noise := d * e

lemma base : e ≺ noise ∧ 0 < noise := by
  utrop <noise, e> [positive, high, start.pos]

def Small (i : Edge) : Prop := (R i).w ≼ d⁻¹

/-- A hit on an edge that isn't small does not get very close.
Use the threshold d on every edge in the torque transfer estimate. -/
private lemma ordinary_hit (hi : Hit i u) (h : ¬ Small i) :
    (un (y i u))⁻¹ ≼ noise := by
  have near : un (ℓ i u - ℓ i τ) ≼ d⁻¹ := by
    rcases Scale.g.le_or_gt (un (ℓ i u - ℓ i τ)) e with he | big
    · utrop <e> [he, small, positive]
    obtain ⟨t, _, j, _, hj, cost⟩ :=
      transfer_hit hi first hi.mem hi.mem.1 (.refl ..) big
    trop [cost, y_lower hj.mem j, positive]
  have diff : un (ℓ i u - (R i).J) ≼ d⁻¹ := by
    vtrop <e> [near, ℓ_initial i, small, positive]
  utrop <Small, noise, e> [h, diff, ℓ_bound hi.mem i, (R i).un_J, radius i, start.pos, high]

private lemma quiet (hi : Hit i u) {a b} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) (hbu : b ≼ u)
    (none : ∀ t ∈ Icc a b, ∀ j, i ≠ j → Hit j t → ¬ Small j) :
    un (ℓ i b - ℓ i a) ≼ noise := by
  rcases Scale.g.le_or_gt (un (ℓ i b - ℓ i a)) e with he | big
  · exact he.trans base.1.le
  obtain ⟨t, ht, j, adj, hj, cost⟩ := transfer_hit hi ha hb hab hbu big
  exact cost.trans (ordinary_hit hj (none t ht j adj.ne hj))

private lemma stop_info (stop : un (y j T) ≤ d) :
    Hit j T ∧ un (ℓ j T) ≼ noise :=
  ⟨⟨last, by trop [stop, small, lower last]⟩,
    by utrop <noise, e> [stop, ℓ_bound last j, radius j, start.pos]⟩

lemma wide (i) : noise ≺ (R i).w := cert.wide i

end

/-- Putative stop on j; transfer from i. -/
class Scenario [World] [Scale] [Stage] where
  i : Edge
  j : Edge
  adj : Adj i j
  stop : un (y j T) ≤ d
  t₀ : K
  hit : Hit i t₀
  cost : (R j).w ≼ (un (y i t₀))⁻¹

variable [World] [Scale] [Stage]

/-- If strict separation fails, we're in the two-hit Scenario. -/
lemma alternative : s.Margin d (arc.q T) (· < ·) ∨ Nonempty Scenario := by
  by_cases hy : ∀ i, d < un (y i T)
  · exact .inl (improve hy)
  right
  obtain ⟨j, stop⟩ := not_forall.mp hy
  rw [not_lt] at stop
  obtain ⟨hj, low⟩ := stop_info stop
  have drop : (R j).w ≼ un (ℓ j T - ℓ j τ) := by
    trop [ℓ_initial j, (R j).un_J, base.1, low, wide j]
  obtain ⟨t, _, i, adj, hi, cost⟩ := transfer_hit hj first last order (.refl ..)
    (base.1.trans ((wide j).trans_le drop))
  exact ⟨⟨i, j, adj.symm, stop, t, hi, drop.trans cost⟩⟩

namespace Scenario

variable [Scenario] {t : K}

lemma stop_hit : Hit j T := (stop_info stop).1

private lemma geometry : Fast i ∧ t₀ ≼ (R j).r ∧ T ≼ T - t₀ :=
  adjacent adj hit stop_hit (Scale.g.of_le (pos hit.mem).le hit.mem.2)

lemma fast : Fast i := geometry.1

lemma t₀_radius : t₀ ≍* (R i).r := hit.time fast

lemma radius_le : (R i).r ≼ (R j).r := t₀_radius.2.trans geometry.2.1

lemma small_j : Small j := by
  utrop <Small> [cost, y_lower hit.mem i, positive]

/-- Time just beyond the hit on i, still safely before the stop. -/
def U := t₀ + min t₀ (T - t₀) / 16

private lemma timing : t₀ ≤ U ∧ U ≤ T ∧ U ≼ t₀ ∧ t₀ ≼ U - t₀ ∧ T ≼ T - U := by
  have eq : U - t₀ = min t₀ (T - t₀) / 16 := add_sub_cancel_left ..
  have rem : T - U = (T - t₀) - (U - t₀) := (sub_sub_sub_cancel_right ..).symm
  refine ⟨sub_nonneg.mp ?_, sub_nonneg.mp ?_, ?_⟩ <;>
    trop [eq, rem, pos hit.mem, hit.mem.2, geometry.2.2, sub_nonneg.mpr hit.mem.2]

lemma before : t₀ ≤ U := timing.1
lemma U_mem : U ∈ I := ⟨hit.mem.1.trans before, timing.2.1⟩
lemma U_le : U ≼ (R i).r := timing.2.2.1.trans t₀_radius.1
lemma U_gap : t₀ ≼ U - t₀ := timing.2.2.2.1

private lemma no_late (ht : U ≤ t) : ¬ Hit i t := by
  intro hi
  trop [hit.unique fast hi, U_gap, sub_nonneg.mpr before, sub_le_sub_right ht t₀]

lemma no_early (ht : t ≤ U) : ¬ Hit j t := by
  intro hj
  have le : t ≼ t₀ := (Scale.g.of_le (pos hj.mem).le ht).trans timing.2.2.1
  have close := hj.unique (adjacent adj.symm hj hit le).1 stop_hit
  trop [close, pos hj.mem, timing.2.2.2.2, sub_nonneg.mpr U_mem.2, hj.mem.2, sub_le_sub_left ht T]

/-- Upper bound scale for the kick. -/
def κ := e / (R i).w

/-- Allowable error scale for prediction. -/
def Δ := noise * (1 + e / (R i).w^2)

lemma small_i : Small i := by
  by_contra h
  exact (wide j).not_ge (cost.trans (ordinary_hit hit h))

lemma only (k : Edge) (hi : i ≠ k) (hj : j ≠ k) : ¬ Small k :=
  (cert.third ⟨adj.ne, hi, hj⟩ small_i small_j).not_ge

/-- Little torque transfer after U. -/
lemma quiet_end : un (ℓ j U) ≼ noise := by
  have diff := quiet stop_hit U_mem last U_mem.2 (.refl ..) (by
    intro t ht k hn hk
    apply only k _ hn
    rintro rfl
    exact no_late ht.1 hk)
  trop [diff, (stop_info stop).2]

/-- Frozen angular momentum on i during its pass. -/
lemma freeze (ht : t ∈ Icc τ U) :
    un (ℓ i t - (R i).J) ≼ noise := by
  have mem := earlier_event U_mem ht
  have le := (Scale.g.of_le (pos mem).le ht.2).trans timing.2.2.1
  have diff := quiet hit first mem ht.1 le (by
    intro u hu k hn hk
    apply only k hn
    rintro rfl
    exact no_early (hu.2.trans ht.2) hk)
  vtrop [diff, ℓ_initial i, base.1]

lemma distance (ht : t ∈ Icc τ U) : (un (y i t))⁻¹ ≼ κ := by
  utrop <κ, e> [freeze ht, wide i, (R i).un_J,
    ℓ_bound (earlier_event U_mem ht) i, radius i, start.pos]

lemma wj_le : (R j).w ≼ κ :=
  cost.trans (distance ⟨hit.mem.1, before⟩)

lemma gap (b : Vertex) : Δ ≺ (R i).Z (R j) (coef s b) := by
  have prod : (R i).w * (R j).w ≼ e := by utrop <κ> [wj_le]
  utrop <Δ, noise> [cert.gap adj.ne b (hit.inbound fast).2.2 prod]

lemma wpos : 0 < (R i).w := by trop [wide i, (R i).w_nonneg]

lemma κ_pos : 0 < κ := by utrop <κ, e> [start.pos, wpos]
lemma noise_κ : noise ≺ κ := by trop [wide j, wj_le]
lemma noise_Δ : noise ≼ Δ := by utrop <Δ, e> [start.pos]
lemma κ_sq : κ^2 ≼ Δ := by utrop <κ, Δ, e> [base, start.pos]

omit [World] [Scale] [Stage] [Scenario] in
private lemma adjacent_one : ∀ a b k : Edge, Adj a b → a ≠ k → b ≠ k → Adj k a ∨ Adj k b := by
  have diff : ∀ a k : Edge, a ≠ k → ¬ Adj k a → a = (!k.1, !k.2) := by
    unfold Adj; decide
  intro a b k h ha hb
  by_contra! hn
  exact h.ne ((diff _ _ ha hn.1).trans (diff _ _ hb hn.2).symm)

/-- Over the early interval, any force besides that on edge i is cheap. -/
lemma cheap (ht : t ∈ Icc τ U) {a b : Vertex} (hne : a ≠ b)
    (other : ¬ Ends i a b) :
    width t / (un (side a b t))^2 ≼ noise := by
  have mem := earlier_event U_mem ht
  rcases Scale.g.le_or_gt t (un (side a b t)) with le | close
  · utrop <e> [le, width_time mem, lower mem, start.pos, base.1]
  obtain ⟨k, pair, dist, hk⟩ := small_side mem hne close
  have hi : i ≠ k := fun h => other (h ▸ pair)
  have hj : j ≠ k := by
    rintro rfl
    exact no_early ht.2 hk
  have fast : Fast k := by
    rcases adjacent_one i j k adj hi hj with ha | ha
    · exact (adjacent ha hk hit ((Scale.g.of_le (pos mem).le ht.2).trans timing.2.2.1)).1
    · exact (adjacent ha hk stop_hit (Scale.g.of_le (pos mem).le mem.2)).1
  trop [dist, ordinary_hit hk (only k hi hj), width_dist mem fast]

end Scenario
end OAI.MathematicalPhysics.NewtonianGravity.One.SD.Stage

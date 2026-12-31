module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Flight.Fleet.ChargeSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Phase slips

Continuing `Charge.Seat`. We estimate the change in the convex
two-point phase in one hop, and isolate a criterion for the
rephasing to be analytic along aligned poses.

In particular:

* `Span` tracks a pair: gap of price `d`, motion even slower
  in the gap (price `r` plus slack). Use the warped slope and its
  derivative to control how much more slowly the two-point phase
  `H` moves. This works also on long baselines; apply mean value
  on segments for `H` and its change.
* A move is shorter/vaster than the child separation. In the
  shorter case (including price tie), carry along the modulation
  by `H`. Otherwise, reset it. The residual needed in this
  update is the slip: child `H` minus parent `H` (or minus zero).
* For a Link, we estimate the motion of that slip; it beats the
  chirp frequency unless there is nonstationary phase.
* `Armed.cancel`: how to handle an integral for such a hop, with
  assumptions only on the amplitude after paying that slip, and a
  support condition (touch).
* `Armed.land`: how to exploit the test to move only the real
  position, for narrow routes, leaving the dummy at a fixed position
  *even if* this isn't a literal pose. Works in the presence of
  missing Legendre phases given a motion hypothesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Flight.Fleet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical ChirpPair ZoomCalc

variable [Zoom]

variable {σ β X R : Type} {F : Fleet β X} {q : ChirpPair.Request σ β X}
variable [AddCommGroup X] [Prices X] [Arcs X]
variable [Reps X R]
variable [ArcTheory] [IntegrationTheory]

set_option linter.unusedSectionVars false

/-- Two-point argument. -/
def pair (x : X) (p : K × K) : TwoPt X := ((x,p.1), p.2)

namespace Warp

variable (W : F.Warp q)
include W

/-! ## Vertical calculus -/

lemma vertical (i x) : UniformZ F.slack (fun y => q.L i (x,y)) := by
  have lifts : Lifts (fun y => q.L i (x,y)) :=
    ((LiftsOn.const x).pair .id).post (W.leg i)
  refine ⟨lifts, ?_⟩
  intro y f hf hm
  have eqn (z) : integralZ (boxZ y z) (q.ray i x) = q.L i (x,z) - q.L i (x,y) :=
    integralZ_eq_sub (lifts.mono (Set.subset_univ _))
      ((W.ray i x).lifts.mono (Set.subset_univ _)) (fun _ _ => W.legendre i x _)
  have ha : Arc (fun t => integralZ (boxZ y (f t)) (q.ray i x)) := by
    apply arc_boxZ (.const _) hf (fun _ _ => (W.ray i x).lifts.mono (Set.subset_univ _))
    intro c hc
    change Arc (fun t => q.ray i x (y + (f t - y) * c))
    apply (W.ray i x).hol y ((Arc.const _).add ((hf.sub (.const _)).mul (.const _)))
    intro t ht
    rw [unitZ_set_k] at hc
    have hc : Price 0 c := Price.one.of_le hc.1 hc.2
    exact add_mem_disc (by zprice [mem_disc.mp (hm ht), hc])
  simpa only [eqn, sub_add_cancel] using ha.add (.const (q.L i (x,y)))

lemma g_holAt (i x y) : HolAt (q.ray i x) y := ⟨_, (W.ray i x).hol y⟩

lemma g_hasDifZ (i x y) : HasDifZ (q.ray i x) y 1 (q.g' i (x,y)) :=
  (W.g_holAt i x y).hasDifZ 1

lemma diff_price (i x) {d y z} (h : Price d (y-z)) :
    Price d (q.ray i x y - q.ray i x z) := by
  by_cases e : y = z
  · rw [e, sub_self]; exact .zero
  zprice [h, W.sec i x y z e, sub_ne_zero.mpr e]

lemma diff_high (i x) {d y z} (h : High d (y-z)) :
    High d (q.ray i x y - q.ray i x z) :=
  let ⟨_,hd,h⟩ := h
  (W.diff_price i x h).high hd

lemma diff_exact (i x) {d y z} (h : ExactPrice d (y-z)) :
    ExactPrice d (q.ray i x y - q.ray i x z) := by
  zprice [h, W.sec i x y z (sub_ne_zero.mp h.low.ne_zero)]

lemma jet_price (i x y) : ExactPrice 0 (q.g' i (x,y)) := by
  obtain ⟨t, hi, ht⟩ := (((W.g_hasDifZ i x y).limZ.high 0).and eventually_ne_puncturedZ).exists
  simp only [smul_eq_mul, mul_one, ← div_eq_inv_mul] at hi
  have h := W.sec i x (y + t) y (by simpa)
  rw [add_sub_cancel_left] at h
  zprice [hi, h]

end Warp

/-- The phase in slope coordinates. -/
def cost (q : ChirpPair.Request σ β X) (i : β) (x : X) (y z : K) := q.H i ((x,y),z)

@[simp] lemma cost_self (i x y) : cost q i x y y = 0 := by
  simp [cost, Request.H, Request.P]

lemma cost_cocycle (i x y z w) :
    cost q i x y w = cost q i x y z + cost q i x z w +
      (z - w) * (q.ray i x y - q.ray i x z) := by
  unfold cost Request.H Request.P Request.ray
  ring

namespace Warp

variable (W : F.Warp q)
include W

lemma cost_v (i x y) : UniformZ F.slack (cost q i x y) where
  lifts := ((((LiftsOn.const y).sub .id).mul (.const (q.ray i x y))).sub (.const (q.L i (x,y)))).add
    (W.vertical i x).lifts
  hol z := ((((Hol.const y).sub .id).mul (.const (q.ray i x y))).sub (.const (q.L i (x,y)))).add
    ((W.vertical i x).hol z)

lemma cost_w (i x z) : UniformZ F.slack (fun y => cost q i x y z) where
  lifts := (((LiftsOn.id.sub (.const z)).mul (W.ray i x).lifts).sub
    (W.vertical i x).lifts).add (.const (q.L i (x,z)))
  hol y := (((Hol.id.sub (.const z)).mul ((W.ray i x).hol y)).sub
    ((W.vertical i x).hol y)).add (.const (q.L i (x,z)))

lemma partial_v (i x y z) :
    HasDifZ (cost q i x y) z 1 (q.ray i x z - q.ray i x y) := by
  simpa only [zero_sub, neg_one_mul, mul_zero, add_zero, sub_zero, neg_add_eq_sub] using!
    (((((HasDifZ.const y).sub .id).mul (.const (q.ray i x y))).sub
      (.const (q.L i (x,y)))).add (W.legendre i x z))

lemma partial_w (i x y z) :
    HasDifZ (fun y => cost q i x y z) y 1 ((y - z) * q.g' i (x,y)) := by
  simpa only [sub_zero, add_zero, one_mul, add_sub_cancel_left] using!
    ((((HasDifZ.id.sub (.const z)).mul (W.g_hasDifZ i x y)).sub (W.legendre i x y)).add
      (.const (q.L i (x,z))))

end Warp

/-! ## Motion calculus -/

namespace Trip
variable {j : Trip F}

/-- Variation price includes the slack separately. -/
def Slow (_j : Trip F) (r : ℝ) (u : K → K) : Prop :=
  ∀ t ∈ delta, High (F.slack + r) (u t - u 0)

variable {d r : ℝ} {y z : K → K}

lemma slow_of {a} (h : ∀ t ∈ delta, High (F.slack + r) (y t - a)) : j.Slow r y :=
  fun _ ht => by simpa using (h _ ht).sub (h 0 zero_mem_delta)

lemma Slow.mono (h : j.Slow r y) (hr : d ≤ r) : j.Slow d y :=
  fun _ ht => (h _ ht).mono (add_le_add le_rfl hr)

lemma Slow.add (h : j.Slow r y) (k : j.Slow r z) : j.Slow r (fun t => y t + z t) :=
  fun _ ht => by rw [add_sub_add_comm]; exact (h _ ht).add (k _ ht)

lemma Slow.sub (h : j.Slow r y) (k : j.Slow r z) : j.Slow r (fun t => y t - z t) :=
  fun _ ht => by rw [sub_sub_sub_comm]; exact (h _ ht).sub (k _ ht)

lemma Slow.flip (h : j.Slow r (fun t => y t - z t)) : j.Slow r (fun t => z t - y t) :=
  fun t ht => by
    dsimp only
    rw [← neg_sub (y t), ← neg_sub (y 0), ← neg_sub']
    exact (h t ht).neg

lemma Slow.scale (h : j.Slow r y) {a} (ha : Price 0 a) : j.Slow r (fun t => a * y t) :=
  fun _ ht => by rw [← mul_sub]; simpa only [zero_add] using ha.mul_high (h _ ht)

/-- A slow quantity with a size price. -/
structure Range (j : Trip F) (d r : ℝ) (u : K → K) : Prop where
  price : ∀ t ∈ delta, Price d (u t)
  slow : j.Slow r u

lemma Range.flip (h : j.Range d r (fun t => y t - z t)) :
    j.Range d r (fun t => z t - y t) :=
  ⟨fun _ ht => (h.price _ ht).sub_symm, h.slow.flip⟩

lemma Range.scale (h : j.Range d r y) {a} (ha : Price 0 a) :
    j.Range d r (fun t => a * y t) :=
  ⟨fun _ ht => by simpa only [zero_add] using ha.mul (h.price _ ht), h.slow.scale ha⟩

lemma Range.product {d' r' s} (h : j.Range d r y) (k : j.Range d' r' z)
    (hs : s ≤ min (d + r') (d' + r)) :
    j.Slow s (fun t => y t * z t) := by
  intro t ht
  rw [show y t * z t - y 0 * z 0 = y t * (z t - z 0) + z 0 * (y t - y 0) by ring]
  zprice [h.price t ht, k.slow t ht, k.price 0 zero_mem_delta, h.slow t ht, hs]

/-- Track a pair, including absolute motion. -/
structure Span (j : Trip F) (d r : ℝ) (y z : K → K) : Prop where
  left : j.Slow j.r.T y
  right : j.Slow j.r.T z
  range : j.Range d r (fun t => y t - z t)
  rate : r ≤ j.r.T + max d 0

lemma Span.flip (h : j.Span d r y z) : j.Span d r z y :=
  ⟨h.right,h.left,h.range.flip,h.rate⟩

lemma Span.part (h : j.Span d r y z) {a} (ha : Price 0 a) :
    j.Span d r (fun t => z t + a * (y t - z t)) z :=
  ⟨h.right.add ((h.left.sub h.right).scale ha), h.right,
   by simpa using h.range.scale ha, h.rate⟩

/-- Variation estimate for a difference, by comparing two
secants via the mean value theorem on their difference. -/
lemma slow_increment {g g' : K → K → K}
    (lift : ∀ t, Lifts (g t)) (hol : ∀ t b, HolAt (g t) b)
    (der : ∀ t b, HasDifZ (g t) b 1 (g' t b))
    (hs : ∀ a, Price 0 a →
      j.Slow r (fun t => (y t - z t) * g' t (z t + a * (y t - z t)))) :
    j.Slow r (fun t => g t (y t) - g t (z t)) := by
  let f t a := g t (z t + a * (y t - z t))
  let f' t a := (y t - z t) * g' t (z t + a * (y t - z t))
  have lf (t) : LiftsOn (f t) (Set.Icc 0 1) :=
    ((LiftsOn.const _).add (.mul .id (.const _))).post (lift t)
  have df (t a) : HasDifZ (f t) a 1 (f' t a) := by
    let h : HasDifZ (fun a => z t + a * (y t - z t)) a 1 (y t - z t) := by
      simpa using (HasDifZ.const (z t)).add ((HasDifZ.id (x := a) (v := 1)).mul (.const (y t - z t)))
    have := h.comp (hol t _)
    rw [(hol t _).difZ_eq_smul, (der t _).difZ] at this
    exact this
  intro t ht
  obtain ⟨a, ha, eqn⟩ := mean_valueZ (f' := fun a => f' t a - f' 0 a)
    zero_lt_one ((lf t).sub (lf 0)) (fun a _ => (df t a).sub (df 0 a))
  simp [f] at eqn
  rw [sub_sub_sub_comm, eqn]
  exact hs a (Price.one.of_le ha.1.le ha.2.le) t ht

/-! ## Motion through warped slope coordinates -/

variable (W : F.Warp q)
include W

lemma slow_ray (h : j.Slow j.r.T y) :
    j.Slow j.r.T (fun t => q.ray j.i (j.x t) (y t)) := by
  intro t ht
  have := (W.motion j.test j.launch (y 0) t ht).1
  simpa only [Request.ray, sub_add_sub_cancel] using
    (W.diff_high j.i (j.x t) (h t ht)).add this

lemma range_jet (h : j.Slow j.r.T y) :
    j.Range 0 j.r.T (fun t => q.g' j.i (j.x t, y t)) where
  price _ _ := (W.jet_price _ _ _).1
  slow t ht := by
    have := (W.motion j.test j.launch (y 0) t ht).2
    simpa using (W.lip j.i (j.x t) _ _ (by price [j.bounds]) (h t ht)).add this

lemma Span.warp (h : j.Span d r y z) :
    j.Range d r (fun t => q.ray j.i (j.x t) (y t) - q.ray j.i (j.x t) (z t)) where
  price _ ht := W.diff_price _ _ (h.range.price _ ht)
  slow := by
    rcases le_total d 0 with hd | hd
    · exact ((slow_ray W h.left).sub (slow_ray W h.right)).mono (by price [hd, h.rate])
    refine slow_increment (fun _ => (W.ray _ _).lifts) (fun _ => W.g_holAt _ _)
      (fun _ => W.g_hasDifZ _ _) ?_
    exact fun _ ha => h.range.product (range_jet W (h.part ha).left)
      (by price [hd, h.rate])

lemma Span.tab (h : j.Span d r y z) :
    j.Slow (d+r) (fun t => cost q j.i (j.x t) (y t) (z t)) := by
  suffices j.Slow (d+r) (fun t =>
    cost q j.i (j.x t) (y t) (z t) - cost q j.i (j.x t) (y t) (y t)) from by simpa
  refine slow_increment (fun t => (W.cost_v _ _ _).lifts)
    (fun _ _ => ⟨_, (W.cost_v _ _ _).hol _⟩)
    (fun _ => W.partial_v _ _ _) ?_
  exact fun _ ha => h.range.flip.product ((h.flip.part ha).warp W) (by price [])

lemma Span.slip_w {d' r' s} {y' : K → K} (h : j.Span d r y z)
    (k : j.Span d' r' y' y)
    (hs : s ≤ min (d'+r') (min (d+r') (d'+r))) :
    j.Slow s (fun t =>
      cost q j.i (j.x t) (y' t) (z t) - cost q j.i (j.x t) (y t) (z t)) := by
  have a := ((k.tab W).mono (hs.trans (min_le_left ..))).add
    (h.range.product (k.warp W) (hs.trans (min_le_right ..)))
  convert a using 1
  ext t
  rw [cost_cocycle j.i _ (y' t) (y t) (z t), add_sub_right_comm, add_sub_cancel_right]

lemma Span.slip_v {d' r' s} {z' : K → K} (h : j.Span d r y z)
    (k : j.Span d' r' z' z)
    (hs : s ≤ min (d'+r') (min (d+r') (d'+r))) :
    j.Slow s (fun t =>
      cost q j.i (j.x t) (y t) (z' t) - cost q j.i (j.x t) (y t) (z t)) := by
  have a := ((k.flip.tab W).mono (hs.trans (min_le_left ..))).add
    (k.range.flip.product (h.warp W) (by price [hs]))
  convert a using 1
  ext t
  rw [cost_cocycle j.i _ (y t) (z t) (z' t), add_sub_right_comm, add_sub_cancel_left]

omit W

variable {e : Hop} {P Q : Seat} {p : K → K × K}

lemma Pose.slow (hp : j.Pose P p) (k : Hand) :
    j.Slow j.r.T (fun t => k.get (p t)) :=
  slow_of fun _ ht => hp.absolute k ht

lemma Pose.span (hp : j.Pose P p) :
    j.Span P.d P.d (fun t => (p t).1) (fun t => (p t).2) :=
  ⟨hp.slow .w,hp.slow .v,⟨fun _ ht => (hp.sep_at ht).2.1, slow_of (hp.gap .w)⟩,by price [j.fee]⟩

lemma Pose.air (hp : j.Pose P p) (hg : ¬ j.grass) :
    j.Span P.d (j.bill P .v) (fun t => (p t).1) (fun t => (p t).2) :=
  ⟨hp.slow .w,hp.slow .v,
   ⟨hp.span.range.price, slow_of fun _ ht => hp.gap_fine hg ht⟩, (j.air_caps hg P).2⟩

namespace Link

lemma span (h : j.Link e P p Q y) :
    j.Span e.g e.g y (fun t => e.h.get (p t)) :=
  ⟨slow_of (fun _ ht => h.abs ht), h.parent.slow _,
    ⟨fun _ ht => (h.gap_at ht).1, slow_of h.motion⟩,by price [j.fee]⟩

lemma air (h : j.Link e P p Q y) (hw : e.h = .w) :
    j.Span e.g (j.bill Q .w) y (fun t => (p t).1) := by
  have := h.span
  rw [hw] at this
  refine ⟨this.left, this.right, ⟨this.range.price,
    slow_of fun _ ht => h.w_fine hw ht⟩, ?_⟩
  rw [j.w_bill, h.cut hw, Trip.cut]
  price []

lemma keep (h : j.Link e P p Q y) (hk : e.keep) :
    e.d ≤ P.d ∧ e.d ≤ e.g := by
  unfold Hop.keep at hk
  price [hk, h.triangle]

lemma air_price (h : j.Link e P p Q y) (hg : ¬ j.grass) (hk : e.keep) (hw : e.h = .w) :
    e.d + j.bill Q .w ≤ e.g + j.bill P .v := by
  rw [j.w_bill,h.cut hw,Trip.cut,j.v_air hg]
  price [h.keep hk]

end Link

/-- The two-point fee along a trip. -/
def feeH (j : Trip F) (q : ChirpPair.Request σ β X) (p : K → K × K) (t : K) :=
  q.H j.i (pair (j.x t) (p t))

/-- Rephasing slip. -/
def slip (j : Trip F) (q : ChirpPair.Request σ β X) (e : Hop) (p : K → K × K)
    (y : K → K) (t : K) :=
  j.feeH q (fun s => e.h.set (p s) (y s)) t -
    (if e.keep then j.feeH q p t else 0)

namespace Link

include W

lemma slip_basic (h : j.Link e P p Q y) :
    j.Slow (e.d + max e.d e.g) (j.slip q e p y) := by
  unfold slip
  split
  · rename_i hk
    have := h.span
    cases hm : e.h <;> rw [hm] at this
    · exact h.parent.span.slip_w W this (by price [h.keep hk])
    · exact h.parent.span.slip_v W this (by price [h.keep hk])
  · rename_i hk
    simp only [sub_zero]
    unfold Hop.keep at hk
    exact (h.child.span.tab W).mono (by price [hk,h.d])

lemma slip_air (h : j.Link e P p Q y) (hg : ¬ j.grass) :
    j.Slow (e.d + j.quote P e) (j.slip q e p y) := by
  unfold slip
  split
  · rename_i hk
    by_cases hw : e.h = .w
    · rw [hw]
      exact (h.parent.air hg).slip_w W (h.air hw)
        (by price [h.keep hk, h.air_price hg hk hw, h.w_bill hw])
    · have bill : j.bill Q .v = j.quote P e := by
        rw [← h.air_bill hg, show e.h = .v by cases k : e.h <;> trivial]
      exact (((h.child.air hg).tab W).mono (by price [bill,h.d])).sub
        (((h.parent.air hg).tab W).mono (by price [bill,h.near hg hk,h.keep hk]))
  · rename_i hk
    simp only [sub_zero]
    exact ((h.child.air hg).tab W).mono (by price [h.d,h.far hg hk])

/-- The slip beats the chirp price, unless nonstationary
phase is available in the child hand. -/
theorem slip_motion (h : j.Link e P p Q y) (hs : F.chirp ≤ e.d + j.ticket P e) :
    j.Slow (2 * F.b) (j.slip q e p y) := by
  by_cases h0 : 2 * F.b ≤ e.d + max e.d e.g
  · exact (h.slip_basic W).mono h0
  unfold chirp ticket at hs
  have hq : 2 * F.b ≤ e.d + j.quote P e := by price [hs,h0]
  exact (h.slip_air W (by unfold grass; price [hq,h0,j.quote_bounds P e])).mono hq

end Link

include W

/-! ## Regularity on poses -/

lemma warp_arc (hy : Arc y) (hi : j.Slow j.r.T y) :
    Arc (fun t => q.ray j.i (j.x t) (y t)) ∧
      Arc (fun t => q.L j.i (j.x t, y t)) := by
  have d : Set.MapsTo y delta (disc F.slack (y 0)) :=
    fun _ ht => (hi _ ht).mono (by price [j.fee])
  exact ⟨arc_diag (fun t u => q.ray j.i (j.x t) (y u))
      (fun _ _ => (W.ray _ _).hol _ hy d)
      (fun _ _ => (W.arc j.test j.launch _).1),
    arc_diag (fun t u => q.L j.i (j.x t, y u))
      (fun _ _ => (W.vertical _ _).hol _ hy d)
      (fun _ _ => (W.arc j.test j.launch _).2)⟩

lemma Pose.cost_arc (hp : j.Pose P p) : Arc (j.feeH q p) :=
  let h := warp_arc W hp.arc.fst (hp.slow .w)
  ((((hp.arc.fst.sub hp.arc.snd).mul h.1).sub h.2).add
    (warp_arc W hp.arc.snd (hp.slow .v)).2)

lemma Link.slip_arc (h : j.Link e P p Q y) : Arc (j.slip q e p y) := by
  apply (h.child.cost_arc W).sub
  split
  · exact h.parent.cost_arc W
  · exact .const _

end Trip

variable [ElemTheory] [OscTheory]

/-! ## Width versus speed -/

lemma high_hol {r p : ℝ} {u : K → K} {x : K} (h : Hol u (disc r x))
    (v : ∀ z ∈ disc r x, Price p (difZ u z 1)) :
    Set.MapsTo u (disc r x) (disc (p+r) (u x)) := by
  intro y hy
  refine h.high_sub_of_difZ ?_ hy mem_disc_self hy
  intro z hz b hb
  rw [(h.at_disc hz).difZ_eq_smul]
  simpa only [zero_add] using hb.smul (v z hz)

lemma rapid {r p : ℝ} {u : K → K} {A : K → KC} {x : K} (h : Hol u (disc r x))
    (v : ∀ z ∈ disc r x, ExactPrice p (difZ u z 1)) (hA : Hol A (disc r x))
    (hp : p + r < 0) :
    NonstationaryZ r (fun y => KC.phase (u y) * A y) x := by
  let t := (r - p)/2
  have ht : r ≤ t ∧ p < -t ∧ 0 ≤ p + r + 2 * (t - r) := by unfold t; price [hp]
  apply NonstationaryZ.mono _ ht.1
  apply nonstationaryZ_of_phase ht.1 ht.2.2 h _
    (hA.mono (disc_anti ht.1)) Price.one
  · zprice [v x mem_disc_self,ht.2.1]
  · exact fun _ hy =>
      (mem_disc.mp (high_hol h (fun _ hz => (v _ hz).price) hy)).price

lemma exact_intCast {k : ℤ} (hk : k ≠ 0) : ExactPrice 0 (k : K) := by
  simpa only [map_intCast] using ExactPrice.real (Int.cast_ne_zero.mpr hk)

variable {i : β} {x : X}

def nextPt (h : Hand) (z : TwoPt X) (y : K) : TwoPt X :=
  pair z.1.1 (h.set (z.1.2,z.2) y)

/-- Phase function in a hop. -/
def spin (q : ChirpPair.Request σ β X) (e : Hop) (k : ℤ) (i : β) (z : TwoPt X) (y : K) : K :=
  k * q.B * (q.H i (nextPt e.h z y) - (if e.keep then q.H i z else 0))

lemma Warp.hand (W : F.Warp q) (i z h) : UniformZ F.slack (fun y => q.H i (nextPt h z y)) := by
  cases h
  · exact W.cost_w i _ _
  · exact W.cost_v i _ _

lemma Warp.speed (W : F.Warp q) (i) {z : TwoPt X} {h : Hand} {d y}
    (gap : ExactPrice d (y - h.other.get (z.1.2,z.2))) :
    ExactPrice d (difZ (fun y => q.H i (nextPt h z y)) y 1) := by
  cases h
  · change ExactPrice d (y - z.2) at gap
    change ExactPrice d (difZ (fun y => cost q i z.1.1 y z.2) y 1)
    rw [(W.partial_w i _ _ _).difZ]
    zprice [gap,W.jet_price i z.1.1 y]
  · change ExactPrice d (difZ (cost q i z.1.1 z.1.2) y 1)
    rw [(W.partial_v i _ _ _).difZ]
    exact W.diff_exact _ _ gap

variable {e : Hop} {k : ℤ} {j : Trip F} {P Q : Seat} {p : K → K × K}

/-- Kill criterion; only involves the trip, parent seat, and hop data. -/
def Exposed (j : Trip F) (P : Seat) (e : Hop) (k : ℤ) : Prop :=
  k ≠ 0 ∧ e.d + j.ticket P e < F.chirp

lemma Exposed.fees (h : Exposed j P e k) :
    F.slack ≤ j.ticket P e ∧ e.d ≤ j.ticket P e ∧ e.d < F.b := by
  unfold Exposed chirp Trip.ticket at *
  price [h.2, j.bounds, j.quote_bounds P e]

lemma Armed.spin_fast (W : F.Armed q)
    {z : TwoPt X} {A : K → KC} {y} (h : Exposed j P e k)
    (sep : F.Sep e.d (e.h.set (z.1.2,z.2) y))
    (hol : Hol A (disc (j.ticket P e) y)) :
    NonstationaryZ (j.ticket P e) (fun y => KC.phase (spin q e k i z y) * A y) y := by
  have atGap : F.At e.d (y - e.h.other.get (z.1.2,z.2)) := by
    simpa [Hand.gap] using sep.gap e.h
  have gap : ExactPrice e.d (y - e.h.other.get (z.1.2,z.2)) :=
    ⟨atGap.2.1,atGap.2.2 h.fees.2.2⟩
  let u (y) := q.H i (nextPt e.h z y)
  have m : Hol u (disc (j.ticket P e) y) :=
    ((W.warp.hand i z e.h).hol y).mono (disc_anti h.fees.1)
  unfold spin
  apply rapid ((Hol.const _).mul (m.sub (.const _))) _ hol
    (show e.d - F.chirp + j.ticket P e < 0 by price [h.2])
  intro y' hy
  have v : ExactPrice e.d (difZ u y' 1) :=
    W.warp.speed _ (by simpa [add_comm] using gap.add ((mem_disc.mp hy).mono h.fees.2.1))
  rw [((HasDifZ.const _).mul (((m.at_disc hy).hasDifZ 1).sub (.const _))).difZ,
    zero_mul, zero_add, sub_zero]
  zprice [exact_intCast h.1,W.chirp,v]

lemma Armed.spin_slow (W : F.Armed q) {y} (l : j.Link e P p Q y) (h : ¬ Exposed j P e k) :
    Arc (fun t => KC.phase (spin q e k j.i (pair (j.x t) (p t)) (y t))) := by
  apply ((Arc.const ((k:K) * q.B)).mul (l.slip_arc W.warp)).phase
  intro t ht
  rw [← mul_sub]
  by_cases hk : k = 0
  · rw [hk, Int.cast_zero, zero_mul, zero_mul]
    exact .zero
  have v := l.slip_motion W.warp (not_lt.mp (fun hl => h ⟨hk,hl⟩)) t ht
  have hb := W.chirp
  unfold Fleet.chirp at hb
  zprice [exact_intCast hk,hb,v]

/-! ## Arc dependence of integrals -/

section Reindex

lemma int_pull {f : K → KC} (hf : IntegrableZ f volumeZ)
    {m : K} (hm : m ≠ 0) (c) :
    IntegrableZ (fun y => f (m * y + c)) volumeZ := by
  rw [integrableZ_volumeZ] at *
  refine ⟨(((LiftsOn.const _).mul .id).add (.const _)).post hf.1, ?_⟩
  obtain ⟨p,hp⟩ := hf.2
  obtain ⟨r,hr⟩ := exists_price c
  obtain ⟨s,hs⟩ := exists_exact hm
  exact ⟨min p r - s, fun y hy => by zprice [hp _ hy,hr,hs]⟩

lemma arc_move {f : K → K → KC} (hf : ∀ t ∈ delta, IntegrableZ (f t) volumeZ)
    {m : K → K} (a : Arc m) (hm : ∀ t ∈ delta, 0 < m t) (c : K → K)
    (h : ∀ y, Arc (fun t => f t (m t * y + c t))) :
    Arc (fun t => ∫ᶻ y, f t y) := by
  refine ((a.pow (Nat.card (Cart.Index K))).smul (arc_integralZ (fun _ _ => h _)
    (fun _ ht => int_pull (hf _ ht) (hm _ ht).ne' _))).congr ?_
  intro t ht
  have hf' : IntegrableZ (fun y => f t (y + c t)) volumeZ := by
    simpa using int_pull (hf t ht) one_ne_zero (c t)
  simpa only [abs_of_pos (hm t ht)] using!
    (volumeZ_scale hf' (hm t ht).ne').trans (volumeZ_translate (c t) (hf t ht))

lemma arc_translate {f : K → K → KC} (hf : ∀ t ∈ delta, IntegrableZ (f t) volumeZ)
    (c : K → K) (h : ∀ y, Arc (fun t => f t (y + c t))) :
    Arc (fun t => ∫ᶻ y, f t y) :=
  arc_move hf (.const 1) (fun _ _ => one_pos) c (by simpa)

lemma arc_of_active {f : K → KC} (h : ∀ t ∈ delta, f t ≠ 0 → Arc f) : Arc f := by
  by_cases ha : ∃ t ∈ delta, f t ≠ 0
  · obtain ⟨_,ht,ne⟩ := ha
    exact h _ ht ne
  · exact (Arc.const 0).congr fun t ht => (not_not.mp fun ne => ha ⟨t,ht,ne⟩).symm

end Reindex

/-- Width test for an integrand along aligned motions. -/
def Air (F : Fleet β X) (e : Hop) (A : β → TwoPt X → K → KC) : Prop :=
  ∀ ⦃j : Trip F⦄ ⦃P p Q y⦄, j.Link e P p Q y →
    Arc (fun t => A j.i (pair (j.x t) (p t)) (y t))

variable {A : β → TwoPt X → K → KC}

lemma Air.vertical (ha : F.Air e A) {y} (h : j.Link e P p Q y)
    {s} (hs : s ∈ delta) :
    Hol (A j.i (pair (j.x s) (p s))) (disc (j.ticket P e) (y s)) :=
  fun _ v d => ha (h.vertical hs v fun _ ht => d ht)

/-- Cancellation alternative, giving analyticity after integration.
When the chirp needn't be a slow phase after realignment,
it kills that whole integral by nonstationary phase, testing at
each active point using a *vertical* variation of alignment. -/
theorem Armed.cancel (W : F.Armed q)
    (ha : F.Air e A) (hp : j.Pose P p) (k : ℤ) {f : K → K → KC}
    (hf : ∀ t ∈ delta, IntegrableZ (f t) volumeZ)
    (touch : ∀ t ∈ delta, ∀ y, f t y ≠ 0 → j.Touch e P t (p t) y)
    (eqn : ∀ t ∈ delta,
      let z := pair (j.x t) (p t)
      ∀ y, f t y = KC.phase (spin q e k j.i z y) * A j.i z y) :
    Arc (fun t => ∫ᶻ y, f t y) := by
  obtain ⟨m,c,am,_,h1,link⟩ := hp.align e
  have pos (t) (ht : t ∈ delta) : 0 < m t := by
    have := (abs_lt.mp (h1 t ht).abs_lt_mon).1
    rwa [mon_zero, lt_sub_iff_add_lt, neg_add_cancel] at this
  by_cases h : Exposed j P e k
  · refine (Arc.const 0).congr fun t ht => Eq.symm ?_
    obtain ⟨lift,b⟩ := integrableZ_volumeZ.mp (hf t ht)
    refine volumeZ_eq_zero_of_nonstationary lift b fun y hy => ⟨j.ticket P e, ?_⟩
    have hc := touch t ht y hy
    let a := (y - c t) / m t
    have eq : m t * a + c t = y := by
      unfold a; rw [mul_div_cancel₀ _ (pos t ht).ne', sub_add_cancel]
    have hv := ha.vertical (link a t ht (by simpa only [eq])) ht
    rw [funext (eqn t ht)]
    exact W.spin_fast h hc.sep (by simpa only [eq] using hv)
  · refine arc_move hf am pos c fun a => arc_of_active fun t ht hy => ?_
    have l := link a t ht (touch t ht _ hy)
    exact ((W.spin_slow l h).mul (ha l)).congr fun _ ht => (eqn _ ht _).symm

/-! ## The rephasing -/

/-- The free amplitude uses the negative of `billow`
as demodulating phase. -/
def billow (q : ChirpPair.Request σ β X) (μ k : ℤ) (i : β) (z : TwoPt X) :=
  k * q.B * q.H i z - μ * q.B * q.L i (z.1.1,z.2)

/-- Vertical width in the dummy position. -/
def Lit (F : Fleet β X) (f : FieldOn β (TwoPt X)) : Prop :=
  ∀ i z v, Price 0 z.2 → Price 0 v → Hol (fun y => f i (z,y)) (disc F.W v)

def Hop.carry (e : Hop) (k : ℤ) := if e.keep then k else 0

variable {μ : ℤ}

lemma spin_eq (charge : e.h = .v → μ = 0) (k i z y) :
    spin q e k i z y =
      billow q μ k i (nextPt e.h z y) - billow q μ (e.carry k) i z := by
  have eqn : μ * q.B * q.L i ((nextPt e.h z y).1.1,(nextPt e.h z y).2)
      = μ * q.B * q.L i (z.1.1,z.2) := by
    cases h : e.h
    · rfl
    · rw [charge h, Int.cast_zero, zero_mul, zero_mul, zero_mul]
  rw [billow, billow, eqn, sub_sub_sub_cancel_right, spin, mul_sub, Hop.carry]
  split
  · rfl
  · simp

lemma Trip.Pose.billow_arc (hp : j.Pose P p) (W : F.Warp q) (μ k) :
    Arc (fun t => billow q μ k j.i (pair (j.x t) (p t))) :=
  ((Arc.const ((k:K)*q.B)).mul (hp.cost_arc W)).sub
    ((Arc.const ((μ:K)*q.B)).mul (warp_arc W hp.arc.snd (hp.slow .v)).2)

namespace Armed

variable (W : F.Armed q)
include W

lemma bounds :
    0 ≤ F.slack ∧ 0 < F.b ∧ F.slack + F.b ≤ F.chirp ∧
      F.chirp ≤ F.W ∧ F.chirp ≤ F.mist ∧ F.mist ≤ F.frost := by
  refine ⟨W.slack_nonneg, W.near, ?_, W.width, W.mist, W.frost⟩
  unfold Fleet.chirp
  price [W.near]

lemma vertical_leg (i x v) :
    Hol (fun y => q.L i (x,y)) (disc F.W v) :=
  ((W.warp.vertical i x).hol v).mono (disc_anti (by price [W.bounds]))

lemma leg_high (i x) {v} (hv : Price 0 v) :
    Set.MapsTo (fun y => q.L i (x,y)) (disc F.W v) (disc F.chirp (q.L i (x,v))) := by
  rw [← sub_add_cancel F.chirp F.W]
  apply high_hol (W.vertical_leg i x v)
  intro z hz
  rw [(W.warp.legendre i x z).difZ]
  exact W.warp.price _ _ _ (by zprice [hv, mem_disc.mp hz, W.bounds])

lemma vertical_factor (μ i x) {v} (hv : Price 0 v) :
    Hol (fun y => q.factor μ i (x,y)) (disc F.W v) := by
  refine (hol_phase (- (μ : K) * q.B * q.L i (x,v))).comp
    ((Hol.const (- (μ : K) * q.B)).mul (W.vertical_leg i x v)) ?_
  intro y hy
  rw [mem_disc, ← mul_sub]
  zprice [mem_disc.mp (W.leg_high i x hv hy), W.chirp, (Price.intCast μ : Price 0 (_ : K))]

lemma payment_lit (μ) : F.Lit (q.payment μ) := by
  intro i z v hz _
  refine (hol_phase ((μ : K) * q.B * q.P i (z,v))).comp ?_ ?_
  · exact (Hol.const ((μ : K)*q.B)).mul
      ((((Hol.const z.2).sub .id).mul (.const (q.g i z))).sub (.const (q.L i z)))
  · intro y hy
    change High 0 ((μ:K) * q.B * ((z.2 - y) * q.ray i z.1 z.2 - q.L i z) -
      μ * q.B * ((z.2 - v) * q.ray i z.1 z.2 - q.L i z))
    rw [← mul_sub, sub_sub_sub_cancel_right, ← sub_mul, sub_sub_sub_cancel_left]
    zprice [mem_disc.mp hy,W.warp.price i z.1 z.2 hz,W.chirp,
      (Price.intCast μ : Price 0 (_ : K))]

/-! ## Landing at a fixed dummy position -/

end Armed

def demo (q : ChirpPair.Request σ β X) (μ k : ℤ) (f : FieldOn β (TwoPt X)) :
    FieldOn β (TwoPt X) :=
  fun i z => KC.phase (-billow q μ k i z) * f i z

lemma restore (q : ChirpPair.Request σ β X) (μ k) (f) (i z) :
    KC.phase (billow q μ k i z) * demo q μ k f i z = f i z := by
  rw [demo, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

/-- Through test useful also on hulls. -/
def Lands (F : Fleet β X) (q : ChirpPair.Request σ β X) (f : FieldOn β (TwoPt X)) : Prop :=
  ∀ (j : Trip F), j.r ∈ F.routes j.i →
    ∀ u w, F.Ride j.r j.τ j.x u w →
      F.W ≤ F.slack + j.r.T →
      ∀ v, Price 0 v →
        (∀ t ∈ delta, High F.chirp (q.L j.i (j.x t, v) - q.L j.i (j.x 0, v))) →
          Arc (fun t => f j.i ((j.x t, w t), v))

namespace Armed
variable {u v : K} {w : K → K}
variable (W : F.Armed q)
include W

lemma land_billow (hp : j.Pose P p)
    (hn : F.W ≤ F.slack + j.r.T) (hd : 0 ≤ P.d)
    (hv : Price 0 v)
    (ml : ∀ t ∈ delta, High F.chirp (q.L j.i (j.x t, v) - q.L j.i (j.x 0, v)))
    (near : ∀ t ∈ delta, High F.W ((p t).2 - v)) (μ k) :
    Arc (fun t => KC.phase (billow q μ k j.i (pair (j.x t) (p t)))) := by
  apply (hp.billow_arc W.warp μ k).phase
  intro t ht
  have fee : 2 * F.b ≤ j.r.T := by
    have := W.width
    unfold Fleet.chirp at this
    price [hn,this]
  have hg : ¬ j.grass := by unfold Trip.grass; price [fee,j.near]
  have h : j.Slow (2 * F.b) (j.feeH q p) :=
    ((hp.air hg).tab W.warp).mono (by price [hd,fee,j.caps P .v])
  have l : High F.chirp (q.L j.i (j.x t, (p t).2) - q.L j.i (j.x 0, (p 0).2)) := by
    have leg (s) (hs : s ∈ delta) :=
      mem_disc.mp (W.leg_high j.i (j.x s) hv (near s hs))
    simpa using ((leg t ht).add (ml t ht)).sub (leg 0 zero_mem_delta)
  show Price 0 ((k * q.B * j.feeH q p t - μ * q.B * q.L j.i (j.x t, (p t).2)) -
    (k * q.B * j.feeH q p 0 - μ * q.B * q.L j.i (j.x 0, (p 0).2)))
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  zprice [h t ht,l,W.chirp,show F.chirp = _ from Fleet.chirp.eq_def F,
    (Price.intCast μ : Price 0 (_ : K)), (Price.intCast k : Price 0 (_ : K))]

lemma land_pose (r : F.Ride j.r j.τ j.x u w)
    (hn : F.W ≤ F.slack + j.r.T) (hu : Price 0 u) (hv : Price 0 v) {s} (hs : s ∈ delta) :
    ∃ P : Seat, 0 ≤ P.d ∧ j.Pose P (fun t => (w t,v - j.drift s v + j.drift t v)) := by
  let a := v - j.drift s v
  have gap : High (F.slack + j.r.T) (v - a) := by simpa [a] using j.drift_high hs v
  obtain ⟨d,hd⟩ := at_exists F (u - a)
  let P : Seat := ⟨(u,a), d⟩
  refine ⟨P, ?_, r.zone, hd, r.arc.pair ((Arc.const a).add (j.drift_arc v)), ?_, ?_⟩
  · unfold At at hd
    show 0 ≤ d
    zprice [hu,hv,hd,gap,j.bounds]
  · intro k t ht
    cases k
    · exact (r.diagonal (j := j)).width .w t ht
    · change High _ ((a + j.drift t v - a) - j.drift t a)
      rw [add_sub_cancel_left]
      exact (j.drift_sec ht gap.price).mono (by price [j.slack, j.caps P .v])
  · intro k t ht
    refine High.mono (p := F.slack + j.r.T) ?_ (by
      show F.slack + d ≤ _
      price [W.bounds, hn, hd.1])
    rw [Hand.gap, Hand.gap, sub_sub_sub_comm]
    have hw := (r.diagonal (j := j)).absolute .w ht
    have ha : High (F.slack + j.r.T) (a + j.drift t v - a) := by simpa using j.drift_high ht v
    cases k
    · exact hw.sub ha
    · exact ha.sub hw

theorem land {f : FieldOn β (TwoPt X)}
    (lit : F.Lit f)
    (air : ∀ ⦃j : Trip F⦄ ⦃P p⦄, j.Pose P p →
      Arc (fun t => demo q μ k f j.i (pair (j.x t) (p t)))) :
    F.Lands q f := by
  intro j hj u w r hn v hv ml
  have near (t) (ht : t ∈ delta) (s) (hs : s ∈ delta) :
      High F.W ((v - j.drift s v + j.drift t v) - v) := by
    rw [add_sub_right_comm, sub_right_comm, sub_self, zero_sub]
    exact ((j.drift_high hs v).neg.add (j.drift_high ht v)).mono hn
  refine (arc_diag (fun t s => f j.i ((j.x t, w t),v - j.drift s v + j.drift t v)) ?_ ?_).congr
    (fun _ _ => by simp)
  · exact fun t ht => lit j.i _ v ((r.diagonal (j := j)).w_price hj ht) hv
      (((Arc.const v).sub (j.drift_arc v)).add (.const _)) (fun _ hs => near t ht _ hs)
  · intro s hs
    obtain ⟨P,hd,hp⟩ := W.land_pose (j := j) r hn ((j.track hj).zone r.zone) hv hs
    exact ((W.land_billow hp hn hd hv ml (fun _ ht => near _ ht s hs) μ k).mul
      (air hp)).congr (fun _ _ => restore q μ k f _ _)

end Armed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Flight.Fleet

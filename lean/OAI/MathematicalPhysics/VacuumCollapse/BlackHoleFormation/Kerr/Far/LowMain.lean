module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarLowTicket
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Low
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SobolevSlab
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.ShapeBounds
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.FarYCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Factoring

/-!
# Low pointwise estimates

Assume budgets through many derivatives in various weighted L² norms
and a peak bound for crucial connection components. We derive pointwise
bounds a few orders down (`Law.Pair.low`), in particular a sharper peak
bound.

We use three combinations of weights and derivative counts, first
via Sobolev to get preliminary pointwise bounds and then via the field
equations and radial integration to gain powers of x. This last step
is needed because conormal derivatives, even in high number, do not
prevent concentration near infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
noncomputable section

/-!
## Initial stock of pointwise tickets

Directly by Sobolev. Two slice estimates with different exponents and order.
Also a slab estimate with a temporal ℓ² gain, involving only the better
projection of the curvature. We will spend one additional derivative
to improve these tickets by radial integration.
-/

namespace LowOrder
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Stock through order `k+1`. The measured curvature (`u`, `u'`) may
be just one component. The spatial price on the connection is x^q, with
q negative, and on curvature one power worse. -/
public structure Stock (k : ℕ) (ε : Hy ℝ) (θ : Bool)
    (w w' : Wave d P W A) (u u' : Jet d.zone W) (s : d.Time) (r : Hy ℝ) (q : ℝ) : Prop where
  curv (z : ∀ [UIdx], d.zone.Loc) : On s z →
    Ticket z (k+1) ε θ u u' (r * x z ^ q / x z)
  a (z : ∀ [UIdx], d.zone.Loc) : On s z →
    Ticket z (k+1) ε θ w.a w'.a (r * x z ^ q)
  param (z : ∀ [UIdx], d.zone.Loc) : On s z →
    Ticket z (k+1) ε θ w.q w'.q r

@[expose] public def slow (t : ℝ) := (1 + t) ^ (-0.01 : ℝ)

section
open Sobolev
variable {s t : d.Time} {ε : Hy ℝ} {θ : Bool}

section
open SmoothBranching
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : Jet d.zone E} {p : V 4 → ℝ} {b : Bool} {m k : ℕ}

private lemma slice
    (h : FarCost (f - f') p b m ε θ t) (h' : FarCost f' p b m 1 true t)
    (hk : k+3 ≤ m) (hs : s ≤ t) {z : ∀ [UIdx], d.zone.Loc} (hz : On s z)
    {r : Hy ℝ}
    (cmp : ∀ y : ∀ [UIdx], d.zone.Loc, Ev (Local z.val y.val) →
      1 / √(p y) ≲ r * √(x z)) :
    Ticket z k ε θ f f' r :=
  ⟨by simpa only [one_mul] using h'.trace_slice hk (hz.le hs) hz.far r cmp,
   h.trace_slice hk (hz.le hs) hz.far r cmp⟩

private lemma slabs
    (h : FarCost (f - f') p b m ε θ t) (h' : FarCost f' p b m 1 true t)
    (hk : k+4 ≤ m)
    (r : (∀ [UIdx], d.zone.Loc) → Hy ℝ)
    (hs : ∀ z y : ∀ [UIdx], d.zone.Loc, Ev (Local z.val y.val) → Ev (z.val 0 ≤ 1) →
      1 / √(p y) ≲ r z * √(x z))
    (hb : ∀ z y : ∀ [UIdx], d.zone.Loc, Ev (Local z.val y.val) →
      1 / √(bulkWeight p b y) ≲ r z * √(x z)) :
    Often fun n B =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val n) → Ev (x z ≤ 1/8) →
        Ticket z k ε θ f f' (r z * B) := by
  majorize [h.trace_slab hk r hs hb, h'.trace_slab hk r hs hb] with n B d d'
  intro z ht hx
  exact ⟨by simpa only [one_mul] using d' z ht hx,
    by simpa only [mul_assoc] using d z ht hx⟩

end

variable {L : Law P W A} {w w' : Wave d P W A} {N : ℕ} (h : L.Pair w w' N ε θ t)
include h

private lemma param (k : ℕ) :
    Often fun n B =>
      ∀ (s : d.Time), Ev (s.val ∈ slab t.val n) →
      ∀ z : ∀ [UIdx], d.zone.Loc, On s z →
        Ticket z k ε θ w.q w'.q (B / (3 : Level).weight s.val) := by
  majorize [h.param.q k, h.param'.q k] with n B q q'
  intro s hs z hz
  have ht := (hz.time.and hs).mono fun h => h.1.symm ▸ h.2
  have e := hz.time.mono fun h => congrArg (3 : Level).weight h
  exact ⟨(q' z ht).trans (by ugrow [e]), (q z ht).trans (by ugrow [e])⟩

private lemma stock_slice {k : ℕ} {r : Hy ℝ} {q : ℝ}
    (l : Level) (hk : k+1+3 ≤ l.order N) (hs : s ≤ t)
    (hp : 1 / (3 : Level).weight s.val ≲ r)
    (cmp : ∀ z y : ∀ [UIdx], d.zone.Loc, On s z → Ev (Local z.val y.val) →
      1 / √(farWeight l y) ≲ r * x z ^ q / x z * √(x z)) :
    Stock k ε θ w w' w.u w'.u s r q where
  curv z hz := slice (h.costs.u l) (h.costs'.u l) hk hs hz (fun y => cmp z y hz)
  a z hz := slice (h.costs.a l) (h.costs'.a l) hk hs hz fun y hy => by
    ugrow [cmp z y hz hy, local_facts hy, weight_far_pos l y, weight_transport l y]
  param z hz :=
    (often_one (param h (k+1)) (Gauge.current s.val) s
      ((Drum.Time.le_iff.mp hs).mono fun h => mem_slab_current ⟨s.mem.1,h⟩) z hz).trans hp

private lemma finest (hs : s ≤ t) :
    Stock (N-20) ε θ w w' w.u w'.u s 1 (-5/8) := by
  have hn := h.large
  refine stock_slice h 3 (by change _ ≤ N-15; omega) hs ?_ ?_
  · have ht : Ev (1 ≤ (3 : Level).weight s.val) :=
      .of_forall ((3 : Level).one_le_weight s.mem.1)
    ugrow [ht]
  · intro z y _ hy
    simp only [farWeight, Level.expo_three]
    ugrow [local_facts hy]

public lemma decaying (hs : s ≤ t) :
    Stock (N-15) ε θ w w' w.u w'.u s (slow s.val) (-7/8) := by
  have hn := h.large
  have ht : Ev (0 ≤ s.val) := .of_forall s.mem.1
  refine stock_slice h 2 (by change _ ≤ N-10; omega) hs ?_ ?_
  · simp only [Level.weight, Level.expo_three, slow]
    ugrow [ht]
  · intro z y hz hy
    simp only [farWeight, Level.expo_two, slow]
    ugrow [ht, hz.time, local_facts hy, weight_x z]

private abbrev spatial (z : ∀ [UIdx], d.zone.Loc) : Hy ℝ :=
  x z ^ (-7/8 : ℝ) / (2 : Level).weight (z.val 0)

omit h in
private lemma early (z y : ∀ [UIdx], d.zone.Loc) (hy : Ev (Local z.val y.val))
    (ht : Ev (z.val 0 ≤ 1)) :
    (1 / √(farWeight 2 y) ≲ spatial z / x z * √(x z)) ∧
    (1 / √(transportWeight 2 y) ≲ spatial z * √(x z)) := by
  have hv : 1 / √(farWeight 2 y) ≲ spatial z / x z * √(x z) := by
    simp only [spatial, farWeight, Level.weight, Level.expo_two]
    ugrow [local_facts hy, weight_x z, ht]
  exact ⟨hv, by ugrow [hv, local_facts hy, weight_far_pos 2 y, weight_transport 2 y]⟩

omit h in
private lemma late (z y : ∀ [UIdx], d.zone.Loc) (hy : Ev (Local z.val y.val)) :
    (1 / √(bulkWeight (farWeight 2) false y) ≲ spatial z / x z * √(x z)) ∧
    (1 / √(bulkWeight (transportWeight 2) false y) ≲ spatial z * √(x z)) := by
  simp only [bulkWeight, Bool.false_eq_true, ↓reduceIte]
  have hv : 1 / √(farWeight 2 y / x y) ≲ spatial z / x z * √(x z) := by
    simp only [spatial, farWeight, Level.weight, Level.expo_two]
    ugrow [local_facts hy]
  exact ⟨hv, by ugrow [hv, local_facts hy, weight_far_pos 2 y, weight_transport 2 y]⟩

private lemma integrated :
    Often fun n B =>
      ∀ s : d.Time, Ev (s.val ∈ slab t.val n) →
        Stock (N-15) ε θ w w' (L.v w) (L.v w') s (B / (2 : Level).weight s.val) (-7/8) := by
  have hk : N-15+1+4 ≤ (2 : Level).order N := by
    change _ ≤ N-10
    have := h.large
    omega
  have hv := h.costs.v 2
  rw [L.v_sub] at hv
  have v := slabs hv (h.costs'.v 2) hk (fun z => spatial z / x z)
    (fun z y hy ht => (early z y hy ht).1) (fun z y hy => (late z y hy).1)
  have a := slabs (h.costs.a 2) (h.costs'.a 2) hk spatial
    (fun z y hy ht => (early z y hy ht).2) (fun z y hy => (late z y hy).2)
  majorize [v, a, param h (N-15+1)] with n B v a p
  intro s hs
  constructor <;> intro z hz
  · have ht := (hz.time.and hs).mono fun h => h.1.symm ▸ h.2
    refine (v z ht hz.far).trans ?_
    unfold spatial
    ugrow [hz.time.mono fun h => congrArg (2 : Level).weight h]
  · have ht := (hz.time.and hs).mono fun h => h.1.symm ▸ h.2
    refine (a z ht hz.far).trans ?_
    unfold spatial
    ugrow [hz.time.mono fun h => congrArg (2 : Level).weight h]
  · refine (p s hs z hz).trans ?_
    have hw : Ev (0 < (2 : Level).weight s.val ∧
        (2 : Level).weight s.val ≤ (3 : Level).weight s.val) :=
      .of_forall ⟨(2 : Level).weight_pos s.mem.1,(2 : Level).weight_le s.mem.1⟩
    ugrow [hw]

end

/-!
## Radial derivative of the nonexceptional Weyl component

Suppose the full Weyl error `u` through order k+1 and the source through
order k cost `r`. Conormal coefficients through order k are assumed
bounded, all at a single point. Then at order k the radial derivative
`x ∂ₓ` of its Q component costs `r * x`, since the singular part of the
system is precisely a regular isomorphism on Q times `∂ₓ`.

Working with prices for paired fields. For the isomorphism estimate
we use the twisted derivatives already available: important structure
at high orders anyway, here just convenient because they commute
with the projections and singular coefficient.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (s : Shape E)

/-- Regular part of the main coefficients. -/
private def reg (d : Drum) (i : Option Axis) : Jet d.zone (End E) :=
  if i = some .radial then ((1/2 : ℝ) • d.jx) • s.Pj d else s.mainJ d i

variable (K : Option Axis → Jet d.zone (End E)) (u : Jet d.zone E)

private def regular : Jet d.zone E :=
  ∑ i, ((reg s d i).ap (s.spin.Y? i u) + (K i).ap (s.spin.Y? i u))

private lemma ident :
    d.jx • (regular s K u - s.Lj K u) = (s.Aj d).ap (u.Z .radial) := by
  rw [regular, Shape.Lj, ← Finset.sum_sub_distrib, Finset.sum_eq_single (some .radial)]
  · rw [reg, ite_eq_left rfl, Shape.mainJ, Rep.Y?_some, Rep.Y_radial]
    apply Jet.ext
    intro i z
    simp only [Jet.run_smul, Jet.run_ap, Jet.run_add, Jet.run_sub,
      add_apply, sub_apply, smul_apply, add_sub_add_right_eq_sub, sub_sub_cancel,
      d.jx_apply, d.jxi_apply]
    rw [smul_inv_smul₀ (d.good.x_pos z.property).ne']
  · intro i _ hi
    rw [reg, ite_eq_right hi]
    exact Jet.ext fun _ => sub_self _
  · exact fun h => (h (Finset.mem_univ _)).elim

private lemma reg_cap (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) (i : Option Axis) :
    Jet.ZCap z k false (reg s d i) 1 := by
  have n := (d.jang_pcap z k).zcap
  have x := (d.jx_pcap z k).zcap
  have p : Jet.ZCap z k false (s.Pj d) 1 := n.smooth s.cdP
  match i with
  | some .time => exact n.smooth s.cdT
  | some (.ang j) => exact n.smooth (s.cdB j)
  | some .radial => exact (x.real_smul _).smul_unit p
  | none => exact (x.real_smul 2).smul_unit p

variable {K u} {K' : Option Axis → Jet d.zone (End E)} {u' : Jet d.zone E}
  {z : ∀ [UIdx], d.zone.Loc} {k : ℕ} {ε r : Hy ℝ} {θ : Bool}

/-- Q projection at same price. -/
private lemma Ticket.q (h : Ticket z k ε θ u u' r) :
    Ticket z k ε θ (s.q u) (s.q u') r := by
  have hQ : Jet.ZCap z k false (s.Qj d) 1 :=
    (d.jang_pcap z k).zcap.smooth s.cdQ
  exact h.act_one (rate_self hQ)

private lemma regular_ticket (h : Ticket z (k+1) ε θ u u' r)
    (hK : ∀ i, Rate z k ε (K i) (K' i) 1) :
    Ticket z k ε θ (regular s K u) (regular s K' u') r := by
  refine Ticket.sum fun i _ => ?_
  have Y : Ticket z k ε θ (s.spin.Y? i u) (s.spin.Y? i u') r := by
    cases i with
    | none => exact h.mono k.le_succ
    | some a => exact (h.Z a).sub ((h.mono k.le_succ).map (s.spin.op a))
  exact (Y.act_one (rate_self (reg_cap s z k i))).add (Y.act_one (hK i))

variable {s} [FiniteDimensional ℝ E] (hs : s.Good)
include hs

private lemma q_bound (z : ∀ [UIdx], d.zone.Loc) (v : Hy E) :
    ‖s.Q (ang z) v‖ ≲ ‖s.A (ang z) v‖ := by
  have h := (hs.scale_A z v).1.2
  have h' := s.pairing (s.Q (ang z) v) (s.A (ang z) v)
  have e [UIdx] : s.g v (s.A (ang z) v) = s.g (s.Q (ang z) v) (s.A (ang z) v) := by
    rw [(hs.loc z).g_A v v, (hs.loc z).AQ]
  simp only [e] at h
  ugrow [h, h']

private lemma inverse_cap (h : Jet.ZCap z k θ ((s.Aj d).ap u) r) :
    Jet.ZCap z k θ (s.q u) r := by
  refine (Jet.zcap_iff_Ys s.spin).mpr fun l hl => ?_
  have hl' := h.val_Ys s.spin l hl
  rw [Rep.Ys_ap_parallel s.spin _ _ _ _ hs.Y_Aj] at hl'
  rw [hs.Ys_q]
  exact Rel.pre (q_bound hs z (s.spin.Ys l u z)) hl'

private lemma inverse (h : Ticket z k ε θ ((s.Aj d).ap u) ((s.Aj d).ap u') r) :
    Ticket z k ε θ (s.q u) (s.q u') r := by
  refine ⟨inverse_cap hs h.right, ?_⟩
  rw [← s.q_sub]
  apply inverse_cap hs
  have e : (s.Aj d).ap (u - u') = (s.Aj d).ap u - (s.Aj d).ap u' :=
    Jet.ext fun _ => map_sub ..
  rw [e]
  exact h.diff

private theorem radial_q
    (hx : Jet.ZCap z k false d.jx (x z))
    (h : Ticket z (k+1) ε θ u u' r)
    (hK : ∀ i, Rate z k ε (K i) (K' i) 1)
    (hL : Ticket z k ε θ (s.Lj K u) (s.Lj K' u') r) :
    Ticket z k ε θ ((s.q u).Z .radial) ((s.q u').Z .radial) (x z * r) := by
  have commute (f : Jet d.zone E) : (s.q f).Z .radial = s.q (f.Z .radial) := by
    simpa only [Rep.Ys_cons, Rep.Ys_nil, Rep.Y_radial] using hs.Ys_q [.radial] f
  rw [commute, commute]
  apply inverse hs
  rw [← ident s K u, ← ident s K' u']
  exact ((regular_ticket s h hK).sub hL).smul hx

end

/-!
## Gain on Weyl projection

The coefficient rates at this stage merely need bounded connection
inputs (`peak`); no decay or radial regularity of the coefficients is
needed. `radial_q` then gives the improved price on radial derivatives
of v, and hence by radial integration we put v at the connection
price.
-/

variable {k : ℕ} {s t : d.Time} {ε : Hy ℝ} {θ : Bool}
    {z : ∀ [UIdx], d.zone.Loc}
variable {L : Law P W A} {w w' : Wave d P W A} {N : ℕ} (h : L.Pair w w' N ε θ t)

section
include h

public lemma param_ticket (k : ℕ) (ht : Ev (z.val 0 ≤ t.val)) :
    Ticket z k ε θ w.p w'.p 1 :=
  ⟨h.param'.p k z ht, by simpa only [mul_one, Wave.sub_p] using h.param.p k z ht⟩

private lemma slot_rate (hk : k ≤ N-15) (ht : Ev (z.val 0 ≤ t.val)) (hx : Ev (x z ≤ 1/8)) :
    Rate z k ε (L.slot w) (L.slot w') 1 := by
  refine (rate_self (d.jang_pcap z k).zcap).pair
    (((rate_self (d.jx_pcap z k).zcap).pair ((param_ticket h k ht).rate h.tiny.bound)).pair ?_)
  refine rate_of_caps h.tiny.bound ((h.peak' z ht hx).mono hk).bound ?_
  simpa only [mul_one, L.basic_sub] using (h.peak z ht hx).mono hk

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ W] [FiniteDimensional ℝ A]

private lemma better_radial (hk : k ≤ N-15) (ht : Ev (z.val 0 ≤ t.val))
    (hz : Ev (x z ≤ 1/8)) (hx : x z ≺ 1) {b : Hy ℝ}
    (hu : Ticket z (k+1) ε θ w.u w'.u b)
    (ha : Ticket z k ε θ w.a w'.a b)
    (hq : Ticket z k ε θ w.q w'.q b) :
    Ticket z k ε θ ((L.v w).Z .radial) ((L.v w').Z .radial) (x z * b) := by
  let := FiniteDimensional.complete ℝ W
  have c := slot_rate h hk ht hz
  have hK (i) : Rate z k ε (L.Kj w i) (L.Kj w' i) 1 :=
    c.smooth .rfl (L.cdK i)
  have f : Rate z k ε (L.fj w) (L.fj w') 1 :=
    c.smooth .rfl L.cdf
  have basic : Ticket z k ε θ (L.basic w) (L.basic w') b := ha.map L.drop
  exact radial_q h.good.shape (d.jx_cap z k) hu hK
    (((basic.pair hq).act_one f).congr
      (h.follows z ht hx).1.symm (h.follows' z ht hx).1.symm)

private theorem better_projection (hk : k ≤ N-15) (hs : s ≤ t)
    {q : ℝ} {r : Hy ℝ} (hq : q < 0)
    (c : Stock k ε θ w w' w.u w'.u s r q) (hz : On s z) :
    Ticket z k ε θ (L.v w) (L.v w') (r * x z ^ q) := by
  refine (gain hq.ne hz (fun m hm => (c.curv m hm).q L.shape) ?_).trans
    (by ugrow [hz.one hq.le])
  intro m hm hx
  have xw := weight_x m
  exact (better_radial h hk (hm.le hs) hm.far hx (c.curv m hm)
    (((c.a m hm).mono k.le_succ).trans (by ugrow [xw]))
    (((c.param m hm).mono k.le_succ).trans (by ugrow [xw, hm.one hq.le]))).trans
      (by ugrow [xw])

end

/-!
## Transport estimates

We complete the estimates using the connection transport equation.
This gains an x on the Euler radial derivative. Thus a crude estimate
at price `x^(-7/8)` becomes bounded by radial integration.

With the full curvature stock we can afford the entire connection
source: the coupling to exceptional curvature comes with an x and
the other projection is cheaper (by the Weyl improvement).
With just the projected curvature stock we work on the deep components:
they don't see exceptional curvature, and the coupling comes with an x.
The latter case gives us slab-summable bounds.
-/

variable {r : Hy ℝ}

/-- Transport gain for a field. -/
private lemma gain_transport {f f' : Jet d.zone A}
    (hc : ∀ m : ∀ [UIdx], d.zone.Loc, On s m →
      Ticket m (k+1) ε θ f f' (r * x m ^ (-7/8 : ℝ)))
    (hr : ∀ m : ∀ [UIdx], d.zone.Loc, On s m → x m ≺ 1 →
      Ticket m k ε θ (Jet.D d.thread f) (Jet.D d.thread f') (r * x m ^ (-7/8 : ℝ)))
    (hz : On s z) : Ticket z k ε θ f f' r := by
  refine (gain (r := r) (show (1:ℝ)/8 ≠ 0 by norm_num) hz ?_ ?_).trans (by ugrow [weight_x z])
  · exact fun m hm => (hc m hm).trans (by ugrow [weight_x m])
  · exact fun m hm hx =>
      ((hc m hm).radial (hr m hm hx) (d.jx_cap m k)).trans (by ugrow [weight_x m])

private lemma split_rate (L : Law P W A) :
    Rate z k ε (L.splitJ d) (L.splitJ d) 1 :=
  rate_self ((d.jang_pcap z k).zcap.smooth L.cdSplit)

include h

public lemma base_rate (k : ℕ) (ht : Ev (z.val 0 ≤ t.val)) :
    Rate z k ε (d.jang.pair (d.jx.pair w.p)) (d.jang.pair (d.jx.pair w'.p)) 1 :=
  (rate_self (d.jang_pcap z k).zcap).pair <|
    (rate_self (d.jx_pcap z k).zcap).pair <| (param_ticket h k ht).rate h.tiny.bound

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A]

public lemma hj_rate (k : ℕ) (ht : Ev (z.val 0 ≤ t.val)) :
    Rate z k ε (L.hj w) (L.hj w') 1 := by
  let := FiniteDimensional.complete ℝ A
  exact (base_rate h k ht).smooth .rfl L.cdh

private lemma source_ticket {u u' : Jet d.zone W} (hs : s ≤ t)
    (c : Stock k ε θ w w' u u' s r (-7/8)) (hz : On s z) :
    Ticket z k ε θ (L.sourceA w) (L.sourceA w') (r * x z ^ (-7/8 : ℝ)) := by
  have aq := (c.a z hz).pair ((c.param z hz).trans (by ugrow [weight_x z]))
  exact (aq.mono k.le_succ).act_one (hj_rate h k (hz.le hs))

private lemma better_deep (hk : k ≤ N-15) (hs : s ≤ t)
    (c : Stock k ε θ w w' (L.v w) (L.v w') s r (-7/8)) (hz : On s z) :
    Ticket z k ε θ (L.deep w) (L.deep w') r := by
  refine gain_transport (fun m hm => (c.a m hm).act_one (split_rate L)) ?_ hz
  intro m hm hx
  have ht := hm.le hs
  have sr := (h.good.coupling_prices .rfl (slot_rate h hk ht hm.far)
    (rate_self (d.jx_cap m k))).2
  have v := ((c.curv m hm).mono k.le_succ).act sr
  have a := (source_ticket h hs c hm).act_one (split_rate L)
  exact (a.add (v.trans (by ugrow [weight_x m]))).congr
    (Law.deep_eq h.good h.follows m ht hx).symm
    (Law.deep_eq h.good h.follows' m ht hx).symm

variable [FiniteDimensional ℝ W]

public lemma thread_ticket (hk : k ≤ N-15) (hs : s ≤ t)
    (c : Stock k ε θ w w' w.u w'.u s r (-7/8)) (hz : On s z) (hx : x z ≺ 1) :
    Ticket z k ε θ (Jet.D d.thread w.a) (Jet.D d.thread w'.a)
      (r * x z ^ (-7/8 : ℝ)) := by
  let := FiniteDimensional.complete ℝ A
  have ht := hz.le hs
  have slot := slot_rate h hk ht hz.far
  have rp := (h.good.coupling_prices .rfl slot (rate_self (d.jx_cap z k))).1
  have rj : Rate z k ε (L.Rj w) (L.Rj w') 1 := slot.smooth .rfl L.cdR
  have u := ((c.curv z hz).mono k.le_succ).act rp
  have v := (better_projection h hk hs (by norm_num) c hz).act_one rj
  exact ((source_ticket h hs c hz).add ((u.trans (by ugrow [weight_x z])).add v)).congr
    (Law.shallow_eq h.follows z ht hx).symm
    (Law.shallow_eq h.follows' z ht hx).symm

public lemma better_a (hk : k ≤ N-15) (hs : s ≤ t)
    (c : Stock k ε θ w w' w.u w'.u s r (-7/8)) (hz : On s z) :
    Ticket z k ε θ w.a w'.a r :=
  gain_transport c.a (fun _ => thread_ticket h hk hs c) hz

/-! ## Collect the output -/

private lemma pointwise (z : ∀ [UIdx], d.zone.Loc)
    (ht : Ev (z.val 0 ≤ t.val)) (hx : Ev (x z ≤ 1/8)) :
    Ticket z (N-20) ε θ w.u w'.u (x z ^ (-13/8 : ℝ)) ∧
    Ticket z (N-20) ε θ (L.v w) (L.v w') (x z ^ (-5/8 : ℝ)) ∧
    Ticket z (N-15) ε θ w.a w'.a 1 := by
  let s : d.Time := ⟨z.val 0, z.property.1⟩
  have hz : On s z := ⟨.of_forall rfl,hx⟩
  have hs : s ≤ t := ht
  have sn : Ev (0 ≤ s.val) := .of_forall s.mem.1
  have c := finest h hs
  refine ⟨((c.curv z hz).mono (Nat.le_succ _)).trans (by ugrow [weight_x z]), ?_,
    (better_a h le_rfl hs (decaying h hs) hz).trans (by unfold slow; ugrow [sn])⟩
  simpa only [one_mul] using better_projection h (by omega) hs (by norm_num) c hz

public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Pair.low :
    L.Low (w - w') N ε θ t ∧ L.Low w' N 1 true t := by
  have slabwise : Often fun n B =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val n) → Ev (x z ≤ 1/8) →
        Ticket z (N-15) ε θ (L.deep w) (L.deep w') (B / ((2 : Level).weight (z.val 0))) := by
    refine Major.mono (integrated h) fun n B c z ht hx => ?_
    let s : d.Time := ⟨z.val 0, z.property.1⟩
    have hs : s ≤ t := ht.mono fun h => (slab_subset h).2
    exact better_deep h le_rfl hs (c s ht) ⟨.of_forall rfl,hx⟩
  constructor <;> constructor
  · intro z ht hx
    obtain ⟨u,v,a⟩ := pointwise h z ht hx
    rw [L.v_sub]
    exact ⟨u.diff,v.diff,by simpa only [mul_one,Wave.sub_a] using a.diff⟩
  · refine Major.mono slabwise fun _ _ p z ht hx => ?_
    simp only [L.deep_sub, mul_div_assoc]
    exact (p z ht hx).diff
  · intro z ht hx
    obtain ⟨u,v,a⟩ := pointwise h z ht hx
    simp only [one_mul]
    exact ⟨u.right,v.right,a.right⟩
  · refine Major.mono slabwise fun _ _ p z ht hx => ?_
    simp only [one_mul]
    exact (p z ht hx).right

end LowOrder

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

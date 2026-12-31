module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeFoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Slides through exposure profiles

Part of effective operator prices through the analytic sleeves used in ADS.
We prove a local criterion `Motor` for carrying along tested arcs through the
integral operators, even with thin crossing collars in the previous
approximations. There will be cases with depth-preserving motion along
the ruling itself (easy) and cases without (also called `hard`). For the
latter, check transverse crossings at the dangerous child points.
The depth-preserving motion then uses a local change of contour in the
integration.

Specifically we check the hypotheses of the motion transport theorem
(`Cross.AffineTrace`), over a single kernel. The same lane and the same
probes work at the endpoints of the kernel move; there is no charge to
accumulate.

The `Ticket` condition on a launch profile has the same format for
depth-preserving and for crossing cases. The crucial point is that
slippage in launch labels does **not** depend on affine time. This
allows us to continue along the same ruling if we have a ticket at a
child. (The chart might get much more sensitive in some variables there.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set ZoomCalc
open DSL Room Room.Zones Stave ChirpPair Room.Zones.Cross

variable [Zoom]

@[expose] public section

/-- A region through which we will price analytic probes, protecting one
depth in its exposed part. -/
structure Lane extends Grid where
  pocket : Set Pin
  exposure : Set Pin
  depth : Pin → K
  width : Pin → K

namespace Lane
variable (L : Lane)

/-- Fine displacement condition. -/
def nudge (x y : Pin) : Prop :=
  L.near x y ∧ (x ∈ L.exposure →
    High 0 ((L.depth y - L.depth x) / (|L.depth x| + L.width x)))

def probes : Roger :=
  travels L.pocket L.nudge

def den (x : Pin) : K :=
  |L.depth x| + L.width x

/-- Danger of sensitivity to fine displacement. -/
def thin (x : Pin) : Prop :=
  x ∈ L.exposure ∧ High L.T (L.den x)

structure OK : Prop where
  near : Equivalence L.near
  keeps {x y} : x ∈ L.pocket → L.nudge x y →
    y ∈ L.pocket ∧ (x ∈ L.exposure ↔ y ∈ L.exposure)
  pos {x} : x ∈ L.pocket → x ∈ L.exposure → 0 < L.width x
  slow {x y} : x ∈ L.pocket → x ∈ L.exposure → L.near x y →
    High 0 ((L.width y - L.width x) / L.width x)
  arc {x} : x ∈ L.pocket → x ∈ L.exposure → Hol L.depth {y | L.near x y}
  high {x y} : x ∈ L.pocket → x ∈ L.exposure → L.near x y → High L.T (L.depth y - L.depth x)

end Lane

abbrev Track := K → Ruling

def charts (r : Track) : Charts :=
  fun v => (r v).chart

def guard (r : Track) (s : Side) (e : Step) : K :=
  Cross.limit (r e.1) s e.2

def slope (r : Track) (e : Step) : K :=
  (r e.1).warp.slope e.2

def tail (r : Track) (e : Step) : K :=
  (r e.1).warp.g ((r e.1).warp.bend e.2)

def rate (r : Track) (e : Step) : K :=
  difZ (r e.1).warp.slope e.2 (0, 1)

/-- Ruling fields along a path. -/
structure Clutch (r : Track) (b : Path) : Prop where
  light : Arc (glow (charts r) ∘ b)
  guards (s) : Arc (guard r s ∘ b)
  slope : Arc (slope r ∘ b)
  tail : Arc (tail r ∘ b)
  rate : Arc (rate r ∘ b)

def shift (e : Step) (g : K) : Step :=
  (e.1, e.2.1, e.2.2 + g)

structure Starts (L : Lane) (r : Track) (e : Step) : Prop where
  pocket : pin (charts r) e ∈ L.pocket
  lit : Bright (glow (charts r) e)

structure Goes (r : Track) (s : Side) (e : Step) (g : K) : Prop where
  lit : Bright (glow (charts r) (shift e g))
  limit : Bright (guard r s (shift e g))
  side : 0 < s.sign * g

/-- Local price-engine criterion.
`Starts` are points over our sleeve with a detectable light marker;
`Goes` are moves outward in the lane to a guarded, lit child (`swing`
ensures these are still in the lane). Through any start, require:
* Normal controls of the rate of the slope, in particular a positive
  real lower bound.
* A ticket, giving motion in this ruling chart through the lane.
  It must include the fine probes but be contained in
  - ordinary probes in the hard case;
  - fine probes in the easy case.
* Regularity of ruling fields along path arcs in the ticket.
* In the hard case: the ruling is transverse at potential risks
  (thin children reached in an outgoing move).
  Among the risks for one parent, in a small real interval, require
  uniqueness of such a crossing at the ordinary probe width.
-/
structure Motor (L : Lane) (r : Track) (p : Skid) (hard : Prop) : Prop where
  ok : L.OK
  knows (v) : Knows (r v)
  g (v l y z) : Price 0 (((r v).warp.g (l, y) - (r v).warp.g (l, z)) / (y-z))
  small {e} : Starts L r e → |slope r e| ≤ 1
  price {e} : Starts L r e → Price 0 (rate r e)
  fast : ∃ α : ℝ, 0 < α ∧ ∀ e, Starts L r e → K.real α ≤ Heel.rate r e
  ticket {e} : Starts L r e →
    ∃ q, Ticket L.toGrid p (charts r) e q ∧ {x | L.nudge (pin (charts r) e) x} ⊆ q ∧
      ∀ x ∈ q, L.near (pin (charts r) e) x ∧ (¬hard → L.nudge (pin (charts r) e) x)
  clutch {e} : Starts L r e → rides L.toGrid p e (Clutch r)
  swing {s e g} : Starts L r e → Goes r s e g → ∀ u ∈ uIcc 0 g, Starts L r (shift e u)
  transverse : hard → ∀ {s e g}, Starts L r e → Goes r s e g →
    L.thin (pin (charts r) (shift e g)) →
    Low 0 (difZ (L.depth ∘ pin (charts r) ∘ shift e) g 1)
  unique : hard → ∀ {e}, Starts L r e → ∃ δ : ℝ, 0 < δ ∧ ∀ {s g u},
    Goes r s e g → Goes r s e u →
    L.thin (pin (charts r) (shift e g)) → L.thin (pin (charts r) (shift e u)) →
    |u-g| ≤ K.real δ → High L.T (u-g)

end

variable {L : Lane}

/-! ## Lane utilities -/

public section

theorem ratio_price {a b : K} (ha : a ≠ 0) (h : High 0 ((b-a)/a)) :
    Price 0 (b/a) ∧ Low 0 (b/a) := by
  have e : b/a = 1 + (b-a)/a := by rw [sub_div, div_self ha, add_sub_cancel]
  rw [e]
  exact ⟨Price.one.add h.price, bright_one.low.add h⟩

theorem high_ratio {a b c : K} (hb : b ≠ 0) (h : High 0 (a/b)) (g : Price 0 (b/c)) :
    High 0 (a/c) := by
  have p := h.mul_price g
  rwa [add_zero, ← mul_div_assoc, div_mul_cancel₀ _ hb] at p

namespace Lane.OK

variable (ok : L.OK) {x y z : Pin}
include ok

theorem den_pos (hx : x ∈ L.pocket) (hx' : x ∈ L.exposure) : 0 < L.den x :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (ok.pos hx hx')

theorem thick (hx : x ∈ L.pocket) (h : ¬ L.thin x) (g : L.near x y) : L.nudge x y := by
  refine ⟨g, fun hx' => ?_⟩
  have l : Low L.T (L.den x) := fun l => h ⟨hx', l⟩
  simpa only [sub_self, den] using (ok.high hx hx' g).div l

theorem slow_den (hx : x ∈ L.pocket) (hx' : x ∈ L.exposure) (g : L.nudge x y) :
    High 0 ((L.den y - L.den x) / L.den x) := by
  have w := ok.pos hx hx'
  have p : Price 0 (L.width x / L.den x) := by
    apply (Price.one (A := K)).of_abs_le
    rw [abs_div, abs_one, abs_of_pos w, abs_of_pos (ok.den_pos hx hx'),
      div_le_one (ok.den_pos hx hx')]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have s := high_ratio w.ne' (ok.slow hx hx' g.1) p
  unfold den
  rw [add_sub_add_comm, add_div]
  refine High.add ((g.2 hx').of_abs_le ?_) s
  rw [abs_div, abs_div]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub ..) (abs_nonneg _)

theorem reroot (hx : x ∈ L.pocket) (g : L.nudge x y) (h : L.nudge x z) : L.nudge y z := by
  refine ⟨ok.near.trans (ok.near.symm g.1) h.1, fun hy' => ?_⟩
  have hx' := (ok.keeps hx g).2.mpr hy'
  have d := (ok.den_pos hx hx').ne'
  apply high_ratio d
  · rw [← sub_sub_sub_cancel_right (L.depth z) (L.depth y) (L.depth x), sub_div]
    exact (h.2 hx').sub (g.2 hx')
  · have i := (ratio_price d (ok.slow_den hx hx' g)).2.inv
    rwa [neg_zero, inv_div] at i

theorem pose {a : K → Pin} (ha : a ∈ L.probes) {t : K} (ht : t ∈ delta) :
    a t ∈ L.pocket ∧ MapsTo a delta {y | L.nudge (a t) y} :=
  ⟨(ok.keeps ha.2.1 (ha.2.2 t ht)).1, fun _ hu => ok.reroot ha.2.1 (ha.2.2 t ht) (ha.2.2 _ hu)⟩

end Lane.OK

/-- A path with allowed slippage. -/
structure Journey (g : Grid) (p : Skid) (b : Path) : Prop where
  arc : Arc b
  reach {t u} : t ∈ delta → u ∈ delta → reaches g p (b t) (b u)

theorem Ticket.entry {p : Skid} {y : Charts} {e : Step} {q : Set Pin} (ok : L.OK)
    (ticket : Ticket L.toGrid p y e q) (sub : {x | L.nudge (pin y e) x} ⊆ q)
    {a} (ha : a ∈ L.probes) {t} (ht : t ∈ delta) (he : a t = pin y e) :
    ∃ z : K → Coord K, Journey L.toGrid p (fun u => ((a u).1, z u)) ∧
      ((a t).1, z t) = e ∧ EqOn (fun u => pin y ((a u).1, z u)) a delta := by
  rw [← he] at sub
  obtain ⟨c, hc, ce, f, s⟩ := ticket.pull ha.1 ht he (fun _ hu => sub ((ok.pose ha ht).2 hu))
  let b (u) : Step := ((a u).1, (c u).2)
  have bc (u) (hu : u ∈ delta) : b u = c u :=
    Prod.ext (congrArg Prod.fst (f u hu)).symm rfl
  have P {u} (hu : u ∈ delta) : pin y (b u) = a u := by rw [bc u hu]; exact f u hu
  have j : Journey L.toGrid p b := by
    refine ⟨ha.1.fst.pair hc.snd, ?_⟩
    intro u v hu hv
    rw [bc u hu, bc v hv]
    exact s _ hu _ hv
  exact ⟨_, j, (bc t ht).trans ce, fun _ hu => P hu⟩

end

public theorem between [IntegrationTheory] {a b : K} {f f' : K → K} (l : LiftsOn f (uIcc a b))
    (d : ∀ x ∈ uIoo a b, HasDifZ f x 1 (f' x)) :
    ∃ x ∈ uIcc a b, f b - f a = f' x * (b-a) := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · rw [uIcc_of_le lt.le] at l ⊢
    rw [uIoo_of_lt lt] at d
    obtain ⟨x, hx, h⟩ := mean_valueZ lt l d
    exact ⟨x, Ioo_subset_Icc_self hx, h⟩
  · exact ⟨a, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge gt.le] at l ⊢
    rw [uIoo_of_gt gt] at d
    obtain ⟨x, hx, h⟩ := mean_valueZ gt l d
    exact ⟨x, Ioo_subset_Icc_self hx, by rw [← neg_sub (f a), h, ← mul_neg, neg_sub]⟩

/-! ## Control of signature gaps -/

public theorem shift_zero (e : Step) : shift e 0 = e := by simp [shift]

variable {r : Track} {p : Skid} {hard : Prop} {s : Side} {e : Step}

namespace Motor

variable (m : Motor L r p hard)
include m

private theorem scale [ArcTheory] [IntegrationTheory] {h u : K} (hh : 0 < h)
    (he : Starts L r e) (go : Goes r s e (h*u)) :
    ∃ e', Starts L r e' ∧
      (slope r (shift e (h*u)) - slope r e) / h = rate r e' * u := by
  obtain ⟨_, q⟩ := (m.knows e.1).slope
  let a (x : K) := (e.2.1, e.2.2 + x)
  have l : LiftsOn (slope r ∘ shift e) (uIcc 0 (h*u)) :=
    q.lifts.comp (f := a) (.pair (.const _) (.add (.const _) .id)) (fun _ _ => trivial)
  have d (x) : HasDifZ (slope r ∘ shift e) x 1 (rate r (shift e x)) := by
    have v : HasDifZ a x 1 (0, 0+1) := .pair (.const _) (.add (.const _) .id)
    rw [zero_add] at v
    exact v.comp ((q.hol _).at_disc mem_disc_self)
  obtain ⟨x, hx, hl⟩ := between l (fun x _ => d x)
  simp only [Function.comp_apply, shift_zero, sub_zero] at hl
  refine ⟨_, m.swing he go x hx, ?_⟩
  rw [hl, div_eq_iff hh.ne']
  ac_rfl

private theorem slope_sign {g : K}
    (hg : 0 < s.sign * (slope r (shift e g) - slope r e)) :
    0 < s.sign * g := by
  have mono := (m.knows e.1).warp.strictMono_slope e.2.1
  change 0 < s.sign * ((r e.1).warp.slope (e.2.1, e.2.2 + g) -
    (r e.1).warp.slope (e.2.1, e.2.2)) at hg
  cases s <;> simp [Side.sign, sub_pos] at hg ⊢
  · simpa using mono.lt_iff_lt.mp hg
  · simpa using mono.lt_iff_lt.mp hg

omit m in
private theorem abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

private structure Size (r : Track) (s : Side) (e : Step) (h u : K) : Prop where
  goes : Goes r s e (h*u)
  small : h ≤ 4
  low : Low 0 (s.sign * u)
  cap {α : ℝ} : 0 < α → (∀ e, Starts L r e → K.real α ≤ rate r e) → |u| ≤ K.real (2 / α)

private theorem size [ArcTheory] [IntegrationTheory] [ChartTheory] {h u : K} (hh : 0 < h)
    (he : Starts L r e) (app : Cross.appears (r e.1) s h e.2 (shift e (h*u)).2) :
    Size (L := L) r s e h u := by
  obtain ⟨lit, guard, lo, hi⟩ := app
  change 1/2 ≤ s.sign * ((slope r (shift e (h*u)) - slope r e) / h) at lo
  change s.sign * ((slope r (shift e (h*u)) - slope r e) / h) ≤ 2 at hi
  have lo' := lo
  rw [← mul_div_assoc, le_div_iff₀ hh] at lo'
  have go : Goes r s e (h*u) :=
    ⟨visible_iff.mp lit, visible_iff.mp guard, m.slope_sign (lt_of_lt_of_le (by positivity) lo')⟩
  have gu : 0 < s.sign * u := by
    have gh := go.side
    rw [mul_left_comm] at gh
    exact pos_of_mul_pos_right gh hh.le
  obtain ⟨e', he', hg⟩ := m.scale hh he go
  rw [hg, mul_left_comm] at lo hi
  refine ⟨go, ?_, ?_, ?_⟩
  · have sm := abs_sub (slope r (shift e (h*u))) (slope r e)
    have le := lo'.trans (le_abs_self _)
    rw [abs_mul, abs_sign, one_mul] at le
    have near := m.swing he go _ right_mem_uIcc
    linarith only [le, sm, m.small he, m.small near]
  · intro h
    have a := (m.price he').mul_high h
    rw [add_zero] at a
    have b : Bright (rate r e' * (s.sign * u)) := ⟨1/2, by norm_num, by simpa [map_ofNat] using lo⟩
    exact b.low a
  · intro α hα hf
    have ha := (Bright.real hα).pos
    rw [map_div₀, map_ofNat, le_div_iff₀ ha, mul_comm]
    have au : |u| = s.sign * u := by rw [← abs_of_pos gu, abs_mul, abs_sign, one_mul]
    rw [au]
    exact (mul_le_mul_of_nonneg_right (hf e' he') gu.le).trans hi

private theorem price_gap [ArcTheory] [IntegrationTheory] {h u : K} (hh : 0 < h)
    (hu : Price 0 u) (he : Starts L r e) (go : Goes r s e (h*u)) :
    Price 0 (Cross.gap (r e.1) h e.2 (shift e (h*u)).2) := by
  let y := slope r (shift e (h*u))
  let z := slope r e
  have a : Price 0 ((y-z)/h) := by
    obtain ⟨_, he', hg⟩ := m.scale hh he go
    unfold y z
    rw [hg]
    simpa only [add_zero] using (m.price he').mul hu
  refine a.pair ?_
  let f (x) := (r e.1).warp.g (e.2.1, x)
  change Price 0 ((f y - f z) / h)
  by_cases g : y = z
  · rw [g, sub_self, zero_div]
    exact Price.zero
  have b := (m.g e.1 e.2.1 y z).mul a
  rwa [add_zero, ← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr g)] at b

/-! ## Riding -/

private structure Route (L : Lane) (r : Track) (p : Skid) (b : Path) : Prop
    extends Journey L.toGrid p b where
  starts {t} : t ∈ delta → Starts L r (b t)
  clutch : Clutch r b

variable {b : Path} {t h : K}

private theorem near {e'} (he : Starts L r e) (g : reaches L.toGrid p e e') :
    L.near (pin (charts r) e) (pin (charts r) e') ∧
    (¬hard → L.nudge (pin (charts r) e) (pin (charts r) e')) := by
  obtain ⟨_, k, -, s⟩ := m.ticket he
  exact s _ (k.rides g)

private theorem clutch_at (ht : t ∈ delta) (he : Starts L r (b t)) (hb : Journey L.toGrid p b) :
    Clutch r b :=
  m.clutch he b hb.arc (fun _ hu => hb.reach ht hu)

omit m in
private theorem holds [ArcTheory] {f : K → K} (hf : Arc f) (p : ∀ t, f t ∈ Icc 0 1)
    (ht : t ∈ delta) (hb : Bright (f t)) {u} (hu : u ∈ delta) : Bright (f u) := by
  apply hb.congr (hf.high_sub _ hu ht)
  intro i _
  apply (Price.one (A := K)).of_abs_le
  rw [abs_one, abs_of_nonneg (p i).1]
  exact (p i).2

private theorem lit [ArcTheory] (ht : t ∈ delta) (he : Starts L r (b t)) (hb : Clutch r b)
    {u} (hu : u ∈ delta) : Bright (glow (charts r) (b u)) :=
  holds hb.light (fun i => (m.knows (b i).1).chart.light _) ht he.lit hu

omit m in
public theorem launch {c : Chart K} (hc : c.Legal) {x} (hx : Bright (c.pad x)) :
    ∃ a, Bright (c.light a) ∧ c.pos a = x := by
  obtain ⟨j, h⟩ : ∃ j, 0 < c.share j x := by
    by_contra! h
    have n := Finset.sum_nonpos (s := Finset.univ) (fun j _ => h j)
    rw [hc.sum_share hx.pos] at n
    exact (not_le.mpr one_pos) n
  exact ⟨_, (hc.light_back hx.pos h).symm ▸ hx, hc.pos_back hx.pos h⟩

private structure Base (L : Lane) (r : Track) (p : Skid) (b : Path) : Prop
    extends Route L r p b where
  nudge {t : K} : t ∈ delta → L.nudge (pin (charts r) (b 0)) (pin (charts r) (b t))

private theorem base [ArcTheory] {a} (ha : a ∈ L.probes) (ht : t ∈ delta)
    (hx : Bright ((r (a t).1).chart.pad (a t).2)) :
    ∃ z : K → Coord K, Base L r p (fun u => ((a u).1, z u)) ∧
      ∀ u ∈ delta, (r (a u).1).chart.pos (z u) = (a u).2 := by
  obtain ⟨s, hs, eq⟩ := launch (m.knows _).chart hx
  let e : Step := ((a t).1, s)
  have pos : pin (charts r) e = a t := Prod.ext rfl eq
  have he : Starts L r e := ⟨pos.symm ▸ (m.ok.pose ha ht).1, hs⟩
  obtain ⟨_, k, S, -⟩ := m.ticket he
  obtain ⟨c, hc, ce, E⟩ := k.entry m.ok S ha ht pos.symm
  let b (u) : Step := ((a u).1, c u)
  rw [← ce] at he
  have j : Journey L.toGrid p b := hc
  have P {u} (hu : u ∈ delta) : pin (charts r) (b u) = a u := E hu
  have cl := m.clutch_at ht he j
  refine ⟨_, (show Base L r p b from ⟨⟨j, ?_, cl⟩, ?_⟩), fun _ hu => congrArg Prod.snd (P hu)⟩
  · intro u hu
    exact ⟨(P hu).symm ▸ (m.ok.pose ha hu).1, m.lit ht he cl hu⟩
  · intro u hu
    rw [P zero_mem_delta, P hu]
    exact ha.2.2 u hu

omit m in
private theorem reaches_shift {e' : Step} {g u : K} (h : reaches L.toGrid p e e')
    (hu : High L.T (u-g)) : reaches L.toGrid p (shift e g) (shift e' u) := by
  refine ⟨h.1, ?_⟩
  change High _ ((e'.2.2 + u) - (e.2.2 + g))
  rw [add_sub_add_comm]
  exact h.2.add hu

private def child (b : Path) (h u : K) (d : K → K) : Path :=
  fun t => shift (b t) (h * (u+d t))

variable {u : K} {d : K → K}

omit m in
private theorem journey (hb : Journey L.toGrid p b) (hd : Shift L.T h d) :
    Journey L.toGrid p (child b h u d) := by
  refine ⟨hb.arc.fst.pair (hb.arc.snd.fst.pair (hb.arc.snd.snd.add
    ((Arc.const _).mul ((Arc.const _).add hd.arc)))), ?_⟩
  intro i j hi hj
  apply reaches_shift (hb.reach hi hj)
  rw [mul_add, mul_add, add_sub_add_left_eq_sub]
  exact (hd.small j hj).sub (hd.small i hi)

private theorem guards (s : Side) (e : Step) : guard r s e ∈ Icc 0 1 := by
  cases s
  · exact (m.knows _).warp.plus _
  · exact (m.knows _).warp.minus _

omit m in
private theorem child_zero (b : Path) (u : K) (hd : Shift L.T h d) :
    child b h u d 0 = shift (b 0) (h * u) := by
  simp [child, hd.zero]

/-- If a child appears somewhere on the proposed path, it rides it
successfully. In particular, the leg persists at parameter 0. -/
private theorem carry [ArcTheory] [ChartTheory] [IntegrationTheory]
    (hb : Route L r p b) (hh : 0 < h) (hd : Shift L.T h d)
    (ht : t ∈ delta)
    (app : Cross.appears (r (b t).1) s h (b t).2 (child b h u d t).2) :
    h ≤ 4 ∧ Route L r p (child b h u d) ∧
      ∀ i ∈ delta, Goes r s (b i) (h*(u+d i)) := by
  let c := child b h u d
  have n := m.size hh (hb.starts ht) app
  have start : Starts L r (c t) := m.swing (hb.starts ht) n.goes _ right_mem_uIcc
  have j : Journey L.toGrid p c := journey hb.toJourney hd
  have cl := m.clutch_at ht start j
  suffices g : ∀ i ∈ delta, Goes r s (b i) (h*(u+d i)) from
    ⟨n.small, ⟨j, fun hi => m.swing (hb.starts hi) (g _ hi) _ right_mem_uIcc, cl⟩, g⟩
  intro i hi
  refine ⟨m.lit ht start cl hi,
    holds (cl.guards s) (fun _ => m.guards s _) ht n.goes.limit hi, ?_⟩
  rw [mul_left_comm]
  apply mul_pos hh
  have tpos := n.goes.side
  rw [mul_left_comm] at tpos
  have tp := pos_of_mul_pos_right tpos hh.le
  have hlt := ((hd.high t ht).sub (hd.high i hi)).abs_lt n.low
  rw [abs_of_pos tp, ← add_sub_add_left_eq_sub (d t) (d i) u,
    ← one_mul |u+d t-(u+d i)|, ← abs_sign s, ← abs_mul, mul_sub] at hlt
  simpa using (abs_lt.mp hlt).2

/-! ## Finding the contour -/

private def here (r : Track) (b : Path) (t g : K) : Pin :=
  pin (charts r) (shift (b t) g)

/-- Which child gaps might need protection in one chart of the contour?
This is tested without shift and at parameter zero. In particular we
don't need any secant hypothesis across multiple parent points. -/
private structure Risk (L : Lane) (r : Track) (hard : Prop) (b : Path) (s : Side) (h : K)
    (c a : ℝ) (g : K) : Prop where
  small : h ≤ 4
  hard : hard
  close : |g / h - K.real c| < K.real a
  goes : Goes r s (b 0) g
  thin : L.thin (here r b 0 g)

omit m in
private theorem price_close {a c : ℝ} (hu : |u - K.real c| < K.real a) : Price 0 u := by
  have h := (Price.real a).of_abs_le (hu.le.trans (le_abs_self _))
  simpa using h.add (Price.real c)

private theorem mesh (hb : Base L r p b) (hh : 0 < h) (s : Side) (c : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ {g u}, Risk L r hard b s h c a g → Risk L r hard b s h c a u →
      u ∈ disc L.T g := by
  by_cases hh' : hard
  swap
  · exact ⟨1, one_pos, fun x => (hh' x.hard).elim⟩
  obtain ⟨δ, hδ, clear⟩ := m.unique hh' (hb.starts zero_mem_delta)
  refine ⟨δ/8, by positivity, ?_⟩
  intro g u hg hu
  apply clear hg.goes hu.goes hg.thin hu.thin
  calc
    |u-g| = |u/h - g/h| * h := by
      rw [← sub_div, abs_div, abs_of_pos hh, div_mul_cancel₀ _ hh.ne']
    _ ≤ (K.real (δ/8) + K.real (δ/8))*4 := by
      apply mul_le_mul_of_nonneg _ hg.small (abs_nonneg _) (by norm_num)
      refine (abs_sub_le _ (K.real c) _).trans (add_le_add hu.close.le ?_)
      rw [abs_sub_comm]
      exact hg.close.le
    _ = _ := by rw [map_div₀, map_ofNat]; ring

private theorem crossing [ArcTheory] (hb : Base L r p b) (hh : 0 < h) (s : Side) (c : ℝ) :
    ∃ a : ℝ, 0 < a ∧ Crossing
      (fun t g => L.depth (here r b t g)) (fun g => L.width (here r b 0 g)) L.T h
      {g | Risk L r hard b s h c a g} := by
  obtain ⟨a, ha, close⟩ := m.mesh hb hh s c
  let D := {g | Risk L r hard b s h c a g}
  have start := hb.starts zero_mem_delta
  have step {g} (hg : g ∈ D) : Starts L r (shift (b 0) g) :=
    m.swing start hg.goes _ right_mem_uIcc
  have w {g} (hg : g ∈ D) : 0 < L.width (here r b 0 g) :=
    m.ok.pos (step hg).pocket hg.thin.1
  have move {g t u} (ht : t ∈ delta) (hu : u ∈ disc L.T g) :=
    reaches_shift (hb.reach zero_mem_delta ht) hu
  have near {g t u} (hg : g ∈ D) (ht : t ∈ delta) (hu : u ∈ disc L.T g) :
      L.near (here r b 0 g) (here r b t u) :=
    (m.near (step hg) (move ht hu)).1
  refine ⟨a, ha, ?_⟩
  exact {
    nonzero := hh.ne'
    bounded := fun _ hg => price_close hg.close
    width := fun _ hg => w hg
    together := fun _ hg _ hu => close hg hu
    transv := fun _ hg => m.transverse hg.hard start hg.goes hg.thin
    hol := by
      intro g hg
      have lift : Hol (fun x => shift (b x.1) x.2) (delta ×ˢ disc L.T g) := by
        have a : Hol (fun x => b x.1) (delta ×ˢ disc L.T g) :=
          hb.arc.hol.comp Hol.id.fst (fun _ hx => hx.1)
        exact a.fst.pair (a.snd.fst.pair (a.snd.snd.add Hol.id.snd))
      obtain ⟨_, k, -⟩ := m.ticket (step hg)
      exact (m.ok.arc (step hg).pocket hg.thin.1).comp
        (k.arc.comp lift (fun _ hx => move hx.1 hx.2))
        (fun _ hx => near hg hx.1 hx.2)
    high := by
      intro g hg t ht u hu
      have f : High L.T (L.depth (here r b 0 g)) :=
        hg.thin.2.of_abs_le ((le_add_of_nonneg_right (w hg).le).trans (le_abs_self _))
      simpa [here] using (m.ok.high (step hg).pocket hg.thin.1 (near hg ht hu)).add f
    anchor := by
      intro g hg tiny
      have zero : 0 ∈ disc L.T g := by
        have a := tiny.mul_price (price_close hg.close)
        rw [add_zero, mul_div_cancel₀ _ hh.ne'] at a
        change High _ (0-g)
        simpa using a.neg
      have n := near hg zero_mem_delta zero
      simp only [here, shift_zero] at n ⊢
      have ex : pin (charts r) (b 0) ∈ L.exposure := by
        by_contra miss
        have nu : L.nudge (pin (charts r) (b 0)) (here r b 0 g) :=
          ⟨m.ok.near.symm n, fun e => (miss e).elim⟩
        exact miss ((m.ok.keeps start.pocket nu).2.mpr hg.thin.1)
      exact ⟨m.ok.pos start.pocket ex, (ratio_price (w hg).ne'
        (m.ok.slow (step hg).pocket hg.thin.1 n)).1, fun _ ht => (hb.nudge ht).2 ex⟩
  }

/-! ## Transport -/

private theorem probe (hb : Base L r p b) :
    (pin (charts r) ∘ b) ∈ L.probes := by
  have s := hb.starts zero_mem_delta
  obtain ⟨_, k, -⟩ := m.ticket s
  exact ⟨k.arc.arc hb.arc (fun _ ht => hb.reach zero_mem_delta ht), s.pocket,
    fun _ ht => hb.nudge ht⟩

variable [ArcTheory] [IntegrationTheory]

private theorem safe (hb : Base L r p b) (hh : 0 < h) (hd : Shift L.T h d)
    (hu : Price 0 u) (hc : Base L r p (child b h u d))
    (go : ∀ t ∈ delta, Goes r s (b t) (h*(u+d t))) :
    Safe (fun t => r (b t).1) {x | (fun t => ((b t).1, x t)) ∈ L.probes}
      s h (fun t => (b t).2) (fun _ => h) (fun t => (child b h u d t).2) := by
  have gap : Arc (fun t => Cross.gap (r (b t).1) h (b t).2 (child b h u d t).2) := by
    simp only [Cross.gap, div_eq_mul_inv]
    exact ((hc.clutch.slope.sub hb.clutch.slope).mul (.const _)).pair
      ((hc.clutch.tail.sub hb.clutch.tail).mul (.const _))
  refine ⟨hc.clutch.light, hc.clutch.guards s, ?_, gap, ?_, (Arc.const _).mul hc.clutch.rate⟩
  · exact ⟨(fun t => (pin (charts r) (child b h u d t)).2), m.probe hc, fun _ _ => rfl⟩
  · exact fun _ ht => gap.high_sub (fun t hi => m.price_gap hh (hu.add (hd.high t hi).price)
      (hb.starts hi) (go t hi)) ht zero_mem_delta

variable [ChartTheory] [CrossTheory]

private theorem run (hb : Base L r p b) (hh : 0 < h) (s : Side) :
    Run (fun t => r (b t).1) {x | (fun t => ((b t).1, x t)) ∈ L.probes}
      s h (fun t => (b t).2) (fun _ => h) := by
  refine ⟨fun _ _ => hh, ?_, ?_⟩
  · obtain ⟨α, hα, f⟩ := m.fast
    exact ⟨_, fun _ ht _ app => (m.size hh (hb.starts ht) app).cap hα f⟩
  intro c
  obtain ⟨a, ha, cr⟩ := m.crossing hb hh s c
  obtain ⟨d, hd, tilt⟩ := CrossTheory.tilt cr
  refine ⟨a, d, ha, hd.arc, hd.high, ?_⟩
  rintro u hu ⟨t, ht, app⟩
  obtain ⟨sm, hc, go⟩ := m.carry hb.toRoute hh hd ht app
  apply m.safe hb hh hd (price_close hu) ⟨hc, ?_⟩ go
  intro i hi
  have start := hc.starts zero_mem_delta
  obtain ⟨near, easy⟩ := m.near start (hc.reach zero_mem_delta hi)
  by_cases soft : ¬hard
  · exact easy soft
  by_cases thin : L.thin (pin (charts r) (child b h u d 0))
  swap
  · exact m.ok.thick start.pocket thin near
  refine ⟨near, fun _ => ?_⟩
  rw [child_zero b u hd] at thin ⊢
  have risk : Risk L r hard b s h c a (h*u) :=
    ⟨sm, not_not.mp soft, by rwa [mul_div_cancel_left₀ _ hh.ne'],
      by simpa [hd.zero] using go 0 zero_mem_delta, thin⟩
  simpa only [child, here, mul_add] using tilt _ risk i hi

/-- Lane probes are safe through integral moves along this ruling. -/
public theorem works : Works 0 r L.probes := by
  intro a ha
  refine CrossTheory.transport ?_ (fun _ _ => m.knows _)
  rintro ⟨t, ht, hx⟩
  obtain ⟨z, hz, pos⟩ := m.base ha ht (visible_iff.mp hx)
  exact ⟨z, ⟨fun _ ht => visible_iff.mpr (hz.starts ht).lit, pos, hz.clutch.light⟩,
    fun s _ hh => ⟨_, m.run hz hh s⟩⟩

end Motor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel

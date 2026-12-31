module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Cleat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Fair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Through-window hard recovery

In an anchored window we charge all momentum at the packet
frequency. Even if the label window was made for a different
slate, the conditions to recover the full hard equations hold:

- For single tickets the window uses axis gauge; the actual
  payment has large component along it.
- For virtual tickets the paid momentum is close to the model
  (at the hard base unit). Thus non-degeneracy against the model
  gauge persists, as does the lower bound for the square.
- The gauge is axial up to a factor in the non-pole virtual
  case; in the pole case it is dual to a momentum close to the
  paid one.

We also give the exact reading formulas through a speaking stem;
these lift both to a primary (even if using a different retention)
and to a complementary solve. Thus in the setting of `Gear`
we have `Counter` (recovery of all proper equations on a festive
edge) and the `Box` of the wage (including recovery on a fresh
leg and exact labels on the hinge).

For F D5, D7–8 and D10.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b}

namespace Pose

open Elastic.Taylor.Oven Pane
open scoped ArrayFast

section
omit [Request] [Design] [Forecast] [Size] [Socket]

theorem charge_dot {u v : K4} {p q} (hu : Price p u) (hv : Price q v) :
    Price (p+q) (u ⬝ᵥ v) :=
  Price.sum fun i _ => (hu i).mul (hv i)

theorem sq_stable {U : KMat 4 4} {u v : K4} {p q}
    (hi : Price 0 U) (hu : Price p u) (hv : Price p v)
    (d : Price q (u-v)) :
    Price (p+q) (SW.sq U u - SW.sq U v) := by
  rw [SW.sq, SW.sq, ← sub_add_sub_cancel _ (u ⬝ᵥ U *ᵥ v) _,
    ← dotProduct_sub, ← Matrix.mulVec_sub, ← sub_dotProduct]
  exact ((charge_dot hu (hi.mulVec d)).mono (by linarith)).add
    ((charge_dot d (hi.mulVec hv)).mono (by linarith))

theorem sq_scale (U : KMat 4 4) (c) (u : K4) :
    SW.sq U (c • u) = c * (c * SW.sq U u) := by
  rw [SW.sq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  rfl

theorem cast_price {u} {p} (h : Price p u) : Price p (cv u) :=
  fun i => (h i).ofK

theorem cast_dot (u v) : KC.ofK (u ⬝ᵥ v) = cv u ⬝ᵥ cv v :=
  (algebraMap K KC).map_dotProduct _ _

theorem cast_scale (c : K) (u) : cv (c • u) = KC.ofK c • cv u :=
  funext fun _ => KC.ofK_mul _ _

theorem cast_sub (u v) : cv (u-v) = cv u - cv v :=
  funext fun _ => KC.ofK_sub _ _

theorem cast_dual {g : KMat 4 4} (hg : g.det ≠ 0) (u) :
    cv (g⁻¹ *ᵥ u) = (cm g)⁻¹ *ᵥ cv u := by
  let k := algebraMap K KC
  have e : (g.map k)⁻¹ = g⁻¹.map k := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hg.isUnit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [show cm g = g.map k from rfl, e]
  exact funext (k.map_mulVec _ _)

abbrev ray₀ : K4 := Pi.single 0 1

theorem cast_axis : cv ray₀ = axis := by
  funext i
  simp only [cv, axis, ray₀, Pi.single_apply]
  split
  · exact KC.ofK_one
  · exact KC.ofK_zero

theorem axial_price : Price 0 ray₀ := by
  intro i
  rw [ray₀, Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem reslice {v Y} (h : SW.Slice (cv v) Y) (c : K) :
    SW.Slice (cv (c • v)) Y :=
  ⟨h.1, by rw [cast_scale, Matrix.mulVec_smul, h.2, smul_zero]⟩

end

section
omit [Socket]

variable (a : Pose o)

abbrev steer := (b.boost a.n.date)⁻¹
abbrev unit := o.a.freq a.n
abbrev push (t : Row b.page) (q) := a.steer • beat o t q

theorem push_cast (t : Row b.page) (q) :
    cv (a.push t q) = (KC.ofK a.unit)⁻¹ • Forge.cvec (t.hz q) := by
  rw [push, beat, smul_smul, ← mul_inv_rev, cast_scale, KC.ofK_inv]
  rfl

variable [FrameTheory] (g : Ground o)
include g

theorem steer_price : Price 0 a.steer :=
  (g.atlas.tariff.boost_low _).inv.mono (neg_zero.ge)

theorem steer_low : Low (b.i 19) a.steer :=
  ((g.atlas.tariff.boost_price _).inv (g.atlas.tariff.boost_low _).ne_zero).mono
    (neg_neg _).le

theorem unit_low : Low (-100*wash b) a.unit :=
  (g.atlas.tariff.base.low.mul (g.atlas.tariff.boost_low _)).mono
    (by eprice [b.yr.pos])

variable {a} {q : K4}

theorem bell_r (hp : q ∈ Glass.patch) (y) :
    o.a.bell a.c y (a.r q) = o.a.bell a.c y q := by
  obtain ⟨_, _, eq⟩ := a.translate g
  rw [eq q hp, g.atlas.slide_bell]

theorem dual [ArcTheory] (hp : q ∈ Glass.patch) :
    Low 0 (a.lens.M q).det ∧ Price 0 (a.lens.M q)⁻¹ := by
  have d := det_near (by eprice [b.yr.pos]) (flat (a := a) g hp)
  have lo := ExactPrice.one.low.neg.add (d.high (by eprice [b.yr.pos]))
  rw [add_comm, add_neg_cancel_right] at lo
  exact ⟨lo, ((M_price g hp).matrix_invZ lo).mono (by simp)⟩

end

variable (a : Pose o) (t : Row b.page) (q : K4)

abbrev model := o.a.base⁻¹ • o.a.bell a.c t.key.1.1 q
abbrev sq := SW.sq (a.lens.M q)⁻¹

structure Fast (v : K4) : Prop where
  price : Price (-b.i 32) (a.model t q)
  gauge : Price (-b.i 32) v
  one : a.model t q ⬝ᵥ v = 1
  low : Low (b.i 32) (a.sq q (a.model t q))
  choice : v = if t.key.1.Pole
    then (a.sq q (a.model t q))⁻¹ • ((a.lens.M q)⁻¹ *ᵥ a.model t q)
    else Pi.single 0 (a.model t q 0)⁻¹

structure Course (v : K4) : Prop extends a.Sharp t q where
  patch : q ∈ Glass.patch
  virtual' : ¬t.key.1.Single → a.Fast t q v
  axis : t.key.1.Single → v = ray₀

variable {a t q}
namespace Course
omit [Socket]

variable {v} (h : a.Course t q v)
include h

theorem gauge : Price (-b.i 32) v := by
  by_cases e : t.key.1.Single
  · rw [h.axis e]; exact axial_price.mono (by eprice [b.yr.pos])
  · exact (h.virtual' e).gauge

theorem beat_low [Wire] : Low (b.i 21) (beat o t q ⬝ᵥ v) := by
  by_cases e : t.key.1.Single
  · rw [h.axis e]
    simpa [ray₀] using h.long (Wire.law.exclusive e)
  have d := charge_dot h.virtual h.gauge
  change Price _ ((beat o t q - a.model t q) ⬝ᵥ v) at d
  rw [sub_dotProduct, (h.virtual' e).one] at d
  simpa using (ExactPrice.one.low.add (d.high (by eprice [b.yr.pos]))).mono
    (by eprice [b.yr.pos])

theorem axial (ax : ¬ t.key.1.Pole) : ∃ c : K, c • v = ray₀ := by
  by_cases e : t.key.1.Single
  · exact ⟨1, by rw [one_smul, h.axis e]⟩
  have f := h.virtual' e
  have eq := f.choice.trans (ite_eq_right ax)
  refine ⟨a.model t q 0, ?_⟩
  have one := f.one
  rw [eq, dotProduct_single] at one
  funext i
  rw [eq, ray₀, Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
  split
  · exact one
  · exact mul_zero _

variable [FrameTheory] (G : Ground o)
include G

theorem paid : Price (-wash b) (cv (a.push t q)) :=
  cast_price (((a.steer_price G).smul h.price).mono (by eprice [b.yr.pos]))

theorem test [Wire] : Low (b.i 35) (cv (a.push t q) ⬝ᵥ cv v) := by
  rw [← cast_dot, push, smul_dotProduct, smul_eq_mul]
  exact ((a.steer_low G).mul h.beat_low).ofK.mono (by eprice [b.yr.pos])

variable [ArcTheory]

theorem square (e : ¬t.key.1.Single) :
    Low (b.i 35) (Tree.sq (a.space.g q) (cv (a.push t q))) := by
  have f := h.virtual' e
  obtain ⟨det, u⟩ := dual (a := a) G h.patch
  have d := sq_stable u (h.price.mono (by eprice [b.yr.pos])) f.price h.virtual
  have lo : Low (b.i 32) (a.sq q (beat o t q)) := by
    rw [← add_sub_cancel (a.sq q (a.model t q)) (a.sq q (beat o t q))]
    exact f.low.add (d.high (by eprice [b.yr.pos]))
  have s := a.steer_low G
  change Low _ (_ ⬝ᵥ (cm (a.lens.M q))⁻¹ *ᵥ _)
  rw [← cast_dual det.ne_zero, ← cast_dot]
  change Low _ (KC.ofK (SW.sq _ _))
  rw [push, sq_scale]
  exact (s.mul (s.mul lo)).ofK.mono (by eprice [b.yr.pos])

theorem pole [Wire] {Y} (p : t.key.1.Pole) (slice : SW.Slice (cv v) Y) :
    ∃ r, Price (b.i 12) (cv (a.push t q) - r) ∧
      SW.Slice ((a.space.g q)⁻¹ *ᵥ r) Y := by
  refine ⟨cv (a.steer • a.model t q), ?_, ?_⟩
  · rw [← cast_sub, push, ← smul_sub]
    exact cast_price (((a.steer_price G).smul h.virtual).mono (by eprice [b.yr.pos]))
  have f := h.virtual' (fun e => Wire.law.exclusive e p)
  have eq := f.choice.trans (ite_eq_left p)
  have dir : a.sq q (a.model t q) • v = (a.lens.M q)⁻¹ *ᵥ a.model t q :=
    by rw [eq, smul_inv_smul₀ f.low.ne_zero]
  change SW.Slice ((cm (a.lens.M q))⁻¹ *ᵥ _) _
  rw [← cast_dual (dual G h.patch).1.ne_zero, Matrix.mulVec_smul, ← dir]
  exact reslice (reslice slice _) _

end Course

namespace Hooked
variable [FrameTheory] {g : Gear o} (h : a.Hooked g t q)
local notation "p" => hook a g t q
local notation "x" => a.r q
include h

theorem model_eq (e : ¬ t.key.1.Single) :
    (p).scene.k x = a.model t q := by
  change Anchor.momentum _ _ t.key.1 _ = _
  rw [Anchor.momentum, receipt, Anchor.freq, ite_eq_right e, ite_eq_right e, bell_r g.toGround h.visit.patch]

theorem fast (e : ¬ t.key.1.Single) :
    a.Fast t q ((p).scene.gauge x) := by
  have no : (p).scene.sec = false :=
    decide_eq_false e
  have fee : (p).scene.fee = b.i 32 := ite_eq_right fun a => e a.1
  have eq := h.model_eq e
  have m := M_eq (a := a) g.toGround h.visit.patch
  have r := h.live.ready.virtual no _ h.seat
  rw [fee, Plate.sq, eq, m] at r
  refine ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, ?_⟩
  rw [sq, ← eq, ← m]
  rfl

theorem course (sharp : a.Sharp t q) :
    ∃ v, a.Course t q v ∧ (p).w.v x = cv v := by
  by_cases s : t.key.1.Single
  · exact ⟨ray₀, ⟨sharp, h.visit.patch, fun ns => (ns s).elim, fun _ => rfl⟩,
      (ite_eq_left ((p).sec.mpr s)).trans cast_axis.symm⟩
  · exact ⟨_, ⟨sharp, h.visit.patch, h.fast, fun y => (s y).elim⟩,
      ite_eq_right (mt (p).sec.mp s)⟩

end Hooked

/-! ## On a bar -/

variable (a) {σ : Type} [Finite σ] (p : Sample b.page σ)
variable (L : σ → Row b.page) (I : Finset σ)

abbrev tagFee := ∑ i ∈ I, L i
local notation "fee" => tagFee L I
local notation "b₀" => bar a p L

theorem bar_k : (b₀).k a.unit I q = cv (a.push fee q) := by
  rw [push_cast, tagFee, Row.hz_sum]; rfl

theorem bar_one (i) :
    (b₀).y {i} = a.Y (L i) (p.grit o.rig {i}).y ∧
    (b₀).F {i} = a.F (L i) (p.grit o.rig {i}).F := by
  have e := Finset.sum_singleton L i
  rw [← e]
  exact ⟨rfl, rfl⟩

/-- Full tests in a suitable course through the slot. -/
def Drilled :=
  ∀ q ∈ a.S, ∃ v, a.Course fee q v ∧ SW.Slice (cv v) ((b₀).y I q) ∧
    ∃ k, SW.test k (cv v) ((b₀).F I q) = 0

variable {a} [FrameTheory]

/-- At a bill with nonzero wire. -/
theorem Posts.drill [Wire] [FourierTheory] [IntegrationTheory] [Pane.Factory] [Axis.Booster]
    (g : Gear o) {s} (day : a.Day s)
    (high : ∀ q ∈ a.S, Fuzzy b.stepup (b.ann.level (a.X q)))
    {y} (h : a.Posts s y) (ne : (a.bill y).key.1 ≠ 0)
    (eq : fee = a.bill y) {k}
    (d : Broadcast o s (a.bill y).key k (p.grit o.rig I).y (p.grit o.rig I).F) :
    a.Drilled p L I := by
  intro q hq
  have hook : a.Hooked g (a.bill y) q :=
    caught (day.place hq) (high _ hq) day.sound (h hq) ne
  rw [← eq] at hook d
  obtain ⟨v, c, vv⟩ := hook.course (eq.symm ▸ h.sharp g.toGround day ne hq)
  refine ⟨v, c, ?_⟩
  rw [← vv]
  exact ⟨hook.sliced d, _, hook.test d⟩

namespace Drilled
variable {p L I} (h : a.Drilled p L I) (G : Ground o)
include h

omit [FrameTheory] in
theorem full (ax : ¬(fee).key.1.Pole) (hq : q ∈ a.S) :
    SW.Slice axis ((b₀).y I q) := by
  obtain ⟨v, c, s, _⟩ := h _ hq
  obtain ⟨d, e⟩ := c.axial ax
  rw [← cast_axis, ← e]
  exact reslice s _

variable [Wire]
include G

theorem test : (b₀).HardTest (wash b) I where
  hard _ hq := by
    obtain ⟨_, c, _, _, t⟩ := h _ hq
    refine ⟨_, _, _, t, a.unit_low G, (cast_price c.gauge).mono (by eprice [b.yr.pos]), ?_⟩
    rw [bar_k]
    exact ⟨c.paid G, (c.test G).mono (by eprice [b.yr.pos])⟩

variable [ArcTheory]

theorem virtual (e : ¬(fee).key.1.Single) (solves : (b₀).Solves I) :
    (b₀).Virtual (b.i 35) a.unit I where
  solves := solves
  low _ hq := by
    obtain ⟨_, c, _⟩ := h _ hq
    rw [bar_k]; exact c.square G e
  slice _ hq := by
    obtain ⟨_, c, s, _⟩ := h _ hq
    rw [bar_k]; exact ⟨_, (cast_price c.gauge).mono (by eprice [b.yr.pos]), c.test G, s⟩

theorem pole (e : (fee).key.1.Pole) (hq : q ∈ a.S) :
    ∃ r, Price (b.i 12) ((b₀).k a.unit I q - r) ∧
      SW.Slice (((b₀).g q)⁻¹ *ᵥ r) ((b₀).y I q) := by
  obtain ⟨_, c, s, _⟩ := h _ hq
  rw [bar_k]; exact c.pole G e s

end Drilled
end Pose

/-! ## At a speaking stem

The receipt in this case has to use the visible chit itself.
Consequently we hear the exact message (no width or propagation
factor), using the leg bench. -/

namespace Pose

open Elastic.Taylor.Oven
open scoped ArrayFast

variable (a : Pose o) (r : Ray b.page) (x : Chit b.page K)

abbrev reed : Stem o.a := (a.c, r, x)
abbrev word := (a.reed r x).word
abbrev lot (q : K4) : Bench := ⟨a.lens.M q, o.a.graver a.c r x q⟩
abbrev line (q) := mark o.a a.c r (a.ξ q) (a.p q) (a.tv 1)
abbrev tap (f : Spark) : Kick o.a := Pi.single (a.reed r x) f

structure Flute (s : Show o.toJar) (q : K4) : Prop where
  day : a.Day s
  mem : q ∈ a.S
  high : Fuzzy b.stepup (b.ann.level (a.X q))
  speaks : s.Speaks (a.d q) (a.reed r x)

/-- Calibrated ticket and its bench. -/
structure Seated [FrameTheory] (g : Gear o) (t : Row b.page) (q) (B : Bench) :
    Prop extends a.Hooked g t q where
  rail : OnRail t.key
  same : (a.hook g t q).Same (a.r q) B

omit [Socket] in
theorem word_neg : a.word r (-x) = -(a.word r x) := by
  apply Prod.ext
  · change wire (o.a.lane a.c r.node.job) (r.put (-x)) = _
    rw [map_neg, map_neg]
    rfl
  · change Slate.copy (r.put (-x)) = _
    rw [map_neg, map_neg]
    rfl

omit [Socket] in
theorem lot_neg (q) : (a.lot r (-x) q).p = -(a.lot r x q).p :=
  eq_neg_of_add_eq_zero_left ((graver_add ..).symm.trans (by rw [neg_add_cancel, graver_zero]))

variable {a r x} {q : K4} {s : Show o.toJar}

namespace Flute

variable (h : a.Flute r x s q)
include h
omit [Socket] in section

theorem visit : a.Visit q := h.day.place h.mem

theorem visible : r.Visible x := h.speaks.visible

theorem neg : a.Flute r (-x) s q where
  day := h.day
  mem := h.mem
  high := h.high
  speaks :=
    { active := h.speaks.active
      visible := fun i hi => (congrArg Neg.neg (h.visible i hi)).trans neg_zero
      ne := neg_ne_zero.mpr h.speaks.ne
      budget := h.speaks.budget.neg
      hit := h.speaks.hit }

theorem read : Show.Read (j := o.toJar) (a.reed r x) :=
  h.day.admit.grammar.read h.speaks

theorem ne : (a.word r x).1 ≠ 0 := h.read.ne

theorem point : (a.word r x).1.point = r := h.read.point

theorem phrase : (a.word r x).1.phrase = x := h.read.phrase

theorem single : (a.word r x).1.Single := h.read.single

theorem fee : receipt (a.word r x).1 = r.put x := by
  rw [receipt, ite_eq_left h.single, h.point, h.phrase]

theorem rail : OnRail (a.word r x) :=
  ⟨h.single, by rw [h.fee]; rfl⟩

end

omit [Request] [Design] [Forecast] [Size] [Socket] h in
theorem tune (B : Bench) {m : K4} {c : K} (e : m = c • B.p) (one : m 0 = 1) :
    B.q = m ∧ B.p 0 ≠ 0 := by
  rw [e, Pi.smul_apply, smul_eq_mul] at one
  have ne := right_ne_zero_of_mul (one.trans_ne one_ne_zero)
  exact ⟨by rw [Bench.q, e, inv_eq_of_mul_eq_one_left one], ne⟩

variable [FrameTheory] (g : Gear o)

theorem seated {t : Row b.page} (eq : t.key = a.word r x) :
    a.Seated g t q (a.lot r x q) := by
  let p := a.hook g t q
  have entry : s.Entry (a.d q) a.c r.node.job t.key.1 (r.put x) := eq.symm ▸ h.speaks.entry
  have hook : a.Hooked g t q :=
    caught h.visit h.high h.day.sound entry (eq.symm ▸ h.ne)
  have sec := p.sec.mpr (show t.key.1.Single from eq.symm ▸ h.single)
  have mom : (p.bench (a.r q)).p =
      (Anchor.freq o.toJar a.c (a.word r x).1)⁻¹ • (a.lot r x q).p := by
    change Anchor.momentum _ _ t.key.1 _ = _
    rw [eq, Anchor.momentum, h.fee, bell_r g.toGround h.visit.patch, bell_put, h.visible.eq]
  obtain ⟨m, n⟩ := tune _ mom (hook.live.head sec hook.seat)
  exact ⟨hook, eq.symm ▸ h.rail, sec, (M_eq g.toGround h.visit.patch).symm, m, n⟩

theorem at_leg : a.Seated g (a.ray r x) q (a.lot r x q) :=
  h.seated g rfl

theorem owing {t : Row b.page} (eq : t.key = -(a.word r x)) :
    a.Seated g t q (a.lot r x q) := by
  have s := h.neg.seated g (eq.trans (word_neg ..).symm)
  have q' : (a.lot r (-x) q).q = (a.lot r x q).q := by
    rw [Bench.q, lot_neg, Pi.neg_apply, inv_neg, neg_smul_neg, Bench.q]
  exact ⟨s.toHooked, s.rail, s.same.sec, s.same.g, q'.symm.trans s.same.q,
    fun e => s.same.ne (by rw [lot_neg, Pi.neg_apply, e, neg_zero])⟩

local notation "t" => ray a r x
local notation "ca" => hook a g t q

theorem tune_card {f} :
    ReelBox.card o.toJar (a.tap r x f) (ticketStem o.toJar a.c (ca).l.1)
      (ca).sky (ca).θ (a.r q) =
      KC.phase ((t).phi q - (ca).scene.φ (a.r q)) • f (a.line r q) := by
  have tk : ticketStem o.toJar a.c (ca).l.1 = a.reed r x :=
    Prod.ext rfl (Prod.ext h.point h.phrase)
  have d : ((ca).sky, (ca).θ, o.a.screen (a.reed r x).c (a.r q)) = a.d q :=
    Prod.ext rfl (Prod.ext rfl (screen g.toGround h.visit.patch))
  rw [tk, ReelBox.card, d, h.visit.beat g.toGround, h.visit.booth g.toGround, tap, Pi.single_eq_same]
  have phase : (ca).scene.φ = o.a.tel (a.reed r x).c (a.reed r x).page :=
    congrArg (o.a.tel a.c) h.fee
  rw [phase, show (a.reed r x).page = r.put x from rfl, theme_put, h.visible.eq]
  rfl

variable [Pane.Factory] {f : Spark} {y F : Packet b.page}
include g

/-- The tap emits exactly its input. -/
theorem emits (d : Broadcast o s (a.word r x) (a.tap r x f) y F) :
    a.Emits t q (o.seed (a.tap r x f)) (f (a.line r q)) := by
  have m := h.at_leg g
  have v := (m.live.plays d).value m.seat
  rw [ite_eq_left m.rail, (ca).taper m.high, one_smul, h.tune_card g,
    ((ca).w.lin_render _).map_smul] at v
  rw [Emits, m.toHooked.pixel_eq m.same.sec, ← m.toHooked.pin]
  apply m.live.good.enter_injective m.seat
  rw [m.live.good.enter_emit m.seat, ((ca).w.lin_enter _).map_smul, ← Axis.Window.Y_enter]
  rw [v, smul_smul, ← KC.phase_add, ← add_sub_assoc, neg_add_cancel, zero_sub, KC.phase_neg]
  rfl

variable [FourierTheory] [IntegrationTheory] [Axis.Booster]

theorem hinge [SW.Theory] (d : Broadcast o s (a.word r x) (a.tap r x f) y F)
    (node : r.node = a.n)
    (kind : ¬ (a.n.kind = .cut ∨ a.n.kind = .star))
    (now : q 3 = o.a.s a.c a.n) :
    (a.lot r x q).read (a.Y t y q) = f (a.line r q) :=
  let m := h.at_leg g
  m.toHooked.hinge m.same d m.rail (h.emits g d) ((congrArg _ h.point).trans node)
    (h.day.active h.mem).slot.works kind now

theorem lead [Cal.ZoomTheory] (d : Primary o s (a.word r x) (a.tap r x f) y F)
    {p} (pf : Price p f) :
    Price (p + b.i 13) (a.Y t y q - SW.writeTT (a.lot r x q).h (f (a.line r q))) := by
  have m := h.at_leg g
  refine m.toHooked.lead m.same d m.rail (h.emits g d.toBroadcast) ?_
  intro k
  rw [tap, Pi.single_apply]
  split
  · exact pf
  · exact Price.zero

end Flute

section
variable (a) (s) {σ : Type} [Finite σ]
variable (p : Sample b.page σ) (L : σ → Row b.page)
variable (i : σ) (r : Ray b.page) (x : Chit b.page K) (f : Spark)

/-- A singleton here in the sample comes also with its released
feedback. This could be for a retention different from that of
the rest of the sample. -/
structure Piping : Prop where
  valid : s.Valid
  flute {q : K4} : q ∈ a.S → a.Flute r x s q
  nugget : Nugget o s p (fun i => (L i).key)
  node : r.node = a.n
  ray : L i = a.ray r x
  contract : s.Contract (a.tap r x f)
  release : ∃ u, (u = .wall ∨ ∃ j ≤ a.n.date.val, u = .mac (some j)) ∧
    Release o s p u i (o.seed (a.tap r x f))

end

namespace Piping

variable {σ : Type} [Finite σ] {p : Sample b.page σ} {L : σ → Row b.page} {i : σ} {f : Spark}
variable [FrameTheory] [Forge.Smith]
variable (h : a.Piping s p L i r x f) (g : Gear o)
include h g

omit [FrameTheory] [Forge.Smith] g in
theorem y : (a.bar p L).y {i} = a.Y (a.ray r x) (p.grit o.rig {i}).y := by
  rw [← h.ray]
  exact (bar_one ..).1

theorem primary (hq : q ∈ a.S) :
    Primary o s (a.word r x) (a.tap r x f) (p.grit o.rig {i}).y (p.grit o.rig {i}).F := by
  obtain ⟨u, safe, e⟩ := h.release
  have key : (L i).key = a.word r x := by rw [h.ray]; rfl
  rw [← key]
  refine h.nugget.primary h.valid g.valid h.contract e ?_ ?_
  · rcases safe with rfl|⟨_, _, rfl⟩ <;> exact nofun
  · rintro ⟨_, _, rfl, early⟩
    rcases safe with impossible|⟨j, le, eq⟩
    · cases impossible
    rw [key, (h.flute hq).point, h.node] at early
    exact not_lt_of_ge le (early j (by cases eq; rfl))

variable [Pane.Factory] [FourierTheory] [IntegrationTheory] [Axis.Booster]

theorem hinge [SW.Theory] (kind : ¬(a.n.kind = .cut ∨ a.n.kind = .star))
    (hq : q ∈ a.S) (now : q 3 = o.a.s a.c a.n) :
    (a.lot r x q).read ((a.bar p L).y {i} q) = f (a.line r q) := by
  rw [h.y]
  exact (h.flute hq).hinge g (h.primary g hq).toBroadcast h.node kind now

theorem lead [Cal.ZoomTheory] (hq : q ∈ a.S) {c} (pf : Price c f) :
    Price (c + b.i 13) ((a.bar p L).y {i} q - SW.writeTT (a.lot r x q).h (f (a.line r q))) := by
  rw [h.y]
  exact (h.flute hq).lead g (h.primary g hq) pf

theorem slice (hq : q ∈ a.S) :
    SW.Slice axis ((a.bar p L).y {i} q) := by
  have m := (h.flute hq).at_leg g
  rw [h.y, ← m.same.v]
  exact m.toHooked.sliced (h.primary g hq).toBroadcast

theorem drill [Wire] : a.Drilled p L {i} := by
  intro q hq
  have job := congrArg Node.job h.node
  have k := h.flute hq
  have key : (a.bill (r.put x)).key = a.word r x := by
    rw [a.bill_put job k.visible]; rfl
  have post : a.Posts s (r.put x) := by
    intro z hz
    rw [key, ← job]
    exact (h.flute hz).speaks.entry
  apply post.drill p L {i} g k.day (fun _ hz => (h.flute hz).high)
      (key.symm ▸ k.ne) _ (key.symm ▸ (h.primary g hq).toBroadcast) _ hq
  rw [tagFee, Finset.sum_singleton, h.ray, a.bill_put job k.visible]

end Piping

/-! ## Blocked channels -/

variable [FrameTheory] {g : Gear o} {B : Bench} {σ : Type} [Finite σ]
variable {p : Sample b.page σ} {L : σ → Row b.page} {I : Finset σ}

omit [FrameTheory] in
theorem combined (v : s.Valid) (nu : Nugget o s p (fun i => (L i).key))
    (safe : p.t ≠ .full) (hi : 2 ≤ I.card) :
    Signal o s (tagFee L I).key p.t 0 (p.grit o.rig I).y (p.grit o.rig I).F := by
  rw [tagFee, Row.key_sum]
  exact nu.combined v safe hi

namespace Seated

theorem kept {t} (m : a.Seated g t q B) :
    Aurora.keep (.mac none) t.key :=
  ⟨m.rail, _, rfl, fun _ h => by cases h⟩

variable [Pane.Factory] [FourierTheory] [IntegrationTheory] [SW.Theory]

theorem block (v : s.Valid) (nu : Nugget o s p (fun i => (L i).key)) (mac : p.t = .mac none)
    (hi : 2 ≤ I.card) (m : a.Seated g (tagFee L I) q B) :
    Choked ((a.bar p L).y I q) ((a.bar p L).F I q) B 0 :=
  m.toHooked.clogged m.same
    ⟨p.t, mac.symm ▸ m.kept, combined v nu (by rw [mac]; exact nofun) hi⟩

theorem debt (v : s.Valid) (nu : Nugget o s p (fun i => (L i).key)) (mac : p.t = .mac none)
    {i z} (m : a.Seated g (L i) q B) (e : a.Emits (L i) q (p.seed i) z) :
    Choked ((a.bar p L).y {i} q) ((a.bar p L).F {i} q) B z := by
  obtain ⟨u, d⟩ := bar_one a p L i
  rw [u, d]
  exact m.toHooked.choked m.same ⟨p.t, mac.symm ▸ m.kept, nu.one v (by rw [mac]; exact nofun) i⟩ e

end Seated
end Pose

/-! ## Through all proper channels -/

namespace Caravan

open Pose Flint.Cast
variable {t : Caravan o}

omit [Size] [Socket] [Forecast] [Zoom] in section

theorem erase_many (i) : 2 ≤ (univ.erase i).card := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (by decide) many)

theorem alternatives {I : Finset Part} (p : I ≠ univ) :
    I.card + 2 ≤ univ.card ∨ ∃ i, I = univ.erase i := by
  by_cases e : I.card + 2 ≤ univ.card
  · left; exact e
  obtain ⟨i, hi⟩ : ∃ i, i ∉ I :=
    not_forall.mp (mt Finset.eq_univ_of_forall p)
  right
  refine ⟨i, Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hi⟩) ?_⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  change univ.card - 1 ≤ I.card
  omega

end

omit [Socket] in
theorem ride_or_erase {I} (ne : I.Nonempty) (p : I ≠ univ) :
    t.Ride I ∨ (t.Brake ∧ ∃ i, I = univ.erase i) := by
  by_cases b : t.Brake
  · exact (alternatives p).imp (ride_small ne) (fun e => ⟨b, e⟩)
  · exact .inl ⟨ne, p, fun h => (b h).elim⟩

namespace Festive

variable (h : t.Festive)
include h

theorem safe : t.sample.t ≠ .full := by
  by_cases e : t.n.kind = .cut
  · rw [h.cut e]; exact nofun
  · rw [h.else_mac e]; exact nofun

theorem openRide [Wire] {I} (e : t.Ride I) (hi : 2 ≤ I.card) :
    ¬ Aurora.keep t.sample.t (t.row I).key := by
  rintro ⟨⟨s, _⟩, _, mac, _⟩
  rw [h.cut (h.here.ride_single e hi s).1] at mac
  cases mac

variable [FrameTheory] (g : Gear o)
include g

theorem tall (q) (hq : q ∈ t.S) : Fuzzy b.stepup (b.ann.level (t.X q)) :=
  tall_edge g.toGround h.sound (d := t.d q) (fun i => h.speaks i hq)

theorem pipe (i) :
    t.Piping t.showtime t.sample t.leg i (t.ray i) (t.chip i) (t.L i) where
  valid := h.valid
  flute hq := ⟨h.toDay, hq, h.tall g _ hq, h.speaks i hq⟩
  nugget := h.here.nugget
  node := rfl
  ray := rfl
  contract := h.contract i
  release := h.release i

variable [Wire]

theorem broadcast {I} (e : t.Ride I) (hi : 2 ≤ I.card) :
    Broadcast o t.showtime (t.row I).key 0 (t.sample.grit o.rig I).y (t.sample.grit o.rig I).F :=
  (combined h.valid h.here.nugget h.safe hi).cast_zero g (h.openRide e hi)

variable [Pane.Factory] [FourierTheory] [IntegrationTheory]

theorem scratch [SW.Theory] [ArcTheory] (i) (b : t.Brake) {q} (hq : q ∈ t.S) :
    Choked (t.bar.y (univ.erase i) q) (t.bar.F (univ.erase i) q) (t.seat i q) 0 := by
  have row : tagFee t.leg (univ.erase i) = t.full - t.leg i :=
    Finset.sum_erase_eq_sub (Finset.mem_univ i)
  have key : (tagFee t.leg (univ.erase i)).key = -(t.leg i).key := by
    rw [row, h.here.payment_zero g.toGround b]
    exact zero_sub _
  exact (((h.pipe g i).flute hq).owing g key).block h.valid h.here.nugget
    (h.else_mac b.1) (erase_many i)

variable [Forge.Smith] [Axis.Booster]

theorem drill {I} (e : t.Ride I) : t.Drilled t.sample t.leg I := by
  rcases (show 1 ≤ I.card from Finset.card_pos.mpr e.1).eq_or_lt with one | hi
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one.symm
    exact (h.pipe g i).drill g
  have ne : (t.row I).key.1 ≠ 0 :=
    fun n => (h.here.piece e.1 e.2.1).1 (congrArg _ n)
  have cast := h.broadcast g e hi
  rw [row_lane] at ne cast
  exact (h.here.posts I).drill _ _ _ g h.toDay (h.tall g) ne (t.row_lane I) cast

variable [ArcTheory]

theorem solve {I} (e : t.Ride I) : t.bar.Solves I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    exact (h.here.estimates g.toGround).recover e.1 ((h.drill g e).test g.toGround)
      (fun J sub ne => ih J sub (e.sub ne sub.1))

theorem cleared [SW.Theory] : t.Cleared where
  solve := h.solve g
  full ne hp ax _ hq := by
    rcases ride_or_erase (t := t) ne hp with e | ⟨br, i, rfl⟩
    · exact (h.drill g e).full ax hq
    · exact (h.scratch g i br hq).slice
  virtual hi :=
    (h.drill g (ride_mid hi)).virtual g.toGround (h.here.mid_not_single hi) (h.solve g (ride_mid hi))
  gauge hi := (h.drill g (ride_mid hi)).pole g.toGround
  co i br := {
    full _ hq := (h.scratch g i br hq).slice
    four _ hq := (h.scratch g i br hq).rest
    read _ hq := (h.scratch g i br hq).label
  }

end Festive
end Caravan

theorem Gear.counter [FrameTheory] [Wire] [Pane.Factory] [FourierTheory] [IntegrationTheory]
    [Forge.Smith] [Axis.Booster] [ArcTheory] [SW.Theory] [Cal.ZoomTheory]
    (g : Gear o) : Counter o where
  cleared _ h := h.cleared g
  bright _ h _ pf := h.here.bright g.toGround pf (fun i _ hq => (h.pipe g i).lead g hq (pf i))

/-! ## Through a wage -/

namespace Wager.Fair

open Pose Elastic.Taylor.Oven
open scoped ArrayFast

variable [FrameTheory] {n : Node b.page} {w : Wager o n} {q : K4}
variable (h : w.Fair) (g : Gear o)
variable {i : Leg n.kind} {d : IOU} {f : Spark} {r : Ray b.page}

theorem readings [Pane.Factory] {t B} (s : w.pose.Seated g t q B) :
    w.Reads q (w.pose.pixel t q) B :=
  ⟨s.toHooked.roundtrip s.same.sec, s.toHooked.assess s.same, s.toHooked.label s.same⟩

include h g

theorem flute (i) (hq : q ∈ w.pose.S) :
    w.pose.Flute (n.ray i) (w.spoke i).x w.showtime q :=
  ⟨h.day g.toGround, hq, h.height g.toGround hq, h.speaks g.toGround i hq⟩

theorem ancestor {arm} (p : n.prev? = some (r, arm)) (hq : q ∈ w.pose.S) :
    w.pose.Flute r w.s.parent w.showtime q :=
  ⟨h.day g.toGround, hq, h.height g.toGround hq, h.speak_old g.toGround p hq⟩

theorem pipe (p : w.Offer i d f) :
    w.pose.Piping w.showtime (w.pairPack i d f) (w.roles i) false (n.ray i) (w.spoke i).x f where
  valid := h.valid
  flute := h.flute g i
  nugget := h.nugget p
  node := rfl
  ray := rfl
  contract := h.contract _ p.tender
  release := ⟨_, .inr ⟨_, le_rfl, rfl⟩, (h.reciprocal p).release⟩

variable [Pane.Factory]

theorem marks : w.Marks where
  straight i _ hq :=
    let s := (h.flute g i hq).at_leg g
    s.same.straight s.live s.seat
  owed i _ hq :=
    readings g ((h.flute g i hq).owing g (t := w.pose.ray _ _) (word_neg ..))
  old p _ hq :=
    readings g ((h.ancestor g p hq).at_leg g)

variable [FourierTheory] [IntegrationTheory] [SW.Theory]

theorem debt (p : w.Offer i d f) (hq : q ∈ w.pose.S) :
    Choked ((w.kBar i d f).y {true} q) ((w.kBar i d f).F {true} q) (w.booth i q)
      (w.atTV d (w.apr q)) :=
  let s := (h.flute g i hq).owing g (t := w.roles i true) (zero_sub _)
  s.debt h.valid (h.nugget p) rfl (p.paid q hq)

variable [Wire]

theorem clip [Forge.Smith] [Axis.Booster] (p : w.Offer i d f) :
    w.Clip i d f where
  test := ((h.pipe g p).drill g).test g.toGround
  slice
    | false, _, hq => (h.pipe g p).slice g hq
    | true, _, hq => (h.debt g p hq).slice
  four _ hq := (h.debt g p hq).rest
  debt _ hq := (h.debt g p hq).label
  lab _ hq := (h.pipe g p).hinge g (not_or.mpr ⟨h.not_cut, h.not_star⟩) hq

variable [ArcTheory]
open Flint.Cast

theorem feature {e arm} {f : Part → Spark} (he : dims.Feature e)
    (p : n.prev? = some (r, arm)) (hf : ∀ i, Tender b n.date.val (f i))
    (hq : q ∈ w.pose.S) :
    Choked ((w.cast e f 0).y univ q) ((w.cast e f 0).F univ q) (w.foyer r q) 0 := by
  let t := w.caravan e f
  have fee : (tagFee t.leg univ).key = w.pose.word r w.s.parent := by
    change (w.full e).key = _
    rw [h.plus g.toGround he p]
    exact zero_add _
  exact ((h.ancestor g p hq).seated g fee).block h.valid
    (h.festive g.toGround e hf).here.nugget rfl (le_trans (by decide) Caravan.many)

theorem boxed [Forge.Smith] [Axis.Booster] : w.Box where
  toMarks := h.marks g
  clip := h.clip g
  feature he p hf := {
    full _ hq := (h.feature g he p hf hq).slice
    four _ hq := (h.feature g he p hf hq).rest
    read _ hq := (h.feature g he p hf hq).label
  }

end Wager.Fair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

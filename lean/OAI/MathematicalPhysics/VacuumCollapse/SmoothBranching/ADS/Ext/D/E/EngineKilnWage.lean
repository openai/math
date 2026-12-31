module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Mac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCodec

/-!
# Transactions on a wallet

For F D8–9. The maps we use to specify the actuators at a choke.
At one node, one public session, instructions per leg are Sparks and
possible debts to that leg. We take packets directly as retained data.

Two order conventions: the choke number `j` begins at one (zero
is precharge); legs by part on an edge. The retained response always
uses the full coefficient in distinctly tagged slots, not divided powers.
All responses here are before adding complex conjugates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

section
namespace Place.Book
open ZoomCalc
variable [Request] [Design] [Forecast] [Zoom] (b : Book)
abbrev tiny : ℝ := b.f * b.page.v 222.28
abbrev hostFloor : ℝ := b.f * b.page.v 224.5
end Place.Book
end

section
namespace Engine.Kiln

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

abbrev Cmd (a : Atlas b) (n : Node b.page) :=
  Session a → Tags b → Leg n.kind → Spark

abbrev Debt (a : Atlas b) (n : Node b.page) :=
  Session a → Tags b → Leg n.kind → IOU

/-- Shape of a fresh launch for the choke at step `j`. -/
structure Tender (b : Book) (j : ℕ) (f : Spark) : Prop where
  lift : Lifts f
  shape : Spark.Shape b (b.py (j+0.2)) (b.pp (j+0.2)) (.day b (j+0.2)) 0 f

/-- A lawful transaction session. -/
structure Admitted (h : Jar b) (n : Node b.page) (s : Session h.a) : Prop where
  pos : 0 < n.date.val
  active : n.Active n.date.val
  eligible : s.Eligible h.g n

abbrev Draft (h : Jar b) (n : Node b.page) (s : Session h.a) (d : IOU) : Prop :=
  h.a.Ready s.cell n (n.date.val + 0.2) d

variable (o : Office b)

/-- Active chamber through which old TT may extend. -/
def Crop (j : ℕ) (X : K4) : Prop :=
  Fuzzy (b.ann.level X) (o.a.depth (j - 0.24))

/-- The retained background for a wage calculation.
The rays have been restricted to the active chamber. -/
structure Incumbent (j : ℕ) (u : Packet b.page) : Prop where
  cabin : Cabin o (.wage j true) u
  met : u.Met (o.hearth (.wage j true))
  tt : tt o u = u
  host : keep (.host j) u = u
  off : off o u = 0
  real : companion u = u
  crop {a z} : keep .rays u a z ≠ 0 → Crop o j z.2
  price : Price b.hostFloor u

/-- Read the retained rows of stress that fail the fee test. -/
def due (k : Kin b.page) (f : Packet b.page) : Packet b.page :=
  keep k (off o (pay o f))

/-- Raw chamber error, all retained rows. -/
def pressure (u : Packet b.page) : Packet b.page :=
  pay o (stress o.rig u)

def forceP (u v : Packet b.page) : Packet b.page :=
  pay o (force o.rig u v)

namespace Trade

variable (u : Packet b.page) (n : Node b.page)

/-- Visible payload of a leg. -/
def key {a : Atlas b} (s : Session a) (t : Tags b) (i : Leg n.kind) : Stem a :=
  (s.cell, n.ray i, (n.ray i).cap (s.pay n t))

variable (s : Session o.a) (t : Tags b)

/-- Primary at the launch key. -/
def play (i : Leg n.kind) (f : Spark) : Packet b.page :=
  primary o.rig n.date.val u (o.seed (Pi.single (key n s t i) f))

/-- Settlement of an IOU at a launch key. -/
def lay (i : Leg n.kind) (d : IOU) : Packet b.page :=
  rollTT o (s.pod n) (n.ray i) (-(key n s t i).x) d

def wSeeds (e : Edge n.kind) (f : Part → Spark) (h : Part) : Packet b.page :=
  play o u n s t (dims.hit e h) (f h)

def kSeeds (i : Leg n.kind) (d : IOU) (f : Spark) : Bool → Packet b.page :=
  fun h => bif h then lay o n s t i d else play o u n s t i f

/-! ## Current transactions, before Tag summation -/

def redeem (i : Leg n.kind) (z : Packet b.page) : IOU :=
  readTT o (s.pod n) (n.ray i) (-(key n s t i).x)
    (due o (.fresh n.date.val) z)

/-- Fresh, missing leg. Output on the *negative* of its label. -/
def WM (e : Edge n.kind) (f : Part → Spark) (h : Part) : IOU :=
  redeem o n s t (dims.hit e h)
    (jet o.rig u (wSeeds o u n s t e f) (Finset.univ.erase h))

/-- Fresh, debt at the leg. -/
def DM (i : Leg n.kind) (d : IOU) : IOU :=
  redeem o n s t i (force o.rig u (lay o n s t i d))

/-- Full stress on host, debt-free transaction. -/
def WS (e : Edge n.kind) (f : Part → Spark) : Packet b.page :=
  due o (.host n.date.val)
    (jet o.rig u (wSeeds o u n s t e f) Finset.univ)

/-- Full stress on host, from a debt. -/
def KS (i : Leg n.kind) (d : IOU) (f : Spark) : Packet b.page :=
  due o (.host n.date.val)
    (jet o.rig u (kSeeds o u n s t i d f) Finset.univ)

/-! ## At pilot -/

def wPack (e : Edge n.kind) (f : Part → Spark) : Sample b.page Part :=
  ⟨.mac none, wSeeds o 0 n s t e f⟩

def kPack (i : Leg n.kind) (d : IOU) (f : Spark) : Sample b.page Bool :=
  ⟨.mac none, kSeeds o 0 n s t i d f⟩

/-- Feature row, targeting the parent. -/
def WRow (r : Ray b.page) (e : Edge n.kind) (f : Part → Spark) : IOU :=
  readTT o (s.pod n) r s.parent (WS o 0 n s t e f)

def WSoft (e : Edge n.kind) (f : Part → Spark) : Booth → KM :=
  read o (s.pod n) .density (WS o 0 n s t e f)

def KSoft (i : Leg n.kind) (d : IOU) (f : Spark) : Booth → KM :=
  read o (s.pod n) .density (KS o 0 n s t i d f)

end Trade

end Engine.Kiln
end

open ZoomCalc Place
variable [Zoom]

/-! ## Having some price

In the transaction predicates we needn't explicitly assume finiteness:
liftability and periods imply it. -/

private theorem wrap (k : K) :
    ∃ r, ∀ t, ∃ t', Price r t' ∧ IntK (k * (t - t')) := by
  obtain ⟨r, hr⟩ := exists_price (k⁻¹)
  refine ⟨r, fun t => ?_⟩
  by_cases h : k = 0
  · exact ⟨0, .zero, by simp [h]⟩
  obtain ⟨n, hn, h₁, h₂⟩ := IntK.exists_floor (k*t)
  refine ⟨k⁻¹ * (k*t - n), ?_, ?_⟩
  · have : Price 0 (k*t - n) :=
      Price.one.of_abs_le (by rw [abs_one, abs_of_nonneg (sub_nonneg.mpr h₁)]
                              linarith only [h₂])
    simpa only [add_zero] using hr.mul this
  · rwa [mul_sub, mul_inv_cancel_left₀ h, sub_sub_cancel]

theorem Place.Book.wrapT [Request] [Design] [Forecast] (b : Book) :
    ∃ r, ∀ v t, ∃ v' t', b.DeckT (v-v') (t-t') ∧ Price r v' ∧ Price r t' := by
  obtain ⟨r, hr⟩ := wrap
    (b.yr.time.inherited * b.ann.pocketUnit * b.ann.red / (2*K.pi))
  obtain ⟨s, hs⟩ := wrap ((2*K.pi)⁻¹)
  refine ⟨min r s, fun v t => ?_⟩
  obtain ⟨t', pt, nt⟩ := hr t
  obtain ⟨v', pv, nv⟩ := hs (v + b.yr.time.slow * ((t-t')*b.ann.pocketUnit*b.ann.red))
  refine ⟨v', t', ⟨?_, ?_⟩, pv.mono (min_le_right ..), pt.mono (min_le_left ..)⟩
  · convert nt using 1
    ring
  · convert nv using 1
    ring

namespace Engine.Kiln

variable [GenericTheory] [IntegrationTheory]

/-- To obtain some price, suffice to capture all nonzero values
on points of uniformly bounded price. -/
theorem cost_of_return
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : A → B} (hf : Lifts f) (r : ℝ)
    (h : ∀ x, f x ≠ 0 → ∃ y, f x = f y ∧ Price r y) : ∃ p, Price p f := by
  classical
  let g := fun x : A => if Price r x then (1 : ℕ) else 0
  have hg : BoundSupportZ g := ⟨r, fun x hx => by_contra fun hn => hx (ite_eq_right hn)⟩
  obtain ⟨_, hu, hus, hu'⟩ := hasCompactSupportZ_iff_bound.mpr hg
  obtain ⟨p, hp⟩ := hu.exists_price_image (hf.mono hus)
  refine ⟨p, fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx]
    exact .zero
  obtain ⟨y, he, hy⟩ := h x hx
  rw [he]
  exact hp y (hu' y (Set.mem_univ y) (by simp [g, hy]))

open Aurora
variable [Request] [Design] [Forecast] {b : Book}

theorem sparkCost {pad pulse : ℝ} {w : Widths} {freq : K} {f : Spark}
    (h : Spark.Shape b pad pulse w freq f) (hf : Lifts f) : ∃ r, Price r f := by
  obtain ⟨r, hr⟩ := b.wrapT
  apply cost_of_return hf (min r (min pad (pulse + b.clock)))
  intro z hz
  obtain ⟨p₀, p₁⟩ := h.support z hz
  obtain ⟨v,t,hvt,pv,pt⟩ := hr (z 3) (z 2)
  let y : KV 4 := ![z 0,z 1,t,v]
  refine ⟨y, ?_, fun i => ?_⟩
  · have he : y + ![0,0,z 2-t,z 3-v] = z := by
      funext i
      fin_cases i
      · exact add_zero _
      · exact add_zero _
      · exact add_sub_cancel _ _
      · exact add_sub_cancel _ _
    rw [← h.period y _ _ hvt, he]
  · fin_cases i
    · exact p₀.mono (min_le_of_right_le (min_le_left ..))
    · exact p₁.mono (min_le_of_right_le (min_le_right ..))
    · exact pt.mono (min_le_left ..)
    · exact pv.mono (min_le_left ..)

theorem Tender.cost {j : ℕ} {f : Spark} (h : Tender b j f) : ∃ r, Price r f :=
  sparkCost h.shape h.lift

end Engine.Kiln

variable [GenericTheory] [IntegrationTheory] [Request] [Design] [Forecast] {b : Book}

/-- Some price for a booth observable. -/
theorem Place.Atlas.Ready.cost
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {a : Atlas b} {c : a.Cell} {n : Node b.page} {w : ℝ} {f : Booth → A}
    (h : a.Ready c n w f) : ∃ r, Price r f := by
  obtain ⟨q, hq⟩ := exists_price (a.middle c n)
  obtain ⟨r, hr⟩ := b.wrapT
  let s := min (b.pp w + b.clock) (b.py w)
  apply Engine.Kiln.cost_of_return h.lift (min (min s q) r)
  intro z hz
  obtain ⟨v,t,hvt,pv,pt⟩ := hr (z.2 1) (z.2 0)
  refine ⟨(z.1, ![t,v]), h.tie ⟨?_, hvt⟩, Price.pair ?_ ?_⟩
  · rfl
  · have hw : Price s (z.1 - a.middle c n) := by
      intro i
      have := h.supp hz i
      fin_cases i
      · exact Price.mono this (min_le_left ..)
      · exact Price.mono this (min_le_right ..)
      · exact Price.mono this (min_le_right ..)
    apply Price.mono _ (min_le_left ..)
    exact (sub_add_cancel z.1 (a.middle c n)) ▸
      (hw.mono (min_le_left ..)).add (hq.mono (min_le_right ..))
  · intro i
    fin_cases i
    · exact pt.mono (min_le_right ..)
    · exact pv.mono (min_le_right ..)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

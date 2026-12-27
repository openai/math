module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist

/-!
# Transfer routes

A `Passage i j k` runs between two ports, rectangular twists with
specified reading durations. It takes two steps followed by an
increase. We use this arity throughout.

Each step changes the active axis (possibly to itself), transporting
along a cut and using a critical lift from that cut.
The `Bill` format of the quantities in a step is adapted to our
particular applications (e.g. the transportation fee is always
on the x-axis). The cut (`stamp`) is either a seam, when switching
axis, or an ordinary pin on the spectator, when staying on the same
axis.

Eventually there will be two ways to travel: between unpadded
twists, transporting coefficients; and purely with scalars,
between padded twists. The padded twists give access to longer
durations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4

abbrev Grade := Twist Bool Pole Seam

/-- Active axis i with its coefficient cutoff (before taking log),
reading duration, and a twist and active-axis padding. -/
structure Halt (i : Bool) where
  d : Grade
  a : ℝ
  time : ℝ
  pad : Backdrop

/-- Data for a step i → j.
The seam is oriented with j first, the spectator !j second.
A pin (on !j) is paired with the seam. We either cut at the pin
(straight) or cut at the seam (switch), dividing by the other.
If cutting at the pin we can also divide by a coprime pin
`free` of the same spectator. The price of these divisions is a
charge on j. Part is archimedean, the "loss", and we will have
to adjust the guard duration accordingly.
-/
structure Bill (i j : Bool) where
  seam : Seam
  pin : Pole
  free : Pole
  cash : Backdrop
  loss : ℝ
  fare : Backdrop

/-- Unary panel: backdrop with arch window -/
structure Panel where
  b : Backdrop
  s : ℝ
  t : ℝ

/-- Two panels, cutoff and padding of the active axis -/
structure Port (i : Bool) where
  panel : Bool → Panel
  a : ℝ
  pad : Backdrop

structure Passage (i j k : Bool) where
  start : Port i
  mid : Halt j
  finish : Port k
  penultimate : Grade
  first : Bill i j
  second : Bill j k

variable {i j k : Bool}

namespace Halt
variable (p : Halt i)

def guardPole : Pole := p.time • Pole.H
def guard : Grade := .unary i p.guardPole
def extra : Grade := .unary i p.pad.pole
def padded : Grade := p.d + p.extra

structure Good : Prop where
  pad_nn : 0 ≤ p.pad.pole
  cutoff : 0 < p.a
  time_nn : 0 ≤ p.time

end Halt

namespace Bill
variable (f : Bill i j)

def seamCut : Grade := .pair j (!j) f.seam
def pinCut : Grade := .unary (!j) f.pin

/-- Cut where we travel -/
def stamp : Grade := if i = j then f.pinCut else f.seamCut

/-- Denominator -/
def den : Grade :=
  if i = j then f.seamCut + Twist.unary (!j) f.free else f.pinCut

def lossPole : Pole := f.loss • Pole.H
def feePole : Pole := f.cash.pole + f.lossPole
def charge : Grade := .unary j f.feePole
def ticket : Grade := .unary false f.fare.pole

def longPole (q : Halt j) : Pole := q.guardPole + f.lossPole

/-- Single equation joining input to output at the reporting twist. -/
def report (q : Halt j) : Grade := q.d + f.den

/-- Reporting twist in padded travel. -/
def tally (p : Halt i) (q : Halt j) : Grade := q.padded + (f.den + p.extra)

structure Straight (p : Halt i) (q : Halt j) : Prop where
  cutoff : p.a = q.a
  time : q.time + f.loss ≤ p.time
  pad : p.pad = q.pad
  free_nn : 0 ≤ f.free
  free_apart : apart f.pin f.free

structure Switch (T : Primary) (p : Halt i) (q : Halt j) : Prop where
  lit : Lit f.seam
  forward : Forward f.seam (Real.log q.a) (Real.log p.a)
  pays : Pays T f.seam (!j) f.fare.pole
  paddedGuard : costPin (rev f.seam) (f.pin + p.pad.pole) (f.feePole + q.pad.pole)
  timeGuard : costPin f.seam (f.longPole q) p.guardPole

structure Good (T : Primary) (p : Halt i) (q : Halt j) : Prop where
  seam_nn : 0 ≤ f.seam
  pin_nn : 0 ≤ f.pin
  cash_nn : 0 ≤ f.cash.pole
  loss_nn : 0 ≤ f.loss
  fare_nn : 0 ≤ f.fare.pole
  funded : p.d + f.ticket + f.charge ≤ f.report q
  guard : costPin (rev f.seam) f.pin f.feePole
  critical : (q.d - f.stamp).width (!j) = (0 : ℝ)
  null : (q.d - f.stamp).seam false true ∈ nulls Seam
  straight : i = j → f.Straight p q
  switch : i ≠ j → f.Switch T p q

end Bill

def Panel.pole (x : Panel) : Pole := x.b.atDepth x.s

namespace Port
variable (p : Port i)

def halt : Halt i where
  d := Twist.unary false (p.panel false).pole + Twist.unary true (p.panel true).pole
  a := p.a
  time := (p.panel i).t - (p.panel i).s
  pad := p.pad

def boosted (j : Bool) : Pole :=
  (p.panel j).pole + (if i = j then p.pad.pole else 0)

structure Good : Prop where
  pos : 0 < p.a
  pad_nn : 0 ≤ p.pad.pole
  ordered (j : Bool) : (p.panel j).s ≤ (p.panel j).t
  active : (p.panel i).t ≤ (p.panel i).b.mass + p.pad.mass
  spectator : (p.panel (!i)).t ≤ (p.panel (!i)).b.mass

def Entire : Prop := (p.panel (!i)).t = (p.panel (!i)).b.mass

end Port

def Passage.pen (r : Passage i j k) : Halt k :=
  { r.finish.halt with d := r.penultimate }

structure Passage.Good (r : Passage i j k) (T : Primary) : Prop where
  start : r.start.Good
  entire : r.start.Entire
  mid : r.mid.Good
  finish : r.finish.Good
  first : r.first.Good T r.start.halt r.mid
  second : r.second.Good T r.mid r.pen
  tail : r.penultimate ≤ r.finish.halt.d

/-! ## Costs of travel -/

variable {I : Type}

abbrev FamilyGrade (v : I → ℝ) := Twist Bool (Ctrl v Pole) (Ctrl v Seam)

/-- Controlled twist -/
def Calm (v : I → ℝ) (d : I → Grade) : Prop :=
  ∃ e : FamilyGrade v, ∀ n, e.eval n = d n

-- Don't need cost of cutoff or of intermediate guards.
structure Halt.Cheap (v : I → ℝ) (p : I → Halt i) : Prop where
  d : Calm v (fun n => (p n).d)
  pad : Controlled v (fun n => (p n).pad.pole)

structure Bill.Cheap (v : I → ℝ) (f : I → Bill i j) : Prop where
  seam : Controlled v (fun n => (f n).seam)
  pin : Controlled v (fun n => (f n).pin)
  free : Controlled v (fun n => (f n).free)
  cash : Controlled v (fun n => (f n).cash.pole)
  loss : Controlled v (fun n => (f n).loss)

structure Panel.Cheap (v : I → ℝ) (p : I → Panel) : Prop where
  b : Controlled v (fun n => (p n).b.pole)
  s : Controlled v (fun n => (p n).s)
  t : Controlled v (fun n => (p n).t)

structure Port.Cheap (v : I → ℝ) (p : I → Port i) : Prop where
  panel (j : Bool) : Panel.Cheap v (fun n => (p n).panel j)
  pad : Controlled v (fun n => (p n).pad.pole)

structure Passage.Cheap (v : I → ℝ) (r : I → Passage i j k) : Prop where
  start : Port.Cheap v (fun n => (r n).start)
  mid : Halt.Cheap v (fun n => (r n).mid)
  finish : Port.Cheap v (fun n => (r n).finish)
  penultimate : Calm v (fun n => (r n).penultimate)
  first : Bill.Cheap v (fun n => (r n).first)
  second : Bill.Cheap v (fun n => (r n).second)

variable {v : I → ℝ}

namespace Calm
variable {d e : I → Grade}

/-- Pack as family twist -/
def packed (h : Calm v d) : FamilyGrade v := h.choose

@[simp] lemma eval (h : Calm v d) (n) : h.packed.eval n = d n := h.choose_spec n

lemma zero : Calm v (fun _ => 0) := ⟨0, by simp⟩

lemma add (h : Calm v d) (k : Calm v e) : Calm v (fun n => d n + e n) :=
  ⟨h.packed+k.packed, by simp⟩

lemma sub (h : Calm v d) (k : Calm v e) : Calm v (fun n => d n - e n) :=
  ⟨h.packed-k.packed, by simp⟩

lemma unary (j) {p : I → Pole} (h : Controlled v p) : Calm v (fun n => .unary j (p n)) :=
  ⟨.unary j ⟨p,h⟩, fun _ => Twist.eval_unary ..⟩

lemma pair (i j) {s : I → Seam} (h : Controlled v s) :
    Calm v (fun n => .pair i j (s n)) :=
  ⟨.pair i j ⟨s,h⟩, fun _ => Twist.eval_pair ..⟩

lemma rectangle {p : I → Bool → Pole} (h : ∀ i, Controlled v (fun n => p n i)) :
    Calm v (fun n => .rectangle (p n)) :=
  ⟨.rectangle (fun i => ⟨_,h i⟩), fun _ => Twist.eval_rectangle ..⟩

end Calm

namespace Halt
variable {p : I → Halt i}

lemma Cheap.extra (h : Cheap v p) : Calm v (fun n => (p n).extra) := .unary _ h.pad

lemma Cheap.padded (h : Cheap v p) : Calm v (fun n => (p n).padded) := h.d.add h.extra

variable {u : Halt i}

lemma Good.extra (h : u.Good) : 0 ≤ u.extra := Twist.unary_nonneg _ h.pad_nn

lemma Good.le (h : u.Good) : u.d ≤ u.padded := le_add_of_nonneg_right h.extra

lemma Good.guardPole (h : u.Good) : 0 ≤ u.guardPole :=
  smul_nonneg h.time_nn Pole.H_nonneg

lemma Good.guard (h : u.Good) : 0 ≤ u.guard := Twist.unary_nonneg _ h.guardPole

end Halt
namespace Bill

namespace Cheap
variable {f : I → Bill i j} {p : I → Halt i} {q : I → Halt j}

lemma seamCut (h : Cheap v f) : Calm v (fun n => (f n).seamCut) := .pair _ _ h.seam

lemma pinCut (h : Cheap v f) : Calm v (fun n => (f n).pinCut) := .unary _ h.pin

lemma stamp (h : Cheap v f) : Calm v (fun n => (f n).stamp) := by
  by_cases e : i = j
  · simpa only [Bill.stamp, _root_.ite_eq_left e] using h.pinCut
  · simpa only [Bill.stamp, _root_.ite_eq_right e] using h.seamCut

lemma den (h : Cheap v f) : Calm v (fun n => (f n).den) := by
  by_cases e : i = j
  · simpa only [Bill.den, _root_.ite_eq_left e] using h.seamCut.add (.unary (!j) h.free)
  · simpa only [Bill.den, _root_.ite_eq_right e] using h.pinCut

lemma feePole (h : Cheap v f) : Controlled v (fun n => (f n).feePole) :=
  h.cash.add (.smul (.const ..) h.loss)

lemma tally (h : Cheap v f) (hp : Halt.Cheap v p) (hq : Halt.Cheap v q) :
    Calm v (fun n => (f n).tally (p n) (q n)) :=
  hq.padded.add (h.den.add hp.extra)

end Cheap

namespace Good
variable {f : Bill i j} {p : Halt i} {q : Halt j} {T : Primary}

lemma seamCut (h : f.Good T p q) : 0 ≤ f.seamCut := Twist.pair_nonneg _ _ h.seam_nn

lemma pinCut (h : f.Good T p q) : 0 ≤ f.pinCut := Twist.unary_nonneg _ h.pin_nn

lemma stamp (h : f.Good T p q) : 0 ≤ f.stamp := by
  unfold Bill.stamp
  split
  · exact h.pinCut
  · exact h.seamCut

lemma den (h : f.Good T p q) : 0 ≤ f.den := by
  unfold Bill.den
  split
  · rename_i e; exact add_nonneg h.seamCut (Twist.unary_nonneg _ (h.straight e).free_nn)
  · exact h.pinCut

lemma ticket (h : f.Good T p q) : 0 ≤ f.ticket := Twist.unary_nonneg _ h.fare_nn

lemma lossPole (h : f.Good T p q) : 0 ≤ f.lossPole := smul_nonneg h.loss_nn Pole.H_nonneg

lemma feePole (h : f.Good T p q) : 0 ≤ f.feePole := add_nonneg h.cash_nn h.lossPole

lemma charge (h : f.Good T p q) : 0 ≤ f.charge := Twist.unary_nonneg _ h.feePole

lemma funded₀ (h : f.Good T p q) : p.d + f.charge ≤ f.report q :=
  (add_le_add_left (le_add_of_nonneg_right h.ticket) _).trans h.funded

lemma paid (h : f.Good T p q) :
    p.padded + f.ticket + (f.charge + q.extra) ≤ f.tally p q := by
  convert add_le_add_left (add_le_add_left h.funded q.extra) p.extra using 1 <;>
    simp only [tally,report,Halt.padded] <;> abel

lemma paid₀ (h : f.Good T p q) :
    p.padded + (f.charge + q.extra) ≤ f.tally p q :=
  (add_le_add_left (le_add_of_nonneg_right h.ticket) _).trans h.paid

end Good
end Bill

lemma Panel.Cheap.pole {x : I → Panel} (h : Panel.Cheap v x) :
    Controlled v (fun n => (x n).pole) :=
  h.b.sub (.smul (.const ..) h.s)

namespace Port

lemma Cheap.halt {p : I → Port i} (h : Cheap v p) : Halt.Cheap v (fun n => (p n).halt) where
  d := .add (.unary _ (h.panel _).pole) (.unary _ (h.panel _).pole)
  pad := h.pad

lemma Cheap.boosted {p : I → Port i} (h : Cheap v p) (k : Bool) :
    Controlled v (fun n => (p n).boosted k) := by
  apply (h.panel k).pole.add
  by_cases e : i = k
  · simpa only [_root_.ite_eq_left e] using h.pad
  · simp only [_root_.ite_eq_right e]
    exact .const ..

variable {p : Port i}

lemma Good.halt (h : p.Good) : p.halt.Good :=
  ⟨h.pad_nn,h.pos,sub_nonneg.mpr (h.ordered _)⟩

lemma boosted_i (p : Port i) :
    p.boosted i = (p.panel i).pole + p.pad.pole := by simp [boosted]

lemma boosted_spec (p : Port i) :
    p.boosted (!i) = (p.panel (!i)).pole := by cases i <;> simp [boosted]

lemma padded_eq (p : Port i) : p.halt.padded = Twist.rectangle p.boosted := by
  apply Twist.ext
  · funext k
    cases i <;> cases k <;> simp [Halt.padded,Halt.extra,halt,boosted]
  · simp [Halt.padded,Halt.extra,halt]

lemma Good.boosted_width (h : p.Good) (k : Bool) :
    (p.panel k).t - (p.panel k).s ≤ (p.boosted k).width := by
  obtain rfl | rfl : k = i ∨ k = (!i) := by cases k <;> cases i <;> simp
  · rw [boosted_i,Pole.width_add,Panel.pole,Backdrop.atDepth_width,sub_add_eq_add_sub]
    exact sub_le_sub_right h.active _
  · rw [boosted_spec,Panel.pole,Backdrop.atDepth_width]
    exact sub_le_sub_right h.spectator _

lemma Good.wide (h : p.Good) (k) : 0 ≤ (p.boosted k).width :=
  (sub_nonneg.mpr (h.ordered _)).trans (h.boosted_width k)

end Port
namespace Passage

lemma Cheap.pen {r : I → Passage i j k} (h : Cheap v r) :
    Halt.Cheap v (fun n => (r n).pen) :=
  ⟨h.penultimate,h.finish.pad⟩

lemma Good.pen {r : Passage i j k} {T} (h : r.Good T) : r.pen.Good :=
  ⟨h.finish.pad_nn,h.finish.pos,h.finish.halt.time_nn⟩

lemma Good.tail_padded {r : Passage i j k} {T} (h : r.Good T) :
    r.pen.padded ≤ r.finish.halt.padded :=
  add_le_add_left h.tail _

end Passage

/-! ## Some elementary plane arithmetic -/

namespace Scenic


abbrev ux (p : Pole) : Grade := .unary false p
abbrev uy (p : Pole) : Grade := .unary true p
abbrev lap (s : Seam) : Grade := .pair false true s

lemma rectangle (p : Bool → Pole) :
    Twist.rectangle p = ux (p false) + uy (p true) := by
  apply Twist.ext
  · funext k; cases k <;> simp [ux,uy]
  · simp [ux,uy]

lemma xy (p : Port i) :
    p.halt.d = ux (p.panel false).pole + uy (p.panel true).pole := rfl

lemma apart_pins {v v' : Place ℚ} (h : v ≠ v') (s t : ℝ) :
    apart (s • Pole.atBase v) (t • Pole.atBase v') := by
  intro x
  simp only [Pole.smul_apply,Pole.atBase_apply]
  split
  · right
    rename_i hx
    have hx' : x ∉ Label.baseSet v' := by
      intro h'
      obtain ⟨a,(ha : a.base = v),rfl⟩ := hx
      obtain ⟨a',(ha' : a'.base = v'),eq⟩ := h'
      cases Sum.inl.inj eq
      exact h (ha.symm.trans ha')
    simp [hx']
  · simp

def plus (b c : Backdrop) : Backdrop :=
  ⟨b.vals+c.vals, by simp [b.finite,c.finite]⟩

def less (b c : Backdrop) : Backdrop :=
  ⟨b.vals-c.vals, by simp [b.finite,c.finite]⟩

def pinA (s : ℝ) : Backdrop := (0 : Backdrop).pin ⟨3,Nat.prime_three⟩ s
def pinB (s : ℝ) : Backdrop := (0 : Backdrop).bump s

lemma pole_zero : (0 : Backdrop).pole = 0 := Pole.uniform_zero

@[simp] lemma plus_pole (b c : Backdrop) : (plus b c).pole = b.pole + c.pole :=
  Pole.uniform_add ..

@[simp] lemma less_pole (b c : Backdrop) : (less b c).pole = b.pole - c.pole :=
  Pole.uniform_sub ..

@[simp] lemma pinA_pole (s) : (pinA s).pole = s • A := by
  rw [pinA,Backdrop.pin_pole,pole_zero,zero_add]; rfl

@[simp] lemma pinB_pole (s) : (pinB s).pole = s • B := by
  rw [pinB,Backdrop.bump,Backdrop.pin_pole,pole_zero,zero_add]; rfl

lemma An {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s • A := smul_nonneg hs (Pole.atBase_nonneg _)

lemma Bn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s • B := smul_nonneg hs (Pole.atBase_nonneg _)

lemma Aw : A.width = 1 := Pole.width_atBase _
lemma Bw : B.width = 1 := Pole.width_atBase _

lemma nuNN {s : Seam} (h : 0 ≤ s) : 0 ≤ s.nu :=
  s.mass_rev ▸ map_nonneg _ (map_nonneg _ h)

end Scenic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

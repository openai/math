module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Integral lifts on a plot

`Station` is the local facade of a model (or of its leg extension).
`Has` asserts there is a sensor-compatible lift on a regular slot.
`Works` asserts this also in any tensor context, for a single gate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]

namespace Sonde
variable (s : Sonde R b B) (D : Dial b I T)

def cuts (ps : List (Cut T)) := ps.map (s.tw D).cut

end Sonde

variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Scan

variable {X : Room R B D} {Y : ∀ s : Sonde R b B, s.Room}
variable (S : Scan D X Y) {ps : List (Cut T)}
variable (hx : QSlot.Regular X ps) (hy : ∀ s, QSlot.Regular (Y s) (s.cuts D ps))
include hx hy

lemma descends (s : Sonde R b B) :
    (S.test s).Descends ps (s.cuts D ps) :=
  (S.test s).descends (s.rays_tw D) S.pm.toIsWeak (S.pmSense s).toIsWeak
    S.pm.conc_high hx (hy s) (fun _ => Iff.rfl)

include S in
omit hy in
lemma pm_qslot : IsPMat D.rays (QSlot X ps) :=
  S.pm.qslot hx

include S in
omit hx in
lemma pmSense_qslot (s : Sonde R b B) :
    IsPMat s.sense.rays (QSlot (Y s) (s.cuts D ps)) :=
  (S.pmSense s).qslot (hy s)

/-- Descended comparisons on quotient slots. -/
def qslot :
    Scan D (QSlot X ps) (fun s => QSlot (Y s) (s.cuts D ps)) :=
  match ps with
  | [] => S
  | _ :: _ =>
    { pm := S.pm_qslot hx
      pmSense := S.pmSense_qslot hy
      test := fun s => (S.test s).qslot (S.descends hx hy s) }

lemma natRel_π (s : Sonde R b B) :
    (S.test s).NatRel ((S.qslot hx hy).test s) (QSlot.π X ps) (QSlot.π (Y s) (s.cuts D ps)) := by
  cases ps with
  | nil =>
    change (S.test s).NatRel (S.test s) (𝟙 _) (𝟙 _)
    intro d
    simp
  | cons => exact (S.test s).natRel_π (S.descends hx hy s)

end Scan

/-- Integral realization of words on one plot. -/
structure Station (R : Realization) [R.World] (B : α → AxBlock ℝ I) (D : Dial b I T) where
  Valid : (α → Wrd I) → Prop
  X : (α → Wrd I) → Room R B D
  scan {x} : Valid x → Scan D (X x) (fun s => s.sense.X (x s.i))

namespace Station

variable (S : Station R B D)
variable {x y : α → Wrd I}

abbrev slot (x : α → Wrd I) (ps : List (Cut T)) : Room R B D :=
  QSlot (S.X x) ps

structure Slot (ps : List (Cut T)) (x : α → Wrd I) : Prop where
  valid : S.Valid x
  reg : QSlot.Regular (S.X x) ps
  regSense (s : Sonde R b B) : QSlot.Regular (s.sense.X (x s.i)) (s.cuts D ps)

lemma slotNil (hx : S.Valid x) : S.Slot [] x :=
  ⟨hx, QSlot.regular_nil _, fun _ => QSlot.regular_nil _⟩

@[simp] lemma slot_nil : S.Slot [] x ↔ S.Valid x :=
  ⟨Slot.valid, S.slotNil⟩

variable {S} {ps : List (Cut T)}

def Slot.scan (hx : S.Slot ps x) :
    Scan D (S.slot x ps) (fun s => s.sense.slot (x s.i) (s.cuts D ps)) :=
  (S.scan hx.valid).qslot hx.reg hx.regSense

lemma Slot.scan_nil (hx : S.Slot [] x) : hx.scan = S.scan hx.valid := rfl

abbrev Slot.test (hx : S.Slot ps x) (s : Sonde R b B) := hx.scan.test s

variable (S)

/-- An operation has an integral lift on the slot. -/
structure Has (ps : List (Cut T)) (d : T) {x y : α → Wrd I}
    (f : ∀ i, WOp (x i) (y i)) : Prop where
  src : S.Slot ps x
  tgt : S.Slot ps y
  cost (i : α) : (f i).cost ≤ D.eval i d
  admits (s : Sonde R b B) : (f s.i).Admits s.sense (s.cuts D ps)
  lifts : ∃ g : Sat (S.slot x ps) (S.slot y ps) d, ∀ s,
    (src.test s).Rel (tgt.test s) g ((f s.i).eval s.sense (s.cuts D ps))

open Classical in
/-- Evaluation (at given fee). Zero fallback if no `Has`. -/
def eval (ps : List (Cut T)) (d : T) {x y : α → Wrd I} (f : ∀ i, WOp (x i) (y i)) :
    Sat (S.slot x ps) (S.slot y ps) d :=
  if hf : S.Has ps d f then hf.lifts.choose else 0

abbrev evalX (d : T) {x y : α → Wrd I} (f : ∀ i, WOp (x i) (y i)) :
    Sat (S.X x) (S.X y) d :=
  S.eval [] d f

variable {S} {d : T} {f : ∀ i, WOp (x i) (y i)}

lemma Has.rel (hf : S.Has ps d f) (s : Sonde R b B) :
    (hf.src.test s).Rel (hf.tgt.test s) (S.eval ps d f)
      ((f s.i).eval s.sense (s.cuts D ps)) := by
  rw [eval, dite_eq_left hf]
  exact hf.lifts.choose_spec s

lemma Has.relX (hf : S.Has [] d f) (s : Sonde R b B) :
    ((S.scan hf.src.valid).test s).Rel ((S.scan hf.tgt.valid).test s)
      (S.evalX d f) ((f s.i).evalX s.sense) :=
  hf.rel s

variable (S)

/-- A single-key operation lifts, also in every right context. -/
structure Works (k : Gate b I) (d : T) {x y : α → Wrd I}
    (f : ∀ i, WOp (x i) (y i)) : Prop where
  wf : k.WF
  single (i : α) : (f i).Single (k.key i)
  avail (i : α) : (f i).Avail
  has : S.Has (k.cuts D) d f
  has_right {w} : S.Valid w → S.Has (k.cuts D) d (fun i => (f i).right (w i))

/-- Weaves lift; gates are regular; validity is closed under tensor. -/
class Standard : Prop where
  one {x : α → Wrd I} : S.Valid x → S.Valid (fun _ => 1)
  mul {x y : α → Wrd I} : S.Valid x → S.Valid y → S.Valid (fun i => x i * y i)
  gate {k : Gate b I} {x : α → Wrd I} : k.WF → S.Valid x → S.Slot (k.cuts D) x
  weave {x y : α → Wrd I} : S.Valid x → S.Valid y → ∀ w : ∀ i, WW.Weave (x i) (y i),
    S.Has [] 0 (fun i => .weave (w i))

variable {S} {k : Gate b I}

lemma Works.src (hf : S.Works k d f) : S.Valid x := hf.has.src.valid

lemma Works.tgt (hf : S.Works k d f) : S.Valid y := hf.has.tgt.valid

lemma Works.cost (hf : S.Works k d f) (i : α) :
    (f i).cost ≤ D.eval i d := hf.has.cost i

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Lanes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BV
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Plate semantics

Small-task format produced in non-catalytic compression, and simulated by
the worker aggregation tensor.

Informally a plate tensor exposes pins of Q bits each, viewed as q lane
words of w bits. There are internal variables each carrying q words of
possibly varying lengths but a prescribed total width. Evaluation sums
over these words, multiplying task factors. Each factor only involves a
few incident variables / pins, via parallel lookup in each lane (allowed
lane shifts and some aggregate counters). No geometry at this layer.

A plate is given on fixed task/variable/pin index types. We give plates a
`View`, encoding their *description* (not the LUT); this supports the
proof that the planner can have low complexity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open scoped Classical

namespace Params

variable (p : Params)

/-- Low lanes. -/
abbrev Low := Binary p.rLo
/-- Within a lane word. -/
abbrev Offset := Binary p.rW

/-- Q-bit pin value. -/
abbrev Bundle := p.Low → BitVec p.w

def bitIndex : p.Offset ≃ Fin p.w := Fintype.equivFinOfCardEq (Binary.card p.rW)

/-- Pack a lane word. -/
def pack : (p.Offset → Bool) ≃ BitVec p.w :=
  (Equiv.ofBijective (fun x : BitVec p.w ↦ fun i ↦ x.getLsbD (p.bitIndex i)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y h
      exact BitVec.eq_of_getLsbD_eq (fun i hi ↦ by
        simpa using congrFun h (p.bitIndex.symm ⟨i, hi⟩))
    · rw [card_bitVec]
      simp [Offset, w])).symm

lemma unpack_w (x : BitVec p.w) (i) :
    p.pack.symm x i = x.getLsbD (p.bitIndex i) := by rfl

lemma pack_w (f : p.Offset → Bool) (i : Fin p.w) :
    (p.pack f).getLsbD i = f (p.bitIndex.symm i) := by
  obtain ⟨x, rfl⟩ := p.pack.symm.surjective f
  simp only [Equiv.apply_symm_apply, p.unpack_w]

lemma pack_false : p.pack (fun _ ↦ false) = 0 := by
  exact BitVec.eq_of_getLsbD_eq (fun i hi ↦ (pack_w p _ ⟨i, hi⟩).trans (by simp))

abbrev Hi := Binary p.rHi

/-- Reformat general SIMD pins into Q pins. -/
def pins {P : Type} (z : p.Lanes → P → Bool) : P × p.Hi → p.Bundle :=
  fun i l ↦ p.pack fun o ↦ z (i.2, l, o) i.1

def portCount := hpow p.n (4/100)
def headerBits := hpow p.n (8/100)
def wordMax := hpow p.n (75/100)
def statMax := p.h ^ 10

abbrev Port := Fin p.portCount

end Params

/-- Plate description. A tasks, V variables, P pins. -/
@[ext]
structure Plate (p : Params) (A V P : Type) where
  width : V → ℕ
  header : A → ℕ
  total : A → p.Port → ℕ
  ref : A → p.Port → Option (V ⊕ P)
  shift : A → p.Port → p.Low

namespace Plate

/-- A variable-length word. -/
abbrev Word := Σ n, BitVec n

def nilWord : Word := ⟨0, 0⟩

/-- Lookup table, common across a family of plates. -/
structure LUT (p : Params) where
  val : ℕ → p.Low → (p.Port → Word) → ℚ
  stat : ℕ → p.Low → (p.Port → Word) → p.Port → ℕ
  val_digit (z l x) : Dig (val z l x)
  stat_le (z l x i) : stat z l x i ≤ p.statMax

/-- Variable row. -/
abbrev Row (p : Params) (b : ℕ) :=
  {x : p.Low → Word //
   (∀ l, (x l).1 ≤ p.wordMax) ∧ ∑ l, (x l).1 = b}

instance instFintypeRow (p : Params) (b) : Fintype (Row p b) := by
  let f (x : Row p b) (l : p.Low) : (Σ n : Fin (p.wordMax+1), BitVec n.val) :=
    ⟨⟨(x.1 l).1, Nat.lt_succ_of_le (x.2.1 l)⟩, (x.1 l).2⟩
  refine Fintype.ofInjective f fun x y h ↦ Subtype.ext (funext fun l ↦ ?_)
  exact congrArg (fun r ↦ (⟨_, r.2⟩ : Word)) (congrFun h l)

variable {p : Params} {A V P : Type} (m : Plate p A V P)

abbrev Vars := (v : V) → Row p (m.width v)

/-- Payloads before displacement. -/
def words (pins : P → p.Bundle) (x : m.Vars) (a : A) (r : p.Port) (l : p.Low) : Word :=
  match m.ref a r with
  | none => nilWord
  | some (.inl v) => (x v).1 l
  | some (.inr i) => ⟨p.w, pins i l⟩

/-- LUT task contribution given incident port payloads. -/
def LUT.localFactor (lut : LUT p) (header : ℕ) (total : p.Port → ℕ)
    (shift : p.Port → p.Low) (w : p.Port → p.Low → Word) : ℚ :=
  let args l r := w r (shift r + l)
  if ∀ r, ∑ l, lut.stat header l (args l) r = total r then
    ∏ l, lut.val header l (args l)
  else 0

def factor (lut : LUT p) (pins : P → p.Bundle) (x : m.Vars) (a : A) : ℚ :=
  lut.localFactor (m.header a) (m.total a) (m.shift a) (m.words pins x a)

/-- Plate tensor. -/
def eval [Fintype A] [Fintype V] (lut : LUT p) (pins : P → p.Bundle) : ℚ :=
  ∑ x : m.Vars, ∏ a, m.factor lut pins x a

/-- Width to charge on variable references. -/
def traffic (a : A) (r : p.Port) : ℕ :=
  match m.ref a r with
  | some (.inl v) => m.width v
  | _ => 0

structure Valid [Fintype A] : Prop where
  tasks : Fintype.card A * p.q * hpow p.n (15/100) ≤ p.T * p.P
  width (v) : m.width v ≤ p.q * p.wordMax
  header (a) : m.header a < 2^p.headerBits
  total (a r) : m.total a r ≤ p.q * p.statMax
  has_var (v) : ∃ a r, m.ref a r = some (.inl v)
  has_pin (i) : ∃! ar : A × p.Port, m.ref ar.1 ar.2 = some (.inr i)
  traffic : 2^(p.s + 5) * (∑ a, ∑ r, m.traffic a r) ≤ p.T * p.P

abbrev Typed (p : Params) (A V P : Type) [Fintype A] :=
  {m : Plate p A V P // m.Valid}

variable [Fintype V] [Fintype P]

/-- View by numeric fields, coding small finite indices using arbitrary ranks. -/
def code (m : Plate p A V P) :=
  (m.width, m.header, m.total,
    (fun a r ↦ (Fintype.equivFin _ (m.ref a r)).val),
    (fun a r ↦ (Fintype.equivFin _ (m.shift a r)).val))

theorem code_injective : Function.Injective (code (p := p) (A := A) (V := V) (P := P)) := by
  intro m n h
  simp only [code, Prod.mk.injEq] at h
  rcases h with ⟨w,d,t,r,s⟩
  refine Plate.ext w d t (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_)
  · exact (Fintype.equivFin _).injective (Fin.ext (congrFun (congrFun r _) _))
  · exact (Fintype.equivFin _).injective (Fin.ext (congrFun (congrFun s _) _))

instance : View (Plate p A V P) := View.comap code code_injective

theorem finiteTyped [Fintype A] : Finite (Typed p A V P) := by
  let f (m : Typed p A V P) :=
    ((fun v ↦ (⟨m.1.width v, Nat.lt_succ_of_le (m.2.width v)⟩ : Fin (_+1))),
     (fun a ↦ (⟨m.1.header a, m.2.header a⟩ : Fin _)),
     (fun a r ↦ (⟨m.1.total a r, Nat.lt_succ_of_le (m.2.total a r)⟩ : Fin (_+1))),
     m.1.ref, m.1.shift)
  refine Finite.of_injective f fun x y h ↦ Subtype.ext ?_
  simp only [f, Prod.mk.injEq] at h
  exact Plate.ext
    (funext fun v ↦ congrArg Fin.val (congrFun h.1 v))
    (funext fun a ↦ congrArg Fin.val (congrFun h.2.1 a))
    (funext fun a ↦ funext fun r ↦ congrArg Fin.val (congrFun (congrFun h.2.2.1 a) r))
    h.2.2.2.1 h.2.2.2.2

instance [Fintype A] : Fintype (Typed p A V P) :=
  letI := finiteTyped (p := p) (A := A) (V := V) (P := P)
  Fintype.ofFinite _

end Plate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BV
import Mathlib.Algebra.BigOperators.Fin

/-!
# Signed devices on a grid

These are particular tensor networks (signed integer entries) using
the ports supplied by a grid. Arc widths are allowed to vary completely
arbitrarily. At each cell is a *key* specifying the incident widths and
an arbitrary ternary-valued function on the incident and external words.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

/-! ## Words and bundles

A message has its length included. This makes the evaluation functions
and proofs with variable wire widths mostly nondependent. A bundle of
given widths is a family of such words with a proof of lengths.
-/

variable {I : Type}

/-- Self-delimiting message. -/
abbrev Msg := Σ n, BitVec n

def blank : Msg := ⟨0,0⟩

@[simp] theorem blank_len : blank.1 = 0 := rfl

def bitsAt (n : ℕ) (x : Msg) : BitVec n := if h : x.1 = n then h ▸ x.2 else 0

@[simp] theorem bitsAt_pair {n : ℕ} (x : BitVec n) : bitsAt n ⟨n,x⟩ = x := by
  simp [bitsAt]

theorem bitsAt_ok {x : Msg} {n : ℕ} (h : x.1 = n) :
    (⟨n, bitsAt n x⟩ : Msg) = x := by cases x; cases h; simp

structure Pack (w : I → ℕ) where
  get : I → Msg
  len : ∀ i, (get i).1 = w i

namespace Pack

variable {w : I → ℕ}

theorem ext {x y : Pack w} (h : ∀ i, x.get i = y.get i) : x = y := by
  cases x; cases y; congr; exact funext h

variable (w)

def equip : Pack w ≃ Words w where
  toFun x i := bitsAt _ (x.get i)
  invFun m := ⟨fun i => ⟨_,m i⟩, fun _ => rfl⟩
  left_inv x := ext fun i => bitsAt_ok (x.len i)
  right_inv _ := funext fun _ => bitsAt_pair _

variable [Fintype I]

instance : Fintype (Pack w) := Fintype.ofEquiv (Words w) (equip w).symm

theorem card : Fintype.card (Pack w) = 2^(∑ i, w i) :=
  (Fintype.card_congr (equip w)).trans (card_words w)

/-- Arbitrary packing of a bloc of messages of given lengths,
specified only by the lengths vector. -/
def join : Pack w ≃ BitVec (∑ i, w i) :=
  Fintype.equivOfCardEq (by rw [card, card_bitVec])

/-- Unpack; decode length-mismatch too in an arbitrary way. -/
def unpack (x : Msg) : I → Msg := ((join w).symm (bitsAt _ x)).get

variable {w}

def joined (x : Pack w) : Msg := ⟨_, join w x⟩

@[simp] theorem joined_len (x : Pack w) : x.joined.1 = ∑ i, w i := rfl
@[simp] theorem unpack_joined (x : Pack w) : unpack w x.joined = x.get := by
  simp [unpack, joined]

end Pack

/-! ## Fields along a sparse injection -/

variable {J α : Type}

def find? (f : I → J) (j : J) : Option I :=
  if h : ∃ i, f i = j then some h.choose else none


theorem find?_none {f : I → J} {j : J} :
    find? f j = none ↔ ∀ i, f i ≠ j := by simp [find?]

theorem find?_eq {f : I → J} {j : J} {i : I} (h : find? f j = some i) : f i = j := by
  unfold find? at h
  split at h
  next h' => rw [← Option.some.inj h]; exact h'.choose_spec
  contradiction

theorem find?_some {f : I → J} (hf : Function.Injective f) (i : I) :
    find? f (f i) = some i := by
  cases h : find? f (f i)
  · exact (find?_none.mp h i rfl).elim
  · exact congrArg some (hf (find?_eq h))

def raster (f : I → J) (a : α) (g : I → α) (j : J) : α :=
  (find? f j).elim a g

theorem raster_apply {f : I → J} (hf : Function.Injective f)
    (a : α) (g : I → α) (i : I) : raster f a g (f i) = g i := by
  simp [raster, find?_some hf]

theorem raster_else {f : I → J} {j : J} (h : ∀ i, f i ≠ j)
    (a : α) (g : I → α) : raster f a g j = a := by
  simp [raster, find?_none.mpr h]

/-! ## Devices -/

/-- Local code format for J slots and Z external ports. -/
structure ISA (J Z : Type) where
  Key : Type
  width : Key → J → ℕ
  gate : Key → (J → Msg) → (Z → Msg) → ℚ
  dig (k x e) : Dig (gate k x e)

variable {q : ℕ}

/-- A device on a grid, with external ports indexed by `P × Binary q`.
Each pin is assigned to a dedicated exterior slot (`Z` slots per cell).
Unused slots get empty messages. -/
structure Device (S : Shape q) (P : Type) {Z : Type} (a : ISA S.Slot Z) where
  g : Grid S
  w : S.Arc → ℕ
  key : S.Cell → a.Key
  width (v j) : a.width (key v) j = w (g.inc j v).2
  dock : P × Binary q → Z × S.Cell
  dock_inj : Function.Injective dock
  dock_shift : ShiftEq (Binary q) dock

namespace Device

variable {S : Shape q} {P Z : Type} {a : ISA S.Slot Z}
variable (n : Device S P a)

theorem width_place (i : S.Inc) :
    a.width (n.key (n.g.place i)) (Grid.slot i) = n.w i.2 := by
  rw [n.width, n.g.inc_slot_place]

def volume : ℕ := ∑ e, n.w e

variable (pins : P × Binary q → Msg)

def ports (v : S.Cell) (z : Z) : Msg :=
  raster n.dock blank pins (z,v)

theorem ports_dock (i : P × Binary q) :
    n.ports pins (n.dock i).2 (n.dock i).1 = pins i :=
  raster_apply n.dock_inj blank pins i

def score (x : S.Inc → Msg) (v : S.Cell) : ℚ :=
  a.gate (n.key v) (fun j => x (n.g.inc j v)) (n.ports pins v)

def weight (x : Pack n.w) : ℚ :=
  ∏ v, n.score pins (fun i => x.get i.2) v

def eval : ℚ := ∑ x : Pack n.w, n.weight pins x

theorem dig_score (x) (v) : Dig (n.score pins x v) := a.dig ..

theorem dig_weight (x) : Dig (n.weight pins x) :=
  Dig.prod (fun _ => n.dig_score ..)

theorem eval_int : IntVal (n.eval pins) :=
  IntVal.sum (fun _ => (n.dig_weight ..).intVal)

theorem eval_pow : PowBd n.volume (n.eval pins) := by
  simpa only [zero_add, volume, eval] using
    PowBd.sum (Pack.card n.w).le (fun x => (n.dig_weight pins x).powBd)

end Device

/-! ## Digitizing local values -/

private theorem digit_aux (b : ℕ) (n : ℕ) (hn : n ≤ 2^b) :
    ∃ f : Fin (b+1) → ℚ, (∀ i, Dig (f i)) ∧
      (n:ℚ) = ∑ i, 2^i.1 * f i := by
  induction b generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · exact ⟨fun _ => 0, by simp⟩
    · exact ⟨fun _ => 1, by simp⟩
  | succ b ih =>
    obtain ⟨p,hp,hd⟩ := ih (n/2) (by rw [pow_succ] at hn; omega)
    refine ⟨Fin.cases ((n%2:ℕ):ℚ) p, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        have : n%2=0 ∨ n%2=1 := by omega
        rcases this with h|h <;> simp [h]
      | succ i => simpa using hp i
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cases_zero, Fin.cases_succ, Fin.val_succ,
      pow_succ', mul_assoc, ← Finset.mul_sum, ← hd]
    exact_mod_cast (Nat.mod_add_div n 2).symm

theorem exists_digit (b : ℕ) (x : ℚ) :
    ∃ f : Fin (b+1) → ℚ, (∀ i, Dig (f i)) ∧
      (IntVal x → PowBd b x → x = ∑ i, 2^i.1 * f i) := by
  by_cases h : IntVal x ∧ PowBd b x
  · obtain ⟨⟨z,rfl⟩,h⟩ := h
    have hz : |z| ≤ 2^b := by
      unfold PowBd at h
      rw [zpow_natCast] at h
      exact_mod_cast h
    obtain ⟨f,hf,hd⟩ := digit_aux b z.natAbs (by rw [← Int.natCast_natAbs] at hz; exact_mod_cast hz)
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hd
    rcases le_total 0 (z:ℚ) with h|h
    · rw [abs_of_nonneg h] at hd
      exact ⟨f,hf,fun _ _ => hd⟩
    · rw [abs_of_nonpos h] at hd
      exact ⟨fun i => -f i, fun i => (hf i).neg, fun _ _ => by simp [← hd]⟩
  · exact ⟨fun _ => 0, fun _ => .zero, fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩

def digit (b : ℕ) (x : ℚ) : Fin (b+1) → ℚ := (exists_digit b x).choose

theorem dig_digit (b : ℕ) (x : ℚ) (i) : Dig (digit b x i) :=
  (exists_digit b x).choose_spec.1 i

theorem digitize (b : ℕ) {x : ℚ} (hx : IntVal x) (h : PowBd b x) :
    x = ∑ i, 2^i.1 * digit b x i := (exists_digit b x).choose_spec.2 hx h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

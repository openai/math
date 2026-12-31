module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Twists

P9 Frame API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-- An ordered presentation of an unordered pair of distinct axes. -/
@[ext]
structure Pair where
  i : ℕ
  j : ℕ
  lt : i < j
deriving DecidableEq, Repr

namespace Pair

lemma ne (r : Pair) : r.i ≠ r.j := r.lt.ne

def ends (r : Pair) : Finset ℕ := {r.i, r.j}

@[simp] lemma mem_ends (r : Pair) (i : ℕ) : i ∈ r.ends ↔ i = r.i ∨ i = r.j := by simp [ends]

def within (U : Set ℕ) : Set Pair := {r | r.i ∈ U ∧ r.j ∈ U}

@[simp]
lemma mem_within {U : Set ℕ} {r : Pair} : r ∈ within U ↔ r.i ∈ U ∧ r.j ∈ U := Iff.rfl

lemma within_mono : Monotone within :=
  fun _ _ h _ hp => ⟨h hp.1, h hp.2⟩

@[simp] lemma within_univ : within Set.univ = Set.univ := Set.ext fun _ => by simp

end Pair

/-- A formal geometric parameter. `P` are poles, `S` seams.
Always countably many axes; relative to a fixed background. -/
abbrev Twist (P S : Type) [Zero P] [Zero S] := (ℕ →₀ P) × (Pair →₀ S)

/-- Turning a seam exchanges its endpoints. -/
class Turn (S : Type) [AddCommGroup S] [PartialOrder S] where
  turn : S →+ S
  turn_turn (x : S) : turn (turn x) = x
  turn_mono : Monotone turn

export Turn (turn turn_turn turn_mono)

attribute [simp] Turn.turn_turn

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

/-- Include rectangular (seam-free) twists. -/
def rect : (ℕ →₀ P) →+ Twist P S := .inl _ _

/-- Twist at an axis only. -/
def mark (i : ℕ) : P →+ Twist P S := rect.comp (Finsupp.singleAddHom i)

/-- Include packets of seam assignments (without unary twists). -/
def web : (Pair →₀ S) →+ Twist P S := .inr _ _

/-- Twist at a pair only, in the standard orientation. -/
def stitch (r : Pair) : S →+ Twist P S := web.comp (Finsupp.singleAddHom r)

@[simp] lemma rect_fst (a : ℕ →₀ P) : (rect (S := S) a).1 = a := rfl
@[simp] lemma rect_snd (a : ℕ →₀ P) : (rect (S := S) a).2 = 0 := rfl
@[simp] lemma web_fst (a : Pair →₀ S) : (web (P := P) a).1 = 0 := rfl
@[simp] lemma web_snd (a : Pair →₀ S) : (web (P := P) a).2 = a := rfl

@[simp]
lemma mark_fst (i : ℕ) (a : P) : (mark (S := S) i a).1 = Finsupp.single i a := rfl
@[simp] lemma mark_snd (i : ℕ) (a : P) : (mark (S := S) i a).2 = 0 := rfl
@[simp] lemma stitch_fst (r : Pair) (a : S) : (stitch (P := P) r a).1 = 0 := rfl
@[simp]
lemma stitch_snd (r : Pair) (a : S) : (stitch (P := P) r a).2 = Finsupp.single r a := rfl

lemma rect_single (i : ℕ) (a : P) :
    rect (S := S) (Finsupp.single i a) = mark i a := rfl
lemma web_single (r : Pair) (a : S) :
    web (P := P) (Finsupp.single r a) = stitch r a := rfl

lemma Twist.split (d : Twist P S) : rect d.1 + web d.2 = d := by
  exact Prod.ext (add_zero _) (zero_add _)

variable [PartialOrder S] {i j : ℕ}

section
variable [PartialOrder P]

@[simp]
lemma rect_le_rect {a b : ℕ →₀ P} :
    rect (S := S) a ≤ rect b ↔ a ≤ b := by simp [Prod.le_def]

@[simp]
lemma rect_nonneg {a : ℕ →₀ P} :
    0 ≤ rect (S := S) a ↔ 0 ≤ a := by simp [Prod.le_def]

@[simp]
lemma mark_le_mark {a b : P} :
    mark (S := S) i a ≤ mark i b ↔ a ≤ b := by simp [Prod.le_def]

@[simp]
lemma mark_nonneg {a : P} :
    0 ≤ mark (S := S) i a ↔ 0 ≤ a := by simp [Prod.le_def]

@[simp]
lemma web_le_web {a b : Pair →₀ S} :
    web (P := P) a ≤ web b ↔ a ≤ b := by simp [Prod.le_def]

@[simp]
lemma web_nonneg {a : Pair →₀ S} :
    0 ≤ web (P := P) a ↔ 0 ≤ a := by simp [Prod.le_def]

@[simp]
lemma stitch_le_stitch {r : Pair} {a b : S} :
    stitch (P := P) r a ≤ stitch r b ↔ a ≤ b := by simp [Prod.le_def]

@[simp]
lemma stitch_nonneg {r : Pair} {a : S} :
    0 ≤ stitch (P := P) r a ↔ 0 ≤ a := by simp [Prod.le_def]

end

variable [Turn S]

@[simp]
lemma turn_le_turn {x y : S} : turn x ≤ turn y ↔ x ≤ y :=
  ⟨fun h => by simpa using turn_mono h, fun h => turn_mono h⟩

@[simp]
lemma turn_nonneg {x : S} : 0 ≤ turn x ↔ 0 ≤ x := by
  simpa using turn_le_turn (x := 0) (y := x)

/-- Twist at a pair only, in a chosen orientation. -/
def seam (i j : ℕ) : S →+ Twist P S :=
  if h : i < j then stitch ⟨i, j, h⟩
  else if h : j < i then (stitch ⟨j, i, h⟩).comp turn
  else 0

lemma seam_of_lt (h : i < j) (x : S) : seam (P := P) i j x = stitch ⟨i, j, h⟩ x := by
  simp [seam, h]

lemma seam_of_gt (h : j < i) (x : S) : seam (P := P) i j x = stitch ⟨j, i, h⟩ (turn x) := by
  simp [seam, h, h.not_gt]

lemma seam_pair (r : Pair) (x : S) : seam (P := P) r.i r.j x = stitch r x :=
  seam_of_lt r.lt x

@[simp]
lemma seam_self (i : ℕ) (x : S) : seam (P := P) i i x = 0 := by simp [seam]

@[simp]
lemma seam_turn (i j : ℕ) (x : S) : seam (P := P) i j (turn x) = seam j i x := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [seam_of_lt h, seam_of_gt h]
  · simp
  · rw [seam_of_gt h, seam_of_lt h, turn_turn]

@[simp]
lemma seam_fst (i j : ℕ) (x : S) : (seam (P := P) i j x).1 = 0 := by
  unfold seam
  split_ifs <;> rfl

section
variable [PartialOrder P]

lemma seam_le_seam (h : i ≠ j) {x y : S} : seam (P := P) i j x ≤ seam i j y ↔ x ≤ y := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [seam_of_lt h]
  · simp [seam_of_gt h]

lemma seam_mono (i j : ℕ) : Monotone (seam (P := P) (S := S) i j) := by
  intro x y h
  by_cases e : i = j
  · simp [e]
  · exact (seam_le_seam e).2 h

lemma seam_nonneg_iff (h : i ≠ j) {x : S} : 0 ≤ seam (P := P) i j x ↔ 0 ≤ x := by
  simpa using seam_le_seam (P := P) (x := 0) (y := x) h

lemma seam_nonneg {x : S} (h : 0 ≤ x) : 0 ≤ seam (P := P) i j x := by
  simpa using seam_mono (P := P) i j h

end

namespace Twist

/-- Reading off an oriented seam. -/
def readHom (i j : ℕ) : Twist P S →+ S :=
  let f (r : Pair) : Twist P S →+ S :=
    (Finsupp.applyAddHom r).comp (AddMonoidHom.snd _ _)
  if h : i < j then f ⟨i, j, h⟩
  else if h : j < i then turn.comp (f ⟨j, i, h⟩)
  else 0

def read (d : Twist P S) (i j : ℕ) : S := readHom i j d

lemma read_of_lt (d : Twist P S) (h : i < j) : d.read i j = d.2 ⟨i, j, h⟩ := by
  simp [read, readHom, h]

lemma read_pair (d : Twist P S) (r : Pair) : d.read r.i r.j = d.2 r := read_of_lt d r.lt

lemma read_of_gt (d : Twist P S) (h : j < i) : d.read i j = turn (d.2 ⟨j, i, h⟩) := by
  simp [read, readHom, h, h.not_gt]

@[simp] lemma read_self (d : Twist P S) (i : ℕ) : d.read i i = 0 := by simp [read, readHom]

@[simp]
lemma turn_read (d : Twist P S) (i j : ℕ) : turn (d.read i j) = d.read j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [read_of_lt _ h, read_of_gt _ h]
  · simp
  · rw [read_of_gt _ h, read_of_lt _ h, turn_turn]

@[simp]
lemma read_add (d e : Twist P S) (i j : ℕ) :
    read (d + e) i j = d.read i j + e.read i j :=
  map_add (readHom i j) d e

@[simp]
lemma read_neg (d : Twist P S) (i j : ℕ) : read (-d) i j = -d.read i j :=
  map_neg (readHom i j) d

@[simp]
lemma read_sub (d e : Twist P S) (i j : ℕ) : read (d - e) i j = d.read i j - e.read i j :=
  map_sub (readHom i j) d e

@[simp]
lemma read_zero (i j : ℕ) : read (0 : Twist P S) i j = 0 := map_zero _

@[simp]
lemma read_rect (a : ℕ →₀ P) (i j : ℕ) : (rect (S := S) a).read i j = 0 := by
  simp only [read, readHom]
  split_ifs <;> simp

@[simp]
lemma read_mark (i : ℕ) (a : P) (j k : ℕ) : (mark (S := S) i a).read j k = 0 :=
  read_rect ..

lemma read_seam_self (h : i ≠ j) (x : S) :
    (seam (P := P) i j x).read i j = x := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [seam_of_lt h, read_of_lt _ h]
  · simp [seam_of_gt h, read_of_gt _ h]

end Twist

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

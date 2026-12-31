module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain

/-!
# Short-jet reading matrices for the section lemma

Take the center (*echo*) and a finite list of exterior points furnishing
poles. These columns, together with a filling set of polynomials, are
read into the short jet (in fixed polynomial coordinates about the
center).

We allow replacement by another block of sections, e.g. Laurent-series
sections with poles at specific projected hole centers. To count as
replacement we ask that

* those sections can be used, by a bounded coefficient matrix, to
  realize the reading matrices to a required precision,
* this realizes the fillers exactly.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open Literal Panel

variable {p : ℕ} [Fact p.Prime] {P : Panel p} {m : ℕ}

@[expose] section

abbrev order (δ : PosReal) (k : ℕ) : ℕ := ⌊(δ : ℝ) * k⌋₊

/-- Jet block. -/
abbrev jet (δ : PosReal) := Block.length δ

/-- Source block: a filling set, echo columns, and columns at `m`
exterior poles. -/
abbrev block (δ : PosReal) (m : ℕ) := (jet δ).copies (m+2)

variable (δ : PosReal) (b : Pin p) (o : Pt P)

def center (w : Pt P) : Ink (jet δ) (jet δ) (Cp p) :=
  fun k => Matrix.of fun (i j : Fin (order δ k)) =>
    b.jet w o.z (order δ k) (b.center o (order δ k) j.rev) i

def outer (v w : Pt P) : Ink (jet δ) (jet δ) (Cp p) :=
  fun k => Matrix.of fun (i j : Fin (order δ k)) =>
    b.jet w o.z (order δ k) (b.outer o v (order δ k) j.rev) i

def entries (v : Fin m → Pt P) (w : Pt P) :
    Fin (m + 2) → Ink (jet δ) (jet δ) (Cp p) :=
  Fin.cases (.id _) (Fin.cases (center δ b o w) (fun i => outer δ b o (v i) w))

/-- The reading matrix at w of:

* the filling sections, i.e. the polynomial basis up to jet order
  (entry = identity),
* center sections (entry = short jet),
* outer sections (entry = short jet).
-/
def readings (v : Fin m → Pt P) (w : Pt P) :
    Ink (block δ m) (jet δ) (Cp p) :=
  fun k => Matrix.of fun i j => entries δ b o v w j.1 k i j.2

variable {δ} {Y : Block}

def Fills (M : Ink (block δ m) (jet δ) (Cp p)) : Prop :=
  ∀ k i j, M k i (0,j) = (1 : Matrix ((jet δ).idx k) _ (Cp p)) i j

theorem readings_fills (v : Fin m → Pt P) (w : Pt P) :
    Fills (readings δ b o v w) := by
  intro k i j
  change entries δ b o v w 0 k i j = _
  rw [entries, Fin.cases_zero]
  rfl

/-- Polynomial fillers indeed give the identity matrix, in these jet coordinates. -/
theorem filler (b : Pin p) (w : Pt P) (c : Cp p) (n i : ℕ) {j : ℕ} (hj : j < n) :
    b.jet w c n (fun y => (y.z - c)^j) i = if i = j then 1 else 0 := by
  simp only [Pin.jet, Pin.coef_power]
  rw [← shiftCoeff_add _ _ hj, sub_add_sub_cancel, sub_self, shiftCoeff_zero]

/-- Replacement on a set of good points by another family of sections (or
more generally matrices) with readings R. Requested precision c very negative.
-/
structure Replaces (v : Fin m → Pt P) (points : Set (Pt P))
    (c : ℝ) (R : Pt P → Ink Y (jet δ) (Cp p)) : Prop where
  pos : 0 < Y.rank
  blue : ∀ w ∈ points, (R w).Blue
  bound : ∃ C, ∀ w ∈ points, (R w).Bound C
  can : ∃ M : Ink (block δ m) Y (Cp p), M.Blue ∧ (∃ C, M.Bound C) ∧
    ∀ w ∈ points, (M.seq (R w) - readings δ b o v w).Bound c ∧ Fills (M.seq (R w))

end

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

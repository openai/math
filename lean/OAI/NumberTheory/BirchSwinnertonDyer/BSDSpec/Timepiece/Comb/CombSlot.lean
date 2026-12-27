module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid

/-!
# Comb seams

Slots represented by projections. Equation notation uses ring order:
`x*y` first applies y, then x.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

variable {A : Type*} [Ring A] [Calculus A] {G : Grid A} {P : G.Pair}

/-- A seam of width r. `write i a` rewrites into a representative supported
on the band `[a,a+r)` on leaf i. Thus filtered projections with common kernel.
Allow also nonpositive widths, meaning the slot and projections are zero. -/
structure Slot (P : G.Pair) (r : ℝ) where
  write : Bool → ℝ → LM Bool A
  supported (i a) : P.Supported (write i a)
  range (i a) : P.strip i a (a + r) * write i a = write i a
  fix (i a) : write i a * P.strip i a (a + r) = P.strip i a (a + r)
  common (i a j b) : write i a * write j b = write i a
  filtered (i a) : Loss P (write i a) 0

variable {r s t : ℝ}

/-- A default projection to the slot. -/
def Slot.rep (U : Slot P r) : LM Bool A := U.write false 0

/-- Restriction: the representation on U factors through V
(the kernel for V is contained in that for U).
Makes sense even on different charts using the same cells as arrays. -/
def Slot.Restricts {P' : G.Pair} (U : Slot P r) (V : Slot P' s) : Prop :=
  U.rep * V.rep = U.rep

def yx : Bool ↪ Bool := ⟨Bool.not, by decide +revert⟩

/-- Reversal condition (ask it in both directions). -/
def Slot.Flip {P' : G.Pair} (U : Slot P r) (V : Slot P' s) : Prop :=
  U.rep * onAxes yx V.rep = U.rep

abbrev Tri := Fin 3

def xy : Bool ↪ Tri := ⟨fun b => if b then 1 else 0, by decide +revert⟩
def yz : Bool ↪ Tri := ⟨fun b => if b then 2 else 1, by decide +revert⟩
def xz : Bool ↪ Tri := ⟨fun b => if b then 2 else 0, by decide +revert⟩

variable {Q R : G.Pair}

/-- Leaf rule on two edges x→y→z: outer-leaf projections commute. -/
def Leaf (U : Slot P r) (V : Slot Q s) : Prop :=
  ∀ a b, Commute (onAxes xy (U.write false a)) (onAxes yz (V.write true b))

/-- On paths of two edges, representative with both outer leaves low (at default).
Intended when the leaf rule holds. -/
def path (U : Slot P r) (V : Slot Q s) : LM Tri A :=
  onAxes xy (U.write false 0) * onAxes yz (V.write true 0)

/-- Triangle rule: the two-edge path representation factors through
restriction to the direct edge. -/
def Triangle (U : Slot P r) (V : Slot Q s) (T : Slot R t) : Prop :=
  path U V * onAxes xz T.rep = path U V

/-- Seam system on all pairs. -/
structure Weft (G : Grid A) where
  slot : ∀ (P : G.Pair) r, Slot P r
  shrink (P : G.Pair) {r s : ℝ} : r ≤ s → (slot P r).Restricts (slot P s)
  reverse (P : G.Pair) (r : ℝ) : (slot P r).Flip (slot (P.along yx) r)
  leaf (F : G.Frame Tri) (r s : ℝ) : Leaf (slot (F.along xy) r) (slot (F.along yz) s)
  triangle (F : G.Frame Tri) (r s : ℝ) :
    Triangle (slot (F.along xy) r) (slot (F.along yz) s) (slot (F.along xz) (r + s))

/-- Transitivity test on one ordered triple at width h. -/
def Weft.Turns (W : Weft G) (F : G.Frame Tri) (h : ℝ) : Prop :=
  Triangle (W.slot (F.along xy) h) (W.slot (F.along yz) h) (W.slot (F.along xz) h)

def Weft.Transitive (W : Weft G) (h : ℝ) : Prop :=
  ∀ F, W.Turns F h

/-- A splitting by a finite family of branches.
`put j` inserts through branch j (including restriction at input),
landing in default representative. -/
structure Split (U : Slot P r) {J : Type} [Fintype J] {s : J → ℝ}
    (V : ∀ j, Slot P (s j)) where
  put : J → LM Bool A
  supported (j) : P.Supported (put j)
  projects (j) : (V j).Restricts U
  output (j) : U.rep * put j = put j
  input (j) : put j * (V j).rep = put j
  read (i j) : (V i).rep * put j = if i = j then (V i).rep else 0
  surjective : ∑ j, put j = U.rep

def Split.Cost {U : Slot P r} {J : Type} [Fintype J] {s : J → ℝ}
    {V : ∀ j, Slot P (s j)} (D : Split U V) (b : ℝ) : Prop :=
  ∀ j, Loss P (D.put j) b

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

module

public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Vision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Tuning
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender

/-!
# Section lemma: geometric setup and outputs

A Canvas packages the domain, center, terminals and allowed exterior,
with their margins (explicit). `Successful` specifies the conclusion of
the section lemma. `Copy` is a witness for the section lattice. Prices
and gaps in probability rank units throughout, with actual jet rank δ.
One can also passively pad with a row of rank 1/δ.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open CategoryTheory.Langlands

open Literal Panel BL BF Filter BLine
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p}

@[expose] section

/-- Geometric setup.

* V : lift; x : center; b : box (for the boundary comparison)
* D : requested region (classical points)
* E : allowed exterior (classical points)
* T : terminal spots

The ambient U (open, a neighborhood for the comparison)
and b are tree regions. In particular b's arguments for averages include
non-classical points; our statements on D are at good points.
Think of D as exactly the classical points of b (or an analogous
domain deleting infinitely many more branches at some vertices).
-/
structure Canvas (U : Region p) (V : Scan S) where
  x : Ground p
  b : Box (Ground p)
  D : Set (Ground p)
  E : Set (Ground p)
  T : Set (Ground p)
  r : ℝ
  pin : Pin p
  sub : U ⊆ V.dom
  domain : D ⊆ pt ⁻¹' U
  center : x ∈ D ∩ V.spots
  inside : pt x ∈ b.set
  compare : b.set ⊆ U
  inward : ∀ y ∈ b.bd, Reaches D y
  terminals : T ⊆ D ∩ V.spots
  exterior : E ⊆ pt ⁻¹' U
  outward : ∀ y ∈ b.bd, Reaches E y
  op : IsOpen E
  small : ‖pin.a‖ < r
  unit : r ≤ 1
  sep {v w} : v ∈ E → w ∈ D → r ≤ dist (V.focus v) (V.focus w)

variable {U : Region p} {V : Scan S}

namespace Canvas
variable (c : Canvas U V)

abbrev points : Set (Pt V.P) := V.focus '' (c.D ∩ V.spots)
abbrev poles : Set (Pt V.P) := V.focus '' (c.E ∩ V.spots)

/-- Margins for omitting a terminal.

Think c.T union of terminal disks with larger disks on which
the same color (crop lattice) holds, all away from x and exterior.
In the larger disks near a terminal where that terminal's pickup
can have a pole, use the second alternative. -/
def Margin {α : Type} (color : Ground p → α) : Prop :=
  ∀ w ∈ c.T, ∀ y ∈ U,
    (∀ᶠ z in y.cn, c.r ≤ dist (V.focus z) (V.focus w)) ∨
    (∀ᶠ z in y.cn, z ∉ insert c.x c.E ∧ color z = color w)

end Canvas

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
variable {A B J : Row (FB C)}

/-- Witness the actual full-lattice image. The arrow splits (has a
right inverse); even a filling floor lifts into the section lattice.
Then it suffices to check push with that floor. -/
def Shows (f : Wire A B) (L : BL A.obj) (H : BL B.obj) : Prop :=
  ∃ (G : BL B.obj) (i : Wire B A), i ≫ₐ f = aid _ ∧ Sends i G L ∧ push f L G = H

variable [LMS.CompletionTheory.{0}]

/-- A copy of the section lattice and its evaluation lattices.
Here u is the (original) crop lattice, o the fixed ceiling,
m the bill (in probability units). c is the geometric canvas.
The jet row tensors on the left. -/
structure Copy (c : Canvas U V) (u : Ground p → FB.system C A)
    (o : FB.system C A) (m : Ground p → ℝ)
    (ε : ℝ) (read : Ground p → Wire B (J * A)) where
  L : BL B.obj
  sheet : Ground p → BL (J * A).obj
  image : ∀ z ∈ c.D ∩ V.spots, Shows (read z) L (sheet z)
  bound : ∀ z ∈ c.D ∩ V.spots,
    (J * A).point (sheet z) ≤ shift ((FB.system C).mul 0 o) ε
  terminal : ∀ z ∈ c.T,
    (J * A).point (sheet z) ≤ shift ((FB.system C).mul 0 (u z)) ε
  gap_le : gap ((FB.system C).mul 0 (u c.x)) ((J * A).point (sheet c.x)) ≤
    c.b.avg (BLine.extend m) (pt c.x) - m c.x + ε

variable [Subsingleton (Eval C)] {d : Shelf p (BF C)}

abbrev slot (h : d.Ready) {X : Block} (pos : 0 < X.rank) : Row (FB C) :=
  (Shelf.active h 1 pos).row

abbrev seats (h : d.Ready) (δ : PosReal) : Row (FB C) :=
  slot h (X := jet δ) δ.prop

abbrev stroke (h : d.Ready) {X Y : Block} (pos : 0 < X.rank) (pos' : 0 < Y.rank)
    (M : Ink X Y (Cp p)) : Wire (slot h pos) (slot h pos') :=
  d.arrow 1 M.pull

/-- Section result predicate. For all small δ:
* we can choose some list v of poles (in `c.poles`).
* Then obtain a copy (witnessed by a coefficient lattice)
  for those readings, **or** any replacement readings at
  requested precision.
* May also postcompose by a fixed jet change of small cost.
-/
def Successful (h : d.Ready) (c : Canvas U V) (u : Ground p → FB.system C A)
    (o : FB.system C A) (m : Ground p → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ δ : PosReal, (δ : ℝ) ≤ k →
    ∃ (n : ℕ) (v : Fin n → V.P.Pt) (cost : ℝ),
      (∀ i, v i ∈ c.poles) ∧ Function.Injective v ∧
      Replaces c.pin (V.focus c.x) v c.points cost (readings δ c.pin (V.focus c.x) v) ∧
      ∀ (Y : Block) (R : Pt V.P → Ink Y (jet δ) (Cp p))
        (hr : Replaces c.pin (V.focus c.x) v c.points cost R)
        (M : Ink (jet δ) (jet δ) (Cp p)), Tune M k →
        Nonempty (Copy (J := seats h δ) c u o m ε (fun z =>
          BF.pad (stroke h hr.pos (Y := jet δ) δ.prop ((R (V.focus z)).seq M)) A))

end

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

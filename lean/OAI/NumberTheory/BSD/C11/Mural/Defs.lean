module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
public import OAI.NumberTheory.BSD.Cat.Grid.NetDefs
public import OAI.NumberTheory.BSD.Cat.Compose
public import OAI.NumberTheory.BSD.C05.Flags.Basic
public import Mathlib.Order.Extension.Linear

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ]

namespace Net

section
variable {L : Type*} [Lattice L] [BoundedOrder L] (N : Net ι L)

instance (i : ι) : Fact (N.lo i ≤ N.hi i) := ⟨N.lo_le_hi i⟩

abbrev Cell (i : ι) : Type _ := Set.Icc (N.lo i) (N.hi i)

end

/-- The downset preceding cell i in our linearization. -/
def prior (i : ι) : LowerSet ι :=
  ⟨{j | toLinearExtension j < toLinearExtension i},
   fun _ _ h h' => (toLinearExtension.monotone h).trans_lt h'⟩

theorem Iio_le_prior (i : ι) : LowerSet.Iio i ≤ prior i :=
  fun _ h => lt_of_le_of_ne (toLinearExtension.monotone (LowerSet.mem_Iio_iff.mp h).le)
    (LowerSet.mem_Iio_iff.mp h).ne

section
variable {L : Type*} [RankLat L] (N : Net ι L)

abbrev Gr := LatPi N.Cell

/-- Grading in a linear extension, carried back to the canonical cells. -/
def linear (x : L) : N.Gr :=
  WProd.mk fun i =>
    ⟨(N (prior i) ⊔ x) ⊓ N.hi i,
     le_inf ((N.mono (Iio_le_prior i)).trans le_sup_left) (N.lo_le_hi i),
     inf_le_right⟩

theorem linear_mono : Monotone N.linear :=
  fun _ _ h _ => inf_le_inf (sup_le_sup le_rfl h) le_rfl

end

variable {C : Stage} {X : C.Obj} (N : Net ι X.Cut)

abbrev cell (i : ι) := (N.lo i).interval (N.hi i)

abbrev obj [Finite ι] := C.pi N.cell

end Net

variable {C : Stage}

/-- Framing of the output (Y) of a net grading on X. -/
structure Mural (ι : Type) [PartialOrder ι] [Finite ι] (X Y : C.Obj) where
  net : Net ι X.Cut
  iso : net.obj ≅ₒ Y

variable [Finite ι] [Finite κ] {X Y X' Y' : C.Obj}

def Net.mural (N : Net ι X.Cut) : Mural ι X N.obj :=
  ⟨N, .refl _⟩

namespace Mural

variable (m : Mural ι X Y)

open Classical in
def slot (i : ι) : m.net.cell i ⟶ₒ Y :=
  m.iso.hom ∘ₒ single _ i

def read (i : ι) : Y ⟶ₒ m.net.cell i :=
  eval _ i ∘ₒ m.iso.symm.hom

def pin (i : ι) : Y ⟶ₒ Y := m.slot i ∘ₒ m.read i

def piece (i : ι) : Y.Cut := (m.slot i).range

/-- Cell quotient map. -/
def paint (i : ι) : (m.net.hi i).sub ⟶ₒ Y :=
  m.slot i ∘ₒ (m.net.lo i).cls (m.net.hi i)

/-- Graph as binary relation. -/
def Ink (i : ι) (x : X) (y : Y) : Prop :=
  ∃ t, (m.net.hi i).incl t = x ∧ m.paint i t = y

/-- Image of one cut at one cell (using only the canonical cell). -/
def apply (i : ι) (x : X.Cut) : Y.Cut :=
  (m.paint i).map ((m.net.hi i).incl.comap x)

/-- Inverse image of one cut at one cell (in [lo, hi]). -/
def back (i : ι) (y : Y.Cut) : X.Cut :=
  (m.net.hi i).incl.map ((m.paint i).comap y)

/-- Two arrows are compatible if they take cell-piece quotient graphs to the corresponding
graphs. -/
def Tracks (m' : Mural κ X' Y') (e : ι → κ) (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') : Prop :=
  ∀ ⦃i x y⦄, m.Ink i x y → m'.Ink (e i) (f x) (g y)

/-- Change-of-coordinate datum. -/
structure Matches (m' : Mural κ X' Y') (e : ι ≃o κ) (f : X ≅ₒ X') (g : Y ≅ₒ Y') : Prop where
  tracks : m.Tracks m' e f.hom g.hom
  rev : m'.Tracks m e.symm f.symm.hom g.symm.hom

/-- Respecting the piece decomposition. -/
def Split (y : Y.Cut) : Prop := ∀ i, (m.pin i).map y ≤ y

variable [C.Full]

def pack (x : m.net.Gr) : Y.Cut :=
  ⨆ i, m.apply i (x i)

/-- Output cut in Y from linearized grading. -/
def linear (x : X.Cut) : Y.Cut := m.pack (m.net.linear x)

end Mural
end OAI.NumberTheory.BSD

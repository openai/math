module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Crate
public import OAI.NumberTheory.Langlands.Price.MapBounded

/-!
# Last camera load setup

Input on generation. At one era dock (direct), an assignment of the
dock category to the source slot, carrying high era objects into the mesh
for portable dry families. Requires compatibility of prices (era
special-gap price to slot i price): only boundedness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory UpperHalfPlane Filter DG
open LatticeModifications PIT Supply Shuttle Replay ArithmeticGeometry.Langlands.Slot Galley

variable {K : Ac.{0}} [Tensor K] {S : Store} {Yr : Type} {U : UFrame Yr} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme Yr}
  {p : Port x T} {m : T.Records} {A : Face} {L : Layout S}
  {X Y : RatSlot}


def center (G : Sweep.Grid) (A : Face) : Col → ℚ :=
  A.extend (fun _ => 3*(G.h:ℚ)/2)

abbrev gapPrice (G : Sweep.Grid) (b : Dock (p.bow m) A L) :=
  b.price (fun _ => ((G.gap 1 : ℍ) : ℂ))

/-- Dry surrogates from the year. -/
def Elevated (G : Sweep.Grid) (ι : (p.dock m A L .direct).D.Obj ⥤ X.Act) (W : X.Act) : Prop :=
  ∃ V, (gapPrice G (p.dock m A L .direct)).High (-(1/16)) V ∧ Nonempty (ι.obj V ≅ W)

def Bins (B : Crate A) (ι : (p.dock m A L .direct).D.Obj ⥤ X.Act) (V : X.Act) : Prop :=
  ∃ y : (p.bow m).Y A L, B.Core y.width ∧
    ∃ W, V = ι.obj ((p.dock m A L .direct).cell y W)

structure Loaded (G : Sweep.Grid) (B : Crate A) (ι : (p.dock m A L .direct).D.Obj ⥤ X.Act)
    (rx : Carry X) : Prop where
  center : B.Core (center G A)
  age : ∃ btn s deck, (p.years L).Age U btn s deck A m ∧ (∑ a : A, s a.val.1) ≤ G.d
  exact : TriCat.Exact (C := (p.dock m A L .direct).D.triCat) ι
  bounded : (gapPrice G (p.dock m A L .direct)).MapBounded (X.P I) ι
  mesh : ∀ v, rx v → (∀ W ∈ v, Dry G X W) → Meshed (X.P I) v (Elevated G ι)

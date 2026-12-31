module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Ports
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Combe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Frame

/-! # Fitting into a port frame -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Double Confluence Filter Bench
open scoped Ac

variable {x : Plan s} {d : Duration} {z : Chart x} {a : x.Flag}

section
omit [Serre.Available]
abbrev Bay (x : Plan s) (X Y : s.D.N) :=
  x.Y → s.D.W.Mat X Y

abbrev Bay.Safe {X Y} (f : Bay x X Y) :=
  ∀ᶠ i in x.y.f, Held s x.seed (f i)

abbrev Basin (x : Plan s) (r : s.D.S.Region) :=
  r ≤ berth s x.seed

theorem safe {r} (le : Basin x r) {X Y} (f : Bay x X Y)
    (h : ∀ i, s.D.R.stored.Supports r (f i)) :
    f.Safe :=
  Eventually.of_forall fun i => (h i).mono le

theorem const_safe {r} (le : Basin x r) {X Y} (f : s.D.W.Mat X Y)
    (h : s.D.R.stored.Supports r f) :
    Bay.Safe (x := x) (fun _ => f : Bay x X Y) :=
  safe le _ fun _ => h

abbrev Skitter (x : Plan s) (V : s.D.N) :=
  x.Y → Shuttle s.D V

namespace Skitter

variable {V : s.D.N} (w : Skitter x V)

abbrev Fresh (r) (tiny : x.Y → s.D.S.Region) :=
  ∀ i, (w i).Held (r \ tiny i)

abbrev drift (X) : Bay x (X ⊗ₒ V) X :=
  fun i => ((w i).atX X).hom

theorem drift_safe {r tiny} (le : Basin x r) (h : w.Fresh r tiny) (X) :
    (w.drift X).Safe :=
  safe le _ fun i => ((h i).atX X).mono sdiff_le

end Skitter

end

namespace Chart.Live
variable (l : z.Live a) (d)

abbrev island (X) := (l.port d).obj (x.bollard d X)
abbrev cross {X Y} (f : Bay x X Y) (h : f.Safe) :
    l.island d X ⟶ l.island d Y :=
  (l.port d).map _ _ f h

end Chart.Live

/-- Fit the crew (on a basin) into a frame. -/
structure Sounding (l : z.Live a) (d) {r} (le : Basin x r) where
  frame : Frame s.D d.val (z.port d).C.triCat
  seat (X) : frame.obj X ≅ l.island d X
  step {X Y} (f : s.D.W.Mat X Y) (h : s.D.R.stored.Supports r f) :
    frame.act f ≫ (seat Y).hom =
      (seat X).hom ≫ l.cross d (fun _ => f) (const_safe le _ h)
  current (X V) {Z} (t : l.island d X ⟶ Z) :
    ∃ tiny : x.Y → s.D.S.Region, (∀ i, s.D.S.Tiny (tiny i)) ∧
      ∀ (w : Skitter x V) (h : w.Fresh r tiny), ∃ u : (frame.T V).obj Z ≅ Z,
        frame.boost V ((seat X).hom ≫ t) ≫ u.hom =
          (seat (X ⊗ₒ V)).hom ≫ l.cross d (w.drift X) (w.drift_safe le h X) ≫ t

def Dock (l : z.Live a) (f : z.Fees) (k : ℝ) : Prop :=
  z.Clearance l ∧
  ∀ d {r} (le : Basin x r), s.D.S.Bank (berth s x.seed \ r) →
    ∃ u : Sounding l d le, u.frame.Sound (z.port d).price (f.port d) k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

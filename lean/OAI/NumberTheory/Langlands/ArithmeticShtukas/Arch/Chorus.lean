module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Peg

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

/-! Sample PEG speech. The warm vertex grows at every row, so
the row formulas hold strictly on every component. -/

open _root_.CategoryTheory
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {L : Type} {D : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

def clipEdge (π : (D.bind Z).Reindex U) (F : Face) (m : S.Records) (a : Note x) :
    ((x.clips π F m).grove.seeds F.plainHead.eff).edge (clip x π F m) (clip x π F m) :=
  @Graph.BoxEdge.horizontal (x.clips π F m).grove.graph (relief F.plainHead.eff) (clip x π F m).1 (clip x π F m).1
    (stroke x U F m a.voice (a.close U)) 0

namespace SamplePeg
variable {π : (D.bind Z).Reindex U} {c F m} (p : SamplePeg x π c F m)

def sing (a : Note x) : p.seat ⟶ p.seat :=
  p.pre.map (clipEdge π F m a)

theorem sing_scan (a : Note x) :
    ((bareDepot K c).scan x π F m).h.map (chant x U c F m a) ≫ p.iso.hom =
      p.iso.hom ≫ (x.repeatBook π F m c).bup.q.h.map (p.sing a) :=
  p.out.inv.naturality (clipEdge π F m a)

omit [Serre.Available] in
private theorem join {C : Type} [Category.{0} C] {X Y Z : C}
    {x : X ⟶ X} {y : Y ⟶ Y} {z : Z ⟶ Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : x ≫ f = f ≫ y) (k : y ≫ g = g ≫ z) :
    x ≫ (f ≫ g) = (f ≫ g) ≫ z := by
  rw [← Category.assoc,h,Category.assoc,k,Category.assoc]

theorem sing_row (a : Note x) (i) :
    ((x.repeatBook π F m c).bup.eval i).h.map (p.sing a) ≫ (p.rowIso i).hom =
      (p.rowIso i).hom ≫ chant _ (Z i) c F (m.pull (π.piece i)) (a.pull (π.piece i)) := by
  let f := (x.clips π F m).lift F.plainHead.eff i
  let e := clipEdge π F m a
  have hw : f.ok (clip x π F m) :=
    warm ((x.pull (π.piece i)).lot (Z i) F (m.pull (π.piece i)))
  have he : f.has e :=
    legal_stroke _ (Z i) F (m.pull (π.piece i)) _ ((a.pull (π.piece i)).close _)
  exact join ((p.rows i).hom.naturality e) (f.nat (x.clipRows π F m c i) e he hw hw)

end SamplePeg
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

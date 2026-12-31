module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Tandem
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera.Binder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist.Permit

/-!
# The same aisle

In EP, with common syntax for tickets as in `Tandem`,
we see that the doors agree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
open scoped Ac
open Filter LatticeModifications Icarus Atlas Depot Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V}
open Display
variable {e : Bool} {c : Cabin} {j : J}
variable {P Q : Pattern B.N.op}

namespace Duet
variable (q : Duet x e c j)

abbrev idD := photoD q.d q.slip.pass
abbrev idA := photoA q.a q.slip

abbrev canvas := q.slip.pass.assay.canvas j

abbrev foyer (P : Pattern B.N.op) :=
  q.canvas.see (pocket x.g.costumer q.T P)

abbrev club (b : Pattern (x.actor c j).B.N) : q.canvas.H.C :=
  q.fleet.Hall (x.weight j) b

abbrev dDoor (p : Ticket q.dawn P) : Mor (q.foyer P) (q.club p.pkt) :=
  ((q.camD.aisle p q.idD).hom :)

abbrev aDoor (r : q.Team P) : Mor (q.foyer P) (q.club r.left.pkt) :=
  ((q.camA.aisle r.right q.idA).hom :)

theorem sameDoor (r : q.Team P) :
    q.dDoor r.left = q.aDoor r :=
  (congrArg (fun f => aid _ ≫ₐ f) (q.sameGate r) :)

variable (p : q.Team P) (r : q.Team Q)

abbrev aLine := p.right.line r.right (x.pages e j)
abbrev aBelt := p.right.belt r.right q.T

abbrev AcceptA (f : q.aLine p r) (u : Mor (q.club p.left.pkt) (q.club r.left.pkt)) :=
  (q.fleet.table (x.weight j) p.left.pkt).ReadsA (q.fleet.table (x.weight j) r.left.pkt)
    (fun _ => (q.noon.eye (x.weight j)).map f.eval) u

abbrev aSnap (g : q.aBelt p r) : Mor (q.foyer P) (q.foyer Q) :=
  q.camA.snap q.idA p.right r.right g

abbrev aFlow (g : q.aBelt p r) : Mor (q.club p.left.pkt) (q.club r.left.pkt) :=
  q.idA.film.sp (q.camA.plank p.right r.right g)

abbrev DocksA (f : q.aLine p r) (g : q.aBelt p r) :=
  Masks q.a q.camA.ink p.right r.right f g

theorem sailA {f : q.aLine p r} {g}
    (h : q.DocksA p r f g) :
    q.AcceptA p r f (q.aFlow p r g) ∧
    q.aSnap p r g ≫ₐ q.dDoor r.left = q.dDoor p.left ≫ₐ q.aFlow p r g := by
  refine ⟨(q.reads p r h :),?_⟩
  rw [q.sameDoor, q.sameDoor]
  have ok := (q.camA.plank_fit (x.weight j) p.right r.right _ _ h).1
  exact (q.camA.swing _ _ q.idA ok :)

theorem sendA {f : q.aLine p p} {n : q.aLine p r} {g w y}
    (h : q.DocksA p p f g)
    (h' : q.DocksA p r n w)
    (knot : icon q.canvas (q.aSnap p p g) (q.aSnap p r w) = y) :
    Mist.Passage (c := q.canvas) (q.dDoor p.left) (q.dDoor r.left)
      (q.AcceptA p p f) (q.AcceptA p r n) y := by
  obtain ⟨a,b⟩ := q.sailA _ _ h
  obtain ⟨c,d⟩ := q.sailA _ _ h'
  exact ⟨_,_,_,_,a,c,b,d,knot⟩

end Duet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine

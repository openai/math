module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.Manifest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon.Safe.Chiffon

/-!
# A courier after a film
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]
namespace Courier
open Passage Passage.Ribbon PIT Supply
variable (q : Courier)

structure Tinsel (w : Height) (C : Heart) where
  d : Film (q.eye' w) (q.medium' w) C
  sp {X Y} : q.D.B.Arr X Y → Mor (d.v (q.img X)) (d.v (q.img Y))
  wash (X) : Sb ((q.eye w).eval X) → Sb (d.v (q.img X))
  sp_eq {X Y} {f : q.D.B.Arr X Y} :
    (q.medium w).ok f → sp f = d.sp (q.send f)
  wash_eq (X p) :
    wash X p = d.wash _ (q.redirect w X p)
  u : (q.ink w).Adder
  v : (q.ink' w).Adder

namespace Tinsel

variable {q} {w : Height} {C : Heart} (t : q.Tinsel w C)

abbrev link (p) := (q.safe_wears p t.u t.v).glint t.d

lemma shine (p : q.PP) (c) :
    (t.link p).hom.push (t.wash _ ((q.frame t.u p).q.pull c)) =
      t.d.wash _ ((q.frame' t.v (q.pkt p)).q.pull ((q.spool p).dye w c)) := by
  rw [t.wash_eq, link, Safe.glint_dye, q.sail]
  rfl


lemma joins (p r : q.PP) (f : q.M p r) (f' : q.M' (q.pkt p) (q.pkt r))
    (g : q.D.B.Arr (q.frame t.u p).wire (q.frame t.u r).wire)
    (m : q.enamel.Matched f (fun _ => f'))
    (a : (q.ink w).ok g)
    (b : (q.frame t.u p).Fits (q.frame t.u r) g ((q.eye w).map f.eval)) :
    ∃ g', (q.ink' w).ok g' ∧
      (q.frame' t.v (q.pkt p)).Fits (q.frame' t.v (q.pkt r)) g' ((q.eye' w).map f'.eval) ∧
      t.sp g ≫ₐ (t.link r).hom = (t.link p).hom ≫ₐ t.d.sp g' := by
  have h : q.mat f = f' := (q.matched_iff ..).mp m
  subst f'
  obtain ⟨g',c,d,e⟩ := q.carry t.u t.v a b
  rw [t.sp_eq a]
  exact ⟨g',c,d,(q.safe_wears ..).glint_square (q.safe_wears ..) t.d e a⟩

end Tinsel
end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

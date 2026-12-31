module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Patron
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.HallGreen
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut.Seats
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Girth

/-!
# Density of the wire-unit crop

Here the Wick inventory is viewed first as a sub-inventory of the
core, then as a sub-inventory of the full seed grove. It uses the
wired unit at each vertex. The bleaching move conjugates to the
literal unit by the passive wire constraint and carries the row
and column diagrams accordingly.

Only these two versions occur; both admit finite padding using
the wires to and from the unit in the seed grove.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
open _root_.CategoryTheory DG LatticeModifications PIT Emission Supply
open scoped Ac

private lemma conjugate {C : Type} [SmallCategory C] {i j i' j' : C}
    {x : i ⟶ j} {y : i' ⟶ j'} {a : i ≅ i'} {b : j ≅ j'}
    (h : x = a.hom ≫ y ≫ b.inv) : x ≫ b.hom = a.hom ≫ y := by
  simp [h]

namespace Wick

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {I : Type} {S : Theme I}
variable {U : UFrame I} [Serre.Available.{0}]
variable (y : Ketch.Deck E S U) (f : Face) (m : Seal.Mode)

lemma free : Girth.Free (y.lot f) := rfl

lemma ready (a : W y f) : (y.lot f).hedge.Ready a :=
  Hedge.Grown.ready a.property

lemma fix : Bleach y f where
  grown a := (ready y f a).root
  legal {a b} g :=
    (Girth.spin (y.lot f) (a := a.val) (b := b.val) g (free y f)).legal

variable (h : (y.years.screen U f y.recs).Fertile m)

include h in
lemma bleached : Bleaches y f m := by
  refine ⟨fix y f, ⟨Iso.symm (Graph.Rep.boxIso _ _
    (fun a d => Girth.vel (y.lot f) (h.plants d) (free y f) (ready y f a)) ?_ ?_)⟩⟩
  · intro a b g d
    apply conjugate
    exact Girth.image_spin (y.lot f) (h.plants d) (free y f)
      (ready y f a) (ready y f b) g
  · intro a d d' e
    exact Girth.vertical (y.lot f) (free y f) h.plants h.quiet (ready y f a) e

abbrev shear : Cart.Cut (y.lot f).grove where
  V := W y f
  vertex a := ⟨_,a.property⟩

lemma eq_cut : crop y f = (shear y f).graph.box (.id _) :=
  Graph.Map.box_comp (bed y f) (.id _) (y.lot f).includeGraph (.id _)

lemma wires (b : (y.lot f).hedge.Basic) : (shear y f).Wires :=
  fun x => ⟨⟨_,Girth.wire_grown _ _ x.property.ready⟩,Girth.wires _ (free y f) b x⟩

include h in
lemma padding (b : (y.lot f).hedge.Basic) :
    ((world y f).gen m).Padded (crop y f) := by
  rw [eq_cut]
  exact Cart.Cut.padded_using (wires y f b) (Girth.cohere _ (free y f)) h.quiet h.plants

public lemma prepared [ZenithLaw] [CastLaw] [CanvasLaw] [SealLaw]
    (a : Prime y f) : Prepared y f := by
  obtain ⟨_,_,age⟩ := a
  have p := age.fertile .direct
  have k := padding y f .direct p age.hedge_basic
  exact ⟨k,Scene.dense_of_pad p.ready p.tiny k,bleached _ _ _ p⟩

end Wick
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

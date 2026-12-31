module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Shoulder
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorStage
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Fundamentals
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Shoulder criterion

Using stage kit, station readiness at every covered twin and unary face
upon seating.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Couture Stereo Cuisine.Tide Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}]
  {I : Type} {U : UFrame I}
  {W : Palace S} {X : WireSys W.bg.N}

namespace Seat.Seated

variable {P : Seat W X U}

lemma ci (h : P.Seated) : U.CI := by
  obtain ⟨_,ha⟩ := h.under.nonempty
  exact (h.under.valid.tempo _ ha).ci

variable [StageKit]

lemma stage (h : P.Seated) (r : W.foundry.Ready) :
    (W.hall.actor P.look).Staged P.look.v :=
  StageKit.staged r.on h.keyed.key.shiny.toReady _

lemma primed (h : P.Seated) (r : W.foundry.Ready)
    {f : Face} (n : f.Nonempty) (c : P.deck.Covers f) :
    Primed U P.buttons (dim S) f P.m := by
  have t := h.stage r
  exact ⟨⟨_,h.age n c⟩,h.fluid n c,Eventually.of_forall fun _ => t.wide,
    (h.age n c).sound.mono fun _ s => t.on s⟩

lemma runs (h : P.Seated) (r : W.foundry.Ready)
    {f : Face} (n : f.Nonempty) (c : P.deck.Covers f) :
    (P.career f).Runs :=
  Career.runs _ h.ci r (.of_forall fun _ => h.keyed.key) (h.primed r n c)

end Seat.Seated

theorem shoulder [StageKit] (r : W.foundry.Ready) : Shoulder W where
  ready {I U X P t} h g c := by
    have x : t.fx.Nonempty := Finset.image_nonempty.mp (show t.fx.slots.Nonempty by
      rw [g.left]
      exact Finset.singleton_nonempty _)
    have y : t.fy.Nonempty := Finset.image_nonempty.mp (show t.fy.slots.Nonempty by
      rw [g.right]
      exact Finset.singleton_nonempty _)
    have cx : P.deck.Covers t.fx := fun a m => Finset.subset_union_left.trans (c a m)
    have cy : P.deck.Covers t.fy := fun a m => Finset.subset_union_right.trans (c a m)
    have n : t.face.Nonempty := x.mono Finset.subset_union_left
    have k := h.primed r n c
    refine ⟨⟨g,⟨_,h.age x cx,h.age y cy,h.age n c⟩,
      h.fluid x cx,h.fluid y cy,k.fluid,k.wide,k.onTokens,?_⟩,h.runs r n c⟩
    exact (h.age n c).sound.mono fun _ s => (h.stage r).slotSplit s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

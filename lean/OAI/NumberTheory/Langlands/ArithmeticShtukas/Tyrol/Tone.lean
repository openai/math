module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Chant
public import OAI.NumberTheory.Langlands.LatticeModifications.Spots

/-!
# Reading the note from an actual stop
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

open Mitten Lander Custodian Epic Mirror Teller Wall Cabinet

variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Flt : Fleet B.rates p} {w : m.Warranty s l Flt}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {z : Island l y}


namespace Tyrol

open Alps Author

abbrev endcap (o : w.tape.Slot Flt) (f : Face) (h : 1 ≤ z.W) (e : Bool) :=
  o.stop h (z.T e) ((film w.polished s l).pad f (z.T e))

abbrev tone (o : w.tape.Slot Flt) (f : Face) (h : 1 ≤ z.W) (e : Bool) :
    Note w f z e where
  flap := (endcap o f h e).flap
  lit := (o.booth h).lit
  rad := (endcap o f h e).sun

omit [Serre.Available] [Brew] [Blend] in
lemma chimes (o : w.tape.Slot Flt) (f : Face) (h : 1 ≤ z.W) (e : Bool) :
    (tone o f h e).Rings where
  rad gr t _ i X := by
    have g : (o.booth h).run.Ground := gr
    change ((endcap o f h e).sun t).acts _ _ _ = _
    unfold Album.Snap.sun Album.beam
    rw [dite_eq_left g]
    exact (g.acts (fun _ => t)).choose_spec _ i X
  back _ := rfl

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas

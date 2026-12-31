module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Root
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Visit
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Arm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra

/-!
# Posting from a timbral year at an endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)
open Showroom
variable (v : t.Valid) (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)

abbrev post := (t.back a).sight (v.valid a) (.id c.V) z

variable [QLinear B.N] (d : ℝ) {X Y : B.N.op}

lemma post_wire (f : Mor X Y) :
    (t.post v a c z).MatchesArrow d
      (X := (t.Demb a c).op X) (Y := (t.Demb a c).op Y)
      ((t.root a c).wire.map f) (fun _ => m.wire.map f) :=
  (t.post v a c z).wire d ((t.Demb a c).op.map f)

lemma post_mul_hom (X Y : B.N.op) :
    (t.post v a c z).MatchesArrow d
      (X := (t.Demb a c).op X ⊗ₒ (t.Demb a c).op Y) (Y := (t.Demb a c).op (X ⊗ₒ Y))
      ((t.root a c).wire.mul X Y).hom (fun _ => (m.wire.mul X Y).hom) := by
  apply ((t.post v a c z).wire d ((t.Demb a c).op.mul X Y).hom).transport
  · exact Mor.aid_seq ((t.actor a c).op.intoCenter.F.map ((t.Demb a c).op.mul X Y).hom)
  · intro j
    change aid _ ≫ₐ m.A.op.intoCenter.F.map _ =
      m.A.op.intoCenter.F.map (aid _ ≫ₐ (m.emb.op.mul X Y).hom)
    erw [Mor.aid_seq, Mor.aid_seq]

lemma post_mul_inv (X Y : B.N.op) :
    (t.post v a c z).MatchesArrow d
      (Y := (t.Demb a c).op X ⊗ₒ (t.Demb a c).op Y) (X := (t.Demb a c).op (X ⊗ₒ Y))
      ((t.root a c).wire.mul X Y).inv (fun _ => (m.wire.mul X Y).inv) := by
  apply ((t.post v a c z).wire d ((t.Demb a c).op.mul X Y).inv).transport
  · exact Mor.seq_aid ((t.actor a c).op.intoCenter.F.map ((t.Demb a c).op.mul X Y).inv)
  · intro j
    change m.A.op.intoCenter.F.map _ ≫ₐ aid _ =
      m.A.op.intoCenter.F.map ((m.emb.op.mul X Y).inv ≫ₐ aid _)
    erw [Mor.seq_aid, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

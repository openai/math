module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Orchestra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.OneNight

/-!
# The circuit and its matrices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

namespace Office
open Patchwork
variable (o : Office d)

abbrev Word := o.V.story.Word
abbrev Label := o.row.lLab.flat

/-- Label identification. -/
def jack (s : ℕ) : o.row.lLab.flat s ≃ o.Word s :=
  (Equiv.uniqueProd _ Unit).trans (o.V.word s)

abbrev trunk : IsoA o.row.lBase.obj o.A.obj :=
  tRUnit _

@[instance_reducible] def core (s : ℕ) : Projection o.K s :=
  ⟨_,TFun.id _⟩

abbrev Auto := Mor o.row.obj o.row.obj

/-- Evaluate a morphism of the category with sensors on the word labels, over the base. -/
def cable (m : o.Auto) (s : ℕ) (x y : o.Label s) : Mor o.A.obj o.A.obj :=
  o.trunk.inv ≫ₐ
    (o.core s).map o.row o.row m x y ≫ₐ
    o.trunk.hom

def circuit (m : o.Auto) : o.Circuit :=
  fun s l => B.R.bs.incl.map (o.cable m s ((o.jack s).symm l.1) ((o.jack s).symm l.2))

def line := o.circuit o.e.inv

variable (p : Nat.Primes)

abbrev plug : IsoA ((Harp.atBs (B.prime p)) o.row.lBase.obj) (Harp.port p o.A) :=
  (Harp.atBs (B.prime p)).iso o.trunk

lemma in_place (s) (m : o.Auto) (x y) :
    (Harp.atBs (B.prime p)).map ((o.core s).map o.row o.row m x y) =
      (o.proj p s).map o.row o.row m x y := by
  induction m using o.K.mor_induction o.row.pure o.row.pure with
  | zero => rw [map_zero, map_zero, Mat.zero_apply, AF.map_zero]; rfl
  | add _ _ hi hj =>
    rw [map_add, map_add, Mat.add_apply,Mat.add_apply, AF.map_add, hi,hj]
  | single =>
    rw [Projection.map_single, Projection.map_single, Mat.jump, Mat.jump]
    split
    · rfl
    · rw [AF.map_zero]

lemma circuit_entry (m : o.Auto) (s) (x y : o.Label s) :
    (B.prime p).atL.map (o.circuit m s (o.jack s x, o.jack s y)) =
      (o.plug p).inv ≫ₐ (o.proj p s).map o.row o.row m x y ≫ₐ (o.plug p).hom := by
  simp only [circuit, Equiv.symm_apply_apply]
  change (Harp.atBs (B.prime p)).map (o.cable ..) = _
  rw [cable,AF.map_seq,AF.map_seq,o.in_place p]
  rfl

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

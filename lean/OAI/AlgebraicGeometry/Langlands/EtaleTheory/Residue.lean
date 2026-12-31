module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomProduct

/-! # Graded cohomology algebra with residue coefficients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Sh

variable (S : Site) (n : ℕ) {X Y Z : Spc}

namespace Residue

variable (X)

def groups : GMod (ZMod n) where
  V i := (residue S X n).H i
  module i := AddCommGroup.zmodModule ((killed_residue S X n).H i)

def bilin : (groups S n X).Bilin (groups S n X) (groups S n X) :=
  fun {_ i j} e => AddMonoidHom.toZModLinearMap n
    ((AddMonoidHom.toZModLinearMapEquiv n).toAddMonoidHom.comp
      (show groups S n X i →+ groups S n X j →+ groups S n X _ from (residueMul S X n).cup e))

private lemma flip_mul : (residueMul S X n).flip = residueMul S X n := by
  ext p x y
  exact @mul_comm (Ab.residue n) _ y x

private lemma act_one :
    (residueMul S X n).act (residueUnit S X n) = (residue S X n).id := by
  ext p x
  exact @one_mul (Ab.residue n) _ x

def alg : GAlg (ZMod n) where
  toGMod := groups S n X
  one := (residue S X n).enter (residueUnit S X n)
  cup := bilin S n X
  one_cup {_} _ x := by
    exact ((residueMul S X n).enter_left (residueUnit S X n) _ x).trans
      (by rw [act_one,id_H]; rfl)
  cup_one {_} _ x := by
    exact ((residueMul S X n).enter_right (residueUnit S X n) _ x).trans
      (by rw [flip_mul,act_one,id_H]; rfl)
  cup_assoc e₁ e₂ e₃ x y z := by
    let p := residueMul S X n
    have h : Sh.Assoc p p p p := fun _ => @mul_assoc (Ab.residue n) _
    exact h.cup e₁ e₂ e₃ _ x y z
  cup_comm {i j _} e x y := by
    have h := (residueMul S X n).flip_cup e y x
    rw [flip_mul,Nat.mul_comm] at h
    exact h

lemma one :
    (alg S n X).one = (residue S X n).enter (residueUnit S X n) := rfl

lemma cup {i j k} (e : i+j=k) (x y) :
    (alg S n X).cup e x y = (residueMul S X n).cup e x y := rfl

variable {X}

def pull (f : Y ⟶ X) : (alg S n X).Hom (alg S n Y) where
  f i := AddMonoidHom.toZModLinearMap n
    (show alg S n X i →+ alg S n Y i from (residue S X n).pullH f i)
  map_one := (residue S X n).pullH_enter f _
  map_cup e x y := (residueMul S X n).pullH f e x y

lemma pull_apply (f : Y ⟶ X) (i x) :
    pull S n f i x = (residue S X n).pullH f i x := rfl

lemma pull_id : pull S n (𝟙 X) = (alg S n X).id := by
  ext i x
  exact (residue S X n).pullH_id i x

lemma pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    pull S n (g ≫ f) = (pull S n g).comp (pull S n f) := by
  ext i x
  exact ((residue S X n).pullH_pullH f g i x).symm

end Residue

open NumberTheory.Langlands.AG Space

/-- API for Künneth modulo ℓ. -/
class ResidueKunneth : Prop where
  product {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    [NeZero (ℓ : Ω)] {X Y Z : Spc} {x : X ⟶ spec Ω} {y : Y ⟶ spec Ω}
    (hx : Proper x) (hy : Proper y) {f : Z ⟶ X} {g : Z ⟶ Y}
    (sq : IsPullback f g x y) :
    GMod.Kunneth (GAlg.cross (Residue.pull etale ℓ f) (Residue.pull etale ℓ g))

lemma ResidueKunneth.pb [ResidueKunneth]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    [NeZero (ℓ : Ω)] {x : X ⟶ spec Ω} {y : Y ⟶ spec Ω}
    (hx : Proper x) (hy : Proper y) :
    GMod.Kunneth (GAlg.cross
      (Residue.pull etale ℓ (pb.fst x y))
      (Residue.pull etale ℓ (pb.snd x y))) :=
  ResidueKunneth.product ℓ hx hy (pb.isPullback x y)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

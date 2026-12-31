module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Matrix equivariant bundles -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {A B : CommAlgCat.{0} k}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Column vectors (a free module). -/
abbrev QC.column (X : Space k) (ι : Type) [Fintype ι] : QC X where
  obj {A} _ := ModuleCat.of A (ι → A)
  map φ _ v := φ.hom ∘ v
  map_add' φ _ _ _ := funext fun _ => map_add φ.hom _ _
  map_smul' φ _ _ _ := funext fun _ => map_mul φ.hom _ _
  map_id _ _ := rfl
  map_map _ _ _ _ _ := rfl
  isBC' φ _ := by
    classical
    refine IsBC.of_basis (Pi.basisFun _ ι) (Pi.basisFun _ ι) ?_
    intro i
    funext j
    change φ.hom (Pi.basisFun _ ι i j) = Pi.basisFun _ ι i j
    simp [Pi.single_apply, apply_ite φ.hom]

lemma QC.hasRank_column (X : Space k) (ι : Type) [Fintype ι] :
    (column X ι).HasRank (Fintype.card ι) := by
  rw [← Nat.card_eq_fintype_card]
  exact fun _ _ => HasRank.of_basis (Pi.basisFun _ ι)

namespace GD

/-- Matrix cocycle on the groupoid. -/
structure Coin (G : GD X) (ι : Type) [Fintype ι] [DecidableEq ι] where
  mat {A : CommAlgCat.{0} k} (g : G.arr A) : Matrix ι ι A
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (g : G.arr A) :
    (mat g).map φ.hom = mat (G.arr.map φ g)
  comp {A : CommAlgCat.{0} k} (g h : G.arr A) (e) :
    mat (G.comp g h e) = mat h * mat g
  unit {A : CommAlgCat.{0} k} (g : G.arr A) : IsUnit (mat g)

namespace Coin

def pull (c : Coin G ι) (u : Map H G f) : Coin H ι where
  mat g := c.mat (u.arr.app g)
  map _ _ := by rw [c.map, ← Space.Hom.naturality]
  comp _ _ _ := by rw [u.comp, c.comp]
  unit _ := c.unit _

lemma bijective_mulVec {R : Type} [CommRing R] {m : Matrix ι ι R} (hm : IsUnit m) :
    Function.Bijective m.mulVec := by
  obtain ⟨m, rfl⟩ := hm
  constructor
  · intro x y e
    simpa [Matrix.mulVec_mulVec] using congrArg (m⁻¹.val.mulVec) e
  · exact fun x => ⟨m⁻¹.val.mulVec x, by simp [Matrix.mulVec_mulVec]⟩

/-- The associated equivariant bundle. -/
@[instance_reducible] def eqc (c : Coin G ι) : EQC G where
  val := QC.column X ι
  act {_ _ _ g} _ := (c.mat g).mulVecLin
  act_bij _ := bijective_mulVec (c.unit _)
  act_act _ _ _ e _ := by
    rw [← e, c.comp]
    exact Matrix.mulVec_mulVec ..
  map_act {_ _ _ _ _ _ g _} φ _ _ _ _ e v := by
    rw [← e, ← c.map]
    exact funext (RingHom.map_mulVec φ.hom.toRingHom (c.mat g) v)

lemma hasRank (c : Coin G ι) : c.eqc.val.HasRank (Fintype.card ι) :=
  QC.hasRank_column ..

lemma pull_eqc (c : Coin G ι) (u : Map H G f) :
    (c.pull u).eqc = (EQC.pull u).obj c.eqc := rfl

/-- Equivariant matrix homomorphism. -/
structure Lift (c : Coin G ι) (d : Coin G ι') where
  mat {A : CommAlgCat.{0} k} (x : X A) : Matrix ι' ι A
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (x : X A) :
    (mat x).map φ.hom = mat (X.map φ x)
  act {A : CommAlgCat.{0} k} (g : G.arr A) :
    mat (G.tgt.app g) * c.mat g = d.mat g * mat (G.src.app g)

namespace Lift

variable {c : Coin G ι} {d : Coin G ι'}

def pull (m : Lift c d) (u : Map H G f) : Lift (c.pull u) (d.pull u) where
  mat x := m.mat (f.app x)
  map _ _ := by rw [m.map, ← Space.Hom.naturality]
  act g := by simpa only [u.src, u.tgt] using! m.act (u.arr.app g)

def hom (m : Lift c d) : c.eqc ⟶ d.eqc where
  hom := QC.Hom.mk' (fun x => (m.mat x).mulVecLin) (by
    intro A B x y φ h
    subst y
    rw [← m.map]
    exact fun v => (funext (RingHom.map_mulVec φ.hom.toRingHom (m.mat x) v)).symm)
  app_act {A x y g} h v := by
    change (m.mat y).mulVec ((c.mat g).mulVec v) =
      (d.mat g).mulVec ((m.mat x).mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← h.src, ← h.tgt, m.act]

lemma pull_hom (m : Lift c d) (u : Map H G f) :
    (m.pull u).hom = (EQC.pull u).map m.hom := rfl


end Lift

instance : One (Coin G ι) where
  one := {
    mat := fun _ => 1
    map := fun φ _ => map_one φ.hom.toRingHom.mapMatrix
    comp := fun _ _ _ => (one_mul _).symm
    unit := fun _ => isUnit_one
  }

lemma ext {c d : Coin G ι} (h : ∀ {A : CommAlgCat.{0} k} (g : G.arr A), c.mat g = d.mat g) :
    c = d := by
  cases c; cases d; congr; exact funext fun _ => funext h

end Coin
end GD
end OAI.NumberTheory.Langlands.AG

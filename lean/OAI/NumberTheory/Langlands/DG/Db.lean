module

public import OAI.NumberTheory.Langlands.DG.Db.Derived
public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.ArithmeticGeometry.Langlands.IntegralSeed

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Db

open ArithmeticGeometry.Langlands

open CategoryTheory

section Criteria

variable {A : Ac.{0}} [Abel A] {D : DGCat} [Stable D]

/-- Oriented exactness and no negative Ext. -/
structure Fits (f : A ⥤ D.Obj) : Prop where
  neg : ∀ X Y, D.NoNeg (f.obj X) (f.obj Y)
  short {X Y Z : A} {u : Mor X Y} {v : Mor Y Z} :
    ShortExactA u v → D.triCat.tri (f.map u.cat) (f.map v.cat)

/-- Effaceability in positive degrees by epimorphisms in the original heart. -/
def Effaces (f : A ⥤ D.Obj) : Prop :=
  ∀ (n : ℤ), 0 < n → ∀ X Y (k : f.obj X ⟶ D.triCat.shift (f.obj Y) n),
    ∃ (T : A) (p : Mor T X), p.Epic ∧ f.map p.cat ≫ k = 0

end Criteria

variable (A : Ac.{0}) [QLinear A]

/-- `up` in additive notation. -/
@[instance_reducible]
def embed : AF A (Db A).triCat.ac where
  obj X := (Db A).triCat.pack ((up A).obj X)
  map f := (Db A).triCat.packMor ((up A).map f.cat)
  map_aid X := (up A).map_id X
  map_seq f g := (up A).map_comp f.cat g.cat
  map_add f g := (up A).map_add (f := f.cat) (g := g.cat)

/-- Interface for the derived-category proof block. -/
class Law : Prop where
  seed (A : Ac.{0}) [QLinear A] [Abel A] : IntegralSeed (embed A)
  effaces (A : Ac.{0}) [QLinear A] [Abel A] : Effaces (up A)
  /-- Transformations governed by a NoNeg criterion; see `Control`. -/
  control (A : Ac.{0}) [QLinear A] (D : DGCat.{0}) [Stable D] :
    Control (Db A) D (up A)
  /-- Enhance, exactly on the given heart. -/
  extend {A : Ac.{0}} [QLinear A] [Abel A] {D : DGCat.{0}} [Stable D]
    (f : A ⥤ D.Obj) [f.Additive] : Fits f → ∃ F : Enh (Db A) D, up A ⋙ F.h = f
  /-- Criterion for full faithfulness on derived. -/
  ff {A : Ac.{0}} [QLinear A] [Abel A] {D : DGCat.{0}} [Stable D]
    (F : Enh (Db A) D) :
    (up A ⋙ F.h).Full → (up A ⋙ F.h).Faithful →
    (∀ X Y, D.NoNeg ((up A ⋙ F.h).obj X) ((up A ⋙ F.h).obj Y)) →
    Effaces (up A ⋙ F.h) → F.h.Full ∧ F.h.Faithful

export Law (seed effaces control extend ff)

end OAI.NumberTheory.Langlands.DG.Db

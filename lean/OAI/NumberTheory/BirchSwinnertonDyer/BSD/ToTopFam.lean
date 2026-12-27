module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TopFam.TopFamOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP

/-!
# Families from schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S]
  {B C : Type} [TopologicalSpace B] [TopologicalSpace C]

namespace Common.Sch

variable (X : Sch R) (σ : Param R B)

@[instance_reducible]
def familyEval (b : B) : TopCat.{0} := .of (X.pt (σ b))

@[instance_reducible]
def familyShift {b c : B} (e : b = c) :
    X.familyEval σ b ⟶ X.familyEval σ c :=
  TopCat.ofHom ⟨_, X.continuous_map (.id ℂ) (congrArg σ e) continuous_id⟩

@[instance_reducible]
def familyModel : TopFam.Model (X.familyEval σ) where
  topology := X.totalTopology σ
  proj_cont := TopFam.memo _ (X.continuous_projTotal σ)
  induces := TopFam.memo _ (X.isEmbedding_incl σ)

@[instance_reducible]
def familyThere {D : Type} [TopologicalSpace D] (g : D → B) (hg : Continuous g) :
    TopFam.Model (X.familyEval σ ∘ g) :=
  X.familyModel (σ.pull g hg)

@[instance_reducible]
def family : TopFam B where
  eval := X.familyEval σ
  shift := @familyShift _ _ _ _ X σ
  here := X.familyModel σ
  there := @familyThere _ _ _ _ X σ
  shift_id := TopFam.memo _ (fun _ => TopCat.ext fun _ => X.map_id _)
  pb := @TopFam.memo _ <| fun {_} _ g hg => X.topPB_pullTotal σ g hg

lemma family_pull (g : C → B) (hg : Continuous g) :
    (X.family σ).pull g hg = X.family (σ.pull g hg) :=
  rfl

variable {X}

@[instance_reducible]
def NatHom.familyApp {Y : Sch R} (u : X ⟶ Y) (σ : Param R B) (b : B) :
    X.pt (σ b) → Y.pt (σ b) :=
  u.app (σ b)

@[instance_reducible]
def NatHom.family {Y : Sch R} (u : X ⟶ Y) (σ : Param R B) :
    X.family σ ⟶ Y.family σ where
  app := u.familyApp σ
  continuous_total := TopFam.memo _ (u.continuous_total σ)

end Common.Sch

namespace Plate.QP

@[instance_reducible]
def family (σ : Param R B) : QP R ⥤ TopFam B where
  obj X := X.space.family σ
  map u := u.hom.family σ
  map_id _ := rfl
  map_comp _ _ := rfl

section

variable (σ : Param R B)

lemma family_eval (b : B) :
    family σ ⋙ TopFam.evalFunctor b = ptFunctor (σ b) :=
  rfl

lemma family_total :
    family σ ⋙ TopFam.totalFunctor B = totalFunctor σ :=
  rfl

lemma family_shift {b c : B} (e : b = c) :
    Functor.isoWhiskerLeft (family σ) (TopFam.shiftIso e) = ptTransport (congrArg σ e) :=
  rfl

lemma family_pull (g : C → B) (hg : Continuous g) :
    family σ ⋙ TopFam.pullFunctor g hg = family (σ.pull g hg) :=
  rfl

lemma family_back (g : C → B) (hg : Continuous g) :
    Functor.whiskerLeft (family σ) (TopFam.backNat g hg) = pullTotal σ g hg :=
  rfl

lemma preserves_family : ProdCat.Preserves (family σ) :=
  fun X Y => TopFam.isIso_fork _ _ (X.space.topPB_total_prod Y.space σ)

lemma fibered_family_iff (X : QP R) :
    ((family σ).obj X).Fibered ↔ X.Fibered σ := Iff.rfl

lemma threaded_family_iff (X : QP R) :
    ((family σ).obj X).Threaded ↔ X.Threaded σ := Iff.rfl

end

/- 'family' through base change is definitional, as usual:
`baseChange a ⋙ family η = family (η.pre a)`.
This can be costly to check (~seconds).
-/

section Map

variable {σ τ : Param R B}
  (i : ℂ →+* ℂ) (h : ∀ b, i.comp (σ b) = τ b) (hi : Continuous i)

/-- Compare families, allowing conjugation. Fiberwise ptMap. -/
@[instance_reducible]
def familyMap : family σ ⟶ family τ where
  app X :=
    ⟨fun b => X.space.map i (h b), X.space.continuous_mapTotal id i h continuous_id hi⟩
  naturality _ _ u := TopFam.Hom.ext fun _ _ => (u.hom.naturality _ _ _).symm

@[instance_reducible]
def familyMapIso : family σ ≅ family τ where
  hom := familyMap i h hi
  inv := familyMap i (fun b => by rw [← h, ← RingHom.comp_assoc, Sch.inv_complex i hi]; rfl) hi
  hom_inv_id := NatTrans.ext (funext fun X => TopFam.Hom.ext fun _ _ =>
    (X.space.map_map_eq (Sch.inv_complex i hi) _).trans (X.space.map_id _))
  inv_hom_id := NatTrans.ext (funext fun X => TopFam.Hom.ext fun _ _ =>
    (X.space.map_map_eq (Sch.inv_complex i hi) _).trans (X.space.map_id _))

lemma familyMap_eval (b : B) :
    Functor.whiskerRight (familyMap i h hi) (TopFam.evalFunctor b) =
      ptMap i (h b) hi :=
  rfl

end Map

section Constant
variable (B) (r : R →+* ℂ)

/-- Identification (identity on points) with the constant family. -/
@[instance_reducible]
def familyConst : family (.const B r) ≅ ptFunctor r ⋙ TopFam.constFunctor B where
  hom :=
    { app := fun X => TopFam.toConst ((totalSnd B r).app X)
      naturality := by intros; rfl }
  inv :=
    { app := fun X => ⟨fun _ => id,
        (X.space.constTotal B r).symm.continuous.comp (TopFam.constHomeo B (X.pt r)).continuous⟩
      naturality := by intros; rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Constant

end Plate.QP
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

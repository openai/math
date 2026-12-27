module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form.FormAbelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import Mathlib.CategoryTheory.Linear.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.Surjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rational


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

namespace Form

/-- The generic fiber of an integral form: its discrete component tensored with ℚ. -/
@[instance_reducible]
def genericFunctor (P : Probe.{u}) : Form P ⥤ P.RAb :=
  { srcFunctor P ⋙ Frac.functor none with obj L := Frac.obj none L.src }

instance : PreservesFiniteLimits (genericFunctor P) :=
  comp_preservesFiniteLimits (srcFunctor P) (Frac.functor none)

instance : PreservesFiniteColimits (genericFunctor P) :=
  comp_preservesFiniteColimits (srcFunctor P) (Frac.functor none)

/-- The null forms: killed by passage to the generic fiber. Equivalently
(see below), these are the forms of locally torsion source and zero target. -/
def null (P : Probe.{u}) : ObjectProperty (Form P) := (genericFunctor P).kernel

instance : (null P).IsSerreClass := by unfold null; infer_instance

omit [P.Saturated] in
lemma null_iff (L : Form P) :
    null P L ↔ IsZero (Frac.obj none L.src) := Iff.rfl

end Form

/-- The rational category of integral forms. Its objects come with chosen
integral models (we keep all of them). -/
structure QForm (P : Probe.{u}) where
  model : Form P

/-- Regard the form as an object of the rational category. -/
abbrev Form.toQ (L : Form P) : QForm P := ⟨L⟩

namespace QForm

omit [P.Saturated] in
@[simp] lemma model_toQ (L : Form P) : L.toQ.model = L := rfl
omit [P.Saturated] in
@[simp] lemma toQ_model (X : QForm P) : X.model.toQ = X := rfl

@[instance_reducible]
def equiv (P : Probe.{u}) : Form P ≃ QForm P :=
  ⟨Form.toQ, model, model_toQ, toQ_model⟩

instance : SmallCategory (QForm P) := (Serre.model (Form.null P) (equiv P)).cat

instance : Abelian (QForm P) := (Serre.model (Form.null P) (equiv P)).ab

instance : HasFiniteBiproducts (QForm P) := Abelian.hasFiniteBiproducts

end QForm

namespace Form

variable (P)

/-- Localization into the rational category of integral forms. -/
@[instance_reducible]
def rat : Form P ⥤ QForm P :=
  { (Serre.model (null P) (QForm.equiv P)).maps.functor with obj := toQ }

instance : (rat P).IsLocalization (null P).isoModSerre :=
  (Serre.model (null P) (QForm.equiv P)).isLocalization

instance : (rat P).Additive :=
  (Serre.model (null P) (QForm.equiv P)).additive

lemma rat_bijective : Function.Bijective (rat P).obj :=
  (QForm.equiv P).bijective

open ObjectProperty.SerreClassLocalization

instance : PreservesFiniteLimits (rat P) := preservesFiniteLimits _ (null P)

instance : PreservesFiniteColimits (rat P) := preservesFiniteColimits _ (null P)

variable {P} {L M N : Form P}

lemma isZero_toQ_iff (L : Form P) : IsZero L.toQ ↔ null P L :=
  isZero_obj_iff (rat P) _ _

@[instance_reducible]
def homQ (f : L ⟶ M) : L.toQ ⟶ M.toQ := (rat P).map f

lemma isIso_homQ_iff (f : L ⟶ M) :
    IsIso (homQ f) ↔ (null P).isoModSerre f :=
  isIso_map_iff (rat P) _ _

lemma exists_roof (f : L.toQ ⟶ M.toQ) :
    ∃ (N : Form P) (s : N ⟶ L) (g : N ⟶ M),
      IsIso (homQ s) ∧ homQ s ≫ f = homQ g :=
  (show (rat P).SubobjectSurjective from .of_isLocalization (null P).isoModSerre).exists_roof f

@[simp] theorem rat_obj : (rat P).obj L = L.toQ := rfl

@[simp] theorem rat_map (f : L ⟶ M) : (rat P).map f = homQ f := rfl

@[simp] theorem homQ_id :
    homQ (𝟙 L) = 𝟙 L.toQ :=
  (rat P).map_id L

@[simp] theorem homQ_comp (f : L ⟶ M) (g : M ⟶ N) :
    homQ (f ≫ g) = homQ f ≫ homQ g :=
  (rat P).map_comp f g

@[simp] theorem homQ_zero :
    homQ (0 : L ⟶ M) = 0 :=
  (rat P).map_zero ..

@[simp] theorem homQ_add (f g : L ⟶ M) :
    homQ (f + g) = homQ f + homQ g :=
  (rat P).map_add ..

@[simp] theorem homQ_neg (f : L ⟶ M) :
    homQ (-f) = -homQ f :=
  (rat P).map_neg ..

@[simp] theorem homQ_sub (f g : L ⟶ M) :
    homQ (f - g) = homQ f - homQ g :=
  (rat P).map_sub ..

@[simp] theorem homQ_nsmul (f : L ⟶ M) (n : ℕ) :
    homQ (n • f) = n • homQ f :=
  (rat P).map_nsmul ..

@[simp] theorem homQ_zsmul (f : L ⟶ M) (n : ℤ) :
    homQ (n • f) = n • homQ f :=
  (rat P).map_zsmul ..

@[simp] theorem homQ_sum {ι : Type*} (s : Finset ι) (f : ι → (L ⟶ M)) :
    homQ (∑ i ∈ s, f i) = ∑ i ∈ s, homQ (f i) :=
  (rat P).map_sum ..

instance (f : L ⟶ M) [Mono f] : Mono (homQ f) :=
  inferInstanceAs (Mono ((rat P).map f))

instance (f : L ⟶ M) [Epi f] : Epi (homQ f) :=
  inferInstanceAs (Epi ((rat P).map f))

instance (f : L ⟶ M) [IsIso f] : IsIso (homQ f) :=
  inferInstanceAs (IsIso ((rat P).map f))

@[simp] theorem homQ_inv (f : L ⟶ M) [IsIso f] :
    homQ (inv f) = inv (homQ f) :=
  (rat P).map_inv f

def isoQ (e : L ≅ M) : L.toQ ≅ M.toQ :=
  (rat P).mapIso e

@[simp] theorem isoQ_hom (e : L ≅ M) :
    (isoQ e).hom = homQ e.hom := rfl

@[simp] theorem isoQ_inv (e : L ≅ M) :
    (isoQ e).inv = homQ e.inv := rfl

end Form

namespace QForm

section Lift
variable {D : Type*} [Category* D]
variable (F : Form P ⥤ D) (hF : (Form.null P).isoModSerre.IsInvertedBy F)

/-- Strict lift through the Serre quotient. -/
@[instance_reducible]
def lift : QForm P ⥤ D :=
  { StrictLocalization.lift (Form.rat P) (Form.rat_bijective P) F hF
      (fun X => F.obj X.model) (fun _ => rfl) with
    obj X := F.obj X.model }

lemma lift_obj (X : QForm P) : (lift F hF).obj X = F.obj X.model := rfl

lemma fac : Form.rat P ⋙ lift F hF = F :=
  StrictLocalization.fac (Form.rat P) (Form.rat_bijective P) F hF
    (fun X => F.obj X.model) (fun _ => rfl)

lemma lift_map {L M} (f : L ⟶ M) :
    (lift F hF).map (Form.homQ f) = F.map f := by
  change (Form.rat P ⋙ lift F hF).map f = F.map f
  have := Functor.congr_hom (fac F hF) f
  change _ = 𝟙 (F.obj L) ≫ F.map f ≫ 𝟙 (F.obj M) at this
  rw [Category.id_comp, Category.comp_id] at this
  exact this

instance [Abelian D] [PreservesFiniteLimits F] : PreservesFiniteLimits (lift F hF) :=
  inferInstanceAs (PreservesFiniteLimits (StrictLocalization.lift (Form.rat P)
    (Form.rat_bijective P) F hF (fun X => F.obj X.model) (fun _ => rfl)))

instance [Abelian D] [PreservesFiniteColimits F] : PreservesFiniteColimits (lift F hF) :=
  inferInstanceAs (PreservesFiniteColimits (StrictLocalization.lift (Form.rat P)
    (Form.rat_bijective P) F hF (fun X => F.obj X.model) (fun _ => rfl)))

lemma naturality (G H : QForm P ⥤ D) (α : ∀ X, G.obj X ⟶ H.obj X)
    (h : ∀ {L M : Form P} (f : L ⟶ M),
      G.map (Form.homQ f) ≫ α M.toQ = α L.toQ ≫ H.map (Form.homQ f))
    {X Y} (f : X ⟶ Y) : G.map f ≫ α Y = α X ≫ H.map f :=
  StrictLocalization.naturality (Form.rat P) (Form.null P).isoModSerre G H
    (fun L => α L.toQ) h (X := X.model) (Y := Y.model) f

end Lift

variable {X Y Z : QForm P}

abbrev generic (X : QForm P) : P.RAb := Frac.obj none X.model.src

omit [P.Saturated] in
lemma local_generic (X : QForm P) : Frac.IsLocal none X.generic :=
  Frac.isLocal_obj _ _

lemma inverts_generic :
    (Form.null P).isoModSerre.IsInvertedBy (Form.genericFunctor P) :=
  Serre.inverts_of_kills _ _ (fun _ h => h)

variable (P) in
@[instance_reducible]
def genericFunctor : QForm P ⥤ P.RAb :=
  { lift _ (inverts_generic (P := P)) with obj := generic }

instance : PreservesFiniteLimits (genericFunctor P) :=
  inferInstanceAs (PreservesFiniteLimits (lift _ (inverts_generic (P := P))))

instance : PreservesFiniteColimits (genericFunctor P) :=
  inferInstanceAs (PreservesFiniteColimits (lift _ (inverts_generic (P := P))))

instance : (genericFunctor P).Additive :=
  Functor.additive_of_preserves_binary_products _

@[instance_reducible]
def genericMap (f : X ⟶ Y) : X.generic ⟶ Y.generic := (genericFunctor P).map f

@[simp] theorem genericFunctor_obj : (genericFunctor P).obj X = X.generic := rfl

@[simp] theorem genericFunctor_map (f : X ⟶ Y) : (genericFunctor P).map f = genericMap f := rfl

@[simp] theorem genericMap_id :
    genericMap (𝟙 X) = 𝟙 X.generic :=
  (genericFunctor P).map_id ..

@[simp] theorem genericMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    genericMap (f ≫ g) = genericMap f ≫ genericMap g :=
  (genericFunctor P).map_comp ..

@[simp] theorem genericMap_zero :
    genericMap (0 : X ⟶ Y) = 0 :=
  (genericFunctor P).map_zero ..

@[simp] theorem genericMap_add (f g : X ⟶ Y) :
    genericMap (f + g) = genericMap f + genericMap g :=
  (genericFunctor P).map_add ..

@[simp] theorem genericMap_neg (f : X ⟶ Y) :
    genericMap (-f) = -genericMap f :=
  (genericFunctor P).map_neg ..

@[simp] theorem genericMap_sub (f g : X ⟶ Y) :
    genericMap (f - g) = genericMap f - genericMap g :=
  (genericFunctor P).map_sub ..

@[simp] theorem genericMap_nsmul (f : X ⟶ Y) (n : ℕ) :
    genericMap (n • f) = n • genericMap f :=
  (genericFunctor P).map_nsmul ..

@[simp] theorem genericMap_zsmul (f : X ⟶ Y) (n : ℤ) :
    genericMap (n • f) = n • genericMap f :=
  (genericFunctor P).map_zsmul ..

@[simp] theorem genericMap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    genericMap (∑ i ∈ s, f i) = ∑ i ∈ s, genericMap (f i) :=
  (genericFunctor P).map_sum ..

instance (f : X ⟶ Y) [Mono f] : Mono (genericMap f) :=
  inferInstanceAs (Mono ((genericFunctor P).map f))

instance (f : X ⟶ Y) [Epi f] : Epi (genericMap f) :=
  inferInstanceAs (Epi ((genericFunctor P).map f))

instance (f : X ⟶ Y) [IsIso f] : IsIso (genericMap f) :=
  inferInstanceAs (IsIso ((genericFunctor P).map f))

@[simp] theorem genericMap_inv (f : X ⟶ Y) [IsIso f] :
    genericMap (inv f) = inv (genericMap f) :=
  (genericFunctor P).map_inv ..

def genericIso (e : X ≅ Y) : X.generic ≅ Y.generic :=
  (genericFunctor P).mapIso e

@[simp] theorem genericIso_hom (e : X ≅ Y) :
    (genericIso e).hom = genericMap e.hom := rfl

@[simp] theorem genericIso_inv (e : X ≅ Y) :
    (genericIso e).inv = genericMap e.inv := rfl


@[simp] lemma genericMap_homQ {L M : Form P} (f : L ⟶ M) :
    genericMap (Form.homQ f) = (Frac.functor none).map (Form.srcMap f) :=
  lift_map _ (inverts_generic) f

lemma isZero_iff (X : QForm P) : IsZero X ↔ IsZero X.generic :=
  X.model.isZero_toQ_iff

instance : (genericFunctor P).Faithful :=
  Serre.faithful_of_detects_zero _ (fun X => X.isZero_iff.mpr)

lemma genericMap_injective :
    Function.Injective (genericMap (X := X) (Y := Y)) :=
  fun _ _ h => (genericFunctor P).map_injective h

lemma mono_iff (f : X ⟶ Y) : Mono f ↔ Mono (genericMap f) :=
  (Functor.mono_map_iff_mono (genericFunctor P) f).symm

lemma epi_iff (f : X ⟶ Y) : Epi f ↔ Epi (genericMap f) :=
  (Functor.epi_map_iff_epi (genericFunctor P) f).symm

instance : (genericFunctor P).ReflectsIsomorphisms where
  reflects f hf := by
    change IsIso (genericMap f) at hf
    have := (mono_iff f).mpr inferInstance
    have := (epi_iff f).mpr inferInstance
    exact isIso_of_mono_of_epi f

lemma isIso_iff (f : X ⟶ Y) : IsIso f ↔ IsIso (genericMap f) :=
  (isIso_iff_of_reflects_iso f (genericFunctor P)).symm

instance : Linear ℚ (QForm P) :=
  ratLinear fun n hn X => by
    rw [isIso_iff, genericMap_nsmul, genericMap_id]
    exact (Frac.isLocal_none_iff _).mp X.local_generic n (Nat.pos_of_ne_zero hn)

abbrev arch (X : QForm P) := X.model.tgt

omit [P.Saturated] in
lemma local_arch (X : QForm P) : Frac.IsLocal none X.arch :=
  (Frac.isLocal_none_iff _).mpr X.model.isForm.tgt.isIso_nat

def toArch (X : QForm P) : X.generic ⟶ X.arch :=
  Frac.desc X.local_arch X.model.hom

omit [P.Saturated] in
@[reassoc] lemma ι_toArch (X : QForm P) :
    Frac.ι none _ ≫ X.toArch = X.model.hom :=
  Frac.ι_desc ..

end QForm

lemma Form.isZero_tgt_of_null (L : Form P) (h : Form.null P L) : IsZero L.tgt := by
  have hz : IsZero L.toQ.generic := h
  have hh : L.hom = 0 := by
    rw [show L.hom = Frac.ι none L.src ≫ L.toQ.toArch from L.toQ.ι_toArch.symm]
    rw [hz.eq_of_src L.toQ.toArch 0, comp_zero]
  let f : L ⟶ L := homMk 0 (𝟙 _) (by rw [hh, zero_comp, zero_comp])
  have : f = 0 := srcMap_injective rfl
  exact (IsZero.iff_id_eq_zero _).mpr (congrArg tgtMap this)

namespace QForm

variable {X Y Z : QForm P}

lemma inverts_arch :
    (Form.null P).isoModSerre.IsInvertedBy (Form.tgtFunctor P) :=
  Serre.inverts_of_kills _ _ Form.isZero_tgt_of_null

variable (P) in
@[instance_reducible]
def archFunctor : QForm P ⥤ P.RAb :=
  { lift _ (inverts_arch (P := P)) with obj := arch }

instance : PreservesFiniteLimits (archFunctor P) :=
  inferInstanceAs (PreservesFiniteLimits (lift _ (inverts_arch (P := P))))

instance : PreservesFiniteColimits (archFunctor P) :=
  inferInstanceAs (PreservesFiniteColimits (lift _ (inverts_arch (P := P))))

instance : (archFunctor P).Additive :=
  Functor.additive_of_preserves_binary_products _

@[instance_reducible]
def archMap (f : X ⟶ Y) : X.arch ⟶ Y.arch := (archFunctor P).map f

@[simp] theorem archFunctor_obj : (archFunctor P).obj X = X.arch := rfl

@[simp] theorem archFunctor_map (f : X ⟶ Y) : (archFunctor P).map f = archMap f := rfl

@[simp] theorem archMap_id :
    archMap (𝟙 X) = 𝟙 X.arch :=
  (archFunctor P).map_id ..

@[simp] theorem archMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    archMap (f ≫ g) = archMap f ≫ archMap g :=
  (archFunctor P).map_comp ..

@[simp] theorem archMap_zero :
    archMap (0 : X ⟶ Y) = 0 :=
  (archFunctor P).map_zero ..

@[simp] theorem archMap_add (f g : X ⟶ Y) :
    archMap (f + g) = archMap f + archMap g :=
  (archFunctor P).map_add ..

@[simp] theorem archMap_neg (f : X ⟶ Y) :
    archMap (-f) = -archMap f :=
  (archFunctor P).map_neg ..

@[simp] theorem archMap_sub (f g : X ⟶ Y) :
    archMap (f - g) = archMap f - archMap g :=
  (archFunctor P).map_sub ..

@[simp] theorem archMap_nsmul (f : X ⟶ Y) (n : ℕ) :
    archMap (n • f) = n • archMap f :=
  (archFunctor P).map_nsmul ..

@[simp] theorem archMap_zsmul (f : X ⟶ Y) (n : ℤ) :
    archMap (n • f) = n • archMap f :=
  (archFunctor P).map_zsmul ..

@[simp] theorem archMap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    archMap (∑ i ∈ s, f i) = ∑ i ∈ s, archMap (f i) :=
  (archFunctor P).map_sum ..

instance (f : X ⟶ Y) [Mono f] : Mono (archMap f) :=
  inferInstanceAs (Mono ((archFunctor P).map f))

instance (f : X ⟶ Y) [Epi f] : Epi (archMap f) :=
  inferInstanceAs (Epi ((archFunctor P).map f))

instance (f : X ⟶ Y) [IsIso f] : IsIso (archMap f) :=
  inferInstanceAs (IsIso ((archFunctor P).map f))

@[simp] theorem archMap_inv (f : X ⟶ Y) [IsIso f] :
    archMap (inv f) = inv (archMap f) :=
  (archFunctor P).map_inv ..

def archIso (e : X ≅ Y) : X.arch ≅ Y.arch :=
  (archFunctor P).mapIso e

@[simp] theorem archIso_hom (e : X ≅ Y) :
    (archIso e).hom = archMap e.hom := rfl

@[simp] theorem archIso_inv (e : X ≅ Y) :
    (archIso e).inv = archMap e.inv := rfl


@[simp] lemma archMap_homQ {L M : Form P} (f : L ⟶ M) :
    archMap (Form.homQ f) = Form.tgtMap f :=
  lift_map _ (inverts_arch) f

@[reassoc] lemma toArch_naturality (f : X ⟶ Y) :
    genericMap f ≫ Y.toArch = X.toArch ≫ archMap f := by
  apply naturality (genericFunctor P) (archFunctor P) toArch _ f
  intro L M g
  simp only [genericFunctor_map, archFunctor_map, genericMap_homQ, archMap_homQ]
  apply Frac.hom_ext M.toQ.local_arch
  erw [Frac.ι_map_assoc, ι_toArch, ι_toArch_assoc]
  exact (Form.comm g).symm

end QForm

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer

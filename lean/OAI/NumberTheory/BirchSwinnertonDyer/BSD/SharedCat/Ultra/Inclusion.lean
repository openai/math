module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Desc

/-!
# Rank ultralimits: the inclusion of bounded into unrestricted
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma incl_inverts : U.bddLen.null.isoModSerre.IsInvertedBy (U.Bounded.ι ⋙ U.rawQ) := by
  apply Serre.inverts_of_kills
  intro X hX
  change U.bddLen X = 0 at hX
  change IsZero (U.rawQ.obj X.obj)
  rw [← elen_eq_zero, elen_rawQ, ← ofReal_bddLen, hX, ENNReal.ofReal_zero]

/-- Canonical inclusion into the unrestricted limit. -/
@[instance_reducible]
def incl : U.UL ⥤ U.Raw where
  obj X := ⟨X.rep⟩
  map := (U.desc _ U.incl_inverts).map
  map_id := (U.desc _ U.incl_inverts).map_id
  map_comp := (U.desc _ U.incl_inverts).map_comp

@[simp] lemma incl_obj_rep (X : U.UL) : (U.incl.obj X).rep = X.rep := rfl

lemma incl_map_arrow (X Y : U.UL) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.incl.map (U.arrow X Y f) = U.rawArrow (U.incl.obj X) (U.incl.obj Y) f :=
  U.desc_arrow _ U.incl_inverts X Y f

lemma Q_incl : U.Q ⋙ U.incl = U.Bounded.ι ⋙ U.rawQ :=
  U.Q_desc _ U.incl_inverts

instance : U.incl.Additive :=
  inferInstanceAs ((U.desc _ U.incl_inverts).Additive)

instance : PreservesFiniteLimits U.incl :=
  inferInstanceAs (PreservesFiniteLimits (U.desc _ U.incl_inverts))

instance : PreservesFiniteColimits U.incl :=
  inferInstanceAs (PreservesFiniteColimits (U.desc _ U.incl_inverts))

lemma elen_incl (X : U.UL) : elen (U.incl.obj X) = ENNReal.ofReal (len X) :=
  (U.elen_rawQ X.rep).trans (U.ofReal_len X).symm

open Subobject

instance : U.incl.Faithful := by
  apply Serre.faithful_of_detects_zero
  intro X hX
  rw [← elen_eq_zero, elen_incl, ENNReal.ofReal_eq_zero] at hX
  exact (len_eq_zero).mp (le_antisymm hX (len_nonneg _))

lemma incl_subobjectSurjective : U.incl.SubobjectSurjective := by
  apply Functor.SubobjectSurjective.of_comp U.Q
  rw [Q_incl]
  exact Functor.SubobjectSurjective.comp (fun _ => ambient_surjective)
    U.rawQ_subobjectSurjective

instance : U.incl.Full := U.incl_subobjectSurjective.full_of_faithful

lemma esize_fmap_incl {X : U.UL} (S : Subobject X) :
    esize (S.fmap U.incl) = ENNReal.ofReal (size S) := by
  rw [fmap_eq_mk, esize_mk, elen_incl]
  rfl

lemma erk_incl {X Y : U.UL} (f : X ⟶ Y) :
    erk (U.incl.map f) = ENNReal.ofReal (rk f) := by
  rw [← esize_imageSubobject, ← fmap_image, esize_fmap_incl]
  rfl

lemma edefect_fmap_incl {X : U.UL} (S T : Subobject X) :
    edefect (S.fmap U.incl) (T.fmap U.incl) = ENNReal.ofReal (dirDist S T) := by
  rw [← pull_proj_bot T, pull_bot, fmap_kernel, ← esize_push_eq_edefect, ← fmap_push,
    esize_fmap_incl, size_push_eq_dirDist]

/-- Subobject order isomorphism to the unrestricted limit. -/
def inclOrderIso (X : U.UL) : Subobject X ≃o Subobject (U.incl.obj X) where
  toEquiv := Equiv.ofBijective (fmap U.incl)
    ⟨fmap_injective _, U.incl_subobjectSurjective X⟩
  map_rel_iff' := fmap_le_fmap_iff ..

lemma inclOrderIso_apply (X : U.UL) (S : Subobject X) :
    U.inclOrderIso X S = S.fmap U.incl := rfl

lemma incl_mapQ {X Y : U.Bdd} (f : X ⟶ Y) :
    U.incl.map (U.Q.map f) = U.rawQ.map f.hom :=
  U.desc_map _ U.incl_inverts f

lemma fmap_incl_fmapQ {X : U.Bdd} (S : Subobject X) :
    (S.fmap U.Q).fmap U.incl = S.ambient.fmap U.rawQ := by
  rw [fmap_def _ S, fmap_image, incl_mapQ, ambient_eq_image, fmap_image]

lemma fmap_incl_cut (X : U.UL) (S : ∀ i, Subobject (X.rep i)) :
    (U.cut X S).fmap U.incl = U.rawCut (U.incl.obj X) S := by
  rw [cut_def, rawCut_def]
  erw [U.fmap_incl_fmapQ]
  exact congrArg (fmap U.rawQ) (ambient_fromAmbient X.family (Subobject.pi S))

lemma bounded_raw_iff (X : U.Raw) : U.Bounded X.rep ↔ elen X ≠ ∞ := by
  rw [bounded_iff, ← U.elen_rawQ]; rfl

lemma finite_incl (X : U.UL) : elen (U.incl.obj X) ≠ ∞ := by
  rw [elen_incl]
  exact ENNReal.ofReal_ne_top

/-- Inclusion as an equivalence onto finite-length objects. -/
@[instance_reducible]
def toFin : U.UL ⥤ LengthInf.Fin U.Raw where
  obj X := ⟨U.incl.obj X, U.finite_incl X⟩
  map f := ⟨U.incl.map f⟩
  map_id X := InducedCategory.hom_ext (U.incl.map_id X)
  map_comp f g := InducedCategory.hom_ext (U.incl.map_comp f g)

@[simp] lemma toFin_obj (X) : (U.toFin.obj X).obj = U.incl.obj X := rfl

@[simp] lemma toFin_map {X Y} (f : X ⟶ Y) : (U.toFin.map f).hom = U.incl.map f := rfl

/-- Object part of the inverse. -/
@[instance_reducible]
def fromFinObj (X : LengthInf.Fin U.Raw) : U.UL :=
  ⟨X.obj.rep, (U.bounded_raw_iff _).mpr X.property⟩

/-- Inverse inclusion. -/
@[instance_reducible]
def fromFin : LengthInf.Fin U.Raw ⥤ U.UL where
  obj := U.fromFinObj
  map f := U.incl.preimage f.hom
  map_id _ := Functor.preimage_id
  map_comp {X Y Z} f g := Functor.preimage_comp (F := U.incl)
    (X := U.fromFinObj X) (Y := U.fromFinObj Y) (Z := U.fromFinObj Z) f.hom g.hom

@[simp] lemma fromFin_obj_rep (X) : (U.fromFin.obj X).rep = X.obj.rep := rfl

lemma incl_fromFin_map {X Y} (f : X ⟶ Y) : U.incl.map (U.fromFin.map f) = f.hom :=
  U.incl.map_preimage _

@[simp] lemma toFin_fromFin_map {X Y} (f : X ⟶ Y) :
    U.toFin.map (U.fromFin.map f) = f := by
  apply InducedCategory.hom_ext
  exact U.incl_fromFin_map f

@[simp] lemma fromFin_toFin_map {X Y} (f : X ⟶ Y) :
    U.fromFin.map (U.toFin.map f) = f :=
  U.incl.preimage_map f

/-- The inclusion identifies the bounded quotient with the finite-length
subcategory. -/
def finEquivalence : U.UL ≌ LengthInf.Fin U.Raw where
  functor := U.toFin
  inverse := U.fromFin
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ U.fromFin.map (U.toFin.map f)
    rw [Category.comp_id, Category.id_comp, fromFin_toFin_map])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change U.toFin.map (U.fromFin.map f) ≫ 𝟙 Y = 𝟙 X ≫ f
    erw [Category.comp_id, Category.id_comp, toFin_fromFin_map])
  functor_unitIso_comp X := by
    change U.toFin.map (𝟙 X) ≫ 𝟙 _ = _
    rw [U.toFin.map_id, Category.id_comp]

instance : U.toFin.IsEquivalence :=
  inferInstanceAs U.finEquivalence.functor.IsEquivalence

instance : U.fromFin.IsEquivalence :=
  inferInstanceAs U.finEquivalence.inverse.IsEquivalence

instance : U.toFin.Additive := U.toFin.additive_of_preserves_binary_products

instance : U.fromFin.Additive := U.fromFin.additive_of_preserves_binary_products

lemma len_toFin (X) : len (U.toFin.obj X) = len X := by
  apply (ENNReal.ofReal_eq_ofReal_iff (len_nonneg _) (len_nonneg _)).mp
  rw [LengthInf.ofReal_len, toFin_obj, elen_incl]

lemma len_fromFin (X) : len (U.fromFin.obj X) = len X :=
  (U.len_toFin (U.fromFin.obj X)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

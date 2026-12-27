module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadGroup

/-!
# Spreading out along unions of subrings and fields
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace RingNet

section

variable {I : Type} [Preorder I] [Algebra R S]
variable (F : I → Subalgebra R S) (hF : Monotone F) (hc : ∀ x : S, ∃ i, x ∈ F i)

@[instance_reducible]
def ofSubalgebras : RingNet I S where
  obj i := F i
  map h := (Subalgebra.inclusion (hF h)).toRingHom
  ι i := (F i).val.toRingHom
  map_refl _ := rfl
  map_trans _ _ := rfl
  ι_map _ := rfl
  surj x := by
    obtain ⟨i,h⟩ := hc x
    exact ⟨i,⟨x,h⟩,rfl⟩
  inj {i x y} e := ⟨i,le_rfl, Subtype.ext e⟩

@[instance_reducible]
def ofSubalgebrasBase : (ofSubalgebras F hF hc).Base (algebraMap R S) where
  of i := algebraMap R (F i)
  map_of _ := rfl
  ι_of _ := rfl

end

section

variable (R S) [Algebra R S]

structure FinStage where
  subalg : Subalgebra R S
  fg : subalg.FG

instance : Preorder (FinStage R S) := Preorder.lift FinStage.subalg

instance : Nonempty (FinStage R S) := ⟨⊥, Subalgebra.fg_bot⟩

instance : IsDirectedOrder (FinStage R S) where
  directed i j := ⟨⟨_, i.fg.sup j.fg⟩,
    show i.subalg ≤ _ ⊔ j.subalg from le_sup_left,
    show j.subalg ≤ i.subalg ⊔ _ from le_sup_right⟩

@[instance_reducible]
def finStageNet : RingNet (FinStage R S) S :=
  ofSubalgebras FinStage.subalg (fun _ _ h => h) (fun x => by
    refine ⟨⟨Algebra.adjoin R {x}, Subalgebra.fg_def.mpr ⟨_,Set.finite_singleton _,rfl⟩⟩, ?_⟩
    exact Algebra.subset_adjoin rfl)

@[instance_reducible]
def finStageBase : (finStageNet R S).Base (algebraMap R S) :=
  ofSubalgebrasBase _ _ _

end

section

variable (K L : Type) [Field K] [Field L] [Algebra K L]

structure FinFieldStage where
  field : IntermediateField K L
  finite : FiniteDimensional K field

instance : Preorder (FinFieldStage K L) := Preorder.lift FinFieldStage.field

instance : Nonempty (FinFieldStage K L) := ⟨⊥, inferInstance⟩

instance : IsDirectedOrder (FinFieldStage K L) where
  directed i j := by
    have := i.finite
    have := j.finite
    exact ⟨⟨i.field ⊔ j.field, inferInstance⟩,
      show i.field ≤ _ ⊔ j.field from le_sup_left, show j.field ≤ i.field ⊔ _ from le_sup_right⟩

variable [Algebra.IsAlgebraic K L]

open IntermediateField in
@[instance_reducible]
def finFieldNet : RingNet (FinFieldStage K L) L :=
  ofSubalgebras (fun i => i.field.toSubalgebra) (fun _ _ h => h) (fun x =>
    ⟨⟨K⟮x⟯, adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩,
      mem_adjoin_simple_self _ _⟩)

@[instance_reducible]
def finFieldBase : (finFieldNet K L).Base (algebraMap K L) :=
  ofSubalgebrasBase _ _ _

end

end RingNet

section

variable (R) [Algebra R S]

lemma Sch.descend_fg (X : Sch S) (hx : X.FP) :
    ∃ A : Subalgebra R S, A.FG ∧
      ∃ X₀ : Sch A, X₀.FP ∧ Nonempty (X₀.bc (algebraMap A S) ≅ X) := by
  obtain ⟨i,h⟩ := (RingNet.finStageNet R S).descend_obj X hx
  exact ⟨i.subalg,i.fg,h⟩

lemma GS.descend_fg (G : GS S) (hg : G.space.FP) :
    ∃ A : Subalgebra R S, A.FG ∧
      ∃ G₀ : GS A, G₀.space.FP ∧ Nonempty (G₀.bc (algebraMap A S) ≅ G) := by
  obtain ⟨i,h⟩ := (RingNet.finStageNet R S).descend_group G hg
  exact ⟨i.subalg,i.fg,h⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

variable (K) in
lemma Sch.descend_finite (X : Sch L)
    [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ X₀ : Sch F, X₀.FP ∧ Nonempty (X₀.bc (algebraMap F L) ≅ X) := by
  obtain ⟨i,h⟩ := (RingNet.finFieldNet K L).descend_obj X (fp_of_ft X)
  exact ⟨i.field,i.finite,h⟩

namespace GS

lemma space_fp_of_finiteType (G : GS R) [G.FiniteType] [IsNoetherianRing R] : G.space.FP := by
  obtain ⟨_,_⟩ := FiniteType.onModel G G.model
  exact Sch.fp_of_ft G.space

lemma finiteType_of_space_fp (G : GS R) (h : G.space.FP) : G.FiniteType where
  exists_model :=
    have := h.lfp
    ⟨G.space.model, inferInstance,h.qc⟩

variable (K) in
lemma descend_finite (G : GS L) [G.FiniteType] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ G₀ : GS F, G₀.FiniteType ∧ Nonempty (G₀.bc (algebraMap F L) ≅ G) := by
  obtain ⟨i,G₀,h,e⟩ := (RingNet.finFieldNet K L).descend_group G G.space_fp_of_finiteType
  exact ⟨i.field,i.finite,G₀,G₀.finiteType_of_space_fp h,e⟩

end GS

lemma Sch.exists_hom_finite {F : IntermediateField K L} [hF : FiniteDimensional K F]
    {X Y : Sch F}
    [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom]
    [LocallyOfFiniteType Y.scheme.hom] (u : X.HomOver Y L) :
    ∃ F' : IntermediateField K L, FiniteDimensional K F' ∧
      ∃ h : F ≤ F',
      ∃ v : X.bc (IntermediateField.inclusion h).toRingHom ⟶
        Y.bc (IntermediateField.inclusion h).toRingHom,
      v.bc (algebraMap F' L) = u := by
  have := (fp_of_ft X).qs
  obtain ⟨i,v,hv⟩ := ((RingNet.finFieldNet K L).tailBase ⟨F,hF⟩).exists_hom (R := F)
    (X := X) (Y := Y) u
  exact ⟨i.val.field,i.val.finite,i.le,v,hv⟩

lemma Sch.exists_hom_finite_base {X Y : Sch K}
    [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom]
    [LocallyOfFiniteType Y.scheme.hom] (u : X.HomOver Y L) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ v : X.HomOver Y F, v.extendOver L = u := by
  have := (fp_of_ft X).qs
  obtain ⟨i,v,hv⟩ := (RingNet.finFieldBase K L).exists_hom (X := X) (Y := Y) u
  exact ⟨i.field,i.finite,v,hv⟩

lemma GS.exists_hom_finite {F : IntermediateField K L} [hF : FiniteDimensional K F]
    {X Y : GS F} [X.FiniteType] [Y.FiniteType] (u : X.HomOver Y L) :
    ∃ F' : IntermediateField K L, FiniteDimensional K F' ∧
      ∃ h : F ≤ F',
      ∃ v : X.bc (IntermediateField.inclusion h).toRingHom ⟶
        Y.bc (IntermediateField.inclusion h).toRingHom,
      v.bc (algebraMap F' L) = u := by
  rcases X.space_fp_of_finiteType with ⟨⟩
  rcases Y.space_fp_of_finiteType with ⟨⟩
  obtain ⟨i,v,hv⟩ := ((RingNet.finFieldNet K L).tailBase ⟨F,hF⟩).exists_group_hom
    (R := F) (G := X) (H := Y) u
  exact ⟨i.val.field,i.val.finite,i.le,v,hv⟩

lemma GS.exists_hom_finite_base {X Y : GS K} [X.FiniteType] [Y.FiniteType]
    (u : X.HomOver Y L) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ v : X.HomOver Y F, v.extendOver L = u := by
  rcases X.space_fp_of_finiteType with ⟨⟩
  rcases Y.space_fp_of_finiteType with ⟨⟩
  obtain ⟨i,v,hv⟩ := (RingNet.finFieldBase K L).exists_group_hom (G := X) (H := Y) u
  exact ⟨i.field,i.finite,v,hv⟩

namespace RingNet

section

structure LocStage (M : Submonoid R) where
  val : R
  mem : val ∈ M

variable (M : Submonoid R)

instance : Preorder (LocStage M) where
  le i j := i.val ∣ j.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

instance : Nonempty (LocStage M) := ⟨1,M.one_mem⟩

instance : IsDirectedOrder (LocStage M) where
  directed i j :=
    ⟨⟨_,M.mul_mem i.mem j.mem⟩,dvd_mul_right _ _,dvd_mul_left _ _⟩

open IsLocalization

lemma unit_away {a b : R} (h : a ∣ b) :
    IsUnit (algebraMap R (Localization.Away b) a) := by
  exact isUnit_of_dvd_unit (map_dvd _ h) (Away.algebraMap_isUnit b)

def locMap {a b : R} (h : a ∣ b) :
    Localization.Away a →+* Localization.Away b :=
  Away.lift a (unit_away h)

lemma locMap_eq {a b : R} (h : a ∣ b) (r : R) :
    locMap h (algebraMap _ _ r) = algebraMap _ _ r :=
  Away.lift_eq _ _ _

variable (S) [Algebra R S] [IsLocalization M S]

def locι (a : R) (ha : a ∈ M) : Localization.Away a →+* S :=
  Away.lift a (map_units S (⟨a,ha⟩ : M))

lemma locι_eq (a : R) (ha : a ∈ M) (x : R) :
    locι S M a ha (algebraMap _ _ x) = algebraMap _ _ x :=
  Away.lift_eq _ _ _

lemma loc_inj (i : LocStage M) (x y : Localization.Away i.val)
    (h : locι S M i.val i.mem x = locι S M i.val i.mem y) :
    ∃ j : LocStage M, ∃ e : i.val ∣ j.val, locMap e x = locMap e y := by
  obtain ⟨a,b,d,hx,hy⟩ := surj₂ (Submonoid.powers i.val) _ x y
  have e : algebraMap R S a = algebraMap R S b := by
    rw [← locι_eq S M _ i.mem a, ← locι_eq S M _ i.mem b,
      ← hx, ← hy, map_mul,map_mul,h]
  obtain ⟨c,hc⟩ := (eq_iff_exists M S).mp e
  let j : LocStage M := ⟨_,M.mul_mem i.mem c.property⟩
  have hic : i.val ∣ j.val := dvd_mul_right _ _
  refine ⟨j,hic,?_⟩
  apply ((map_units _ d).map (locMap hic)).mul_right_cancel
  rw [← map_mul, ← map_mul, hx, hy, locMap_eq,locMap_eq]
  apply (unit_away (show c.val ∣ j.val from dvd_mul_left _ _)).mul_left_cancel
  rw [← map_mul, ← map_mul, hc]

@[instance_reducible]
def locNet : RingNet (LocStage M) S where
  obj i := Localization.Away i.val
  map h := locMap h
  ι i := locι S M i.val i.mem
  map_refl i := by
    apply ringHom_ext (Submonoid.powers i.val)
    ext1
    simp only [RingHom.comp_apply, locMap_eq, RingHom.id_apply]
  map_trans {i _ _} _ _ := by
    apply ringHom_ext (Submonoid.powers i.val)
    ext1
    simp only [RingHom.comp_apply, locMap_eq]
  ι_map {i _} _ := by
    apply ringHom_ext (Submonoid.powers i.val)
    ext1
    simp only [RingHom.comp_apply,locMap_eq,locι_eq]
  surj x := by
    obtain ⟨⟨y,a,ha⟩,e⟩ := IsLocalization.surj M x
    let d : Submonoid.powers a := ⟨a,Submonoid.mem_powers a⟩
    refine ⟨⟨a,ha⟩,mk' _ y d,?_⟩
    have h := congrArg (locι S M a ha) (mk'_spec (Localization.Away a) y d)
    rw [map_mul, locι_eq,locι_eq] at h
    exact (map_units S (⟨a,ha⟩ : M)).mul_right_cancel (h.trans e.symm)
  inj h := loc_inj S M _ _ _ h

@[instance_reducible]
def locBase : (locNet S M).Base (algebraMap R S) where
  of i := algebraMap R (Localization.Away i.val)
  map_of h := DFunLike.ext _ _ (locMap_eq h)
  ι_of i := DFunLike.ext _ _ (locι_eq S M _ i.mem)

end
end RingNet
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

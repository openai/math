module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl

/-!
# Square-zero logarithm

`G.sqLog I hI` identifies the kernel of reduction modulo a square-zero
ideal I with `I ⊗ G.Lie`, for a smooth group scheme G. `G.sqLogCoord` is
a coordinate, given by applying a linear form to the Lie factor. We relate
it to regular functions in affine charts through zero.
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory TensorProduct

namespace BSD.Common

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : R →+* B}
  {G H : GS R} {I : Ideal A} {J : Ideal B}

namespace GS

/-- Kernel of reduction modulo an ideal. -/
abbrev modKer (G : GS R) (f : R →+* A) (I : Ideal A) : AddSubgroup (G.pt f) :=
  (G.map (Ideal.Quotient.mk I) rfl).ker

lemma map_mem_modKer (i : A →+* B) (hi : i.comp f = g) (h : I ≤ J.comap i)
    {x : G.pt f} (hx : x ∈ G.modKer f I) :
    G.map i hi x ∈ G.modKer g J := by
  let k := Ideal.quotientMap J i h
  have he : k.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp i := rfl
  have w : k.comp ((Ideal.Quotient.mk I).comp f) = (Ideal.Quotient.mk J).comp g := by
    rw [← RingHom.comp_assoc, he, RingHom.comp_assoc, hi]
  change G.map (Ideal.Quotient.mk I) rfl x = 0 at hx
  change G.map _ _ _ = 0
  rw [map_map, ← G.map_map_eq (hj := w) (hi := rfl) he, hx, map_zero]

lemma NatHom.app_mem_modKer (u : G ⟶ H) {x : G.pt f} (hx : x ∈ G.modKer f I) :
    u.app f x ∈ H.modKer f I := by
  change G.map (Ideal.Quotient.mk I) rfl x = 0 at hx
  change H.map _ _ _ = 0
  rw [← u.naturality, hx, map_zero]

open Sch (Split)

def realizeHom (G : GS R) (f : R →+* A) (hI : I^2 = ⊥) :
    G.space.Split (0 : G.pt f) I →+ G.modKer f I where
  toFun v := ⟨Split.realize hI v,
    (Split.reduce_realize hI (.quotient _ hI) Ideal.mk_ker rfl v).trans
      (map_zero (G.map _ _))⟩
  map_zero' := Subtype.ext (Split.realize_zero (X := G.space) (x := (0 : G.pt f)) hI)
  map_add' v w := Subtype.ext (show G.map _ _ (v+w).gval = _ from by
    rw [Split.add_gval', map_add]; rfl)

lemma bijective_realizeHom (G : GS R) (f : R →+* A) (hI : I^2 = ⊥) :
    Function.Bijective (G.realizeHom f hI) where
  left v w e := by
    have k := congrArg Subtype.val e
    exact Split.realize_injective hI k
  right x := by
    obtain ⟨v,h⟩ := (Split.range_realize (X := G.space) (x := (0 : G.pt f)) hI (.quotient _ hI)
      Ideal.mk_ker rfl x.val).mpr (show G.map _ _ x.val = G.map _ _ 0 from by rw [map_zero]; exact x.property)
    exact ⟨v,Subtype.ext h⟩

variable (G) [Algebra R A] [G.IsSmooth]

open AlgebraicGeometry

lemma smooth_space_hom : Smooth G.space.scheme.hom :=
  inferInstanceAs (Smooth G.scheme.hom)

/-- Tangent vectors at zero with coefficients as a tensor product with Lie. -/
def lieSplitEquiv (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    (M ⊗[R] G.Lie) ≃ₗ[A] G.space.Split (0 : G.pts A) M :=
  have := G.smooth_space_hom
  (AlgebraTensorModule.cancelBaseChange R A A M G.Lie).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl A M)
      ((G.isBaseChange_lieExtend A).equiv ≪≫ₗ (G.tangentLie (0 : G.pts A)).symm) ≪≫ₗ
    LinearEquiv.ofBijective _ (G.space.bijective_tangentTensor _ M)

lemma lieSplitEquiv_tmul {M : Type} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] (m : M) (w : G.Lie) :
    G.lieSplitEquiv A M (m ⊗ₜ w) =
      Split.post (LinearMap.toSpanSingleton A M m)
        ((G.tangentLie (0 : G.pts A)).symm (G.lieExtend A w)) := by
  simp [lieSplitEquiv, IsBaseChange.equiv_tmul, Sch.tangentTensor_tmul]

abbrev reductionKernel (G : GS R) (I : Ideal A) : AddSubgroup (G.pts A) :=
  G.modKer (algebraMap R A) I

/-- Square-zero logarithm. -/
def sqLog (I : Ideal A) (hI : I^2 = ⊥) :
    G.reductionKernel I ≃+ (I ⊗[R] G.Lie) :=
  ((G.lieSplitEquiv A I).toAddEquiv.trans
    (AddEquiv.ofBijective _ (G.bijective_realizeHom _ hI))).symm

lemma sqLog_symm_val (hI : I^2 = ⊥) (t : I ⊗[R] G.Lie) :
    ((G.sqLog I hI).symm t).val = Split.realize hI (G.lieSplitEquiv A I t) := rfl

lemma realize_sqLog (hI : I^2 = ⊥) (x : G.reductionKernel I) :
    Split.realize hI (G.lieSplitEquiv A I (G.sqLog I hI x)) = x.val := by
  rw [← sqLog_symm_val, AddEquiv.symm_apply_apply]

end GS

variable [Algebra R A]

namespace DualNum

/-- Evaluate a dual number in a square-zero ideal. -/
def evalSq (R : Type) [CommRing R] [Algebra R A] (hI : I^2 = ⊥) (m : I) :
    DualNumber R →+* A :=
  (SplitSq.realize hI).comp ((SplitSq.map (LinearMap.toSpanSingleton A I m)).comp
    (DualNum.map (algebraMap R A)))

lemma evalSq_apply (hI : I^2 = ⊥) (m : I) (x : DualNumber R) :
    evalSq R hI m x = algebraMap R A x.fst + algebraMap R A x.snd * (m : A) := rfl

variable (R)

lemma evalSq_comp (hI : I^2 = ⊥) (m : I) :
    (evalSq R hI m).comp (algebraMap R _) = algebraMap R A := by
  ext; simp [evalSq_apply]

end DualNum

namespace GS

open Sch (Split)

variable (G) [G.IsSmooth] (hI : I^2 = ⊥)

lemma sqLog_symm_tmul (m : I) (w : G.Lie) :
    ((G.sqLog I hI).symm (m ⊗ₜ w)).val =
      G.map _ (DualNum.evalSq_comp R hI m) w.val := by
  rw [sqLog_symm_val, lieSplitEquiv_tmul]
  change G.map _ (SplitSq.realize_incl hI (algebraMap R A)) (Split.gval _) = _
  rw [Split.post_gval, tangentLie_zero_symm_gval]
  have hw : (G.lieExtend A w).val =
      G.map _ (lieMap_triangle (f := .id R) (g := algebraMap R A) (algebraMap R A) rfl) w.val := rfl
  rw [hw, map_map, map_map]
  rfl

/-- Equivariant under morphisms. -/
lemma sqLog_naturality [H.IsSmooth] (u : G ⟶ H) (x : G.reductionKernel I) :
    H.sqLog I hI ⟨u.app _ x.val, u.app_mem_modKer x.property⟩ =
      u.lie.lTensor I (G.sqLog I hI x) := by
  obtain ⟨t,rfl⟩ := (G.sqLog I hI).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  apply (H.sqLog I hI).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Subtype.ext
  induction t with
  | add _ _ h k =>
    simp only [map_add, AddSubgroup.coe_add] at *
    rw [h,k]
  | tmul m w =>
    simp only [LinearMap.lTensor_tmul, sqLog_symm_tmul]
    exact u.naturality _ _ _

section

variable [Algebra R B] (i : A →ₐ[R] B) (h : I ≤ J.comap i)

/-- Restriction to ideals. -/
def idealMap (i : A →ₐ[R] B) (h : I ≤ J.comap i) : I →ₗ[R] J where
  toFun x := ⟨i x, h x.property⟩
  map_add' _ _ := Subtype.ext (map_add i _ _)
  map_smul' _ _ := Subtype.ext (map_smul i _ _)

omit [G.IsSmooth] in
include h in
lemma mapPts_mem_reductionKernel (x : G.reductionKernel I) :
    G.mapPts i x.val ∈ G.reductionKernel J :=
  map_mem_modKer _ i.comp_algebraMap h x.property

lemma sqLog_map (hJ : J^2 = ⊥) (x : G.reductionKernel I) :
    G.sqLog J hJ ⟨G.mapPts i x.val, G.mapPts_mem_reductionKernel i h x⟩ =
      (idealMap i h).rTensor G.Lie (G.sqLog I hI x) := by
  obtain ⟨t,rfl⟩ := (G.sqLog I hI).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  apply (G.sqLog J hJ).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Subtype.ext
  induction t with
  | add _ _ h k =>
    simp only [map_add, AddSubgroup.coe_add] at *
    rw [h,k]
  | tmul m w =>
    simp only [LinearMap.rTensor_tmul, sqLog_symm_tmul, mapPts, map_map]
    apply map_congr
    apply RingHom.ext
    intro z
    simp [DualNum.evalSq_apply, idealMap]

end

/-- Coordinate of the square-zero logarithm. -/
def sqLogCoord (I : Ideal A) (hI : I^2 = ⊥) (L : G.Lie →ₗ[R] R) :
    G.reductionKernel I →+ I :=
  ((TensorProduct.rid R I).toLinearMap.comp (L.lTensor I)).toAddMonoidHom.comp (G.sqLog I hI).toAddMonoidHom

lemma sqLogCoord_apply (L : G.Lie →ₗ[R] R) (x : G.reductionKernel I) :
    G.sqLogCoord I hI L x = TensorProduct.rid R I (L.lTensor I (G.sqLog I hI x)) := rfl

lemma sqLogCoord_naturality [H.IsSmooth] (u : G ⟶ H) (L : H.Lie →ₗ[R] R)
    (x : G.reductionKernel I) :
    H.sqLogCoord I hI L ⟨u.app _ x.val, u.app_mem_modKer x.property⟩ =
      G.sqLogCoord I hI (L.comp u.lie) x := by
  rw [sqLogCoord_apply, sqLogCoord_apply, G.sqLog_naturality]
  induction (G.sqLog I hI x) with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul => simp

lemma sqLogCoord_map [Algebra R B] (i : A →ₐ[R] B) (h : I ≤ J.comap i)
    (hJ : J^2 = ⊥) (L : G.Lie →ₗ[R] R) (x : G.reductionKernel I) :
    G.sqLogCoord J hJ L ⟨G.mapPts i x.val, G.mapPts_mem_reductionKernel i h x⟩ =
      idealMap i h (G.sqLogCoord I hI L x) := by
  rw [sqLogCoord_apply, sqLogCoord_apply, G.sqLog_map hI i h]
  induction (G.sqLog I hI x) with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul => simp

end GS

namespace Sch.AffChart

variable (c : G.space.AffChart)

lemma contains_reductionKernel (h : c.contains (0 : G.pt (.id R))) (hI : I^2 = ⊥)
    (x : G.reductionKernel I) : c.contains x.val := by
  apply c.contains_of_nilSurj (SqZero.quotient _ hI).nilSurj rfl
  have e : G.space.map (Ideal.Quotient.mk I) rfl x.val = (0 : G.pt _) := x.property
  rw [e]
  exact c.contains_zero h _

variable [G.IsSmooth]

lemma dsplit_lieSplitEquiv
    {M : Type} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    (h : c.contains (0 : G.pt (.id R))) (s : c.S) (t : M ⊗[R] G.Lie) :
    c.dsplit (c.contains_zero h (algebraMap R A)) s (G.lieSplitEquiv A M t) =
      TensorProduct.rid R M ((c.dlie h s).lTensor M t) := by
  induction t with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul m w =>
    rw [G.lieSplitEquiv_tmul, c.dsplit_post, LinearMap.toSpanSingleton_apply,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    change c.dlieAt (c.contains_zero h (algebraMap R A)) s (G.lieBaseChange _ w) • m = _
    rw [c.dlie_baseChange h, IsScalarTower.algebraMap_smul]

/-- A coordinate of the logarithm can be computed using a regular function
with that differential. -/
lemma sqLogCoord_dlie (h : c.contains (0 : G.pt (.id R))) (s : c.S)
    (hI : I^2 = ⊥) (x : G.reductionKernel I) :
    (G.sqLogCoord I hI (c.dlie h s) x).val =
      c.coord s x.val - c.coord s (0 : G.pts A) := by
  rw [← G.realize_sqLog hI x, c.coord_realize hI (c.contains_zero h _),
    add_sub_cancel_left, c.dsplit_lieSplitEquiv h]
  rfl

end Sch.AffChart

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

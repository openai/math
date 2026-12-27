module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc

/-!
# Finite-free schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace BSD.Common

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]

namespace Sch
variable {X Y : Sch R}

/-- Affine with finite-free coordinate ring. -/
class FiniteFree (X : Sch R) : Prop extends Aff X where
  finite (X) : Module.Finite R X.Func
  free (X) : Module.Free R X.Func

attribute [instance] FiniteFree.finite FiniteFree.free

/-- Order: module rank of the coordinate ring. -/
def finOrder (X : Sch R) : ℕ := Module.finrank R X.Func


lemma of_coord [Algebra R S] [Module.Finite R S] [Module.Free R S] [X.Aff]
    (e : X.Func ≃ₐ[R] S) : X.FiniteFree :=
  ⟨.equiv e.symm.toLinearEquiv, .of_equiv e.symm.toLinearEquiv⟩

lemma FiniteFree.of_iso (e : X ≅ Y) [Y.FiniteFree] : X.FiniteFree :=
  have := Aff.of_iso e
  of_coord (funcEquiv e).symm

lemma finOrder_eq (e : X ≅ Y) : X.finOrder = Y.finOrder :=
  (funcEquiv e).toLinearEquiv.finrank_eq.symm

lemma Univ.finiteFree [Algebra R S] [Module.Finite R S] [Module.Free R S]
    {x : X.pts S} (h : Univ x) : X.FiniteFree :=
  have := h.aff
  of_coord h.algEquiv

lemma Univ.finOrder [Algebra R S] {x : X.pts S} (h : Univ x) :
    X.finOrder = Module.finrank R S := h.algEquiv.toLinearEquiv.finrank_eq

instance (X : Sch R) [X.FiniteFree] (a : R →+* S) : (X.bc a).FiniteFree :=
  letI := a.toAlgebra
  of_coord (X.tensorFuncBc S).symm

lemma finOrder_bc (X : Sch R) [X.FiniteFree] [Nontrivial S] (a : R →+* S) :
    (X.bc a).finOrder = X.finOrder :=
  have := a.domain_nontrivial
  letI := a.toAlgebra
  (X.tensorFuncBc S).symm.toLinearEquiv.finrank_eq.trans Module.finrank_baseChange

lemma trivial_univ (R : Type) [CommRing R] : (trivial R).Univ (a := algebraMap R R) ⟨⟩ :=
  univ_iff.mpr fun b => ⟨fun {i j} _ => Subtype.ext (i.property.trans j.property.symm),
    fun _ => ⟨⟨b,rfl⟩,rfl⟩⟩

instance : (trivial R).FiniteFree := (trivial_univ R).finiteFree

@[simp] lemma finOrder_trivial [Nontrivial R] : (trivial R).finOrder = 1 :=
  (trivial_univ R).finOrder.trans (Module.finrank_self R)

instance [X.FiniteFree] [Y.FiniteFree] : (X.prod Y).FiniteFree :=
  of_coord (prodFuncEquiv X Y)

lemma finOrder_prod [Nontrivial R] (X Y : Sch R) [X.FiniteFree] [Y.FiniteFree] :
    (X.prod Y).finOrder = X.finOrder * Y.finOrder :=
  (prodFuncEquiv X Y).toLinearEquiv.finrank_eq.trans Module.finrank_tensorProduct

lemma finite_scheme_iff (X : Sch R) [X.Aff] :
    IsFinite X.scheme.hom ↔ Module.Finite R X.Func :=
  (prop_func X @IsFinite).trans ((IsFinite.SpecMap_iff _).trans RingHom.finite_algebraMap)

lemma flat_scheme_iff (X : Sch R) [X.Aff] :
    Flat X.scheme.hom ↔ Module.Flat R X.Func :=
  (prop_func X @Flat).trans (Flat.SpecMap_iff.trans RingHom.flat_algebraMap_iff)

lemma Aff.of_finite (h : IsFinite X.scheme.hom) : X.Aff :=
  ⟨isAffine_of_isAffineHom X.scheme.hom⟩

lemma FiniteFree.isFinite (X : Sch R) [X.FiniteFree] : IsFinite X.scheme.hom :=
  (finite_scheme_iff X).mpr inferInstance

lemma FiniteFree.flat (X : Sch R) [X.FiniteFree] : Flat X.scheme.hom :=
  (flat_scheme_iff X).mpr inferInstance

lemma of_finite_flat [IsLocalRing R] (h : IsFinite X.scheme.hom) (k : Flat X.scheme.hom) :
    X.FiniteFree :=
  have := Aff.of_finite h
  have := (finite_scheme_iff X).mp h
  have := (flat_scheme_iff X).mp k
  ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

lemma finiteFree_iff_finite (X : Sch K) : X.FiniteFree ↔ IsFinite X.scheme.hom :=
  ⟨fun _ => FiniteFree.isFinite _, fun h =>
    have := Aff.of_finite h
    ⟨(finite_scheme_iff X).mp h, inferInstance⟩⟩

lemma isClosedImmersion_of_mono [X.FiniteFree] [IsSeparated Y.scheme.hom]
    (f : X ⟶ Y) [h : Mono f] : IsClosedImmersion f.scheme.left :=
  have : IsFinite (f.scheme.left ≫ Y.scheme.hom) := by rw [Over.w]; exact FiniteFree.isFinite X
  (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨IsFinite.of_comp _ Y.scheme.hom, (mono_scheme_iff f).mpr h⟩

lemma spec_closedImmersion_iff {R S : CommRingCat.{0}} (f : R ⟶ S) :
    IsClosedImmersion (Spec.map f) ↔ Function.Surjective f := by
  refine ⟨fun _ x => ?_, IsClosedImmersion.spec_of_surjective f⟩
  obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).2 x
  obtain ⟨z,rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2 y
  exact ⟨_, ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f).symm z⟩

lemma isClosedImmersion_iff [X.Aff] [Y.Aff] (f : X ⟶ Y) :
    IsClosedImmersion f.scheme.left ↔ Function.Surjective f.pullFun :=
  (prop_pullFun f @IsClosedImmersion).trans
    (spec_closedImmersion_iff _)

lemma isIso_of_pullFun_bijective [X.Aff] [Y.Aff] (f : X ⟶ Y)
    (h : Function.Bijective f.pullFun) : IsIso f := by
  let e := AlgEquiv.ofBijective _ h
  refine ⟨ofPullFun e.symm.toAlgHom, ?_, ?_⟩ <;> apply pullFun_injective <;>
    ext <;> rw [pullFun_comp, pullFun_ofPullFun, pullFun_id]
  · exact e.apply_symm_apply _
  · exact e.symm_apply_apply _

variable [X.FiniteFree]

lemma pullFun_surjective_of_mono [Y.Aff] (f : X ⟶ Y) [Mono f] :
    Function.Surjective f.pullFun :=
  have := Aff.scheme Y
  (isClosedImmersion_iff f).mp (isClosedImmersion_of_mono f)

variable [Y.FiniteFree] [Nontrivial R]

lemma finOrder_le_of_mono (f : X ⟶ Y) [Mono f] :
    X.finOrder ≤ Y.finOrder :=
  LinearMap.finrank_le_finrank_of_surjective (f := f.pullFun.toLinearMap)
    (pullFun_surjective_of_mono f)

omit [Nontrivial R] in
lemma isIso_of_finOrder_le (f : X ⟶ Y) [Mono f] (h : Y.finOrder ≤ X.finOrder) : IsIso f :=
  isIso_of_pullFun_bijective f (OrzechProperty.bijective_of_surjective_of_finrank_le
    f.pullFun.toLinearMap (pullFun_surjective_of_mono f) h)

end Sch

namespace GS
open Limits

abbrev FiniteFree (G : GS R) := G.space.FiniteFree
abbrev finOrder (G : GS R) := G.space.finOrder

variable {G H : GS R}

lemma finiteFree_iso (e : G ≅ H) [H.FiniteFree] : G.FiniteFree :=
  Sch.FiniteFree.of_iso ((forgetSpace R).mapIso e)

lemma finOrder_eq (e : G ≅ H) : G.finOrder = H.finOrder :=
  Sch.finOrder_eq ((forgetSpace R).mapIso e)

instance : (trivial R).FiniteFree := inferInstanceAs (Sch.trivial R).FiniteFree

@[simp] lemma finOrder_trivial [Nontrivial R] : (trivial R).finOrder = 1 :=
  Sch.finOrder_trivial

lemma of_finite_flat [IsLocalRing R] (h : IsFinite G.scheme.hom) (k : Flat G.scheme.hom) :
    G.FiniteFree :=
  Sch.of_finite_flat h k

lemma finiteFree_iff_finite (G : GS K) : G.FiniteFree ↔ IsFinite G.scheme.hom :=
  Sch.finiteFree_iff_finite _

lemma mono_forget_iff (f : G ⟶ H) : Mono f.space ↔ Mono f :=
  (Sch.mono_iff_app f.space).trans (mono_iff_app f).symm

section
variable [G.FiniteFree]

instance (p : R →+* S) : (G.bc p).FiniteFree :=
  inferInstanceAs (G.space.bc p).FiniteFree

lemma finOrder_bc (G : GS R) [G.FiniteFree] [Nontrivial S] (p : R →+* S) :
    (G.bc p).finOrder = G.finOrder :=
  G.space.finOrder_bc p

lemma finiteFree_separated : G.Separated :=
  have : IsFinite G.scheme.hom := Sch.FiniteFree.isFinite G.space
  ⟨G.model, inferInstanceAs (IsSeparated G.scheme.hom)⟩

lemma finOrder_pos [Nontrivial R] (G : GS R) [G.FiniteFree] : 0 < G.finOrder :=
  (Module.finrank_pos_iff_of_free R G.Func).mpr (G.eval (0 : G.pts R)).domain_nontrivial

lemma pullFun_surjective_of_mono [H.Aff] (f : G ⟶ H) [Mono f] :
    Function.Surjective f.pullFun :=
  have := (mono_forget_iff f).mpr inferInstance
  Sch.pullFun_surjective_of_mono f.space

lemma isClosedImmersion_of_mono [H.Separated] (f : G ⟶ H) [Mono f] :
    IsClosedImmersion f.scheme.left :=
  have := (mono_forget_iff f).mpr inferInstance
  have : IsSeparated H.space.scheme.hom := inferInstanceAs (IsSeparated H.scheme.hom)
  Sch.isClosedImmersion_of_mono f.space

variable [H.FiniteFree]

instance : (G.prod H).FiniteFree :=
  inferInstanceAs (G.space.prod H.space).FiniteFree

lemma finOrder_prod [Nontrivial R] (G H : GS R) [G.FiniteFree] [H.FiniteFree] :
    (G.prod H).finOrder = G.finOrder * H.finOrder :=
  Sch.finOrder_prod G.space H.space

lemma finOrder_le_of_mono [Nontrivial R] (f : G ⟶ H) [Mono f] :
    G.finOrder ≤ H.finOrder :=
  have := (mono_forget_iff f).mpr inferInstance
  Sch.finOrder_le_of_mono f.space

lemma isIso_of_finOrder_le (f : G ⟶ H) [Mono f] (h : H.finOrder ≤ G.finOrder) : IsIso f :=
  have := (mono_forget_iff f).mpr inferInstance
  (isIso_iff_app f).mpr ((Sch.isIso_iff_app f.space).mp (Sch.isIso_of_finOrder_le _ h))

lemma isZero_of_finOrder_le [Nontrivial R] (h : G.finOrder ≤ 1) : IsZero G := by
  have : Mono (0 : trivial R ⟶ G) := (isZero_trivial R).mono _
  have := isIso_of_finOrder_le (0 : trivial R ⟶ G) ((finOrder_trivial (R := R)).symm ▸ h)
  exact (isZero_trivial R).of_iso (asIso (0 : trivial R ⟶ G)).symm

end

lemma isClosedImmersion_kerι [H.Separated] (f : G ⟶ H) :
    IsClosedImmersion (kerι f).scheme.left := by
  have : Mono (0 : trivial R ⟶ H) := (isZero_trivial R).mono _
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (kerSquare f).scheme.flip (isClosedImmersion_of_mono (0 : trivial R ⟶ H))

section
variable {G H : GS K} [G.FiniteFree]

lemma finiteFree_ker [H.Separated] (f : G ⟶ H) : (ker f).FiniteFree := by
  have := isClosedImmersion_kerι f
  have : IsFinite G.scheme.hom := Sch.FiniteFree.isFinite _
  exact (finiteFree_iff_finite _).mpr
    ((Over.w (kerι f).scheme) ▸
      (inferInstanceAs (IsFinite ((kerι f).scheme.left ≫ G.scheme.hom))))

instance [H.FiniteFree] (f : G ⟶ H) : (ker f).FiniteFree :=
  have := finiteFree_separated (G := H)
  finiteFree_ker f

end

lemma finiteFree_ker_of_finite_flat [IsLocalRing R] (f : G ⟶ H)
    (h : IsFinite f.scheme.left) (k : Flat f.scheme.left) : (ker f).FiniteFree := by
  have hf : IsFinite (0 : ker f ⟶ trivial R).scheme.left :=
    MorphismProperty.of_isPullback (P := @IsFinite) (kerSquare f).scheme h
  have hk : Flat (0 : ker f ⟶ trivial R).scheme.left :=
    MorphismProperty.of_isPullback (P := @Flat) (kerSquare f).scheme k
  have : IsFinite (trivial R).scheme.hom := Sch.FiniteFree.isFinite _
  have : Flat (trivial R).scheme.hom := Sch.FiniteFree.flat _
  apply of_finite_flat <;> rw [← Over.w (0 : ker f ⟶ trivial R).scheme] <;> infer_instance

lemma finiteFree_ker_of_finite {G H : GS K} (f : G ⟶ H)
    (h : IsFinite f.scheme.left) : (ker f).FiniteFree := by
  have hf : IsFinite (0 : ker f ⟶ trivial K).scheme.left :=
    MorphismProperty.of_isPullback (P := @IsFinite) (kerSquare f).scheme h
  have : IsFinite (trivial K).scheme.hom := Sch.FiniteFree.isFinite _
  rw [finiteFree_iff_finite, ← Over.w (0 : ker f ⟶ trivial K).scheme]
  infer_instance

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

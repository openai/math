module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Specialization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CyclicInertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteResult
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tate specialization

Specialization through a Néron model identifies the ℓ-adic Tate module
of the neutral special fiber with inertia invariants of the Tate module
of A, compatibly with Frobenius and with endomorphisms.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory Function
open scoped TensorProduct

namespace BSD.Common

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

namespace GS

variable {k : Type} [Field k] (G : GS k)

lemma tp_injective (p : Nat.Primes) :
    Injective (TensorProduct.mk ℤ_[p] ℚ_[p] (G.Tp p) 1) := by
  intro x y h
  obtain ⟨d,hd⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ_[p]) h
  exact smul_right_injective _ (nonZeroDivisors.ne_zero d.prop) hd

variable [G.IsSmooth] [G.FiniteType]

lemma neutralι_onTp (p : Nat.Primes) :
    Bijective (G.neutralι.onTp p) := by
  let f := G.neutralι.onPts (AlgebraicClosure k)
  have hi : Injective f := G.neutralι_injective _
  have : Finite (_ ⧸ f.range) := G.neutralι_finite_quotient _
  refine ⟨Tate.map_injective f hi,fun y => ?_⟩
  have ex : Function.Exact f (QuotientAddGroup.mk' f.range) :=
    fun _ => QuotientAddGroup.eq_zero_iff _
  exact (Tate.map_exact f _ hi ex y).mp (Subsingleton.elim _ _)

lemma neutralι_onVp (p : Nat.Primes) :
    Bijective (G.neutralι.onVp p) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap _ (G.neutralι_onTp p).1,
   LinearMap.lTensor_surjective _ (G.neutralι_onTp p).2⟩

end GS

namespace AV

open GS

variable (A B : AV F) (p : Nat.Primes) [NeZero (p.val : LocalRes F)]

def specializeTp : Tate p A.inertiaPts ≃ₗ[ℤ_[p]] A.special.Tp p :=
  LinearEquiv.ofBijective (Tate.map A.specialize) (Tate.map_bijective _ (fun n =>
    A.bijective_ntors_specialize _ (by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _))))

def spTp : A.special.Tp p →ₗ[ℤ_[p]] A.Tp p :=
  (Tate.map A.inertiaPts.subtype) ∘ₗ (A.specializeTp p).symm.toLinearMap

lemma spTp_apply (x : Tate p A.inertiaPts) :
    A.spTp p (A.specializeTp p x) = Tate.map A.inertiaPts.subtype x := by
  simp [spTp]

lemma spTp_injective : Injective (A.spTp p) :=
  (Tate.map_injective _ A.inertiaPts.subtype_injective).comp (A.specializeTp p).symm.injective

lemma spTp_range : LinearMap.range (A.spTp p) = inertiaSpace (A.ρT p) (localInertia F) := by
  ext x
  rw [mem_inertiaSpace]
  constructor
  · rintro ⟨y,rfl⟩ σ hσ
    obtain ⟨z,rfl⟩ := (A.specializeTp p).surjective y
    rw [spTp_apply]
    exact Tate.ext fun n => (z n).property σ hσ
  · intro h
    let z : Tate p A.inertiaPts :=
      ⟨fun n => ⟨x n, fun σ hσ => DFunLike.congr_fun (h σ hσ) n⟩,
        Subtype.ext x.apply_zero, fun n => Subtype.ext (x.step n)⟩
    exact ⟨_,A.spTp_apply p z⟩

lemma spTp_arith (x : A.special.Tp p) :
    A.spTp p (A.special.ρT p (ffArith _) x) =
      A.ρT p (localFrob F) (A.spTp p x) := by
  obtain ⟨z,rfl⟩ := (A.specializeTp p).surjective x
  let y := Tate.map (DistribSMul.toAddMonoidHom _ (localFrob F)) z
  let := Fintype.ofFinite (LocalRes F)
  have h : A.specializeTp p y =
      A.special.ρT p (ffArith _) (A.specializeTp p z) :=
    Tate.ext (fun n => A.specialize_frob (z n))
  rw [← h, spTp_apply, spTp_apply]
  rfl

lemma spTp_natural (f : A.toGS ⟶ B.toGS) (x : A.special.Tp p) :
    B.spTp p ((A.specialMap B f).onTp p x) = f.onTp p (A.spTp p x) := by
  obtain ⟨z,rfl⟩ := (A.specializeTp p).surjective x
  have h : B.specializeTp p (Tate.map f.onInertiaPts z) =
      (A.specialMap B f).onTp p (A.specializeTp p z) :=
    Tate.ext (fun n => A.specialize_naturality B f (z n))
  rw [← h, spTp_apply, spTp_apply]
  rfl

def spVp : A.special.Vp p →ₗ[ℚ_[p]] A.Vp p :=
  (A.spTp p).baseChange ℚ_[p]

lemma spVp_tmul (a : ℚ_[p]) (x : A.special.Tp p) :
    A.spVp p (a ⊗ₜ x) = a ⊗ₜ A.spTp p x := rfl

lemma spVp_injective : Injective (A.spVp p) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (A.spTp_injective p)

lemma spVp_range : LinearMap.range (A.spVp p) = inertiaSpace (A.ρV p) (localInertia F) := by
  ext x
  rw [mem_inertiaSpace]
  constructor
  · rintro ⟨y,rfl⟩ σ hσ
    induction y using _root_.TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    | tmul a z =>
      have h : A.spTp p z ∈ inertiaSpace (A.ρT p) (localInertia F) := by
        rw [← spTp_range]; exact ⟨_,rfl⟩
      rw [spVp_tmul,ρV_tmul,(mem_inertiaSpace ..).mp h _ hσ]
  · intro h
    obtain ⟨⟨y,d⟩,eq⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[p])
      (TensorProduct.mk ℤ_[p] ℚ_[p] (A.Tp p) 1) x
    let c := algebraMap ℤ_[p] ℚ_[p] d
    have ne : c ≠ 0 := (IsLocalization.map_units ℚ_[p] d).ne_zero
    have e : c • x = (1 : ℚ_[p]) ⊗ₜ y :=
      (algebraMap_smul ℚ_[p] _ _).trans eq
    have hy : y ∈ LinearMap.range (A.spTp p) := by
      rw [spTp_range,mem_inertiaSpace]
      intro σ hσ
      apply A.tp_injective p
      rw [TensorProduct.mk_apply, TensorProduct.mk_apply, ← ρV_tmul,
        ← e,map_smul,h _ hσ]
    obtain ⟨z,rfl⟩ := hy
    refine ⟨c⁻¹ • ((1:ℚ_[p]) ⊗ₜ z),?_⟩
    rw [map_smul,spVp_tmul, ← e,inv_smul_smul₀ ne]

lemma spVp_arith (x : A.special.Vp p) :
    A.spVp p (A.special.ρV p (ffArith _) x) =
      A.ρV p (localFrob F) (A.spVp p x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul => rw [ρV_tmul,spVp_tmul,spVp_tmul,ρV_tmul,spTp_arith]

lemma spVp_natural (f : A.toGS ⟶ B.toGS) (x : A.special.Vp p) :
    B.spVp p ((A.specialMap B f).onVp p x) = f.onVp p (A.spVp p x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul => rw [onVp_tmul,spVp_tmul,spVp_tmul,onVp_tmul,spTp_natural]

end AV

namespace AV

open GS

variable (A : AV F)

/-- Realizing a finite-field Tate module as the inertia invariants. -/
structure SpecialRealization (X : GS (LocalRes F)) (sp : End A.toGS → End X)
    (p : Nat.Primes) where
  map : X.Vp p →ₗ[ℚ_[p]] A.Vp p
  injective : Injective map
  range_eq : LinearMap.range map = inertiaSpace (A.ρV p) (localInertia F)
  arith (x) : map (X.ρV p (ffArith _) x) = A.ρV p (localFrob F) (map x)
  comm (f : End A.toGS) (x) : map (onVpEnd p (sp f) x) = onVpEnd p f (map x)


def specialEndo (f : End A.toGS) : End A.special := A.specialMap A f

def neutralEndo (f : End A.toGS) : End A.special.neutral :=
  neutralMap (A.specialEndo f)

section

variable (p : Nat.Primes) [NeZero (p.val : LocalRes F)]

def specialRealization : A.SpecialRealization A.special A.specialEndo p where
  map := A.spVp p
  injective := A.spVp_injective p
  range_eq := A.spVp_range p
  arith := A.spVp_arith p
  comm f := A.spVp_natural A p f

def neutralRealization : A.SpecialRealization A.special.neutral A.neutralEndo p where
  map := A.spVp p ∘ₗ A.special.neutralι.onVp p
  injective := (A.spVp_injective p).comp (A.special.neutralι_onVp p).1
  range_eq := by
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (A.special.neutralι_onVp p).2,
      Submodule.map_top,spVp_range]
  arith x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,onVp_intertwines,spVp_arith]
  comm f x := by
    rw [LinearMap.comp_apply, onVpEnd_apply, neutralEndo,
      ← LinearMap.comp_apply (A.special.neutralι.onVp p), ← onVp_comp,neutralMap_ι,
      specialEndo,onVp_comp,LinearMap.comp_apply,spVp_natural]
    rfl

end

namespace SpecialRealization

variable {A} {X : GS (LocalRes F)} {sp : End A.toGS → End X} {p : Nat.Primes}
    (r : A.SpecialRealization X sp p)

lemma geo (x) : r.map (X.ffGeo p x) = A.ρV p (localFrob F)⁻¹ (r.map x) := by
  have h := congrArg (A.ρV p (localFrob F)⁻¹) (r.arith (X.ffGeo p x))
  simpa [ffGeo] using h.symm

include r in
lemma finrank :
    Module.finrank ℚ_[p] (inertiaSpace (A.ρV p) (localInertia F)) =
      Module.finrank ℚ_[p] (X.Vp p) := by
  rw [← r.range_eq]
  exact LinearMap.finrank_range_of_inj r.injective

end SpecialRealization
end AV
end BSD.Common

end
end

/-!
# Independence of ℓ for dimensions of inertia invariants

After finite extension, reduce via specialization to a finite-field problem.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped RepNotation

namespace BSD.Common.AV.LocalAVImpl

open GS

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (A : AV F)

theorem unram (h : A.Good) (ℓ : Nat.Primes) (hℓ : (ℓ.val : LocalRes F) ≠ 0) :
    localInertia F ≤ (A.ρT ℓ).ker := by
  have := h.isAV
  have : NeZero (ℓ.val : LocalRes F) := ⟨hℓ⟩
  have full : inertiaSpace (A.ρV ℓ) (localInertia F) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [(A.specialRealization ℓ).finrank,
      finrank_Vp, finrank_Vp,A.dim_special]
  intro σ hσ
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun x => A.tp_injective ℓ ?_
  rw [Module.End.one_apply, TensorProduct.mk_apply, ← ρV_tmul]
  exact (mem_inertiaSpace ..).mp (full.symm ▸ Submodule.mem_top) σ hσ


open scoped LocalNorm

lemma realize_open (Ω : Type) [NormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω]
    (S : Subgroup (GalAbs F)) (hS : IsOpen (S : Set (GalAbs F))) :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E)
      (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E),
      (GalAbs.restrict i).range = S := by
  let L := IntermediateField.fixedField S
  have : FiniteDimensional F L := GalAbs.finite_fixedField S hS
  let σ := (IsAlgClosure.equiv F (AlgebraicClosure F) Ω).toAlgHom
  let E := L.map σ
  let j : E ≃ₐ[F] L := (L.equivMap σ).symm
  have : FiniteDimensional F E :=
    FiniteDimensional.of_injective j.toLinearMap j.injective
  have : IsUltrametricDist Ω := by
    rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
    intro n
    rw [← map_natCast (algebraMap F Ω),norm_algebraMap']
    exact IsUltrametricDist.norm_natCast_le_one F n
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective (L.val.comp j.toAlgHom)
  refine ⟨E,inferInstance,inferInstance,i,?_⟩
  have e : (GalAbs.embedding i).fieldRange = L := by
    rw [hi]
    refine le_antisymm (fun _ ⟨x,h⟩ => h ▸ (j x).property) ?_
    intro x hx
    obtain ⟨y,hy⟩ := j.surjective ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  rw [GalAbs.range_restrict,e]
  exact GalAbs.fixingSubgroup_fixedField S hS

section

variable {k V W G H : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Group G] [Group H]
    {ρ : Representation k G V}

lemma mem_inertia_equiv {σ : Representation k G W}
    (e : ρ ≃ᵣ σ) (I : Subgroup G) (x : V) :
    x ∈ inertiaSpace ρ I ↔ e x ∈ inertiaSpace σ I := by
  simp only [mem_inertiaSpace, ← e.comm, (show Function.Injective e from e.toLinearEquiv.injective).eq_iff]

lemma mem_inertia_res {σ : Representation k H W} {f : H →* G}
    (e : ρ.pull f ≃ᵣ σ) (I : Subgroup H) (x : V) :
    x ∈ inertiaSpace ρ (I.map f) ↔ e x ∈ inertiaSpace σ I := by
  rw [← mem_inertia_equiv,mem_inertiaSpace,mem_inertiaSpace]
  exact ⟨fun h i hi => h _ ⟨i,hi,rfl⟩, by rintro h _ ⟨i,hi,rfl⟩; exact h i hi⟩

end

open scoped LocalIntAlgebra

lemma residue_ne (ℓ : Nat.Primes) (hℓ : (ℓ.val : LocalRes F) ≠ 0)
    (E : Type) [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E] :
    NeZero (ℓ.val : LocalRes E) :=
  ⟨by rw [← map_natCast (algebraMap (LocalRes F) (LocalRes E))]
      exact (map_ne_zero _).mpr hℓ⟩

theorem finrank_eq
    (S : Subgroup (GalAbs F)) (hS : IsOpen (S : Set (GalAbs F)))
    (ℓ ℓ' : Nat.Primes) (hℓ : (ℓ.val : LocalRes F) ≠ 0) (hℓ' : (ℓ'.val : LocalRes F) ≠ 0) :
    Module.finrank ℚ_[ℓ] (inertiaSpace (A.ρV ℓ) (S ⊓ localInertia F)) =
      Module.finrank ℚ_[ℓ'] (inertiaSpace (A.ρV ℓ') (S ⊓ localInertia F)) := by
  obtain ⟨E,_,_,i,rfl⟩ := realize_open (AlgebraicClosure F) S hS
  let B := A.bc (algebraMap F E)
  obtain ⟨P,d,w,-⟩ := B.special.neutral.exists_finiteFactor
  have h (p : Nat.Primes) (hp : (p.val : LocalRes F) ≠ 0) :
      Module.finrank ℚ_[p] (inertiaSpace (A.ρV p)
        ((GalAbs.restrict i).range ⊓ localInertia F)) = P.natDegree := by
    have := residue_ne p hp E
    rw [← w.finrank p, ← (B.neutralRealization p).finrank]
    have m := Subgroup.map_comap_eq (GalAbs.restrict i).toMonoidHom (localInertia F)
    erw [comap_localInertia (E := E) i] at m
    rw [← m]
    let e := A.resVp p i
    refine (e.toLinearEquiv.ofSubmodules _ _ ?_).finrank_eq
    ext y
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y

    refine Iff.trans ?_ (mem_inertia_res e _ x)
    exact ⟨fun ⟨z,h,k⟩ => (e.toLinearEquiv.injective k) ▸ h, fun h => ⟨_,h,rfl⟩⟩
  exact (h ℓ hℓ).trans (h ℓ' hℓ').symm

end BSD.Common.AV.LocalAVImpl

end
end
end OAI.NumberTheory.BirchSwinnertonDyer

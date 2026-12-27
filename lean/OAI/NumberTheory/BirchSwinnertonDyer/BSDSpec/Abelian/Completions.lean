module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalRes

/-!
# Completions and Tate–Shafarevich group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common

variable {K : Type} [Field K]

section
variable [NumberField K]

open NumberField

instance {v : FinitePrime K} (M : FiniteLocal v) : LocalFld M.F where
  toProperSpace := FiniteDimensional.proper ℚ_[M.p] _
  toCharZero := charZero_of_injective_algebraMap (algebraMap K M.F).injective

namespace Completions

variable (C : Completions K)

/-- Interpreting the chosen completions. -/
@[instance_reducible]
def places : Places K where
  fin := FinitePrime K
  prime := Equiv.refl _
  finiteModel v := ⟨(C.finite v).F, (C.finite v).p⟩
  inf := InfinitePlace K
  arch := Equiv.refl _
  infiniteModel v := { F := (C.infinite v).F, field := (C.infinite v).rc }
  q v := Ideal.absNorm v.asIdeal
  q_spec _ := rfl
  alg
    | .inl v => (C.finite v).alg
    | .inr v => (C.infinite v).alg
  dense
    | .inl v => (C.finite v).dense
    | .inr v => (C.infinite v).dense
  finite_spec v := (C.finite v).place
  infinite_spec v := (C.infinite v).place

def idx : letI := C.places; Place K ≃ PlaceIndex K :=
  letI := C.places
  { toFun := Place.toSum
    invFun := Sum.elim (Place.finite (K := K)) (Place.infinite (K := K))
    left_inv v := by cases v <;> rfl
    right_inv v := by cases v <;> rfl }

end Completions

/-- The completion at v as a `Local`. -/
@[instance_reducible]
def here [Places K] (v : Place K) : Local K :=
  ⟨v.Completion, v.localDegree⟩

lemma Completions.atPlace_idx (C : Completions K) :
    letI := C.places; ∀ v, C.atPlace (C.idx v) = here v := by
  let := C.places
  rintro (v|v) <;> rfl

lemma Completions.forall_iff (C : Completions K) (P : Local K → Prop) :
    letI := C.places; (∀ v, P (C.atPlace v)) ↔ ∀ v : Place K, P (here v) := by
  let := C.places
  rw [← C.idx.forall_congr_right]
  simp only [C.atPlace_idx]

theorem Completions.nonempty (K : Type) [Field K] [NumberField K] : Nonempty (Completions K) := by
  let := Places.canonical K
  suffices (∀ v : FinitePrime K, Nonempty (FiniteLocal v)) ∧
    (∀ v : InfinitePlace K, Nonempty (InfiniteLocal v)) from
    ⟨⟨fun v => Classical.choice (this.1 v), fun v => Classical.choice (this.2 v)⟩⟩
  constructor
  · refine FPlace.equivPrime.forall_congr_right.mp fun v => ?_
    exact ⟨⟨v.Completion, v.p, v.dense, v.norm_le_one_iff⟩⟩
  refine IPlace.equivInfinite.forall_congr_right.mp fun v => ?_
  let := v.rclike
  exact ⟨⟨v.Completion, v.dense, v.norm_eq⟩⟩

end

open CRep


variable (G : GS K) [G.LocallyFiniteType]

local notation "cl" => CRep.H1.mk

lemma split_iff {L : Type} [Field L] [Algebra K L] (z : G.galPts.Z1)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    Split G.spec z L ↔ G.galResH1 i (cl z) = 0 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h i.toRingHom (i.comp_algebraMap.trans (IsScalarTower.algebraMap_eq K L _))
    rw [G.galResH1_mk, CRep.H1.mk_eq_zero_iff]
    exact ⟨y, Z1.ext fun τ => (hy _ _ (GalAbs.restrict_apply i τ)).symm⟩
  · intro h j hj
    rw [← IsScalarTower.algebraMap_eq K L] at hj
    let a : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
      { j with commutes' := DFunLike.congr_fun hj }
    rw [G.galResH1_indep i a, G.galResH1_mk, CRep.H1.mk_eq_zero_iff] at h
    obtain ⟨x, hx⟩ := h
    refine ⟨x, fun σ τ he => ?_⟩
    have : σ = GalAbs.restrict a τ := AlgEquiv.ext fun b =>
      a.injective ((he b).trans (GalAbs.restrict_apply a τ b).symm)
    subst σ
    exact (congrArg (fun z => z τ) hx).symm

variable [NumberField K] (C : Completions K)

lemma splitSha_iff (z : G.galPts.Z1) : letI := C.places;
    (∀ v, Split G.spec z (C.atPlace v).F) ↔ cl z ∈ G.sha := by
  let := C.places
  rw [C.forall_iff (fun L => Split G.spec z L.F), G.mem_sha_iff]
  exact forall_congr' fun v => split_iff G z v.prolong

private def z1 (x : {z // LocallySplit G.spec C z}) : G.galPts.Z1 :=
  .mk x.val ((IsLocallyConstant.iff_continuous _).mp x.property.continuous) x.property.cocycle

private lemma z1_eq_iff (x y) :
    cl (z1 G C x) = cl (z1 G C y) ↔
      ∃ p, ∀ σ, x.val σ - y.val σ = G.spec.act σ p - p := by
  rw [CRep.H1.mk_eq_mk_iff]
  refine exists_congr fun p => ⟨fun h σ => (congrArg (fun z => z σ) h).symm, fun h => ?_⟩
  exact Z1.ext fun σ => (h σ).symm

@[no_expose]
def shaEquiv : letI := C.places; Sha G.spec C ≃ G.Sha := by
  letI := C.places
  refine Equiv.ofBijective
    (Quot.lift (fun x => ⟨cl (z1 G C x), (splitSha_iff G C _).mp x.property.split⟩)
      fun x y h => Subtype.ext ((z1_eq_iff G C x y).mpr h)) ⟨?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.sound ((z1_eq_iff G C x y).mp (congrArg Subtype.val h))
  · rintro ⟨⟨z⟩, h⟩
    exact ⟨Quot.mk _ ⟨z, (IsLocallyConstant.iff_continuous z).mpr z.continuous, z.mul,
      (splitSha_iff G C z).mpr h⟩, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

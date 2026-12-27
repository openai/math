module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegreeImpl.LocalDegreeImpl

/-!
# Unramified quotient at a local field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

theorem localDegree_exists :
    ∃ d : GalAbs F →ₜ* Multiplicative ZHat, Function.Surjective d ∧
      d.ker = localInertia F ∧
      ∀ σ, IsLocalArithFrob F σ ↔ d σ = ZHat.gen := by
  exact LocalDegreeImpl.exists_map F

/-- The degree homomorphism to the profinite integers,
taking arithmetic Frobenius to `1` (additively). -/
def localDegreeMap : GalAbs F →ₜ* Multiplicative ZHat :=
  (localDegree_exists F).choose

lemma localDegreeMap_surjective : Function.Surjective (localDegreeMap F) :=
  (localDegree_exists F).choose_spec.1

lemma ker_localDegreeMap : (localDegreeMap F).ker = localInertia F :=
  (localDegree_exists F).choose_spec.2.1

variable {F} in
lemma isLocalArithFrob_iff {σ : GalAbs F} :
    IsLocalArithFrob F σ ↔ localDegreeMap F σ = ZHat.gen :=
  (localDegree_exists F).choose_spec.2.2 σ

lemma localFrob_spec : IsLocalArithFrob F (localFrob F) :=
  Classical.epsilon_spec (by
    obtain ⟨σ,h⟩ := localDegreeMap_surjective F ZHat.gen
    exact ⟨σ,isLocalArithFrob_iff.mpr h⟩)

@[simp]
lemma localDegreeMap_frob : localDegreeMap F (localFrob F) = ZHat.gen :=
  isLocalArithFrob_iff.mp (localFrob_spec F)


lemma localDegreeMap_isOpenQuotientMap :
    IsOpenQuotientMap (localDegreeMap F) :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap
    ((localDegreeMap F).continuous.isClosedMap.isQuotientMap
      (localDegreeMap F).continuous (localDegreeMap_surjective F))

variable {F} in
lemma localDegreeMap_eq_one_iff {σ : GalAbs F} :
    localDegreeMap F σ = 1 ↔ σ ∈ localInertia F := by
  rw [← ker_localDegreeMap]
  rfl

lemma isClosed_localInertia : IsClosed (localInertia F : Set (GalAbs F)) := by
  rw [← ker_localDegreeMap]
  exact isClosed_eq (localDegreeMap F).continuous continuous_const

instance : CompactSpace (localInertia F) :=
  isCompact_iff_compactSpace.mp (isClosed_localInertia F).isCompact

lemma dense_localFrob_inertia :
    DenseRange (fun x : ℕ × localInertia F => localFrob F ^ x.1 * x.2.1) := by
  apply (Dense.preimage ZHat.denseRange_pow_gen
    (localDegreeMap_isOpenQuotientMap F).isOpenMap).mono
  rintro σ ⟨n,hn⟩
  refine ⟨(n,⟨(localFrob F ^ n)⁻¹ * σ, localDegreeMap_eq_one_iff.mp ?_⟩),?_⟩
  · rw [map_mul, map_inv, map_pow, localDegreeMap_frob, ← hn, inv_mul_cancel]
  · simp

variable {F}

/-- Check a closed property using inertia and Frobenius. -/
lemma GalAbs.local_induction {P : GalAbs F → Prop} (σ : GalAbs F)
    (inertia : ∀ τ ∈ localInertia F, P τ)
    (frob : P (localFrob F))
    (mul : ∀ τ υ, P τ → P υ → P (τ * υ))
    (closed : IsClosed {σ | P σ}) : P σ := by
  refine (dense_localFrob_inertia F).induction_on σ closed ?_
  rintro ⟨n,τ⟩
  exact mul _ _ (by
    induction n with
    | zero => simpa only [pow_zero] using inertia 1 (Subgroup.one_mem _)
    | succ n ih =>
      rw [pow_succ]
      exact mul _ _ ih frob) (inertia _ τ.2)

lemma GalAbs.local_ext {G : Type*} [Monoid G] [TopologicalSpace G] [T2Space G]
    {f g : GalAbs F →ₜ* G}
    (inertia : ∀ τ ∈ localInertia F, f τ = g τ)
    (frob : f (localFrob F) = g (localFrob F)) :
    f = g :=
  DFunLike.ext _ _ fun σ => σ.local_induction inertia frob
    (by intro τ υ h₁ h₂; rw [map_mul, map_mul, h₁, h₂])
    (isClosed_eq f.continuous g.continuous)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD

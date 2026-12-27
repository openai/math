module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Global

/-!
# Brauer reciprocity and the invariants on μ

The normalized system of local Brauer invariants.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable def BSD.Common.Br.bhn : BSD.Common.Br.BHN := by
  exact BSD.Common.Br.normalized

@[expose] public noncomputable section

namespace BSD.Common

open _root_.CategoryTheory CategoryTheory Function

local notation "QZ" => AddCircle (1 : ℚ)

theorem Br.exists_bhn : Nonempty Br.BHN := ⟨Br.bhn⟩

/-- A local invariant on H² of roots of unity. -/
def muInv (F : Type) [NontriviallyNormedField F] (n : ℕ) :
    (muRep F n).H 2 →+ QZ :=
  (Br.bhn.inv F).comp (muRep.toBr F n)

section Local
variable (F : Type) [NontriviallyNormedField F] (n : ℕ)

lemma muInv_apply (x : (muRep F n).H 2) :
    muInv F n x = Br.bhn.inv F (muRep.toBr F n x) := rfl

lemma muInv_inclusion {m n : ℕ} (h : m ∣ n) (x : (muRep F m).H 2) :
    muInv F n ((muRep.inclusion F h).H 2 x) = muInv F m x := by
  rw [muInv_apply, muRep.toBr_inclusion, muInv_apply]

variable [NeZero n]

lemma nsmul_muInv (x : (muRep F n).H 2) :
    n • muInv F n x = 0 := by
  rw [muInv_apply, ← map_nsmul, muRep.nsmul_toBr, map_zero]

private lemma muInv_range_aux (hi : Injective (Br.bhn.inv F)) (t : QZ) :
    (∃ x, muInv F n x = t) ↔ n • t = 0 ∧ (∃ y, Br.bhn.inv F y = t) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨nsmul_muInv .., ⟨_,rfl⟩⟩
  · rintro ⟨ht,y,rfl⟩
    obtain ⟨x,rfl⟩ := (muRep.mem_range_toBr F n y).mpr (hi (by rw [map_nsmul,ht,map_zero]))
    exact ⟨x,rfl⟩

variable [LocalFld F]

lemma muInv_injective : Injective (muInv F n) :=
  (Br.bhn.bijective_local F).1.comp (muRep.toBr_injective ..)

lemma muInv_range (t : QZ) : (∃ x, muInv F n x = t) ↔ n • t = 0 := by
  rw [muInv_range_aux _ _ (Br.bhn.bijective_local F).1]
  exact and_iff_left (Br.bhn.bijective_local F |>.2 t)

omit [NeZero n] in
lemma muInv_res₂ {E : Type} [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    (x : (muRep F n).H 2) :
    muInv E n (muRep.res₂ n i x) =
      Module.finrank F E • muInv F n x := by
  rw [muInv_apply, muRep.toBr_res₂, Br.bhn.res_local, muInv_apply]

end Local

variable {K : Type} [Field K] (n : ℕ) [NeZero n]

lemma muRep.res₂_independent {L : Type} [Field L] [Algebra K L]
    (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    res₂ n i = res₂ n j := by
  ext x
  apply toBr_injective L n
  rw [toBr_res₂, toBr_res₂, Br.bhn.res_independent i j]

variable [NumberField K] [Places K]

lemma muInv_injective_arch (v : IPlace K) :
    Injective (muInv v.Completion n) :=
  (Br.bhn.arch v).1.comp (muRep.toBr_injective ..)

lemma muInv_range_arch (v : IPlace K) (t : QZ) :
    (∃ x, muInv v.Completion n x = t) ↔ n • t = 0 ∧
      (if v.localDegree = 1 then 2 • t = 0 else t = 0) := by
  rw [muInv_range_aux _ _ (Br.bhn.arch v).1, (Br.bhn.arch v).2]

lemma muInv_injective_place (v : Place K) :
    Injective (muInv v.Completion n) := by
  cases v with
  | finite v => exact muInv_injective v.Completion n
  | infinite v => exact muInv_injective_arch n v

namespace muRep

variable (r : Ref K)

lemma res₂_injective (x : (muRep K n).H 2)
    (h : ∀ v : Place K, res₂ n (r v) x = 0) : x = 0 := by
  apply toBr_injective K n
  rw [map_zero]
  exact Br.bhn.injective_global r _ fun v => by rw [← toBr_res₂, h, map_zero]

lemma res₂_finite_support (x : (muRep K n).H 2) :
    {v : Place K | res₂ n (r v) x ≠ 0}.Finite :=
  (Br.bhn.finite_support r (toBr K n x)).subset fun v hv h =>
    hv (toBr_injective _ n (by rw [toBr_res₂, map_zero]; exact h))

lemma res₂_exact (y : ∀ v : Place K, (muRep v.Completion n).H 2)
    (hy : {v | y v ≠ 0}.Finite) :
    (∃ x, ∀ v, res₂ n (r v) x = y v) ↔
      ∑ᶠ v : Place K, muInv v.Completion n (y v) = 0 := by
  have hb : {v : Place K | toBr _ n (y v) ≠ 0}.Finite :=
    hy.subset fun v hv h => hv (by rw [h,map_zero])
  refine Iff.trans ?_ (Br.bhn.exact_global r _ hb)
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨toBr K n x, fun v => by rw [← toBr_res₂,hx]⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := (mem_range_toBr K n z).mpr (Br.bhn.injective_global r _ fun v => by
      rw [map_nsmul, hz, nsmul_toBr])
    exact ⟨x,fun v => toBr_injective _ n (by rw [toBr_res₂]; exact hz v)⟩

lemma sum_muInv_res₂ (x : (muRep K n).H 2) :
    ∑ᶠ v : Place K, muInv v.Completion n (res₂ n (r v) x) = 0 :=
  (res₂_exact n r _ (res₂_finite_support ..)).mp ⟨x,fun _ => rfl⟩

end muRep
end BSD.Common

end
end OAI.NumberTheory.BirchSwinnertonDyer

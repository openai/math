module

public import OAI.NumberTheory.Langlands.BZTwist
public import OAI.NumberTheory.Langlands.SmRep.LengthDefs
import OAI.NumberTheory.Langlands.SmRep.Schur
import OAI.NumberTheory.Langlands.BasicTop
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Central character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Filter _root_.Topology

variable {K : Type} [NontriviallyNormedField K] {n : ℕ} {π τ : SmRep (MGL n K)} {χ η : LocalChar K}

namespace HasCentral

lemma unique [Nontrivial π] (h : HasCentral π χ) (h' : HasCentral π η) : χ = η := by
  obtain ⟨v, hv⟩ := exists_ne (0 : π)
  ext a
  exact (smul_left_inj hv).mp ((h a v).symm.trans (h' a v))

lemma central_eq [Nontrivial π] (h : HasCentral π χ) : central π = χ :=
  (hasCentral_central h).unique h

lemma of_injective (h : HasCentral π χ) (f : τ.Hom π) (hf : Function.Injective f) :
    HasCentral τ χ := by
  intro a v
  apply hf
  rw [f.comm, h, map_smul]

lemma of_surjective (h : HasCentral π χ) (f : π.Hom τ) (hf : Function.Surjective f) :
    HasCentral τ χ := by
  intro a v
  obtain ⟨v, rfl⟩ := hf v
  rw [← f.comm, h, map_smul]

lemma of_subquotient (h : HasCentral π χ) (hq : τ.IsSubquotient π) : HasCentral τ χ := by
  obtain ⟨_, f, g, hf, hg⟩ := hq
  exact (h.of_injective f hf).of_surjective g hg

lemma of_iso (h : HasCentral π χ) (e : π.IsIso τ) : HasCentral τ χ := by
  obtain ⟨e⟩ := e
  exact h.of_surjective e.toHom e.surjective

lemma dual (h : HasCentral π χ) : HasCentral π.dual χ⁻¹ := by
  intro a v
  apply π.eval_injective
  ext
  rw [π.eval_ρ, ← map_inv, h, map_smul, map_inv, map_smul]
  rfl

lemma isUnitary [Nontrivial π] (h : HasCentral π χ) (hu : π.Unitarizable) : χ.IsUnitary := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨v, hv⟩ := exists_ne (0 : π)
  intro a
  let z : ℂ := χ a
  have hright : c.inner v (z • v) = z * c.inner v v :=
    InnerProductSpace.Core.inner_smul_right _ _
  have e := hc (MGL.scalar (Fin n) a) v v
  rw [h, c.smul_left, hright, ← mul_assoc, Complex.conj_mul'] at e
  have ne : c.inner v v ≠ 0 := fun h => hv (c.definite v h)
  have e' : (‖z‖ : ℂ) ^ 2 = 1 := mul_right_cancel₀ ne (e.trans (one_mul _).symm)
  have e'' : ‖z‖ ^ 2 = 1 := by exact_mod_cast e'
  change ‖z‖ = 1
  nlinarith [norm_nonneg z]

lemma detTwist [LocalFld K] [IsUltrametricDist K] (h : HasCentral π χ) (η : LocalChar K) :
    HasCentral (π.detTwist η) (χ * η ^ n) := by
  intro a v
  rw [π.detTwist_ρ, h, smul_smul, mul_comm,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow,
    ← ContinuousMonoidHom.pow_apply]
  rfl

end HasCentral

lemma hasCentral_of_scalar
    (h : ∀ a : Kˣ, ∃ z : ℂ, ∀ v, π.ρ (MGL.scalar (Fin n) a) v = z • v) :
    HasCentral π (central π) := by
  cases subsingleton_or_nontrivial π
  · exact fun _ _ => Subsingleton.elim _ _
  obtain ⟨v, hv⟩ := exists_ne (0 : π)
  choose c hc using h
  let f : Kˣ →* ℂ :=
    { toFun := c
      map_one' := (smul_left_inj hv).mp (by rw [← hc, map_one, π.ρ_one, one_smul])
      map_mul' := fun a b => (smul_left_inj hv).mp (by rw [← hc, map_mul, π.ρ_mul, hc, hc, mul_smul]) }
  have hlc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(MGL.continuous_scalar.tendsto a).eventually
      ((π.locallyConstant_ρ v).eventually_eq (MGL.scalar (Fin n) a))] with b hb
    exact (smul_left_inj hv).mp (((hc b v).symm.trans hb).trans (hc a v))
  let χ : LocalChar K := ⟨MonoidHom.toHomUnits f,
    Units.isEmbedding_val₀.continuous_iff.mpr hlc.continuous⟩
  exact hasCentral_central (χ := χ) hc

lemma hasCentral_trivial :
    HasCentral (.trivial (MGL n K) ℂ) 1 :=
  fun _ _ => (one_smul ℂ _).symm

variable [LocalFld K]

lemma hasCentral_of_irred (hπ : π.Irred) : HasCentral π (central π) :=
  hasCentral_of_scalar fun a => hπ.scalarEnd.central _
    (Matrix.GeneralLinearGroup.scalar_commute a)

namespace Irr

lemma hasCentral (x : Irr K) : HasCentral x.rep x.central :=
  hasCentral_of_irred x.irred

lemma rho_scalar (x : Irr K) (a : Kˣ) (v : x.rep) :
    x.rep.ρ (MGL.scalar (Fin x.rank) a) v = (x.central a : ℂ) • v :=
  x.hasCentral a v

lemma hasCentral_repAt (x : Irr K) (h : x.rank = n) : HasCentral (x.repAt h) x.central := by
  subst n; exact x.hasCentral

lemma hasCentral_ofRep (hπ : π.Irred) : HasCentral π (ofRep π).central :=
  (ofRep π).hasCentral.of_iso (isIso_ofRep hπ)

lemma central_ofRep (hπ : π.Irred) : (ofRep π).central = BZ.central π := by
  have := hπ.nontrivial
  exact (hasCentral_ofRep hπ).central_eq.symm

lemma central_isUnitary (x : Irr K) (h : x.rep.Unitarizable) : x.central.IsUnitary :=
  x.hasCentral.isUnitary h

omit [LocalFld K] in
lemma central_eq (x : Irr K) (h : HasCentral x.rep χ) : x.central = χ :=
  h.central_eq

omit [LocalFld K] in
@[simp] lemma central_triv (n : ℕ) : (triv K n).central = 1 :=
  (triv K n).central_eq (hasCentral_trivial.of_iso (rep_triv n).symm)

omit [LocalFld K] in
@[simp] lemma central_one : (1 : Irr K).central = 1 :=
  central_triv _

end Irr

omit [LocalFld K] in
lemma Irr.eq_one_of_rank_zero {x : Irr K} (hx : x.rank = 0) : x = 1 := by
  let σ := x.repAt hx
  have hσ : σ.Irred := x.irred_repAt hx
  have := hσ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : σ)
  let f : (SmRep.trivial (MGL 0 K) ℂ).Hom σ :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v, fun g z => by
      rw [show g = 1 from Subsingleton.elim _ _, σ.ρ_one]; rfl⟩
  have ne : f ≠ 0 := by
    intro h
    apply hv
    calc v = f (1 : ℂ) := (one_smul ℂ v).symm
         _ = 0 := by rw [h]; rfl
  refine Irr.ext hx (((SmRep.irred_trivial _).isIso hσ ne).symm.trans Irr.rep_one.symm)

namespace Irr

omit [LocalFld K] in
lemma rank_eq_zero_iff (x : Irr K) : x.rank = 0 ↔ x = 1 :=
  ⟨eq_one_of_rank_zero, by rintro rfl; rfl⟩

lemma rank_mul_slope (x : Irr K) : x.rank * x.slope = x.central.exponent := by
  by_cases h : x.rank = 0
  · rw [eq_one_of_rank_zero h]
    simp
  · exact mul_div_cancel₀ _ (by exact_mod_cast h)

lemma central_unitary_iff (x : Irr K) : x.central.IsUnitary ↔ x.slope = 0 := by
  rw [LocalChar.isUnitary_iff]
  exact ⟨fun h => by rw [slope, h, zero_div],
    fun h => by rw [← rank_mul_slope, h, mul_zero]⟩

lemma slope_of_unitary (x : Irr K) (h : x.rep.Unitarizable) : x.slope = 0 :=
  x.central_unitary_iff.mp (x.central_isUnitary h)

@[simp] lemma slope_triv (n : ℕ) : (triv K n).slope = 0 := by simp [slope]

@[simp] lemma slope_one : (1 : Irr K).slope = 0 := slope_triv 0

end Irr

end OAI.NumberTheory.Langlands.BZ

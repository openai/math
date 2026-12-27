module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Transfer
import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

/-!
# Multiplicity lower bound and relative conclusion
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine

open BSD BSD.Common Abelian

open scoped TensorProduct RepNotation

section

variable {G : Type} [Group G] [Fintype G]
variable {T V : Type} [AddCommGroup T] [AddCommGroup V] [Module ℂ T] [Module ℂ V]
variable [FiniteDimensional ℂ T] [FiniteDimensional ℂ V]

lemma copies {n : ℕ} (τ : Representation ℂ G T) (ρ : Representation ℂ G V)
    (P : Fin n × G → V) (hP : LinearIndependent ℂ P)
    (h : ∀ g i k, ρ g (P (i, k)) = P (i, g * k)) :
    n * Module.finrank ℂ T ≤ Module.finrank ℂ (τ →ᵣ ρ) := by
  let formula (f : Fin n → Module.Dual ℂ T) (x : T) :=
    ∑ i : Fin n × G, f i.1 (τ i.2⁻¹ x) • P i
  let intertwiner (f : Fin n → Module.Dual ℂ T) : τ →ᵣ ρ :=
    { toFun := formula f
      map_add' := by intros; simp [formula, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [formula, Finset.smul_sum, smul_smul]
      isIntertwining' := fun g => LinearMap.ext fun x => by
        change formula f (τ g x) = ρ g (formula f x)
        unfold formula
        rw [map_sum]
        refine (Fintype.sum_equiv
          (Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)) _ _ ?_).symm
        rintro ⟨i,k⟩
        simp [h, ← Module.End.mul_apply, ← map_mul] }
  let u : (Fin n → Module.Dual ℂ T) →ₗ[ℂ] (τ →ᵣ ρ) :=
    { toFun := intertwiner
      map_add' := fun f₁ f₂ => by
        ext x
        change formula _ _ = formula _ _ + formula _ _
        simp [formula, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext x
        change formula _ _ = r • formula _ _
        simp [formula, Finset.smul_sum, smul_smul] }
  suffices Function.Injective u by
    simpa [Module.finrank_pi_fintype] using u.finrank_le_finrank_of_injective this
  refine (injective_iff_map_eq_zero u).mpr fun f hf => ?_
  ext i x
  have hx : formula f x = 0 := DFunLike.congr_fun hf x
  simpa using Fintype.linearIndependent_iff.mp hP _ hx (i, 1)

end

variable {K F : Type} [Field K] [NumberField K]
variable [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
variable (A : AV K)

omit [IsGalois K F] in
lemma lower_twist (n) (h : Orbits F A.spec n) {T : Type} [AddCommGroup T]
    [Module ℂ T] [FiniteDimensional ℂ T] (τ : Representation ℂ Gal(F/K) T) :
    n * Module.finrank ℂ T ≤ A.twistMultiplicity 1 τ := by
  classical
  rw [A.twistMultiplicity_one]
  obtain ⟨P, hP, h⟩ := h
  have : Module.Finite ℤ (A.pts F) := A.fg (algebraMap K F)
  refine copies τ _ (fun i => 1 ⊗ₜ P i) (Module.Flat.linearIndependent_one_tmul hP) ?_
  intro g i k
  rw [GS.ptsRep_tmul, ← h]
  rfl

omit [IsGalois K F] in
public lemma lower (n) (h : Orbits F A.spec n) {T : Type} [AddCommGroup T]
    [Module ℂ T] [FiniteDimensional ℂ T] (τ : Representation ℂ Gal(F/K) T) :
    n * Module.finrank ℂ T ≤ multiplicity A.spec 1 τ := by
  rw [multiplicity_eq, map_one]
  exact lower_twist A n h τ

variable {k : Type} [Field k] [Finite k] (e : Gal(F/K) ≃* Γ k)

open BSD.P8.Affine (overAV induced)

lemma bound (n) (h : Orbits F A.spec n) :
    A.rank + n * (Nat.card k - 1) ≤ (overAV (D e) A).rank := by
  obtain ⟨χ, hχ⟩ := BSD.P8.Affine.exists_ne_one e
  rw [← BSD.P8.Affine.dim_induced e χ]
  refine le_trans ?_ (BSD.P8.Affine.gap A e χ hχ).ge
  exact Nat.add_le_add_left (lower_twist A n h _) _

variable [Places (M e)]

public abbrev eul (χ : U e →* ℂ) :=
  BSD.P8.Rational.T (overAV (U e) A) IsAlgClosed.lift (.of (line e χ))

local notation "X" => overAV (U e) A
local notation "Y" => overAV (D e) A

omit [Finite k] in
public lemma isTwist_iff (χ : U e →* ℂ) (T : EulerProduct (M e)) :
    IsTwist A.spec e χ T ↔ T = ofCovariant (eul A e χ) := by
  change IsArtin (X).spec 1 (line e χ) T ↔ _
  rw [isArtin_iff _ _ _ IsAlgClosed.lift IsIdempotentElem.one, map_one]

lemma comparison [Places K] [Places (N e)] : Comparison A.spec e where
  avM := (X).spec_isAV
  avN := (Y).spec_isAV
  restrict := ⟨_, (restriction_iff _).mpr ⟨IsAlgClosed.lift, rfl⟩⟩
  nontrivial := BSD.P8.Affine.exists_ne_one e
  nonreal χ o := BSD.P8.Affine.nonreal e o χ
  existsUnique χ := ⟨_, (isTwist_iff ..).mpr rfl, fun _ h => (isTwist_iff ..).mp h⟩
  converges χ T h := by
    rw [(isTwist_iff ..).mp h]
    exact converges_ofCovariant _ (BSD.P8.Rational.good ..)
  rank := BSD.P8.Affine.rank_le A (D e)
  bound := bound A e
  quotient χ T hχ h s hs := by
    rw [(isTwist_iff ..).mp h]
    change _ = (Y).spec.euler.L s / A.spec.euler.L s
    rw [AV.spec_euler, AV.spec_euler, L_ofCovariant, L_ofCovariant, L_ofCovariant]
    let : Places (BSD.P8.Affine.M e) := inferInstanceAs (Places (M e))
    let : Places (BSD.P8.Affine.N e) := inferInstanceAs (Places (N e))
    exact BSD.P8.Affine.twist_L A e IsAlgClosed.lift χ hχ (by simp; linarith)
  leading χ T hχ h := by
    rw [(isTwist_iff ..).mp h]
    change ∃ c d : ℝ, _ ∧ _ ∧
      (ofCovariant (eul A e χ)).HasLeading ((Y).rank - A.rank) c ∧
      (X).spec.euler.HasLeading _ d ∧
      _ = (Y).spec.B / (_ * (X).spec.B)
    simp_rw [AV.spec_euler, AV.spec_B, leading_iff, Nat.cast_sub (BSD.P8.Affine.rank_le A (D e))]
    let : Places (BSD.P8.Affine.M e) := inferInstanceAs (Places (M e))
    let : Places (BSD.P8.Affine.N e) := inferInstanceAs (Places (N e))
    exact BSD.P8.Affine.leading_ratio A e IsAlgClosed.lift χ hχ

lemma ordinary :
    Footing A.spec ∧ Stable A.spec ∧ ∃ c : ℝ, 0 < c ∧ A.spec.euler.HasLeading A.spec.rank c := by
  let := Places.canonical K
  refine ⟨footing A, A.spec_isAV.stable, ?_⟩
  rw [AV.spec_euler]
  have h := P7.leading_rel BSD.P4.Basin.chosen A
    (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  exact ⟨_, mul_pos A.B_pos (Real.exp_pos _), (leading_iff ..).mpr h⟩

public theorem relative : Relative where
  ordinary _ h := ordinary h.av
  points := by
    intro K F _ _ _ _ _ _ h
    exact h.av.fg (algebraMap K F)
  comparison := by
    intro K F _ _ _ _ _ _ k _ _ A e hA
    let := Places.canonical K
    let := Places.canonical (M e)
    let := Places.canonical (N e)
    exact comparison hA.av e

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine

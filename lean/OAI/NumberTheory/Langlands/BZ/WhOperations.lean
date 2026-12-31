module

public import OAI.NumberTheory.Langlands.BZTwist
public import OAI.NumberTheory.Langlands.WhBasic

/-!
# Twisting and conjugating Whittaker functions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BZ
open MGL
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}
  {π : SmRep (MGL n K)} {ψ : AddCharacter K}

section Twist
variable [LocalFld K] [IsUltrametricDist K]

lemma wh_detTwist (ψ : AddCharacter K) (π : SmRep (MGL n K)) (χ : LocalChar K) :
    wh ψ (π.detTwist χ) = wh ψ π := by
  ext L
  rw [mem_wh, mem_wh]
  refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun v => ?_
  rw [π.detTwist_ρ, det_of_mem_unip hu, map_one, Units.val_one, one_smul]

def whTwist (L : wh ψ π) (χ : LocalChar K) : wh ψ (π.detTwist χ) :=
  ⟨L.val, by rw [wh_detTwist]; exact L.property⟩

lemma whFn_whTwist (L : wh ψ π) (χ : LocalChar K) (v : π) (g : MGL n K) :
    whFn (whTwist L χ) v g = whFn L v g * χ (det g) := by
  rw [whFn_apply, π.detTwist_ρ]
  change L.val (_ • _) = _
  rw [map_smul, smul_eq_mul, mul_comm, whFn_apply]

lemma whittaker_detTwist {W} (h : W ∈ Whittaker ψ π) (χ : LocalChar K) :
    (fun g => W g * χ (det g)) ∈ Whittaker ψ (π.detTwist χ) := by
  refine Whittaker_induction_on h ?_ ?_ ?_ ?_
  · intro L v
    simp_rw [← whFn_whTwist]
    exact whFn_mem _ _
  · simp only [Pi.zero_apply, zero_mul]; exact (Whittaker _ _).zero_mem
  · intro _ _ h₁ h₂; simp_rw [Pi.add_apply, add_mul]
    exact (Whittaker _ _).add_mem h₁ h₂
  · intro c _ h; simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact (Whittaker _ _).smul_mem c h

end Twist

def whConjugate (L : wh ψ π) : wh ψ⁻¹ π.conjugate :=
  ⟨{ toFun := fun v => conj (L.val (π.unbar v))
     map_add' := by intros; simp
     map_smul' := by intros; simp [map_smulₛₗ] },
    by
      intro u hu v
      simp [π.unbar_ρ, L.property u hu, ← Circle.coe_inv_eq_conj]⟩

lemma whFn_whConjugate (L : wh ψ π) (v : π.conjugate) (g : MGL n K) :
    whFn (whConjugate L) v g = conj (whFn L (π.unbar v) g) := rfl


lemma whittaker_conjugate {W} (h : W ∈ Whittaker ψ π) :
    (fun g => conj (W g)) ∈ Whittaker ψ⁻¹ π.conjugate := by
  refine Whittaker_induction_on h ?_ ?_ ?_ ?_
  · intro L v
    obtain ⟨v,rfl⟩ := π.unbar.surjective v
    exact whFn_mem (whConjugate L) v
  · simp only [Pi.zero_apply, map_zero]; exact (Whittaker _ _).zero_mem
  · intro _ _ h₁ h₂; simp_rw [Pi.add_apply, map_add]
    exact (Whittaker _ _).add_mem h₁ h₂
  · intro c _ h; simp_rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (Whittaker _ _).smul_mem (conj c) h

end OAI.NumberTheory.Langlands.BZ

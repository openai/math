module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Spectral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Comparator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS

/-! Spectral energy formula. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Spectral

open MeasureTheory Filter Common
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius Topology

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]


lemma artin : Artin.Holomorphy ∧ Artin.OrderSpec :=
  ⟨P1.artin_statement.1,P1.artin_statement.2.1⟩

def irr : Character K ≃ Irr Gal(K/ℚ) where
  toFun χ := ⟨χ.fn, by
    rcases χ.ok with ⟨V,_,_,_,ρ,h⟩
    exact ⟨FiniteRep.of ρ,h⟩⟩
  invFun r := ⟨r.char, by
    rcases r.exists_rep with ⟨A,h⟩
    exact ⟨_,_,_,inferInstance,A.ρ,h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma correct (χ : Character K) (s : ℂ) : Correct χ s (mult χ s) := by
  refine Classical.epsilon_spec ⟨if s.re = 1/2 then P1.mult (irr χ) s.im else 0, ?_⟩
  intro V _ _ _ ρ h hχ
  rw [P1.artin_order_eq_mult ρ h, show Irr.of ρ h = irr χ from Irr.ext hχ]

lemma mult_eq (χ : Character K) (s : ℂ) :
    mult χ s = if s.re = 1/2 then P1.mult (irr χ) s.im else 0 := by
  rcases χ.ok with ⟨V,_,_,_,ρ,h,hχ⟩
  rw [← correct χ s V ρ h hχ, P1.artin_order_eq_mult ρ h,
    show Irr.of ρ h = irr χ from Irr.ext hχ]

lemma critical_eq (v) : critical v = P1.center v := rfl

lemma mult_critical (χ : Character K) (v : ℝ) : mult χ (critical v) = P1.mult (irr χ) v := by
  simp [mult_eq, critical_eq]

def model (χ : Character K) : Model χ :=
  ⟨_, (irr χ).matrix, (irr χ).matrix_inv, (irr χ).trace_matrix⟩

variable {χ : Character K}

lemma hs_eq (M : Model χ) (p : Gal(K/ℚ) → ℝ → ℝ) (v : ℝ) :
    hs M p v = ‖(irr χ).fourier (fun g => laplace (p g) (critical v))‖ ^ 2 := by
  let c (g) := laplace (p g) (critical v)
  let m := (Nat.card Gal(K/ℚ) : ℂ)⁻¹
  have : hs M p v = ‖m • ∑ g, c g • M.U g⁻¹‖ ^ 2 := by
    simp [P1.matrix_norm_sq_sum, Matrix.sum_apply, hs, entry, tsum_fintype, div_eq_inv_mul,
      degree, m, c, ← IsGalois.card_aut_eq_finrank]
  rw [this, Irr.fourier_apply, P1.matrix_norm_sq, P1.matrix_norm_sq]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
    ← M.unitary, ← Irr.matrix_inv, ← map_mul, Matrix.trace_sum, Matrix.trace_smul,
    M.trace, Irr.trace_matrix]
  rfl

private lemma jointSum {I : Type} [Fintype I] (p : I → ℝ → ℝ)
    (h : ∀ i x, 0 ≤ p i x) {e : ℝ} (he : e = (∑ i, ∑' x, p i x) / 2)
    (hs : ∀ i, Summable (p i)) :
    HasSum (fun z : I × ℝ => p z.1 z.2) (2 * e) := by
  have hm : Summable (fun z : I × ℝ => p z.1 z.2) :=
    (summable_prod_of_nonneg (fun _ => h _ _)).mpr ⟨hs,(hasSum_fintype _).summable⟩
  have := hm.hasSum
  rw [hm.tsum_prod, tsum_fintype] at this
  rwa [he, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem formula (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    Formula weights K where
  finite := Finite.of_equiv _ irr.symm
  models χ := ⟨model χ⟩
  multiplicity χ z :=
    ⟨correct χ z, fun hz => (mult_eq χ z).trans (_root_.ite_eq_right hz)⟩
  energy j p s h := by
    obtain ⟨he,hs,hi⟩ := (seams s).energy_formula j p (fun z => h z.t z.g)
    refine ⟨fun v g => hi g v, fun M => ?_⟩
    suffices HasSum ((fun z => P2.Seam.energyTerm p z.1 z.2) ∘
        (irr (K := K)).prodCongr (Equiv.refl ℝ)) (2 * weights.energy s) by
      refine this.congr_fun fun z => ?_
      rw [mult_critical, hs_eq]
      rfl
    rw [Equiv.hasSum_iff]
    exact jointSum (P2.Seam.energyTerm p)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) he hs

lemma energy_neg (s : Seam) : weights.energy (-s) = weights.energy s := by
  rw [energy_eq,map_neg]
  exact (seams s).energy_neg

open CategoryTheory
attribute [local instance 2000] Preorder.smallCategory
variable {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
  [(Ind.yoneda (C := C)).PreservesZeroMorphisms]
  [MonoidalCategory C] [Length C]
  {W : Pole ⥤ C} {R : Cohomology C}


lemma cancels (h : RiemannRoch weights W R)
    {s A B} (ha : Cancels weights s A B) :
    Concentrated R (pair A B (-s)) 1 (weights.energy s) := by
  have zm :
      (weights.width A + weights.μ (-s)) * (weights.width B + weights.ν (-s)) = 0 := by
    rcases ha with h|h <;> simp [h]
  obtain ⟨_,_,hx⟩ := h.two_axes (-s)
  simpa only [energy_neg, zm, sub_zero] using (hx A B).2.1 zm.le

end Spectral
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

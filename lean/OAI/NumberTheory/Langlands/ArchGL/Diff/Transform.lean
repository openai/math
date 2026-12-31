module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import OAI.NumberTheory.Langlands.ArchGL.Diff.Difference
public import OAI.NumberTheory.Langlands.AddCharacter
import OAI.NumberTheory.Langlands.ArchGL.Mira.Fourier
import OAI.NumberTheory.Langlands.HilbRepIntegral

/-!
# Regularized Fourier evaluation

Given a function with integrable differences in every direction (of some high order),
we evaluate the Fourier transform at any nontrivial character via differences.
We need only uniqueness of regularization based on change of direction, not order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Diff

open _root_.MeasureTheory

variable {X : Type*} [AddCommGroup X]

lemma δ_comm (v w : X) (f : X → ℂ) (n m : ℕ) :
    δ v (δ w f n) m = δ w (δ v f m) n := by
  have h (F : X → ℂ) (x) :
      δ w (fun y => F (y+v) - F y) n x = δ w F n (x+v) - δ w F n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      simp only [δ, ih, add_right_comm x w v]
      abel
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x
    rw [δ, ih]
    exact (h _ _).symm

section

variable [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) (ψ : AddCharacter X)

def FT (f : X → ℂ) : ℂ := ∫ x, (ψ (-x) : ℂ) * f x ∂μ

variable [IsTopologicalAddGroup X] [BorelSpace X] [μ.IsAddHaarMeasure]

lemma FT_add (f : X → ℂ) (v : X) :
    FT μ ψ (fun x => f (x+v)) = ψ v * FT μ ψ f := by
  unfold FT
  rw [← integral_const_mul]
  nth_rw 2 [← integral_add_right_eq_self _ v]
  congr 1
  funext x
  rw [← mul_assoc, ← Circle.coe_mul, ← ψ.map_add, neg_add_rev, add_neg_cancel_left]

variable {μ} {f g : X → ℂ}

omit [μ.IsAddHaarMeasure] in
lemma twist (hf : Integrable f μ) : Integrable (fun x => (ψ (-x) : ℂ) * f x) μ :=
  hf.mono ((continuous_subtype_val.comp (ψ.continuous.comp continuous_neg)).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (by simp)

lemma int_δ (hf : Integrable f μ) (v) (n) : Integrable (δ v f n) μ := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.comp_add_right v).sub ih

lemma FT_δ (hf : Integrable f μ) (v) (n) :
    FT μ ψ (δ v f n) = ((ψ v : ℂ)-1)^n * FT μ ψ f := by
  induction n with
  | zero => simp [δ]
  | succ n ih =>
    unfold FT
    simp_rw [δ, mul_sub]
    rw [integral_sub (twist ψ ((int_δ hf v n).comp_add_right v)) (twist ψ (int_δ hf v n))]
    change FT μ ψ (fun x => _) - FT μ ψ (δ v f n) = _ * FT μ ψ f
    rw [FT_add, ih]
    ring

lemma exchange {n : ℕ} (h : ∀ v, Integrable (δ v f n) μ) (v w) :
    ((ψ v : ℂ)-1)^n * FT μ ψ (δ w f n) = ((ψ w : ℂ)-1)^n * FT μ ψ (δ v f n) := by
  rw [← FT_δ ψ (h w), ← FT_δ ψ (h v), δ_comm]

end

variable {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
lemma exists_FT_clm {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E]
    [SequentialSpace E] [Module ℂ E] [BarrelledSpace ℂ E]
    (A : Y → E →L[ℂ] ℂ) {v : Y} {n : ℕ}
    (hi : ∀ e, Integrable (δ v (fun y => A y e) n) μ)
    (ψ : AddCharacter Y) :
    ∃ L : E →L[ℂ] ℂ, ∀ e, L e = FT μ ψ (δ v (fun y => A y e) n) := by
  have he (y e) : δ v A n y e = δ v (fun y => A y e) n y :=
    δ_map (v := v) (f := A) (g := fun y => A y e) (w := v) id (fun _ => rfl)
      (fun F => F e) (fun _ _ => rfl)
      (fun _ => rfl) n y
  let T := fun y => (ψ (-y) : ℂ) • δ v A n y
  refine ⟨pointInt μ T, fun e => ?_⟩
  have hT (e) : (fun y => T y e) = fun y => (ψ (-y) : ℂ) * δ v (fun y => A y e) n y := by
    simp [T, he]
  rw [pointInt_apply (fun e => (hT e).symm ▸ twist ψ (hi e)), hT]
  rfl

variable [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {f : Y → ℂ}

/-- Vanishing of the regularized transform forces high differences to vanish. -/
lemma δ_zero {v : Y} {n : ℕ} (hi : Integrable (δ v f n) μ)
    (h : ∀ ψ : AddCharacter Y, ψ ≠ 1 → FT μ ψ (δ v f n) = 0) :
    δ v f (n+1) =ᵐ[μ] 0 := by
  have he : δ v f (n+1) = δ v (δ v f n) 1 := by funext; simp [δ]
  rw [he]
  have hFT (ψ) : FT μ ψ (δ v (δ v f n) 1) = 0 := by
    rw [FT_δ ψ hi]
    by_cases hp : ψ = 1
    · simp [hp]
    · rw [h _ hp, mul_zero]
  let E := (Module.finBasis ℝ Y).toDualEquiv
  let B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ := E.toLinearMap
  have : B.IsPerfPair := .of_bijective _ E.bijective
  refine Mira.ae_zero μ B (int_δ hi _ _) (fun a => ?_)
  let ψ : AddCharacter Y := .mk (fun x => Real.fourierChar (B a x))
    (by intros; rw [map_add, AddChar.map_add_eq_mul])
    (Real.continuous_fourierChar.comp (B a).continuous_of_finiteDimensional)
  simpa only [FT, ψ, AddCharacter.mk_apply, map_neg] using hFT ψ

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] [μ.IsAddHaarMeasure] in
/-- Covariance before regularization. Here the measure change is supplied by `hA`;
`d` is the inverse Jacobian. -/
lemma covariance (A : Y → Y) (ha : ∀ x y, A (x+y) = A x + A y)
    {d : ℂ} (hA : ∀ F : Y → ℂ, (∫ x, F (A x) ∂μ) = d * ∫ x, F x ∂μ)
    {g : Y → ℂ} {c : ℂ} (hg : ∀ x, g x = c * f (A x))
    {φ ψ : AddCharacter Y} (hc : ∀ x, φ (A x) = ψ x)
    (v : Y) (n : ℕ) :
    FT μ ψ (δ v g n) = c * (d * FT μ φ (δ (A v) f n)) := by
  have hd (x) : δ v g n x = c * δ (A v) f n (A x) := by
    induction n generalizing x with
    | zero => exact hg x
    | succ n ih => simp [δ, ih, mul_sub, ha]
  unfold FT
  rw [← hA, ← integral_const_mul]
  congr 1
  funext x
  rw [hd, ψ.map_neg, φ.map_neg, hc, mul_left_comm]

end OAI.NumberTheory.Langlands.ArchGL.Diff

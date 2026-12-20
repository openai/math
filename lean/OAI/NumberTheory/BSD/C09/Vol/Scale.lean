module

public import OAI.NumberTheory.BSD.C09.Vol.Numerics
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Scaling wave graphs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Edges

variable {ι κ : Type}

/-- Scale amplitudes by the positive part of a scalar. -/
instance : SMul ℝ (Edges ι WaveSum) where
  smul c P := P.map (c • ·) (smul_zero _) (fun _ => by simp)

@[simp] theorem smul_apply (c : ℝ) (P : WGraph ι) (i j) :
    (c • P) i j = c • P i j := rfl

instance : DistribSMul ℝ (Edges ι WaveSum) where
  smul_add _ _ _ := ext fun _ _ => smul_add _ _ _
  smul_zero _ := ext fun _ _ => smul_zero _

instance : SMulWithZero ℝ (Edges ι WaveSum) where
  zero_smul _ := ext fun _ _ => zero_smul _ _

@[simp] theorem one_smul_wave (P : WGraph ι) : (1 : ℝ) • P = P :=
  ext fun _ _ => WaveSum.one_smul_real _

/-- Vertex scaling with log-frequencies `s`: edge mixed degrees are
multiplied by `exp ((s i + s j)/2)`, masses by `exp (s j)`,
and log windows translated by `s i - s j`. -/
def weight (P : WGraph ι) (s : ι → ℝ) : WGraph ι where
  edge i j := (P i j).weight (s i) (s j)
  diag _ := by rw [P.diag, WaveSum.weight_zero]
  rev _ _ := by rw [WaveSum.star_weight, P.rev]

@[simp] theorem weight_apply (P : WGraph ι) (s : ι → ℝ) (i j) :
    P.weight s i j = (P i j).weight (s i) (s j) := rfl

@[simp] theorem weight_zero (s : ι → ℝ) :
    (0 : WGraph ι).weight s = 0 := ext fun _ _ => WaveSum.weight_zero _ _

@[simp] theorem weight_add (P Q : WGraph ι) (s : ι → ℝ) :
    (P + Q).weight s = P.weight s + Q.weight s :=
  ext fun _ _ => WaveSum.weight_add _ _ _ _

theorem weight_const (P : WGraph ι) (s : ℝ) :
    P.weight (fun _ => s) = Real.exp s • P :=
  ext fun _ _ => WaveSum.weight_self _ _

@[simp] theorem weight_zero' (P : WGraph ι) : P.weight 0 = P :=
  ext fun _ _ => WaveSum.weight_zero_zero _

theorem weight_weight (P : WGraph ι) (s t : ι → ℝ) :
    (P.weight s).weight t = P.weight (s + t) :=
  ext fun _ _ => WaveSum.weight_weight _ _ _ _ _

theorem weight_sub (P : WGraph ι) (s : ι → ℝ) (f : κ → ι) :
    (P.weight s).sub f = (P.sub f).weight (s ∘ f) := rfl

@[simp] theorem mass_weight [Fintype ι] (P : WGraph ι) (s : ι → ℝ) (i : ι) :
    (P.weight s).mass i = Real.exp (s i) * P.mass i := by
  simp [mass, WaveSum.mass_weight, Finset.mul_sum]

open Sum

theorem weight_aug (P : WGraph ι) (p : ι → WaveSum) (s : ι ⊕ Unit → ℝ) :
    (P.aug p).weight s =
    (P.weight (s ∘ inl)).aug (fun i => (p i).weight (s (inl i)) (s (inr ()))) := by
  apply ext
  rintro (i|_) (j|_)
  · rfl
  · rfl
  · exact (WaveSum.star_weight _ _ _).symm
  · exact WaveSum.weight_zero _ _

end OAI.NumberTheory.BSD.C09.Edges

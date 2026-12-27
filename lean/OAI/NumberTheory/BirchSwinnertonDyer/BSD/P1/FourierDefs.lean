module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Law


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common MeasureTheory

variable {G : Type} [Group G]

section
variable [Finite G]

/-- Fourier matrix of a complex test. -/
def fourierC (r : Irr G) (f : G → ℝ → ℂ) (s : ℂ) : r.Mat :=
  r.fourier (fun g ↦ laplace (f g) (s - 1 / 2))

/-- Fourier matrix of a real test. -/
def fourier (r : Irr G) (f : G → ℝ → ℝ) : ℂ → r.Mat :=
  fourierC r (fun g x ↦ f g x)

def corr (L : Law G) (f h : G → ℝ → ℝ) (w : ℝ) : ℝ :=
  L.expect (fun a ↦
    (Law.uniform G).expect fun g ↦ ∫ x, f g x * h (a * g) (x + w))

end

lemma corr_def [Fintype G] (L : Law G) (f h : G → ℝ → ℝ) (w : ℝ) :
    corr L f h w = L.expect (fun a ↦
      (Nat.card G : ℝ)⁻¹ * ∑ g, ∫ x, f g x * h (a * g) (x + w)) := by
  simp only [corr, Law.expect_uniform, smul_eq_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

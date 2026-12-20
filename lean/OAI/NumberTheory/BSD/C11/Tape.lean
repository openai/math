module

public import OAI.NumberTheory.BSD.C11.H.Dimension.Gram
public import OAI.NumberTheory.BSD.C11.G.Balanced

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C11

abbrev Tape (ι : Type*) := Score ι × (ι → Tag)

namespace Tape

variable {ι : Type*}

def gram (x : Tape ι) : Gram ι :=
  x.1.gram

def signed (ε : ι → ℤ) (x : Tape ι) : ℝ :=
  x.1 1 (fun i => ↑(ε i))

theorem continuous_gram [Finite ι] : Continuous (gram (ι := ι)) :=
  Score.continuous_gram.comp continuous_fst

theorem continuous_eval [Finite ι] (z : ι → ℍ) (u : ι → ℂ) :
    Continuous (fun x : Tape ι => x.1 z u) := by
  cases nonempty_fintype ι
  have h : Continuous (fun x : Tape ι => x.1 z) :=
    Continuous.quad_app (E := ι → ℍ) (F := QuadraticMap ℝ (ι → ℂ) ℝ)
      continuous_fst (continuous_const (y := z))
  exact Continuous.quad_app (E := ι → ℂ) (F := ℝ) h (continuous_const (y := u))

theorem continuous_signed [Finite ι] (ε : ι → ℤ) : Continuous (signed ε) :=
  continuous_eval 1 _

variable [Fintype ι]

def tag (x : Tape ι) : Tag :=
  ∑ i, x.2 i

theorem continuous_tag : Continuous (tag (ι := ι)) := by
  unfold tag
  fun_prop

def Moment (β a : ℝ) (μ : Measure (Tape ι)) : Prop :=
  ∀ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) →
    G.LawMoment β (a * Fintype.card ι) μ tag (signed ε)

/-- Pointwise bounds and signed moments on a word. -/
structure Quality (a : ℕ) (μ : Measure (Tape ι)) : Prop where
  score : ∀ᵐ t ∂μ, IsScore t.1
  rank : ∀ᵐ t ∂μ, t.1.BoundedRank a
  tagLaw : TagLaw ((a : ℝ) * Fintype.card ι) μ tag
  moment : Moment (a : ℝ)⁻¹ a μ

end Tape
end OAI.NumberTheory.BSD.C11

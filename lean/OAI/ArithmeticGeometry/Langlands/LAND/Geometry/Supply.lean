module

public import OAI.ArithmeticGeometry.Langlands.LAND.CertificateAPI
public import OAI.ArithmeticGeometry.Langlands.LAND.Slot
public import OAI.NumberTheory.Langlands.RepeatBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Calls
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Stock

/-!
# Slot supply from certificates
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Slot Filter

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem supply [RepDescent.{0}] (h : Certified E S) : Supply S E := by
  intro Y strikes m ε hε b
  let δ := min (ε/2) ((ε/2)^2)
  have h₀ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ ε/2 := min_le_left ..
  have h₂ : δ ≤ (ε/2)^2 := min_le_right ..
  have h₃ : δ ≤ ε := by linarith
  filter_upwards [boards h (Fin m) (hue Y) h₀ ((m+1)*b)] with n hn
  intro G hG
  obtain ⟨B⟩ := hn _ (book_size G hG)
  obtain ⟨T⟩ := getTray B
  refine ⟨T.cloud,?_,?_,?_,?_,?_,?_⟩
  · exact fun a hy => (T.radius a hy).trans h₃
  · exact fun a hy hz => (T.horiz a hy hz).trans h₃
  · exact fun a hy hz => (T.disjoint a hy hz).trans h₃
  · intro _ _ _ a hy hhalf
    nlinarith only [T.merge a hy hhalf,h₂,hε,sq_nonneg ε]
  · intro _ _ t a hy _
    refine (T.calls a hy t).trans ?_
    linarith only [h₁,(Real.sqrt_le_iff.mpr ⟨by positivity,h₂⟩)]
  · exact fun a hy hg => ((T.served a hy).2 _ hg).trans h₃

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry

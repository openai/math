module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Page
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw

/-!
# Limiting raw volumes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Topology Tensor

/-- A sheet collects one nonarchimedean volume law at each scale K.
The costs of fixed denominators tend to zero along the ultrafilter. -/
structure Sheet (F : Type) [Field F] where
  U : Ultrafilter ℕ+
  abs : ℕ+ → AbsoluteValue F ℝ
  nonarch (K) : IsNonarchimedean (abs K)
  scale : ℕ+ → ℝ
  pos (K) : 0 < scale K
  tiny (d : ℕ+) : Tendsto (fun K => scale K * Real.log (abs K (d.val : F)⁻¹)) U (𝓝 0)
  raw : ℕ+ → Raw F
  law (K) : (raw K).Law (.finite (abs K) (nonarch K) (scale K) (pos K))

namespace Sheet

variable {F : Type} [Field F] (S : Sheet F) {B : Type}
  {s : Assay F B} {p : B → ℕ+} {A : Row s.C}

def tariff (K : ℕ+) : Tariff F :=
  .finite (S.abs K) (S.nonarch K) (S.scale K) (S.pos K)

/-- Raw volume of a page. -/
def vol (x : s.Page p A) : ℝ := limUnder S.U (fun K => (S.raw K).val (x.tri K))

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

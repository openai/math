module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
public import OAI.NumberTheory.Langlands.CForm

/-!
# Bright families in a moving film
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {X : N}
variable {p : ℕ} [Fact p.Prime]

/-- A window in positive coordinates. -/
def glint {A : FB C} {d : ℝ} (u : Sb (win d A)) : (LForm.base A).Cell :=
  (LForm.baseChart A).embed ((BL.ofSb u).move d)

/-- Glows uniformly through fixed moving-axis generators.

`Z` can be any set within a region, or e.g. multiple copies
for different readings. -/
def Film.Bright (f : Film p S F) {Z : Type} (j : Z → Cyc.K p)
    (q : Z → (LForm.base (F X)).Cell) : Prop :=
  ∀ P, Tint 0 P →
    (∀ d : ℝ, 0 ≤ d → ∀ x : S.pred X, P (fun z => glint (f.cut (j z) d x))) →
      Shines P q

end OAI.NumberTheory.Langlands.ArithmeticShtukas

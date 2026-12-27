module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Basic.Real.Basic

/-!
# Length function applicable on some objects

For instance when working with a frame in an ambient category (such as
an ind-category), we may have a length function only on the essential image
of a fully faithful exact functor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P2

universe v u

/-- A real length on an abelian subcategory with exact inclusion. No
extension or subquotient closure in the ambient category is required. To
simplify rewriting, `len` and isomorphism invariance are asked for all
objects (e.g., assign zero length off the subcategory of interest). -/
structure LocalLen (C : Type u) [Category.{v} C] [Abelian C] where
  ok : ObjectProperty C
  iso_closed : ok.IsClosedUnderIsomorphisms
  kernel_closed : ok.IsClosedUnderKernels
  cokernel_closed : ok.IsClosedUnderCokernels
  product_closed : ok.IsClosedUnderFiniteProducts
  len : C → ℝ
  iso {X Y} (e : X ≅ Y) : len X = len Y
  zero {X} (h : IsZero X) : len X = 0
  nonneg {X} (h : ok X) : 0 ≤ len X
  exact {S : ShortComplex C} (he : S.ShortExact) (h₁ : ok S.X₁)
    (h₂ : ok S.X₂) (h₃ : ok S.X₃) :
    len S.X₂ = len S.X₁ + len S.X₃

namespace LocalLen

attribute [instance] iso_closed kernel_closed cokernel_closed product_closed

variable {C : Type u} [Category.{v} C] [Abelian C]

def Faithful (L : LocalLen C) : Prop := ∀ ⦃X⦄, L.ok X → L.len X = 0 → IsZero X

/-- Rank. -/
def rk (L : LocalLen C) {X Y : C} (f : X ⟶ Y) : ℝ := L.len (image f)

end LocalLen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

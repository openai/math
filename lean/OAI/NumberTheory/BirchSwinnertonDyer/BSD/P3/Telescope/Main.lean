module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Hypotheses
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Scanner


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits SharedCat Stars

universe v u v' u'
variable {C : Type u} [Category.{v} C] [Preadditive C] [FDel C]
variable [HasFastSums C] [HasFastSplitting C]
variable {ι G : Type} [Group G] [LinearOrder ι]
variable {ℓ : ℝ} {bw : ι → ℝ} {b : Base ι G}
variable {X : Subtype (b.Short ℓ) ⥤ C}

variable {A : Type u'} [Category.{v'} A] [Abelian A]
variable [HasLimitsOfSize.{0,0} A] [AB5StarOfSize.{0,0} A]
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- Formal cohomology vanishes in high degrees (vertex in degree 1 + r). -/
theorem vanish (hℓ : 0 < ℓ) (hb : ∀ i ∈ b.axes, 0 < bw i)
    (hX : Fast12 X ℓ bw) (p : ℕ)
    (m : Meter C) [m.Lawful]
    (hs : Nonempty (Summation m))
    (hest : Estimates m X bw p)
    (J : Finset ι) (hJ : (J : Set ι) ⊆ b.axes)
    (r k : ℤ) (hk : p + 1 < k - r) (hsize : k - r + 2 + p ≤ J.card)
    (U : C ⥤ A) [U.Additive]
    (F : FaceLimit (X ⋙ U)) :
    IsZero (((faceCochain r J).obj F.diagram).homology k) := by
  exact (hest.trims hs hℓ hb hX J hJ r k hk hsize).vanish hℓ hX (by omega) (by omega) U F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope

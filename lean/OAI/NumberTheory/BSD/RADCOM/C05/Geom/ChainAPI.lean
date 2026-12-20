module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Chain
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-!
# Auxiliary definitions for the grading calculus
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.WProd
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
variable {w : ι → {r : ℝ // 0 < r}}

/-- Block scalar flag. -/
def central (s : ι → ℝ) : F (WProd L w) := join fun i => anchor (s i)

/-- Translation by block-scalar scores. -/
def translate (s : ι → ℝ) (x : F (WProd L w)) : F (WProd L w) :=
  cadd x (central s)

end OAI.NumberTheory.ShaFiniteness.WProd

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

section
variable {L : Type*} [RankLat L] (a b : L) [Fact (a ≤ b)]

/-- Restrict a cut to an interval. -/
def layerCut (U : L) : Set.Icc a b :=
  ⟨a ⊔ b ⊓ U, le_sup_left, sup_le Fact.out inf_le_left⟩

/-- Restrict a flag to an interval. -/
def layerFlag : F L → F (Set.Icc a b) := pushF (layerCut a b)
end

namespace FChain
section

variable {L : Type*} [PartialOrder L] [BoundedOrder L] (c : FChain L)

/-- Endpoint in the chain. -/
def Edge (U : L) : Prop := U = ⊥ ∨ ∃ i, U = c.hi i

/-- A cut aligned with the chain (comparable with each endpoint). -/
def Aligned (U : L) : Prop := ∀ ⦃V⦄, c.Edge V → V ≤ U ∨ U ≤ V

end

variable {L : Type*} [RankLat L] (c : FChain L)

/-- Flag aligned with the chain. -/
def AlignedF (x : F L) : Prop := ∀ t, c.Aligned (cut x t)

/-- Shorthand. -/
abbrev center (s : c.ι → ℝ) : F c.Gr := WProd.central s

/-- Componentwise admissible graded cuts. -/
def grOn (D : Set L) : Set c.Gr :=
  {U | ∀ i, (U i : L) ∈ D}

end FChain
end OAI.NumberTheory.BSD.RADCOM

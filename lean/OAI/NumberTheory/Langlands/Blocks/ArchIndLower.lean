module

public import OAI.NumberTheory.Langlands.IndSpec.ArchIndDefs
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.Blocks.ParabolicDefs

/-!
# Lower parabolic induction (definition)

We use lower block triangulars and right translation, with
square root of their modulus, i.e. inverse square root
of `Blocks.delta` (which is for upper).
This definition makes sense for every local field but our
results in `ArchInd` use it in the archimedean case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (K : Type) [NontriviallyNormedField K] [LocalFld K]

/-- Data for normalized induction from the lower parabolic. -/
def lowerSpec : IndSpec (MGL n K) (s.lower K) (∀ i, MGL (s.size i) K) where
  K := MGL.maxK n K
  emb := (s.lower K).subtype
  proj := s.lowerProj
  half := {
    toFun p := (√(s.delta (s.lowerProj p)))⁻¹
    map_one' := by simp
    map_mul' _ _ := by rw [map_mul, map_mul, Real.sqrt_mul (s.delta_pos _).le, mul_inv] }

variable {K}

/-- Induction of Hilbert representations from the lower parabolic. -/
abbrev lowerInd (τ : HilbRep (∀ i, MGL (s.size i) K)) : HilbRep (MGL n K) :=
  (s.lowerSpec K).ind τ

lemma lowerSpec_K : (s.lowerSpec K).K = MGL.maxK n K := rfl
lemma lowerSpec_emb : (s.lowerSpec K).emb = (s.lower K).subtype := rfl
lemma lowerSpec_proj : (s.lowerSpec K).proj = s.lowerProj := rfl

lemma lowerSpec_half (p : s.lower K) :
    (s.lowerSpec K).half p = (√(s.delta (s.lowerProj p)))⁻¹ := rfl

end OAI.NumberTheory.Langlands.Blocks

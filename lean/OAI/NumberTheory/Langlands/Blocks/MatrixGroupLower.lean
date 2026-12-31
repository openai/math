module

public import OAI.NumberTheory.Langlands.ParabolicTop
public import OAI.NumberTheory.Langlands.BinaryLower
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Additional basic API for lower parabolics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {R : Type} [CommRing R]

lemma det_lower (p : s.lower R) :
    MGL.det p.val = ∏ i, MGL.det (s.lowerProj p i) := by
  simp_rw [lowerProj_def, MGL.det_contragredient, Finset.prod_inv_distrib,
    ← s.det_parabolic, coe_lowerEquiv, MGL.det_contragredient, inv_inv]

/-- Levi embedding with target restricted to the lower parabolic. -/
def lowerBlock : (∀ i, MGL (s.size i) R) →* s.lower R :=
  s.block.codRestrict _ s.block_mem_lower

@[simp]
lemma coe_lowerBlock (m : ∀ i, MGL (s.size i) R) :
    (s.lowerBlock m : MGL n R) = s.block m := rfl

@[simp]
lemma lowerProj_lowerBlock (m : ∀ i, MGL (s.size i) R) :
    s.lowerProj (s.lowerBlock m) = m :=
  s.lowerProj_block _

lemma continuous_lowerBlock [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (s.lowerBlock (R := R)) :=
  s.continuous_block.subtype_mk _

end OAI.NumberTheory.Langlands.Blocks

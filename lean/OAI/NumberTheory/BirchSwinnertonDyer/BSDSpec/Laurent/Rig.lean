module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles

/-! # Wiring on positive rectangles -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

open SAC CategoryTheory Limits

/-- Positive rectangles on the finite axes I. -/
abbrev Chart (w : Weights) (I : Finset ℝ) :=
  {d : I → Pole // ∀ i, 0 < w.width (d i)}

/-- Wiring of coefficients by labels of arithmetic sections on a positive
rectangle d. Here just the formal properties, deferring its description
and in particular monicity of the inclusions. -/
structure Rig (P : Plaza) (w : Weights) (I : Finset ℝ) where
  W (d : Chart w I) : Ab ⥤ P.Δ
  [faithful (d) : (W d).Faithful]
  [additive (d) : (W d).Additive]
  [lex (d) : PreservesFiniteLimits (W d)]
  [cocont (d) : PreservesColimits (W d)]
  inc {d e} (h : d ≤ e) : W d ⟶ W e
  inc_refl (d) : inc (le_refl d) = 𝟙 _
  inc_trans {d e f} (h : d ≤ e) (k : e ≤ f) : inc h ≫ inc k = inc (h.trans k)

attribute [instance] Rig.faithful Rig.additive Rig.lex Rig.cocont

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

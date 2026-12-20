module

public import OAI.NumberTheory.BSD.C14.Cost.Defs
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.C14.Scale

/-!
# Beacon: the finite detection input from a signed-price bound

A concrete bundle/register carrying cuts `X t`, with separation and
cheap slope-modulated mixtures over the sectors. This interface allows
working without the abstract bank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor]

structure Beacon (v : A.Place) (u : Param) {ι : Type}
    (Z : A.Bundle) (block : ι → Z.DCut) (mark : ι → u.Γ)
    (Y V : A.Bundle) (Q : u.Γ → V.DCut) where
  /-- Register bundle. -/
  B : A.Bundle
  X : u.Γ → B.DCut
  theta : ℝ
  /-- Floor. -/
  L : (V ⊗ᵦ B).DCut
  pos : 0 < B.rank
  neutral : B.Neutral
  detects : ∃ t, (theta + 0.001) * B.rank ≤ len (X 0 ⊔ X t)
  contains (t : u.Γ) : Q t ⊗ᵈ X t ≤ L
  small : len L ≤ (theta + 0.0005) * (V ⊗ᵦ B).rank
  cheap : (V ⊗ᵦ B).DGood L ∧ (V ⊗ᵦ B).fee L ≤ 3 * (V ⊗ᵦ B).rank
  shift (z : u.Γ) :
    ∃ φ : (Y ⊗ᵦ (V ⊗ᵦ B)).DCut ≃o (Y ⊗ᵦ (V ⊗ᵦ B)).DCut,
      (∀ a, len (φ a) = len a) ∧ ∀ (y : Y.DCut) t,
        φ (y ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ X t) = y ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ X (z+t)
  cheapX (t : u.Γ) :
    let F := Y ⊗ᵦ (V ⊗ᵦ B)
    let x : F.DCut := (⊤ : Y.DCut) ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ X t
    F.DGood x ∧ F.fee x ≤ 3 * F.rank
  price (k : ℤ) (hk : |(k : ℝ)| ≤ u.L) (z : u.Γ) :
    liftPrice v u.T (Z ⊗ᵦ (Y ⊗ᵦ (V ⊗ᵦ B)))
      (⨆ i, block i ⊗ᵈ (⊤ : Y.DCut) ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ X (k • mark i + z))
      ≤ u.X ^ (-1/32 : ℝ)

end OAI.NumberTheory.BSD.C14.Detect

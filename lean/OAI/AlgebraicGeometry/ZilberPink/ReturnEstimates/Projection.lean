module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnData
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Projection of packet supply
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace Supply

variable {Y : Hall} {ι κ : Type} [Finite ι] {cc : ι → Y.A} {R : Set Y.Mark}

theorem comp {price} (h : Supply Y cc R price) (f : κ → ι)
    (hp : ∀ d a b δ, b ≤ a → price d a δ → price d b δ) :
    Supply Y (cc ∘ f) R price := by
  intro M J _ tag j₀
  obtain ⟨b, hb⟩ := h M tag j₀
  refine ⟨b, hb.home, hb.region, hb.hits, hp _ _ _ _ ?_ hb.cost⟩
  let z (i : ι) : b.leaf.D := ⟨_, b.mem (cc i)⟩
  calc
    _ = Arith.affineHeight (z ∘ f) := Arith.affineHeight_map (algebraMap b.leaf.D ℂ) _
    _ ≤ Arith.affineHeight z := Arith.affineHeight_comp_le (Set.finite_range z) f
    _ = _ := (Arith.affineHeight_map (algebraMap b.leaf.D ℂ) z).symm

theorem comp_coarse {C} (h : Supply Y cc R (coarsePrice C)) (f : κ → ι) :
    Supply Y (cc ∘ f) R (coarsePrice C) :=
  h.comp _ (fun _ _ _ _ le h => ⟨le.trans h.1, h.2⟩)

theorem comp_fine {k η} (h : Supply Y cc R (finePrice k η)) (f : κ → ι) :
    Supply Y (cc ∘ f) R (finePrice k η) :=
  h.comp _ (fun _ _ _ _ le h => (add_le_add_right le 1).trans h)

end Supply
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

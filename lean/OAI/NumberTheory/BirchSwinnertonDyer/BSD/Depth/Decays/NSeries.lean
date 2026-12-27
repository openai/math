module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Thin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCut

/-! # From decay to nuclear series -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.P3.Jensen
open scoped ENNReal

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [HasTower C]
variable [Linear ℝ C] [CostLinear ℝ C] [TowerCost C] [ShrinkRank C]

/-- Nuclear series criterion, from depth decay and polynomial target rank. -/
theorem Decays.nSeries {X Y : DSeq (Formal C)} {F : Mat X Y} {p q} (hf : EDecays F p q)
    {r : C → ℝ≥0∞} (hr : ∀ A, ShrinkRank.rk (𝟙 A) ≤ r A)
    (hy : PolyRank r (fun _ : Unit => 0) (fun _ => Y.base)) :
    NSeries hf.operator := by
  have hc := hf
  obtain ⟨c,_,h⟩ := hc
  let π : ℕ → Unit := fun _ => ()
  obtain ⟨g,hg⟩ := (((h.reindex π).coeff' (fun n => n)).strong_emit_base
    hr (hy.reindex π) (.const ..)).soft.bound
  refine ⟨g, fun n t ht => ?_⟩
  specialize hg n t ht
  rw [zero_sub, abs_zero, zero_add] at hg
  rw [Decays.operator_series, hf.emit_coeff]
  exact hg.trans (ENNReal.ofReal_le_ofReal (g.mono (le_add_of_nonneg_left (by positivity))))

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer

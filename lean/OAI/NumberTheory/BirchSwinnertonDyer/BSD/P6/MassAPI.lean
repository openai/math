module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Redepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.P6Budget

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.MassImpl.Clip


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P3.Vol BSD.P3.Potential BSD.P3.Jensen
open BSD.Bound Filter Metric
open scoped ENNReal Topology

namespace BSD.P6

variable {P : Probe} [P.Saturated] {X Y : RList}

section
variable {W : Ban ℂ P}

theorem RM.Rapid.nSeries {f : RM W X Y} (hf : f.Rapid) (hr : W.rank ≠ ⊤) :
    NSeries f.operator := by
  exact MassImpl.nSeries hf hr

variable {f : RM W X X}

theorem RM.Flat.exists_ld_ne_bot (hf : f.Flat) (hr : W.rank ≠ ⊤) :
    ∃ z, ld (𝟙 _ - f.operator) z ≠ ⊥ := by
  exact (MassImpl.singleton hf hr).exists_ld_ne_bot ()

theorem RM.Flat.wall (hf : f.Flat) (hr : W.rank ≠ ⊤) :
    Blue.Wall (riesz (ld (𝟙 _ - f.operator))) := by
  exact MassImpl.flat_wall hf hr

theorem Grid.Step.blue {G : Grid X} (hf : G.Step f) (hr : W.rank ≠ ⊤) :
    Blue (riesz (ld (𝟙 _ - f.operator))) 3 := by
  exact MassImpl.cubic hf hr

theorem Grid.Step.blue_thin {G : Grid X} (hf : G.Step f) (hr : W.rank ≠ ⊤) (ht : X.Thin) :
    Blue (riesz (ld (𝟙 _ - f.operator))) 2 := by
  exact MassImpl.quadratic hf hr ht

end

/-- Vanishing of compact-disk mass with auxiliary tail gain. -/
theorem RM.tendsto_riesz_zero {I : Type*} {W : I → Ban ℂ P}
    {f : ∀ i, RM (W i) X X} {s : I → ℝ} {a b c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : ∀ i, (W i).rank ≤ ENNReal.ofReal r)
    (hf : PMWeight (fun e : I × X × X => ell (s e.1) + RMat.size X X e.2)
      (fun _ => a) (fun _ => b)
      (fun e => -c * (|s e.1| + RMat.gain X X e.2.1 e.2.2))
      (fun e => f e.1 e.2.1 e.2.2))
    {l : Filter I} (hs : Tendsto s l atTop) {K : Set ℂ} (hk : IsCompact K) :
    Tendsto (fun i => riesz (ld (𝟙 _ - (f i).operator)) K) l (𝓝 0) := by
  exact (MassImpl.tested ha hc hr hf).tendsto_riesz_zero hs hk

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer

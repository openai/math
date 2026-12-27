module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Identify


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Tape
open H SharedCat

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] {a w : ℝ} {p : Profile}

/-- Rationality for all widths (the kernel being zero at widths below or equal to mass). -/
theorem rational_kernel (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV) :
    Rational (T.kernel w p) := by
  exact (Edges.formula T hp hc hb).rational

theorem cutDeg_kernel (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV) (hw : p.mu < w) :
    -cutDeg (T.kernel w p) = (w - p.mu) * p.nu + p.energy := by
  exact (Edges.formula T hp hc hb).cost hw

theorem size_diag_lower (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV)
    (ha : p.nu ≤ a) (hw : p.mu ≤ w) :
    (a - p.nu) * (w - p.mu) - p.energy ≤ size (T.diag a w p) := by
  exact (Edges.formula T hp hc hb).lower ha hw

theorem size_diag_upper (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV) :
    size (T.diag a w p) ≤ (a - p.nu)⁺ * (w - p.mu)⁺ := by
  exact (Edges.formula T hp hc hb).upper

theorem limit_size_diag (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV) (hw : p.mu < w) :
    Tendsto (fun a => (a - p.nu) * (w - p.mu) - size (T.diag a w p))
      atTop (𝓝 p.energy) := by
  exact (Edges.formula T hp hc hb).left hw

theorem limit_size_diag' (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV) (ha : p.nu < a) :
    Tendsto (fun w => (a - p.nu) * (w - p.mu) - size (T.diag a w p))
      atTop (𝓝 p.energy) := by
  exact (Edges.formula T hp hc hb).right ha

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer

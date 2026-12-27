module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.JCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.Ready.Join

/-! # Cusp surgery and Hardy inequality

`Ready.sew` constructs a low-energy field from collar estimates at the cusps (Ad
F.10). `hardy` uses a comparison field to extend a squared-distance estimate on
the core to the whole surface.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
open Set RS CAT RS.Modular
open scoped UpperHalfPlane

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]

/-- Low energy by cusp surgery. -/
theorem Ready.sew {G : ℍ → X → Y} {p o : X} {O : Y} {δ L : ℝ}
    (h : Ready G p o O δ L) :
    ∃ ψ : ℍ → Y, arena.Reg ψ ∧ arena.J ψ ≤ fee * δ ∧
      ∀ H ∈ Icc 2 (L+2), ∀ τ ∉ arena.tail H, dist (ψ τ) (G τ p) ≤ H * δ := by
  exact h.result

/-- Hardy inequality, tail comparison form. -/
theorem hardy {F ψ b : ℍ → X} (hF : arena.Reg F) (hψ : arena.Reg ψ) (hb : arena.Reg b)
    {U M H : ℝ} (hH : 2 ≤ H) (hU : ∀ τ ∉ arena.tail H, dist (F τ) (ψ τ) ≤ U)
    (hM : ∀ τ, dist (F τ) (b τ) ≤ M) :
    d2sq F ψ ≤ fee * (U^2 + M^2/H + arena.J ψ + arena.J b) := by
  exact via_hardy hF hψ hb hH hU hM

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery

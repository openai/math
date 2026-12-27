module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Climate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Tiny


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

variable {S : World} {X A P : Type} [Finite X] [Nonempty X] [Finite P] [Nonempty P]

/-- Internal smoothness for controlled block SL₂ at temperature 1,
given lower cap at 0. -/
theorem Sky.Lower.smooth_special {x : S.Sky X} (hx : x.Lower 0) :
    (x.fog _ 1).Smooth (special X P) := by
  exact Thermal.climate.supply.smooth_special hx

/-- Internal smoothness for controlled block GL₂ on a reading. -/
theorem smooth_read (S : World) (f : X → A) :
    ((S.read f 0 1).fog _ 1).Smooth (chambers X P) := by
  exact Thermal.climate.supply.smooth_read S f

/-- Small cost for analytic controlled blocks, uniform even in block count.
Only sampled blocks need satisfy the determinant condition (one in general;
on a reading, just independent of block index). -/
theorem cost_tiny {C : ℝ} (hc : 1 ≤ C) :
    ∃ D : ℝ, 1 < D ∧
    ∀ {S : World} {X P : Type} [Finite X] [Nonempty X] [Finite P] [Nonempty P]
      {x : S.Sky X} {a : ℝ} {z : X → ℂ} {v : P → ℂ → MatU (Fin 2)},
      x.Lower 0 →
      1/4 ≤ a →
      D ≤ a * S.k →
      (∀ y, ‖z y‖ ≤ Real.exp (-a * S.k)) →
      (∀ p, v p 0 = 1) →
      (∀ p i j w, ‖w‖ < C⁻¹ →
        DifferentiableAt ℂ (fun t => (v p t).mat i j) w) →
      (∀ p i j w, ‖w‖ < C⁻¹ → ‖(v p w).mat i j‖ ≤ C) →
      ((∀ y p, (v p (z y)).det = 1) ∨
        ((∀ y p q, (v p (z y)).det = (v q (z y)).det) ∧
          ∃ (A : Type) (f : X → A), x = S.read f 0 1)) →
      x.cost 1 (fun y => MatU.block (fun p => v p (z y))) ≤ D * Real.exp (-a / D) := by
  exact Thermal.climate.supply.cost_tiny hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

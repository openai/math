module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OverBan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Journey


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open BSD.P2 _root_.CategoryTheory CategoryTheory Probe Vol

variable {R : Realization}

/-- Nominal assembly, for all active axes disjoint from path. -/
theorem Trek.assembly [R.World] (p : Trek R .base .base)
    (A : Finset ℝ) (ha : Disjoint p.axes (pad A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃U⦄ ⦃g : RealOp R U⦄, p.Runs g →
      ∀ (n : ℕ) {V} (a : V ⟶ U),
      ∃ D, ∃ b : D ⟶ V,
        R.sat.loss b ≤ ENNReal.ofReal (Real.exp (-n)) ∧
        ∃ (ι : Type) (_ : Fintype ι) (f : ι → RealOp R D) (t : ι → Test R A D),
        g.res (b ≫ a) = ∑ j, f j ∧
        (Fintype.card ι : ℝ) ≤ Real.exp (C*(1+n)) ∧
        ∀ j, ((t j).band.Thin (Real.exp (-n))) ∧
          p.floor ≤ (t j).band.slope.lo ∧
          ((R.sat.over D).map R.W.incl ≫ (f j).hom =
            (t j).nom ≫ (R.sat.over D).map R.W.incl) ∧
          ∀ h : ℝ, 0 ≤ h →
            ocost (f j) (C*(1+h)) ≤ ENNReal.ofReal (Real.exp (-h)) := by
  exact p.assembly_impl A ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

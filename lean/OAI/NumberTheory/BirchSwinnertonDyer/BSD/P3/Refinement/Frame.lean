module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rename99
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Wide


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Refinement
open P2 Log

variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

omit [R.World] in
theorem refine_ref_nonneg (R : P2.Realization) (p : Nat.Primes) :
    0 ≤ mass (ordinary (RefinedPole p) R.ref) := by
  apply mass_ord_nonneg
  change 0 ≤ (R.b • Pole.H).width
  simpa using R.b_pos.le

/-- Scalar on refined twists at coefficients c^n. -/
noncomputable def fplus (n : ℕ) :
    Scalar (WideLayout _ Seam (refine_ref_nonneg R p))
      (Plot.any _) (M.palettePlus n) := by
  exact (Track.cloth M).level n

theorem fplus_goodFrame (n : ℕ) : (M.fplus n).GoodFrame := by
  exact (Track.cloth M).level_good n

instance instGoodFrame (n : ℕ) : (M.fplus n).GoodFrame := M.fplus_goodFrame n

abbrev plusRedHom (_M : Refinement R z c p) {m n : ℕ} (h : m ≤ n) :
    PlotHom (Plot.any (End (R.Wmod (c.val ^ n))))
      (Plot.any (End (R.Wmod (c.val ^ m)))) :=
  .toAny (R.red (pow_dvd_pow _ h)) _

theorem plusRedHom_supported {m n : ℕ} (h : m ≤ n) :
    (M.plusRedHom h).Supported (M.palettePlus n) (M.palettePlus m) :=
  fun _ _ hx => M.red_mem h hx

theorem fplus_baseChange {m n : ℕ} (h : m ≤ n) :
    (M.fplus n).baseChange (M.plusRedHom h) (M.plusRedHom_supported h) = M.fplus m := by
  exact (Track.cloth M).level_bc h (M.plusRedHom_supported h)

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer

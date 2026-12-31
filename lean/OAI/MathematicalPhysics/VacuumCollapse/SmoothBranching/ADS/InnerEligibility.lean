module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Row
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineSeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import Mathlib.Tactic.ScopedNS

/-!
# Test ranges and seat specification

See ADc and ADl.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open ADS.Tangent

/-- Seat from a valid singular leg. The regular waveforms use any
regular boxes as usual. The extended signal is from the leg's own
continuation through the cut. The bound for incoming rays uses one
particular quiet box. -/
def Star.Leg.seat (l : Star.Leg) (past : Box) : Seat where
  exp := l.seed.experiment
  cut θ := l.box.last θ.val
  B := (l.box.wave .future).dom
  signal := radiation l.box.news
  bound := past.catchBound + 3

sb_fix_matrix

namespace Tangent
open SmoothBranching.Extensions

/-- Regularity of the news signal in cylinder tensor frames. -/
theorem tensorAt_radiation {N : V 4 → Mat 3 3} {k : ℕ∞ω} {q : cyl}
    (hN : ContDiffAt ℝ (k + 1) N (cylMap q)) :
    cyl.TensorAt k (radiation N) q := by
  let P := jac (flat 4) (flat 3) sp
  let g (z : V 4) := pull (pd 0 N z) (P z)
  have hg : (flat 4).TensorAt k g (cylMap q) := by
    have hP : ContDiffAt ℝ k P (cylMap q) := by
      rw [show P = _ from (jacmat_eq_jac _).symm]
      exact contDiff_sp.contDiffAt.jacmat le_rfl
    exact Mfd.tensorAt_flat_iff.mpr
      ((hP.matrix_transpose.matrix_mul (hN.pd 0 le_rfl)).matrix_mul hP)
  have hir := (hg.pullback (cd_cylMap q)).const_smul (2 / 3)
  have he : radiation N = (2 / 3 : ℝ) • cyl.pullback (flat 4) cylMap g := by
    have hf : (fun z : cyl => z.2.val) = sp ∘ cylMap := by
      funext z
      exact (sp_tx ..).symm
    funext z
    rw [radiation, hf, jac_comp _ cd_sp.cdAt (cd_cylMap z), pull_mul]
    rfl
  exact he.symm ▸ hir

end Tangent

namespace Box

variable {k n : ℕ∞ω} {b : Box}

theorem WindowCalibration.cd_final (h : b.WindowCalibration k) :
    Cd (sph 2) line k (fun θ : sph 2 => b.final θ.val) :=
  fun θ => ((cdAt_iff_contDiffAt (flat 3) line).mpr
    (h.final_cd (sph.incl_ne_zero θ))).comp θ (sph.cd_incl k θ)

theorem FoldCalibration.cd_last (h : b.FoldCalibration k) :
    Cd (sph 2) line k (fun θ : sph 2 => b.last θ.val) :=
  fun θ => ((cdAt_iff_contDiffAt (flat 3) line).mpr
    (h.last_cd (sph.incl_ne_zero θ))).comp θ (sph.cd_incl k θ)

theorem WindowCalibration.isOpen (h : b.WindowCalibration k) :
    IsOpen (b.wave .future).dom :=
  isOpen_lt continuous_fst (h.cd_final.continuous.comp continuous_snd)

theorem WindowCalibration.tensorAt (h : b.WindowCalibration n) (hn : k + 1 ≤ n) :
    ∀ q ∈ (b.wave .future).dom, cyl.TensorAt k (radiation b.news) q :=
  fun q hq => tensorAt_radiation ((h.news_cd (sph.incl_ne_zero q.2)
    (le_of_lt hq)).of_le hn)

theorem PastCalibration.tensorAt (h : b.PastCalibration) (q : cyl) :
    cyl.TensorAt ∞ (radiation b.news) q :=
  tensorAt_radiation ((h.news_cd (sph.incl_ne_zero q.2)).of_le (by simp))

end Box

theorem afValid [Box.NewsAPI] : AFValidAPI where
  valid := by
    rintro E ⟨s, hs, rfl⟩
    refine ⟨hs.1.toSmoothVac, ?_, ?_⟩
    · rintro w (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact isOpen_univ
      · exact (Box.NewsAPI.window_calibration hb.1).isOpen
    · rintro w (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact fun q _ => (Box.NewsAPI.past_calibration hb.1).tensorAt q
      · exact (Box.NewsAPI.window_calibration hb.1).tensorAt (by simp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.afValid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

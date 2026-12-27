module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Harvest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Page
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Ray

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

open Sonar BSD.Sonar BSD.Common Taylor

private theorem flux_bound {T : Target} (hg : T.g = 1) (n) :
    |T.flux n| ≤ 2 * tick n * Real.exp (-tick n/2) := by
  by_cases hn : IsPrimePow n
  case neg =>
    rw [T.flux_zero hn, abs_zero]
    have := tick_nonneg n
    positivity
  obtain ⟨⟨p,k⟩,rfl⟩ := Target.size_range.mpr hn
  let n := p.val ^ (k+1)
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.pos
  have sp : (p.val:ℝ) ≤ n := by exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero k) _
  have np : 0 < (n:ℝ) := by linarith
  change |T.flux n| ≤ 2 * Real.log n * Real.exp (-Real.log n/2)
  have ht : |(T.t p (k+1):ℝ)| ≤ 2 * √n := by
    rw [show √n = _ from sqrt_size Subtype.val (p,k)]
    simpa [hg] using T.trace_bound p (k+1)
  rw [T.flux_primePow p.property k.succ_pos, abs_div, abs_mul, abs_neg,
    abs_of_nonneg (Real.log_nonneg hp), abs_of_pos np]
  calc
    _ ≤ Real.log n * (2 * √n) / n := by
      gcongr
    _ = _ := by
      rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log np]
      field_simp
      rw [Real.sq_sqrt np.le]

public theorem report_of_halfPlane [EC.HalfPlane] {T : Target} {N : ℕ}
    (hg : T.g = 1) (hN : HasLevel T.A N) :
    Report N (fun v => T.m (I*v)) T.flux := by
  obtain ⟨E,hE⟩ := exists_curve T.av (T.g_eq.symm.trans hg)
  have h : Completion T.A N E.page.G := by
    have e : Completion T.A E.conductor E.page.G := hE.symm ▸ completion_page E
    rw [level_unique T.av hN ⟨_,e⟩]
    exact e
  have q {z : ℂ} (hz : 1/2 < z.re) : echo N (logDeriv E.page.G) z = T.Q z := by
    rw [page_echo (T.gammaDegree_eq.trans hg) h hz, T.spectrum.extends_derivative.2 hz]
    change _ = logDeriv (fun w => T.D.L (1+w)) z
    rw [T.D_eq]
  refine Book.harvest ⟨page_sheet T.av h T.marks T.m_conj,
    fun {z} hz => ?_, flux_bound hg, fun {z} hz => ?_⟩
  · rw [q hz, T.hasSum_flux (fun n => exp (-z * tick n))]
    exact T.hasSum_Q z hz
  · rw [q (by linarith)]
    exact (T.norm_Q z hz).trans (by rw [hg]; norm_num)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

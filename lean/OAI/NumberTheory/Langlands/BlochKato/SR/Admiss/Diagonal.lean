module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shots
import OAI.NumberTheory.Langlands.BlochKato.SR.Linearity

/-! # The common diagonal profile -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Spectrum ι}
variable {K ρ i : ℝ} {I : Type} {l : Filter I} {z : I → Shot R K}

/-- Convergence of the horizontal and vertical losses, with moving arguments.
Their limits are lines of the same prescribed slope (in the exponential variable). -/
theorem Admiss.diagonal (h : Admiss ρ i l z) (hK : 0 < K)
    {s r : ℝ} (hs : s < 0) (hr : r < 0) {x y : I → ℝ}
    (hx : Tendsto x l (𝓝 s)) (hy : Tendsto y l (𝓝 r)) :
    Tendsto (fun n => ((z n).H (x n), (z n).V (y n))) l
      (𝓝 (i / (4 * Jθ) * Real.exp s, i / (4 * Jθ) * Real.exp r)) := by
  rw [tendsto_iff_ultrafilter]
  intro U le
  let S : Study R := ⟨I,U,K,hK,ρ,i,z,h.comp (tendsto_id.mono_left le)⟩
  have hx' := S.h_slide hs (hx.mono_left le)
  have hy' := S.v_slide hr (hy.mono_left le)
  rw [(S.line hs hr).1] at hx'
  rw [(S.line hs hr).2] at hy'
  exact hx'.prodMk_nhds hy'

end OAI.NumberTheory.Langlands.BlochKato.SR

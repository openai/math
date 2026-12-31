module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemDTurn
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemRadialLemmas

/-! # Regularity of AP residuals -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace BlackHoleFormation.Pulse.AP
open scoped Reg

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open Filter
open scoped ContDiff

ap_rules ap_Drow [ℝ, Q, Pt →L[ℝ] ℂ] : Drow where m z := by
  unfold Drow horiz
  ap_reg

section
variable {p : Pt} {e : ℝ} {m : ℕ∞ω}

@[ap_reg] theorem FullAt.Extensions.ContDiffAt.ap_D
    {f : Pt → ℂ} (hf : ContDiffAt ℝ (m + 1) f p) :
    ContDiffAt ℝ m (D e f) p := by
  change ContDiffAt ℝ m (fun p : Pt => Drow e p.u (fderiv ℝ f p)) p
  ap_reg

@[ap_reg] theorem FullAt.Extensions.ContDiffAt.ap_curl
    {f : Pt → Row} (hf : ContDiffAt ℝ (m + 1) f p) :
    ContDiffAt ℝ m (curl e f) p := by
  unfold curl
  ap_reg

variable {s : Pt → State} {l : Pt → ℝ} (hs : ContDiffAt ℝ (m + 1) s p)
include hs

@[ap_reg] theorem FullAt.Extensions.ContDiffAt.ap_nab (j) :
    ContDiffAt ℝ m (fun q => nab e s q j) p := by
  unfold nab
  ap_reg
  exact le_self_add

@[ap_reg] theorem FullAt.Extensions.ContDiffAt.ap_A (hd : (s p).det p.w ≠ 0) (j) :
    ContDiffAt ℝ m (fun q => A e s q j) p := by
  unfold A
  ap_reg
  · exact le_self_add
  · exact hd

@[ap_reg] theorem FullAt.Extensions.ContDiffAt.ap_B (hl : ContDiffAt ℝ m l p)
    (hg : (s p).Good p.w (l p)) (j) :
    ContDiffAt ℝ m (fun q => B e l s q j) p := by
  unfold B
  ap_reg
  · exact le_self_add
  · exact hg
  · exact hg.2.ne'

@[ap_reg] theorem FullAt.Extensions.ContDiffAt.ap_F (hl : ContDiffAt ℝ (m + 1) l p) :
    ContDiffAt ℝ m (F e l s) p := by
  unfold F Fa Fb Fc Ft Fq Fy
  ap_reg
  exact le_self_add

end
open Topology

open FullAt.Extensions

theorem FullAt.of_frequently {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt}
    (hs : ContDiffAt ℝ 1 s p) (hl : ContDiffAt ℝ 1 l p)
    (hg : (s p).Good p.w (l p)) (hf : ∃ᶠ q in 𝓝 p, FullAt e l s q) :
    FullAt e l s p := by
  have close {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Pt → G}
      (hc : ContDiffAt ℝ 0 f p) (hz : ∀ q, FullAt e l s q → f q = 0) :
      f p = 0 :=
    tendsto_nhds_unique_of_frequently_eq hc.continuousAt tendsto_const_nhds (hf.mono hz)
  constructor
  · exact hg
  · have : F e l s p = 0 :=
      close (hs.ap_F hl) (fun _ h => h.F_eq_zero)
    intro i j
    rw [this]
    rfl
  · intro j hj
    exact close (hs.ap_A hg.2.ne' j) (fun _ h => h.a j hj)
  · intro j hj
    exact close (hs.ap_B (hl.of_le (by decide)) hg j) (fun _ h => h.b j hj)
end BlackHoleFormation.Pulse.AP

end
end

end OAI.MathematicalPhysics.VacuumCollapse

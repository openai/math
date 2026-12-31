module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemRegularComplex
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle

/-! # Angle calculus for locally converging families

Registers `ap_reg` for the pointwise angle constructions.
For the derivatives `eth`, `ethBar`, use the `.ap_eth`, `.ap_ethBar`
lemmas on families jointly with the spinor. For example
`h : TendsCAt (k+1) l f f₀ (z,u)` on `E × Q` gives
`h.ap_eth : TendsCAt k ...`, with the same domain and point.
These use one extra derivative and do not assume spin or a nonzero angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace BlackHoleFormation.Pulse.AP
open SmoothBranching SmoothBranching.Extensions
open scoped AP.Reg

open _root_.Set
open scoped ComplexConjugate _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open _root_.Filter
open scoped Topology

ap_rules ap_horiz [Q] : horiz where k z := contDiff_horiz.contDiffAt

ap_rules ap_rot [ℂ] : rot if (· ≠ 0) where k z := contDiffAt_rot

ap_rules ap_qsq [Q] : qsq where k z := contDiff_qsq.contDiffAt

ap_rules ap_n [Q] : n if (· ≠ 0) where k z := contDiffAt_n

ap_rules ap_eOne [Q] : eOne if (· ≠ 0) where k z := contDiffAt_eOne

ap_rules ap_eTwo [Q] : eTwo if (· ≠ 0) where k z := contDiffAt_eTwo

ap_rules ap_dyad [Q, V 3] : dyad if (fun u _ => u ≠ 0) where k z :=
  fun h => contDiffAt_dyad h z.2

ap_rules ap_axial [V 3, Q] : axial if (fun _ u => u ≠ 0) where k z :=
  fun h => contDiffAt_axial_uncurry h z.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {p : E × Q} {ι : Type*} {l : Filter ι}
  {f : ι → E × Q → ℂ} {f₀ : E × Q → ℂ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.ap_eth (h : TendsCAt (k+1) l f f₀ p) :
    TendsCAt k l (fun i x => eth (fun u => f i (x.1,u)) x.2)
      (fun x => eth (fun u => f₀ (x.1,u)) x.2) p := by
  have hd := h.fderiv2 le_rfl
  have hq := (tendsCAt_snd (p := p) (n := k) (l := l)).ap_horiz
  have hi := tendsCAt_fixed (x := p) (n := k) (l := l) (c := Complex.I)
  exact Reg.tends_div_const ((hd.clm_apply hq).sub (hi.mul (hd.clm_apply (hi.smul hq)))) (Real.sqrt 2 : ℂ)

lemma Extensions.ContDiffAt.ap_eth (h : ContDiffAt ℝ (k+1) f₀ p) :
    ContDiffAt ℝ k (fun x => eth (fun u => f₀ (x.1,u)) x.2) p :=
  (h.tendsCAt (l := pure ())).ap_eth.contDiffAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.ap_ethBar (h : TendsCAt (k+1) l f f₀ p) :
    TendsCAt k l (fun i x => ethBar (fun u => f i (x.1,u)) x.2)
      (fun x => ethBar (fun u => f₀ (x.1,u)) x.2) p := by
  have hd := h.fderiv2 le_rfl
  have hq := (tendsCAt_snd (p := p) (n := k) (l := l)).ap_horiz
  have hi := tendsCAt_fixed (x := p) (n := k) (l := l) (c := Complex.I)
  exact Reg.tends_div_const ((hd.clm_apply hq).add (hi.mul (hd.clm_apply (hi.smul hq)))) (Real.sqrt 2 : ℂ)

lemma Extensions.ContDiffAt.ap_ethBar (h : ContDiffAt ℝ (k+1) f₀ p) :
    ContDiffAt ℝ k (fun x => ethBar (fun u => f₀ (x.1,u)) x.2) p :=
  (h.tendsCAt (l := pure ())).ap_ethBar.contDiffAt

end BlackHoleFormation.Pulse.AP

end
end

end OAI.MathematicalPhysics.VacuumCollapse

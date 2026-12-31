module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Tender
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights
public import OAI.NumberTheory.Langlands.Study.StudyLine
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.ToneTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.Coupon
import OAI.NumberTheory.Langlands.Digit.WideGraph
import OAI.NumberTheory.Langlands.Digit.RowClosure
import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.Rack.Law
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.BLine.Radius

/-!
# Cost continuity using physical lights
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology
open Digit Meters Jensen

variable {p : Nat.Primes}
variable {V : Set (BLine (Tilt p (Cp p)))}
local notation "K" => Tilt p (Cp p)

attribute [local instance] rowAPI Rack.transferAPI Rack.natTransferWorks

private lemma cn_limit {f g : K → ℝ} (hv : IsOpen V) (hg : WPSHOn V g)
    (e : Digit.End) (c : ℝ)
    (eq : ∀ z, pt z ∈ V → g z = e.sign * 1 * f z + c)
    (h : ∀ b : Box K, b.set ⊆ V → ∀ᶠ z in glint b.set, f z.1 = f z.2)
    {x} (hx : x ∈ V) :
    ∃ a, Tendsto f x.cn (𝓝 a) := by
  have hc : ContinuousAt (extend g) x := by
    apply (hg x hx).continuousAt_of_resolution
    intro ε hε
    obtain ⟨b,hb,hs⟩ := exists_box (hv.mem_nhds hx)
    have d := h b hs
    rw [glint, eventually_inf_principal] at d
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformity_basis_dist.eventually_iff.mp d
    refine ⟨_, mem_interior_iff_mem_nhds.mp hb, δ, hδ, fun z w hz hw hzw ↦ ?_⟩
    rw [eq _ (hs hw), eq _ (hs hz), show f z = f w from hd (x := (z,w)) hzw ⟨hz,hw⟩]
    exact le_add_of_nonneg_right hε.le
  have ht := ((hc.tendsto.comp (tendsto_pt_cn x)).sub_const c).const_mul e.sign
  refine ⟨_, ht.congr' ?_⟩
  filter_upwards [(tendsto_pt_cn x).eventually (hv.eventually_mem hx)] with z hz
  simp only [Function.comp_apply, (hg _ hz).extend_pt, eq z hz]
  cases e <;> simp [Digit.End.sign]

public theorem tender_line (hv : IsOpen V) (hl : Lights (p := p) (line K) V) :
    Tender (line K) V := by
  obtain ⟨L⟩ := hl _ one_pos
  intro D _ _ _ U hU x hx
  obtain ⟨a,b,pres⟩ := hU
  obtain ⟨e,B,h⟩ := (pres.weaken le_rfl (le_max_right a b)).withSpread (le_max_left ..)
  obtain ⟨_,_,_,q,_,ξ,c,app,hb,_⟩ := PosModel.lease (D := .ofFinite D) L.valid L.renders h
    (r := max a b - a + 1) (by linarith [le_max_left a b]) (by linarith) le_rfl
  have mq : MarkOn L.T V L.g q :=
    .of_approx hv fun _ hs ε he =>
      let ⟨r,m,d⟩ := app ε he
      ⟨r,m.mono hs,fun z _ ↦ (dist_comm ..).trans_le (d z).le⟩
  refine cn_limit hv (mq.busemann_const ξ 0 hv L.joint) e c hb ?_ hx
  intro box hs
  have t : EvenTone (line K) box.set := evenTone_line box.isCompact
  filter_upwards [t.eqOn (pres.presented.mono hs)] with _ ht
  exact congrArg₂ (·-·) (gapOn_congr (eqOn_refl ..) ht)
    (gapOn_congr ht (eqOn_refl ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

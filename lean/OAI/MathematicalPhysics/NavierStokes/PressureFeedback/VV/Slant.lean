module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Rotor
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus

/-!
# Rotor calculus

Tilting a chart by a horizontal bias.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VV
open Analysis.AsymptoticField Set Cadence WindingPlacement LaunchLabels LaunchLabels.Address
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Address]

section
variable [Params] [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK]

theorem axial_region : OpenRep Address.axial :=
  AddressOK.region.preimage (f := mk3 0) (by fun_prop)

variable [HarmonicTransfer.BufferedCylinder.Day] [Act] {P d : ℝ} {T : 𝓡 → AsymptoticVector2}
variable {z : 𝓡}

theorem Bias.move (h : Bias P d T) (hz : z ∈ Address.axial) {y} (hy : ‖y - z‖ < 1) :
    ‖T y - T z‖ ≤ ‖y - z‖ * (P * d) := by
  have sub : uIcc z y ⊆ Address.axial :=
    fun _ hx => AddressOK.axial_margin hz ((col_step hx).trans_lt hy)
  refine (h.reg.ni.mono sub).norm_sub_le' (f' := dirDerivWithin univ 1 T) (fun x hx => ?_)
    (fun _ hx => h.slopes (sub hx))
  have r := h.reg.regAt (axial_region.isOpen.mem_nhds (sub hx))
  exact (hasDerivAt_dirDerivWithin r.diff).hasDerivWithinAt

/-- Local variations at the price given by the first derivative.
This covers even a bias handed off from the first tour, whose size
may exceed the horizontal width. -/
theorem Bias.centered (h : Bias P d T) (hz : z ∈ Address.axial)
    {u} (u0 : 0 ≤ u) (u1 : u < 1) (w : u ≤ (P * d ^ 2)⁻¹) :
    JetBound {v | ‖v‖ ≤ u} (fun y => T y - T z) z (u * (P * d)) := by
  have i : Metric.closedBall z u ⊆ Address.axial :=
    fun _ hy => AddressOK.axial_margin hz ((mem_closedBall_iff_norm.mp hy).trans_lt u1)
  apply (h.reg.sub (.const (T z))).interp axial_region.isOpen i (JetThick.closedBall z u).step
    (fun y hy => ((h.jets (i hy)).mono_set (fun _ hv => le_trans hv w)).sub (JetBound.const (T z)))
  · intro y hy
    have b := mem_closedBall_iff_norm.mp hy
    exact (h.move hz (b.trans_lt u1)).trans
      (mul_le_mul_of_nonneg_right b ((norm_nonneg _).trans (h.slopes hz)))
  · exact Metric.mem_closedBall_self u0

end

omit [Address] in
theorem Rotor.split (z : Rotor) (p : AsymptoticVector3) :
    z.send p = p + mk3 (z.bias (p 2) + z.err p) (z.hop p) := by
  rw [err, add_sub_cancel]
  exact (congrArg (p + ·) (mk3_hor (z.send p - p))).trans (add_sub_cancel ..) |>.symm

omit [Address] in
theorem split_map {p : AsymptoticVector3} {x u v : ℝ}
    {f : AsymptoticVector3 → AsymptoticVector2} {g : AsymptoticVector3 → 𝓡}
    (i : PositiveOrderJetBound (window x u) id p (window x u))
    (j : PositiveOrderJetBound (window x u) f p {v | ‖v‖ ≤ x})
    (k : PositiveOrderJetBound (window x u) g p {w | ‖w‖ ≤ v})
    (widen : u ≤ v) :
    PositiveOrderJetBound (window x u) (fun t => t + mk3 (f t) (g t)) p (window x v) := by
  have m := (j.prod k).clm pair3.toContinuousLinearMap (R := window x v)
    (fun a ha => show mk3 a.1 a.2 ∈ window x v from ⟨by rw [hor_mk3]; exact ha.1, ha.2⟩)
  exact i.add m fun _ ha _ hb => window_add (window_mono le_rfl widen ha) hb

variable [Params] [HarmonicTransfer.BufferedCylinder.Day] [Act]

namespace Bearing
variable {r d H z} (h : Bearing r d H z)
include h

variable [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK]

theorem dirDerivWithin_send {p} (hp : p ∈ disk) (v) :
    dirDerivWithin univ v z.send p =
      v + mk3 (dirDerivWithin univ (v 2) z.bias (p 2) + dirDerivWithin univ v z.err p)
        (dirDerivWithin univ v z.hop p) := by
  have b := h.bias.reg.regAt (axial_region.isOpen.mem_nhds (AddressOK.axis hp))
  conv_lhs => rw [funext z.split]
  exact (HasRegularDerivAlongAt.id.add (CDAt.mk3 (((b.cdat _).comp
    (f := fun t : AsymptoticVector3 => t 2) (HasRegularDerivAlongAt.id.apply 2)).add
    ((h.err hp).reg.cdat _)) ((h.hop hp).reg.cdat _))).eqn

/-- Positive derivatives taken in a small window of directions send
into the larger window. The horizontal width itself is preserved.
Input must fit both jet rates (for bias and errors). -/
theorem maps {p} (hp : p ∈ disk) {x u v : ℝ}
    (x0 : 0 ≤ x) (u0 : 0 ≤ u) (u1 : u < 1) (widen : u ≤ v)
    (wh : x ≤ H⁻¹) (wz : u ≤ (r.bill * r.depth ^ 2)⁻¹)
    (wb : u ≤ (r.bill * d ^ 2)⁻¹)
    (small : u * (r.bill * d) ≤ x) (err : r.bill / d ^ 2 ≤ x) (hop : r.bill / d ^ 4 ≤ v) :
    PositiveOrderJetBound (window x u) z.send p (window x v) := by
  have sub := window_mono wh wz
  have i := PositiveOrderJetBound.refl p (window_zero x0 u0)
  have b := h.bias.centered (AddressOK.axis hp) u0 u1 wb
  have e := ((h.err hp).mono_set sub).mono err
  have k := ((h.hop hp).mono_set sub).mono hop
  have j : PositiveOrderJetBound (window x u) (fun t => z.bias (t 2) + z.err t) p {v | ‖v‖ ≤ x} := by
    have c := (b.mono small).comp_linear (x := p) (P := window x u)
      (ContinuousLinearMap.proj 2) (fun _ hv => hv.2)
    have d := (c.add e).mono (max_le le_rfl le_rfl)
    simpa only [← add_assoc, add_sub_cancel] using! d.map.const_add (z.bias (p 2))
  rw [funext z.split]
  exact split_map i j k.map widen

end Bearing
end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes

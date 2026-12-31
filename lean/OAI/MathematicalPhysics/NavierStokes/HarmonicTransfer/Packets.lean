module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Calculus of quiet packets

Algebra and derivative closure (`Base`, then also `BaseQ` concerning
rates in q). Vertical reserve for particular fields.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

section Horizontal

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y}

omit [Frame X] in
theorem Packet.Rate.norm_pd_le {f : Packet a} {r : ℝ} {v : X} (h : Rate v (fun _ => r) f)
    (ok : a.RateOK v (fun _ => r)) : ‖Packet.pd v f‖ ≤ r * ‖f‖ := by
  rw [mul_comm]
  simpa only [Function.iterate_one, pow_one] using h.norm_pd_iter_le 1 ok

theorem Panel.baseOK [Panel a] :
    a.SquareOK (fun _ => ‖sig‖) (fun _ => ‖baseLength‖⁻¹) where
  t := Panel.rate_sig
  z := Panel.rate_z (by tfast)
  stable _ _ _ _ _ _ := ⟨rfl, rfl⟩

theorem Packet.base_le_eRate (w : Width) (t z : 𝓡) : ‖baseLength‖⁻¹ ≤ eRate w t z :=
  le_min (le_trans (by cases w <;> tfast) (zRate_lower _ _))
    (le_trans (by tfast) (eraRate_lower _ _))

namespace Packet

variable {f g : Packet a}

theorem Base.sole (hf : Base f) : Sole f := hf.only

theorem Base.single (hf : Base f) : Single f := ⟨hf.real, hf.sole⟩

theorem Base.horizontal (hf : Base f) :
    Horizontal (fun _ => ‖sig‖) (fun _ => ‖baseLength‖⁻¹) f :=
  ⟨hf.real, hf.sole.low, hf.t, hf.z⟩

theorem base_iff : Base f ↔
    Sole f ∧ Horizontal (fun _ => ‖sig‖) (fun _ => ‖baseLength‖⁻¹) f :=
  ⟨fun h => ⟨h.sole, h.horizontal⟩, fun h => ⟨h.2.real, h.1, h.2.t, h.2.z⟩⟩

namespace Base

theorem «macro» (hf : Base f) (w : Width) : Macro w f := by
  rw [hf.sole.single]
  apply Macro.single_zero
  · exact (hf.t 0).mono (fun _ _ => norm_nonneg _) (fun _ _ => w.sig_le_tRate)
  · exact (hf.z 0).mono (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
      (fun _ _ => base_le_eRate ..)

theorem rt (hf : Base f) : Rate Frame.et (fun _ => ‖sig‖) f := hf.t

theorem rz (hf : Base f) : Rate Frame.ez (fun _ => ‖baseLength‖⁻¹) f := hf.z

theorem zero : Base (0 : Packet a) := base_iff.mpr ⟨.zero, .zero⟩

theorem neg (hf : Base f) : Base (-f) := base_iff.mpr ⟨hf.sole.neg, hf.horizontal.neg⟩

theorem add (hf : Base f) (hg : Base g) : Base (f + g) :=
  base_iff.mpr ⟨hf.sole.add hg.sole, hf.horizontal.add hg.horizontal⟩

theorem sub (hf : Base f) (hg : Base g) : Base (f - g) :=
  base_iff.mpr ⟨hf.sole.sub hg.sole, hf.horizontal.sub hg.horizontal⟩

theorem smul (hf : Base f) (c : 𝓡) : Base (c • f) :=
  base_iff.mpr ⟨hf.sole.smul _, hf.horizontal.smul c⟩

theorem smul_complex (hf : Base f) {c : 𝓒} (hc : star c = c) : Base (c • f) :=
  ⟨(hf.single.smul_complex hc).real, hf.sole.smul _, hf.rt.csmul c, hf.rz.csmul c⟩

variable [Panel a]

theorem one : Base (1 : Packet a) := base_iff.mpr ⟨.one, .one Panel.baseOK⟩

theorem two : Base (2 : Packet a) := one_add_one_eq_two (R := Packet a) ▸ one.add one

theorem mul (hf : Base f) (hg : Base g) : Base (f * g) :=
  base_iff.mpr ⟨hf.sole.mul hg.sole, hf.horizontal.mul hg.horizontal Panel.baseOK⟩

theorem pow (hf : Base f) (n : ℕ) : Base (f ^ n) :=
  base_iff.mpr ⟨hf.sole.pow _, hf.horizontal.pow Panel.baseOK _⟩

theorem inverse (hf : Base f) (h : ‖f - 1‖ < 1) : Base (Ring.inverse f) :=
  ⟨hf.single.inverse.real, hf.sole.inverse, hf.rt.inverse h Panel.baseOK.t,
    hf.rz.inverse h Panel.baseOK.z⟩

theorem pd (hf : Base f) (v) : Base (pd v f) :=
  base_iff.mpr ⟨hf.sole.pd _, hf.horizontal.pd Panel.baseOK _⟩

theorem dt (hf : Base f) : Base (dt f) := hf.pd _

theorem dz (hf : Base f) : Base (dz f) := hf.pd _

theorem dt_bound (hf : Base f) : ‖Packet.dt f‖ ≤ ‖sig‖ * ‖f‖ :=
  hf.rt.norm_pd_le Panel.baseOK.t

theorem dz_bound (hf : Base f) : ‖Packet.dz f‖ ≤ ‖baseLength‖⁻¹ * ‖f‖ :=
  hf.rz.norm_pd_le Panel.baseOK.z

end Base
end Packet

namespace Vert

variable {u : Packet a → Packet b} {f : Packet a}

theorem sole (hu : Vert u) (hf : Sole f) : Sole (u f) := by
  obtain ⟨_, _, h⟩ := hu
  exact fun i hi => by rw [h, hf i hi, _root_.map_zero]

theorem preservesSingle (hu : Vert u) (hf : Single f) : Single (u f) :=
  ⟨by rw [← hu.star, hf.real], hu.sole hf.sole⟩

theorem base (hu : Vert u) (hf : Base f) : Base (u f) :=
  base_iff.mpr ⟨hu.sole hf.sole,
    hu.horizontal (fun _ => ‖sig‖) (fun _ => ‖baseLength‖⁻¹) hf.horizontal⟩

end Vert

namespace VertVia

variable {ι R : Type} [Fintype ι] {site : R → ι → Packet a}
  {act : (Packet a → Packet a) → R → R} {u : R → Packet b} {j : R}

theorem preservesSingle (hu : VertVia site act u)
    (hj : ∀ i, Single (site j i)) : Single (u j) := by
  obtain ⟨_, hm, h⟩ := hu.decomp
  rw [h]
  exact Single.sum fun i _ => (hm i).preservesSingle (hj i)

end VertVia

end Horizontal

namespace Packet

variable {f g : Qpkt}

theorem baseQ_iff : BaseQ f ↔ Base f ∧ Rate (0, 1) (fun _ => ‖B‖) f :=
  ⟨fun h => ⟨h.toBase, h.q⟩, fun h => ⟨h.1, h.2⟩⟩

namespace BaseQ

theorem rq (hf : BaseQ f) : Rate (0, 1) (fun _ => ‖B‖) f := hf.q

theorem zero : BaseQ 0 := baseQ_iff.mpr ⟨.zero, .zero⟩

theorem one : BaseQ 1 := baseQ_iff.mpr ⟨.one, .one rate_q_B⟩

theorem neg (hf : BaseQ f) : BaseQ (-f) := ⟨hf.toBase.neg, hf.rq.neg⟩

theorem add (hf : BaseQ f) (hg : BaseQ g) : BaseQ (f + g) :=
  ⟨hf.toBase.add hg.toBase, hf.rq.add hg.rq⟩

theorem sub (hf : BaseQ f) (hg : BaseQ g) : BaseQ (f - g) :=
  ⟨hf.toBase.sub hg.toBase, hf.rq.sub hg.rq⟩

theorem mul (hf : BaseQ f) (hg : BaseQ g) : BaseQ (f * g) :=
  ⟨hf.toBase.mul hg.toBase, hf.rq.mul hg.rq rate_q_B⟩

theorem two : BaseQ 2 := one_add_one_eq_two (R := Qpkt) ▸ one.add one

theorem smul (hf : BaseQ f) (c : 𝓡) : BaseQ (c • f) :=
  ⟨hf.toBase.smul _, hf.rq.smul _⟩

theorem smul_complex (hf : BaseQ f) {c : 𝓒} (hc : star c = c) : BaseQ (c • f) :=
  ⟨hf.toBase.smul_complex hc, hf.rq.csmul _⟩

theorem pow (hf : BaseQ f) (n : ℕ) : BaseQ (f ^ n) :=
  ⟨hf.toBase.pow _, hf.rq.pow _ rate_q_B⟩

theorem inverse (hf : BaseQ f) (h : ‖f - 1‖ < 1) : BaseQ (Ring.inverse f) :=
  ⟨hf.toBase.inverse h, hf.rq.inverse h rate_q_B⟩

theorem pd (hf : BaseQ f) (v) : BaseQ (pd v f) :=
  ⟨hf.toBase.pd _, hf.rq.pd _ rate_q_B⟩

theorem dt (hf : BaseQ f) : BaseQ (dt f) := hf.pd _

theorem dz (hf : BaseQ f) : BaseQ (dz f) := hf.pd _

theorem dq (hf : BaseQ f) : BaseQ (dq f) := hf.pd _

theorem dq_bound (hf : BaseQ f) : ‖HarmonicTransfer.dq f‖ ≤ ‖B‖ * ‖f‖ :=
  hf.rq.norm_pd_le rate_q_B

end BaseQ
end Packet

/-! ## Vertical reserve

Run the quiet solver with more regularity in y than required in
later stages. Thus these packets are especially smooth in **both**
vertical directions.
-/

abbrev Packet.Velvet (f : Qpkt) : Prop :=
  Packet.Rate ((0, 1), 0) (fun _ => ‖P‖) f

class BedVelvet [AxisymmetricTransport] : Prop where
  y_Y (b i) : Velvet (AxisymmetricTransport.Y b i)
  y_p (b i) : Velvet (AxisymmetricTransport.p b i)
  y_u (b i) : Velvet (AxisymmetricTransport.u b i)
  y_shift (b i) : Velvet (AxisymmetricTransport.shift b i)

namespace Packet

theorem velvetOK : qSlab.RateOK ((0, 1), 0) (fun _ => ‖P‖) :=
  (rate_y (by tfast)).left

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

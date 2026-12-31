module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace Packet
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {b : Tile X}

/-- Inverse axial rate for the quiet fields on the emission interval. -/
abbrev baseLength : 𝓡 := cpowN (Ex.P + 8e15)

/-- Class of background packets. Real, zeroth harmonic only; very
slow axial variation. (Spelled out to keep this interface light;
see `Packets` for these conditions as `Sole`, `Single` and `Rate`.) -/
structure Base (f : Packet b) : Prop where
  real : star f = f
  only : ∀ l, l ≠ 0 → f l = 0
  t : ∀ l, TrigonometricField.Rate Frame.et (fun _ => ‖sig‖) (f l)
  z : ∀ l, TrigonometricField.Rate Frame.ez (fun _ => ‖baseLength‖⁻¹) (f l)

/-- As `Base` but in addition has a modest rate in the strip coordinate. -/
structure BaseQ (f : Qpkt) : Prop extends Base f where
  q : ∀ l, TrigonometricField.Rate (0, 1) (fun _ => ‖B‖) (f l)

end Packet

/-- Quiet layer. Area Y is absolute (radius squared over two). i and o
mark inner and outer faces; F is self-flux primitive for that side's
vacuum, p reduced pressure. Lane has axial velocity u, mass m, all
other *coordinate* velocity components zero. Its axial material coordinate differs
from the forecast label by del, or from z by shift; v0 the rest
speed. `masked` is an axial density factor transported like mass,
such that m is constant per lane times masked. `jump` is an
unreduced potential trace jump. -/
class AxisymmetricTransport where
  iY : Skt
  oY : Skt
  iF : Skt
  oF : Skt
  ip : Skt
  op : Skt
  Y : Block → Strip → Qpkt
  p : Block → Strip → Qpkt
  u : Block → Strip → Qpkt
  m : Block → Strip → Qpkt
  del : Block → Strip → Qpkt
  shift : Block → Strip → Qpkt
  v0 : Block → Strip → Qpkt
  masked : Block → Strip → Qpkt
  jump : Skt

open Packet

variable [AxisymmetricTransport]

/-- Sizes, rates and label/density transport for the background.
See also `BedLaneLaw` for the lane interpretation. -/
class BedEst : Prop where
  base_iY : Base AxisymmetricTransport.iY
  base_oY : Base AxisymmetricTransport.oY
  base_iF : Base AxisymmetricTransport.iF
  base_oF : Base AxisymmetricTransport.oF
  base_ip : Base AxisymmetricTransport.ip
  base_op : Base AxisymmetricTransport.op
  base_jump : Base AxisymmetricTransport.jump
  base_v0 (b i) : BaseQ (AxisymmetricTransport.v0 b i)
  base_u (b i) : BaseQ (AxisymmetricTransport.u b i)
  base_del (b i) : BaseQ (AxisymmetricTransport.del b i)
  base_shift (b i) : BaseQ (AxisymmetricTransport.shift b i)
  base_masked (b i) : BaseQ (AxisymmetricTransport.masked b i)
  base_m (b i) : BaseQ (AxisymmetricTransport.m b i)
  base_Y (b i) : BaseQ (AxisymmetricTransport.Y b i)
  base_p (b i) : BaseQ (AxisymmetricTransport.p b i)

  norm_iY_sub : ‖AxisymmetricTransport.iY - (2⁻¹ : 𝓒) • 1‖ ≤ ‖P‖⁻¹
  norm_oY_sub : ‖AxisymmetricTransport.oY - (2⁻¹ : 𝓒) • 1‖ ≤ Real.exp (-0.4)
  norm_iF : ‖AxisymmetricTransport.iF‖ ≤ ‖P‖⁻¹
  norm_oF : ‖AxisymmetricTransport.oF‖ ≤ Real.exp (-0.4)
  norm_ip : ‖AxisymmetricTransport.ip‖ ≤ ‖P‖⁻¹
  norm_op : ‖AxisymmetricTransport.op‖ ≤ ‖P‖⁻¹
  norm_v0 (b i) : ‖AxisymmetricTransport.v0 b i‖ ≤ ‖P‖
  norm_u_sub (b i) : ‖AxisymmetricTransport.u b i - AxisymmetricTransport.v0 b i‖ ≤ ‖P‖⁻¹
  norm_del (b i) : ‖AxisymmetricTransport.del b i‖ ≤ ‖P‖⁻¹
  norm_shift (b i) : ‖AxisymmetricTransport.shift b i‖ ≤ ‖P‖ * ‖emissionTimescale‖
  norm_dz_shift (b i) : ‖dz (AxisymmetricTransport.shift b i)‖ ≤ ‖P‖⁻¹ ^ 2
  norm_masked (b i) : ‖AxisymmetricTransport.masked b i‖ ≤ 1
  norm_m (b i) : ‖AxisymmetricTransport.m b i‖ ≤ 1
  norm_Y_sub (b i) : ‖AxisymmetricTransport.Y b i - (2⁻¹ : 𝓒) • 1‖ ≤ Real.exp (-0.4)
  norm_p (b i) : ‖AxisymmetricTransport.p b i‖ ≤ ‖P‖⁻¹

  norm_dt_u (b i) : ‖dt (AxisymmetricTransport.u b i)‖ ≤ ‖P‖⁻¹
  norm_dz_u (b i) : ‖dz (AxisymmetricTransport.u b i)‖ ≤ ‖P‖⁻¹ ^ 2
  norm_dt_oY : ‖dt AxisymmetricTransport.oY‖ ≤ Real.exp (-1.8 * Ex.P)
  norm_dt_Y (b i) : ‖dt (AxisymmetricTransport.Y b i)‖ ≤ Real.exp (-1.8 * Ex.P)
  norm_dz_Y (b i) : ‖dz (AxisymmetricTransport.Y b i)‖ ≤ Real.exp (-2.8 * Ex.P)

  dt_v0 (b i) : dt (AxisymmetricTransport.v0 b i) = 0
  shift_eq (b i) : dt (AxisymmetricTransport.shift b i) + AxisymmetricTransport.u b i *
    dz (AxisymmetricTransport.shift b i) = -AxisymmetricTransport.u b i
  masked_eq (b i) : dt (AxisymmetricTransport.masked b i) + dz
    (AxisymmetricTransport.u b i * AxisymmetricTransport.masked b i) = 0

namespace AxisymmetricTransport

variable [BedEst]

theorem norm_two_Y_sub_one (b i) :
    ‖2 * Y b i - 1‖ ≤ Real.exp (-0.4) := by
  rw [two_mul, ← two_smul 𝓒, ← smul_inv_smul₀ (show (2 : 𝓒) ≠ 0 by norm_num) (1 : Qpkt),
    ← smul_sub, norm_smul, norm_ofNat_col, one_mul]
  exact BedEst.norm_Y_sub b i

theorem norm_u (b i) : ‖u b i‖ ≤ ‖P‖ := by
  rw [← sub_add_cancel (u b i) (v0 b i)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le ((BedEst.norm_u_sub b i).trans (by tfast)) (BedEst.norm_v0 b i))

end AxisymmetricTransport
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

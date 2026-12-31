module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.IdealElasticResponse
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CompactDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PopulationEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators

/-!
# The speed layout, in packets

Part of the passage to emission dynamics (Paper II A8 and on). We take
profiles from `HarmonicTransfer.Data` into carrier packets — at label zero, with
the required numerical, derivative and rate estimates.

* Background for the reduced equations (`ElasticDrive.Base`): a static area
  profile and the compact population transported at velocity q. These
  include a cutoff, when applicable, on the distant axial scale L0.
* Ordinary (unmodulated) speeds and populations, here **without** such
  cutoffs. See `filmPop` for the population profile.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

@[expose] public section

namespace ElasticDrive
open Base

/-- Estimates on the time-dependent incident data. Here `m`
follows the compact free transport, `Yref` is stationary; `axisRef`
is its flat-in-z, untapered counterpart. -/
class BaseLaw [Challenge] [KPop] [DPop] [Base] : Prop where
  m_base (b) : Packet.BaseQ (m b)
  m_YRate (b) : Qpkt.YRate (m b)
  m_free (b) : Compact.travel (m b) = 0
  m_cost (b z q) : Packet.Over (m b) (QPatch z q) (.const ‖n0 b q‖)
  m_norm (b) : ‖m b‖ ≤ ‖K‖⁻¹ ^ 2
  m_apply (b) {x} (hx : x ∈ qSlab.dom) :
    m b 0 x = ↑(n0 b x.2 * sail (Frame.z x - x.2 * Frame.t x))
  m_apply_center (b) {x} (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ < ‖L0‖) :
    m b 0 x = n0 b x.2

  Yref_base (b) : Packet.Base (Yref b)
  Yref_YRate (b) : Ypk.YRate (Yref b)
  Yref_norm (b) : ‖Yref b‖ ≤ 1
  Yref_close (b) : ‖2 * Yref b - 1‖ ≤ ‖hM‖
  Yref_dt (b) : Packet.dt (Yref b) = 0
  Yref_dz (b) : ‖Packet.dz (Yref b)‖ ≤ ‖L0‖⁻¹
  Yref_apply (b) {x} (hx : x ∈ ySlab.dom) :
    Yref b 0 x = ↑(1 / 2 + nHeight b x.2 * sail (Frame.z x))

  axisRef_base (b) : Packet.Base (axisRef b)
  axisRef_YRate (b) : Ypk.YRate (axisRef b)
  axisRef_norm (b) : ‖axisRef b‖ ≤ 1
  axisRef_close (b) : ‖2 * axisRef b - 1‖ ≤ ‖hM‖
  axisRef_dt (b) : Packet.dt (axisRef b) = 0
  axisRef_dz (b) : Packet.dz (axisRef b) = 0
  axisRef_apply (b) {x} (hx : x ∈ ySlab.dom) :
    axisRef b 0 x = ↑(1 / 2 + nHeight b x.2)

  Yref_axisRef (b) {x} (hx : x ∈ ySlab.dom) (hz : ‖Frame.z x‖ < ‖L0‖) :
    Yref b 0 x = axisRef b 0 x

namespace BaseLaw

variable [Challenge] [KPop] [DPop] [Base] [BaseLaw]

theorem m_macro (b) {w} : Packet.Macro w (m b) := (m_base b).toBase.macro _

theorem Yref_macro (b) {w} : Packet.Macro w (Yref b) := (Yref_base b).macro _

theorem axisRef_macro (b) {w} : Packet.Macro w (axisRef b) := (axisRef_base b).macro _

theorem m_compact (b) {w} : CompactSym w (m b) := (m_macro b).compact (m_base b).q

end BaseLaw
end ElasticDrive

open Packet ElasticDrive.Pad

/-- Realizing the design velocities and film populations. -/
class LayoutPkt where
  designQ : Block → Strip → Qpkt
  popQ : Block → Strip → Qpkt

export LayoutPkt (designQ popQ)

def energyPkt [PadPop] (b : Block) : Ypk :=
  realPkt ySlab (fun x => padEnergy b x.2)

class LayoutPktLaw [Layout] [KPop] [DPop] [PadPop] [LayoutPkt] : Prop where
  design_profile (b i) : Profile (designQ b i) (design b i)
  design_unit (b i) : IsUnit (designQ b i)
  design_norm (b i) : ‖designQ b i‖ ≤ ‖P‖
  design_pd (b i) {v} (hv : v ∈ qSlab.cap) :
    ‖Packet.pd v (designQ b i)‖ ≤ ‖P‖⁻¹ ^ 4
  design_pad {b} (hb : b ≠ .outer) : designQ b .pad = P • Q
  inverse_profile (b i) : Profile (Ring.inverse (designQ b i)) (fun q => (design b i q)⁻¹)
  inverse_norm (b i) : ‖Ring.inverse (designQ b i)‖ ≤ ‖U‖⁻¹
  pop_base (b i) : BaseQ (popQ b i)
  pop_dt (b i) : dt (popQ b i) = 0
  pop_dz (b i) : dz (popQ b i) = 0
  pop_apply (b i) {x} (hx : x ∈ qSlab.dom) : popQ b i 0 x = filmPop b i x.1.2 x.2
  pop_norm (b i) : ‖popQ b i‖ ≤ ‖K‖⁻¹ ^ 2
  pop_pad_norm (b) : ‖popQ b .pad‖ ≤ ‖S / P ^ 2‖
  energy_base (b) : Base (energyPkt b)
  energy_apply (b) {x} (hx : x ∈ ySlab.dom) : energyPkt b 0 x = padEnergy b x.2
  pop_pad (b) : popQ b .pad = (P ^ 2)⁻¹ • (liftQ (energyPkt b) * wt)

end

open Set Packet ElasticDrive.Pad

/-! ## Jet directions and resulting packet rates

Horizontal length L0, variable y length, q length 1/B.
-/

attribute [local simp] Real.exp_nonneg

namespace LongDirs

abbrev plane := {u : 𝓡 | ‖u‖ ≤ ‖L0‖} ×ˢ {u : 𝓡 | ‖u‖ ≤ ‖L0‖}
abbrev y (r : ℝ) := plane ×ˢ {u : 𝓡 | ‖u‖ ≤ r}
abbrev q (r : ℝ) := y r ×ˢ {u : 𝓡 | ‖u‖ ≤ ‖B‖⁻¹}

theorem cap_plane : slab.cap ⊆ plane := by
  intro x hx
  have h : ‖K‖⁻¹ ≤ ‖L0‖ := by tfast
  exact ⟨le_trans hx.1 h, le_trans hx.2 h⟩

variable {r : ℝ}

theorem cap_y (hr : yBand.radius ≤ r) : ySlab.cap ⊆ y r :=
  fun _ hx => ⟨cap_plane hx.1, le_trans hx.2 hr⟩

theorem cap_q (hr : yBand.radius ≤ r) : qSlab.cap ⊆ q r :=
  fun _ hx => ⟨cap_y hr hx.1, le_trans hx.2 (by tfast : yBand.radius ≤ ‖B‖⁻¹)⟩

theorem et_y {s : 𝓡} (hr : 0 ≤ r) (hs : ‖s‖ ≤ ‖L0‖) :
    s • Frame.et ∈ y r := by
  simpa [y, plane, Frame.et_prod, Frame.et_base] using And.intro hs hr

theorem ez_y {s : 𝓡} (hr : 0 ≤ r) (hs : ‖s‖ ≤ ‖L0‖) :
    s • Frame.ez ∈ y r := by
  simpa [y, plane, Frame.ez_prod, Frame.ez_base] using And.intro hs hr

end LongDirs

open LongDirs

namespace Packet.RealJet

theorem base {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [Frame X] {b : Tile X} {p : Packet b} {f V A}
    (hf : RealJet p f V A)
    (ht : sig⁻¹ • Frame.et ∈ V) (hz : baseLength • Frame.ez ∈ V) :
    Base p where
  real := hf.real
  only := hf.sole
  t := hf.rate (by tfast) ht
  z := by
    rw [← norm_inv]
    exact hf.rate (by tfast) (by rwa [inv_inv])

theorem base_y {r p f A} (hf : RealJet (b := ySlab) p f (y r) A) (hr : 0 ≤ r) :
    Base p :=
  hf.base (et_y hr (by tfast)) (ez_y hr (by tfast))

theorem base_q {r p f A} (hf : RealJet (b := qSlab) p f (q r) A) (hr : 0 ≤ r) :
    BaseQ p where
  toBase := hf.base
    ⟨et_y hr (by tfast), show ‖_ • (0 : 𝓡)‖ ≤ ‖B‖⁻¹ by simp⟩
    ⟨ez_y hr (by tfast), show ‖_ • (0 : 𝓡)‖ ≤ ‖B‖⁻¹ by simp⟩
  q := hf.rate (by tfast) (by simp [q, y, plane, hr])

theorem yRate_y {p f A} (hf : RealJet (b := ySlab) p f (y 1) A) :
    Ypk.YRate p :=
  hf.rate_one (by simp [y, plane])

theorem yRate_q {p f A} (hf : RealJet (b := qSlab) p f (q 1) A) :
    Qpkt.YRate p :=
  hf.rate_one (by simp [q, y, plane])

end Packet.RealJet

namespace Lay

theorem coarse {u : 𝓡} (hu : ‖u‖ ≤ ‖B‖⁻¹) : ‖u‖ * ‖K * C‖ ≤ 1 :=
  (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (by tfast)

/-! ## Engine background -/

section Base
variable [Challenge]

theorem sail_center {x} (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ < ‖L0‖) :
    sail (Frame.z x - x.2 * Frame.t x) = 1 := by
  apply sail_eq_one
  refine um_sub_lt hz ?_
  rw [norm_mul, norm_of_mem_qBand hx.2, one_mul]
  exact (Time.norm_le (Panel.t_dom hx)).trans_lt (by tfast)

theorem sail_fit {x} (hx : x ∈ qSlab.dom) :
    JetBound (LongDirs.q 1) (fun y => sail (Frame.z y - y.2 * Frame.t y)) x 1 := by
  -- The shift moves on length L0 in these jet directions.
  have m := PositiveOrderJetBound.refl x (cap_q yBand.radius_lt.le qSlab.zero_mem_cap)
  have t : JetBound (q 1) (fun y => Frame.t y) x ‖L0‖ :=
    m.fst.fst.fst.cjet ((Time.norm_le (Panel.t_dom hx)).trans (by tfast))
  have v : JetBound (q 1) (fun y => y.2) x 1 :=
    (m.snd.mono (fun _ h => le_trans h (by tfast : ‖B‖⁻¹ ≤ 1))).cjet (qBand.norm_le hx.2)
  refine (sail_jet _).comp (m.fst.fst.snd.sub (v.mul_one_left t).map ?_)
  exact fun _ ha _ hb => um_sub ha hb

open BankPopBounds

variable [KPop] [DPop] [BankPopBounds]

def density (b : Bank) (x : Compact.Coord) : 𝓡 :=
  n0 b x.2 * sail (Frame.z x - x.2 * Frame.t x)

def densityPkt (b : Bank) := realPkt qSlab (density b)

theorem density_fits (b) :
    RealJet (densityPkt b) (density b) (q 1) (‖K‖⁻¹ ^ 2) := by
  have cap := cap_q yBand.radius_lt.le
  refine .pack cap ?_ ?_
  · exact ((is_n0 b).reg.after RegularOn.id.snd).mul (regular_sail.after
      ((RegularOn.id.clm Frame.z).sub (RegularOn.id.snd.mul (RegularOn.id.clm Frame.t))))
  · intro x hx
    have m := PositiveOrderJetBound.refl x (cap qSlab.zero_mem_cap)
    have n := ((is_n0 b).cjet _).comp (m.snd.mono (fun _ => coarse))
    exact (n.mul_one_right (sail_fit hx)).mono ((is_n0 b).norm_le _)

theorem density_cost (b z q) : Over (densityPkt b) (QPatch z q) (.const ‖n0 b q‖) := by
  intro x hx hp i
  rw [Cost.eval_const]
  have h : ‖x.2 - q‖ * ‖K * C‖ < 1 :=
    (mul_lt_mul_of_pos_right (show ‖x.2 - q‖ < ‖B‖⁻¹ from hp.2)
      (show 0 < ‖K * C‖ by tfast)).trans_le (by tfast)
  refine ((ev x (densityPkt b)).norm_apply_le i).trans ?_
  rw [(density_fits b).ev hx, norm_algebraMap', density, norm_mul, (is_n0 b).norm_eq h]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_sail _)

omit [BankPopBounds] in
theorem density_invariant (b) (x : Compact.Coord) (t : 𝓡) :
    density b (x + t • (Frame.et + x.2 • Frame.ez)) = density b x := by
  have hq : (x + t • (Frame.et + x.2 • Frame.ez)).2 = x.2 := by
    simp [Frame.et_prod, Frame.ez_prod]
  simp only [density, map_add, map_smul, Frame.z_et, Frame.t_et, Frame.z_ez, Frame.t_ez,
    hq, smul_eq_mul, mul_one, zero_add, mul_zero, add_zero]
  rw [mul_add, mul_comm t, add_sub_add_right_eq_sub]

theorem density_free (b) :
    dt (densityPkt b) + Q * dz (densityPkt b) = 0 := by
  have hs : Sole (densityPkt b) := (density_fits b).sole
  refine (hs.dt.add (profile_Q.sole.mul hs.dz)).ext .zero (TrigonometricField.ext fun x hx => ?_)
  have hp := (density_fits b).pd_val_zero hx (density_invariant b x)
  rw [pd_add_dir, pd_smul_dir, Pack.add_apply, TrigonometricField.add_apply,
    Pack.smul_apply, TrigonometricField.smul_apply,
    Algebra.smul_def] at hp
  rw [Pack.add_apply, TrigonometricField.add_apply, profile_Q.mul_apply _ _ hx]
  exact hp

/-! ### Reference areas -/

-- Toggle for multiplying the height by the sail.
def win : Bool → 𝓡 → 𝓡
  | true => sail
  | false => fun _ => 1

omit [KPop] [DPop] [BankPopBounds] in
theorem win_jet (i z) : JetBound {v | ‖v‖ ≤ ‖L0‖} (win i) z 1 := by
  cases i
  · exact (JetBound.const (1 : 𝓡)).mono norm_one.le
  · exact sail_jet z

def area (i : Bool) (b : Bank) (x : (𝓡 × 𝓡) × 𝓡) : 𝓡 :=
  1 / 2 + nHeight b x.2 * win i (Frame.z x)

def areaPkt (i : Bool) (b : Bank) : Ypk :=
  realPkt ySlab (area i b)

theorem area_fits (i b) : RealJet (areaPkt i b) (area i b) (y 1) 1 := by
  have cap := cap_y yBand.radius_lt.le
  refine .pack cap ?_ ?_
  · have h : Regular (win i) := by cases i; exact .const 1; exact regular_sail
    exact (RegularOn.const _).add (((nHeight_regular b).after RegularOn.id.snd).mul
      (h.after (.clm .id Frame.z)))
  · intro x hx
    have m := PositiveOrderJetBound.refl x (cap ySlab.zero_mem_cap)
    have hw := (win_jet i _).comp m.fst.snd
    have hn := (nHeight_cjet b hx.2).comp m.snd
    exact ((JetBound.const _).add (hn.mul hw)).mono (by tfast)

theorem area_close (i b) : ‖2 * areaPkt i b - 1‖ ≤ ‖hM‖ := by
  rw [two_mul]
  refine norm_le_ev fun x hx => ?_
  rw [RingHom.map_sub, RingHom.map_add, RingHom.map_one, (area_fits i b).ev hx,
    ← RingHom.map_add, ← RingHom.map_one (algebraMap 𝓡 _),
    ← RingHom.map_sub, norm_algebraMap']
  rw [area, add_add_add_comm, add_halves, add_sub_cancel_left]
  have h := um_mul_right (nHeight_cjet b hx.2).norm (win_jet i (Frame.z x)).norm
  exact um_add h h

theorem area_dt (i b) : dt (areaPkt i b) = 0 := by
  refine (area_fits i b).pd_zero (v := Frame.et) fun x _ t => ?_
  have h : (x + t • Frame.et).2 = x.2 := by simp [Frame.et_prod]
  rw [area, h, map_add, map_smul, Frame.z_et, smul_zero, add_zero]
  rfl

theorem axis_dz (b) : dz (areaPkt false b) = 0 := by
  refine (area_fits false b).pd_zero (v := Frame.ez) fun x _ t => ?_
  simp [area, win, Frame.ez_prod]

theorem area_dz (i b) : ‖dz (areaPkt i b)‖ ≤ ‖L0‖⁻¹ := by
  have h := (area_fits i b).pd_le (s := L0⁻¹) (by tfast)
    (LongDirs.ez_y zero_le_one (by rw [inv_inv]))
  rw [norm_inv, one_mul] at h
  exact h

/-! ### Putting the engine fields -/

local instance data : ElasticDrive.Base where
  m := densityPkt
  Yref := areaPkt true
  axisRef := areaPkt false

theorem baseLaw : ElasticDrive.BaseLaw where
  m_base b := (density_fits b).base_q zero_le_one
  m_YRate b := (density_fits b).yRate_q
  m_free := density_free
  m_cost := density_cost
  m_norm b := (density_fits b).norm_le
  m_apply b := (density_fits b).val
  m_apply_center b x hx hz := by
    change densityPkt b 0 x = _
    rw [(density_fits b).val hx, density, sail_center hx hz, mul_one]
  Yref_base b := (area_fits _ b).base_y zero_le_one
  Yref_YRate b := (area_fits _ b).yRate_y
  Yref_norm b := (area_fits _ b).norm_le
  Yref_close := area_close _
  Yref_dt := area_dt _
  Yref_dz := area_dz _
  Yref_apply b := (area_fits _ b).val
  axisRef_base b := (area_fits _ b).base_y zero_le_one
  axisRef_YRate b := (area_fits _ b).yRate_y
  axisRef_norm b := (area_fits _ b).norm_le
  axisRef_close := area_close _
  axisRef_dt := area_dt _
  axisRef_dz := axis_dz
  axisRef_apply b x hx := by
    change areaPkt false b 0 x = _
    rw [(area_fits _ b).val hx, area, win, mul_one]
  Yref_axisRef b x hx hz := by
    change areaPkt true b 0 x = areaPkt false b 0 x
    rw [(area_fits _ b).val hx, (area_fits _ b).val hx, area, win, sail_eq_one hz]
    rfl

end Base

omit [Scale] in
public theorem putBase :
    WStep (Challenge BankPopBounds) (ElasticDrive.Base : ElasticDrive.BaseLaw) := by
  filter_upwards with p
  intros
  exact ⟨data, baseLaw⟩

/-! ## Film packets -/

section Film
section Design

variable [Layout] [LayoutBounds]

open LayoutBounds (design_pos)

theorem design_speed (b i) : SpeedFits (design b i) ‖P‖ where
  reg := (LayoutBounds.reg b i).mono (subset_univ _)
  jet _ hq := by
    have hu := norm_mono (design_pos b i hq).le (LayoutBounds.high b i hq)
    exact ((LayoutBounds.cjet b i hq).mono_set
      (fun _ hv => le_trans hv (by tfast : ‖B‖⁻¹ ≤ 1))).mono (hu.trans (by tfast))

theorem inverse_speed (b i) : SpeedFits (fun q => (design b i q)⁻¹) ‖U‖⁻¹ where
  reg := (design_speed b i).reg.inv fun _ hq => (design_pos b i hq).ne'
  jet _ hq := by
    have hl := norm_mono (by tfast) (LayoutBounds.low b i hq)
    exact (((LayoutBounds.cjet b i hq).inv (design_pos b i hq).ne' le_rfl).mono_set
      (fun _ hv => le_trans hv (by tfast : ‖B‖⁻¹ ≤ 1))).mono (inv_anti₀ (by tfast) hl)

theorem design_pd (b i) {v} (hv : v ∈ qSlab.cap) :
    ‖Packet.pd v (speedPkt (design b i))‖ ≤ ‖P‖⁻¹ ^ 4 := by
  let s := P⁻¹ ^ 5
  have h : ‖s⁻¹ * v.2‖ ≤ ‖B‖⁻¹ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (show ‖v.2‖ ≤ yBand.radius from hv.2) (norm_nonneg _)).trans
      (by tfast)
  exact ((design_speed b i).realJet.pd_le (by tfast : s ≠ 0) h).trans (by tfast)

theorem design_pad {b} (hb : b ≠ .outer) : speedPkt (design b .pad) = P • Q := by
  refine ext_ev fun x hx => ?_
  rw [(design_speed _ _).profile.ev hx, LayoutBounds.pad hb,
    ev_real_smul, profile_Q.ev hx, RingHom.map_mul]
  exact (Algebra.smul_def _ _).symm

theorem design_mul (b i) :
    speedPkt (design b i) * speedPkt (fun q => (design b i q)⁻¹) = 1 := by
  refine ext_ev fun x hx => ?_
  rw [RingHom.map_mul, (design_speed b i).profile.ev hx, (inverse_speed b i).profile.ev hx,
    ← RingHom.map_mul, mul_inv_cancel₀ (design_pos b i hx.2).ne', RingHom.map_one, RingHom.map_one]

theorem design_unit (b i) : IsUnit (speedPkt (design b i)) :=
  ⟨⟨_, _, design_mul b i, (mul_comm ..).trans (design_mul b i)⟩, rfl⟩

theorem inverse_design (b i) :
    Ring.inverse (speedPkt (design b i)) = speedPkt (fun q => (design b i q)⁻¹) :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (design_unit b i)) (design_mul b i)

end Design

open PadPopBounds

theorem floor_cap : yBand.radius ≤ ‖shadeFloor‖ := by tfast

variable [PadPop]

theorem energy_fits [PadPopBounds] (b) :
    RealJet (energyPkt b) (fun x => padEnergy b x.2) (y ‖shadeFloor‖) ‖S‖ := by
  have cap := cap_y floor_cap
  refine .pack cap ((padEnergy_regular b).after RegularOn.id.snd) (fun x hx => ?_)
  exact ((padEnergy_cjet b hx.2).mono (padEnergy_le b hx.2)).comp
    ((PositiveOrderJetBound.refl x (cap ySlab.zero_mem_cap)).snd.mono fun v hv =>
      show ‖v‖ ≤ max _ _ from le_max_of_le_right hv)

variable [KPop] [DPop] [Layout]

local instance packets : LayoutPkt where
  designQ b i := speedPkt (design b i)
  popQ b i := realPkt qSlab (fun x => filmPop b i x.1.2 x.2)

variable [FilmPopBounds]

theorem pop_fits (b i) :
    RealJet (popQ b i) (fun x => filmPop b i x.1.2 x.2) (q ‖shadeFloor‖) (‖K‖⁻¹ ^ 2) := by
  have cap := cap_q floor_cap
  refine .pack cap ((FilmPopBounds.reg b i).after (RegularOn.id.fst.snd.prod RegularOn.id.snd))
    (fun x hx => ?_)
  have m := PositiveOrderJetBound.refl x (cap qSlab.zero_mem_cap)
  have h := (FilmPopBounds.cjet b i hx.1.2 x.2).mono (FilmPopBounds.norm_le b i hx.1.2 x.2)
  exact h.comp (f := fun y => (y.1.2, y.2)) (x := x)
    (m.fst.snd.prod (m.snd.mono fun _ => coarse))

theorem pop_pd (b i) {v : Compact.Coord} (hv : v.1.2 = 0) (hv' : v.2 = 0) :
    Packet.pd v (popQ b i) = 0 :=
  (pop_fits b i).pd_zero (by simp [hv, hv'])

variable [PadPopBounds]

theorem pop_pad_norm (b) : ‖popQ b .pad‖ ≤ ‖S / P ^ 2‖ :=
  (pop_fits b .pad).toOfReal.norm_le fun _ hx => padPop_le b hx.1.2 _

theorem pop_pad (b) : popQ b .pad = (P ^ 2)⁻¹ • (liftQ (energyPkt b) * wt) := by
  refine ext_ev fun x hx => ?_
  have lift : ev x (liftQ (energyPkt b)) = ev x.1 (energyPkt b) :=
    Pack.ext fun i => liftQ_apply _ _ hx
  rw [ev_real_smul, RingHom.map_mul, (pop_fits _ _).ev hx, filmPop, padPop, lift,
    (energy_fits _).ev hx.1, wt_profile.ev hx, div_eq_inv_mul, mul_assoc,
    RingHom.map_mul, RingHom.map_mul]
  exact (Algebra.smul_def _ _).symm

theorem law [LayoutBounds] : LayoutPktLaw where
  design_profile b i := (design_speed b i).profile
  design_unit := design_unit
  design_norm b i := (design_speed b i).norm_le
  design_pd := design_pd
  design_pad := design_pad
  inverse_profile b i :=
    (inverse_design b i).symm ▸ (inverse_speed b i).profile
  inverse_norm b i :=
    (inverse_design b i).symm ▸ (inverse_speed b i).norm_le
  pop_base b i := (pop_fits b i).base_q (norm_nonneg _)
  pop_dt b i := pop_pd b i rfl rfl
  pop_dz b i := pop_pd b i rfl rfl
  pop_apply b i := (pop_fits b i).val
  pop_norm b i := (pop_fits b i).norm_le
  pop_pad_norm := pop_pad_norm
  energy_base b := (energy_fits b).base_y (norm_nonneg _)
  energy_apply b := (energy_fits b).val
  pop_pad := pop_pad

end Film

omit [Scale] in
public theorem putPkt :
    WStep (LayoutBounds FilmPopBounds PadPopBounds) (LayoutPkt : LayoutPktLaw) := by
  filter_upwards with p
  intros
  exact ⟨packets, law⟩

end Lay
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

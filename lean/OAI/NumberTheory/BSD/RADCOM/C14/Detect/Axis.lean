module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Optics
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.WallTest
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Shorten
import OAI.NumberTheory.BSD.RADCOM.Mix.Register
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-!
# Axis computations for detection

Pure axis in the mixed system. Optics steps along either vAxis or yAxis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Sheet Mix QMat OAI.NumberTheory.HeckeWeil.AR

variable {a : ℕ} {E : Curve}
variable {T : Tower} {W : Coh}

theorem probe_unit {i} (hi : color i = .E) : Step.Probe (unitCol i) := by
  unfold Step.Probe
  rw [← hi]
  exact Graded.unitCol _

namespace pureFrame

variable {i j : ℕ} {b d : ℚ}

@[simp] theorem mark : (pureFrame (a := a) i).mark = {i} := rfl
@[simp] theorem slots : (pureFrame (a := a) i).slots = ∅ := rfl
@[simp] theorem axes : (pureFrame (a := a) i).axes = {i} := by simp [pureFrame]

theorem valid (hi : color i = .E) : (pureFrame (a := a) i).Valid := by
  simpa [pureFrame]

theorem row (hi : color i = .E) : (pureFrame (a := a) i).Row (unitRow i) :=
  (valid hi).row_unitRow (by simp)

theorem q_sub : pureQ i b - pureQ i d = pureQ i (b-d) := (sub_smul ..).symm

theorem ok (hi : color i = .E) (hb : 0 < b) :
    (pureFrame (a := a) i).OK (pureQ i b) := by
  rw [pureQ, sq_unitRow]
  exact (valid hi).ok_diag.rat_smul hb

theorem on_q : (pureQ i b).On {i} := by
  rw [pureQ, sq_unitRow]
  exact ((HMat.Width.diagId _).rat_smul _).on

theorem fits (hi : color i = .E) (hb : 0 < b) (hd : d < b) :
    (pureFrame (a := a) i).Fits (pureQ i b) (pureQ i d) :=
  ⟨ok hi hb, q_sub.symm ▸ ok hi (sub_pos.mpr hd), on_q⟩

theorem det_q (hb : 0 < b) : ((pureQ i b).restr {i}).det = b := by
  rw [pureQ, sq_unitRow, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_restr,
    HMat.det_smul, abs_of_pos (Rat.cast_pos.mpr hb)]
  simp

variable (M : Mix T W a)

section
variable [M.Energy]
theorem register (hi : color i = .E) (hb : 0 < b) :
    W.Register (M.obj (pureFrame i) (pureQ i b)) :=
  M.register_marker (ok hi hb) on_q

theorem rank (hi : color i = .E) (hb : 0 < b) :
    W.r (M.obj (pureFrame i) (pureQ i b)) = b :=
  (M.rank (ok hi hb)).trans (det_q hb)
end

variable [T.CoreBridge] [W.Coords] [M.Core]

theorem unary [MarkerAPI] (hi : color i = .E) (hb : 0 < b) :
    M.obj (pureFrame i) (pureQ i b) = W.unary i b := by
  rw [pureQ, sq_unitRow]
  exact M.obj_axis hi hb

variable [T.Laws] [M.Energy] [M.Transfer]

theorem jet [MarkerAPI] (hi : color i = .E) (hb : 0 < b) (g : T.E.dyadic) (r) :
    M.hpacket (pureFrame i) (pureQ i b) i g r =
      W.jet T.E i b g r := by
  rw [pureQ, sq_unitRow]
  exact M.hpacket_axis hi hb g r

variable [PacketAPI]

theorem length (hi : color i = .E) (hb : 0 < b) (hd : 0 < d) (hlt : d < b)
    (g : T.E.dyadic) :
    len (M.bpacket (pureFrame i) (pureQ i b) i g d) = d := by
  have pd := (ok (a := a) hi (sub_pos.mpr hlt)).pd
  rw [bpacket,
    M.packets.len_dualPacket (ok hi hb) (row hi) (Rat.cast_nonneg.mpr hd.le),
    Rat.cast_smul_eq_qsmul, ← pureQ, q_sub, pd.restr.detP_eq,
    mark, det_q hb, det_q (sub_pos.mpr hlt), Rat.cast_sub, sub_sub_cancel]

theorem cost [Sheet.BackAPI] [MarkerAPI] [Coh.JetShortenAPI]
    (hi : color i = .E) (hb : 0 < b) (g : T.E.dyadic) (r) :
    W.cost (M.obj (pureFrame i) (pureQ i b)) (M.bpacket (pureFrame i) (pureQ i b) i g r) =
    W.cost (M.obj (pureFrame i) (pureQ i b)) (M.bpacket (pureFrame i) (pureQ i b) i 0 r) := by
  obtain ⟨f,hf,iso,spec⟩ :=
    W.jet_signed T.E i i (w := b) g ⟨_, rfl⟩ (Rat.cast_pos.mpr hb) (Or.inl rfl)
  rw [← unary M hi hb] at hf
  specialize spec 0 r
  rw [smul_zero, add_zero, ← jet M hi hb, ← jet M hi hb] at spec
  unfold Mix.hpacket at spec
  unfold Coh.cost Mix.bpacket Mix.dualPacket
  rw [Ob.orth_perp (M.packet_le ..), Ob.orth_perp (M.packet_le ..), ← spec,
    (M.packets.reg_packet (ok hi hb) (row hi)).deg_map_of_iso hf iso]

end pureFrame

section
variable {ι κ γ : Type}

theorem z_cols {A : QMat ι κ} {s} (n : ℤ) (h : A.Cols s) :
    (n • A).Cols s := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact h.smul _

theorem z_mul (n : ℤ) (A : QMat ι κ) (B : QMat κ γ) :
    (n • A) * B = n • (A * B) := by
  rw [← Int.cast_smul_eq_zsmul ℝ, QMat.smul_mul, Int.cast_smul_eq_zsmul]

theorem mul_z (A : QMat ι κ) (n : ℤ) (B : QMat κ γ) :
    A * (n • B) = n • (A * B) := by
  rw [← Int.cast_smul_eq_zsmul ℝ, QMat.mul_smul, Int.cast_smul_eq_zsmul]

theorem z_ne {n : ℤ} {A : QMat ι κ} (hn : n ≠ 0) (h : A ≠ 0) :
    n • A ≠ 0 := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact smul_ne_zero (Int.cast_ne_zero.mpr hn) h
end

abbrev vAxis : QRow ℕ := unitRow vIx
abbrev yAxis : QRow ℕ := unitRow yIx

theorem v_row : (vFrame (a := a)).Row vAxis := pureFrame.row v_color
theorem y_row : (yFrame (a := a)).Row yAxis := pureFrame.row y_color

namespace Optics

variable (o : Optics)

abbrev low (b : ℚ) := pureQ yIx b

def headStep (u : E.dyadic) : Step E := ⟨vAxis, u, 2 * o.h₀⟩
def jetStep (u : E.dyadic) : Step E := ⟨yAxis, u, o.h⟩
def finalStep (t : E.dyadic) : Step E := ⟨o.row, -(o.m • t), o.r⟩

theorem row_ok : (yFrame (a := a)).Row o.row :=
  let r := y_row (a := a)
  ⟨r.integral.zsmul _, z_cols _ r.cols, z_ne o.m_pos.ne' r.ne⟩

theorem jet_dec (u : E.dyadic) : (o.jetStep u).dec = low o.h := rfl

theorem final_dec (t : E.dyadic) : (o.finalStep t).dec = low o.g := by
  change o.r • (o.m • yAxis).sq = ((o.m : ℚ)^2 * o.r) • yAxis.sq
  rw [← Int.cast_smul_eq_zsmul ℝ, sq_smul,
    ← Rat.cast_smul_eq_qsmul ℝ, smul_smul,
    ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, mul_comm]

namespace Valid

variable {o} (ok : o.Valid)
variable {u t : E.dyadic} {b : ℚ}

include ok

theorem head_ok : (vFrame (a := a)).OK o.head :=
  pureFrame.ok v_color ok.f_pos

theorem foot_ok : (yFrame (a := a)).OK o.foot :=
  pureFrame.ok y_color ok.b_pos

theorem head_step : (o.headStep u).Valid (vFrame (a := a)).mark :=
  Step.valid v_row (mul_pos (by norm_num) ok.h₀_pos)

theorem head_fits : (vFrame (a := a)).Fits o.head (o.headStep u).dec :=
  pureFrame.fits v_color ok.f_pos ok.width

theorem jet_step : (o.jetStep u).Valid (yFrame (a := a)).mark :=
  Step.valid y_row ok.h_pos

theorem jet_fits (hb : o.h < b) :
    (yFrame (a := a)).Fits (low b) (o.jetStep u).dec :=
  pureFrame.fits y_color (ok.h_pos.trans hb) hb

theorem final_step : (o.finalStep t).Valid (yFrame (a := a)).mark :=
  Step.valid o.row_ok ok.r_pos

theorem final_fits (hb : o.g < b) :
    (yFrame (a := a)).Fits (low b) (o.finalStep t).dec := by
  rw [final_dec]
  exact pureFrame.fits y_color (ok.g_pos.trans hb) hb

theorem g_lt_b : o.g < o.b := by
  linarith [ok.room, ok.crowd_nonneg, ok.h_pos]

variable (M : Mix T W a)

theorem V_register [M.Energy] : W.Register (o.V M) :=
  pureFrame.register M v_color ok.f_pos
theorem Y_register [M.Energy] : W.Register (o.Y M) :=
  pureFrame.register M y_color ok.b_pos

variable [T.CoreBridge] [W.Coords] [M.Core]

theorem V_eq [MarkerAPI] : o.V M = W.unary vIx o.f := by
  rw [V, head, pureFrame.unary M v_color ok.f_pos, Rat.cast_natCast]

variable [T.Laws] [M.Energy] [M.Transfer]

theorem patch_agree [MarkerAPI] (g) :
    o.patch M g = (W.η.ob (W.unary vIx o.f)).perp
      (W.jet T.E vIx o.f g.val (2 * (o.h₀ : ℝ))) := by
  unfold patch head
  rw [pureQ, sq_unitRow]
  simpa only [vFrame, pureFrame, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
    M.bpacket_axis v_color ok.f_pos g ((2 * o.h₀ : ℚ) : ℝ)

variable [PacketAPI]

theorem reg_jet (g) : W.Regular (o.Y M) (o.jet M g) :=
  M.packets.regular_dualPacket ok.foot_ok y_row

theorem rank_jet (g) : o.fraction * W.r (o.Y M) = len (o.jet M g) := by
  unfold Y jet foot
  rw [pureFrame.rank M y_color ok.b_pos,
    pureFrame.length M y_color ok.b_pos ok.h_pos ok.h_lt_b]
  exact div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr ok.b_pos.ne')

end Valid
end Optics
end OAI.NumberTheory.BSD.RADCOM.C14.Detect

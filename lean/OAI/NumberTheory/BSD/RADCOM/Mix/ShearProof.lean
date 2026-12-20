module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shear
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.Mix.ShearAction
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor

/-! Shearing transports packets. -/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Arr Ob LitMult

variable {a : ℕ} {b : Frame a} {i : ℕ} {v w : QRow ℕ}
    {Q : HMat ℕ} {s : ℚ}
local notation "S" => b.shear i v

lemma wall_pull (s : ℚ) (w : QRow ℕ) (B : QMat ℕ ℕ) :
    (s • w.sq).pull B = s • (w*B).sq := by
  simp only [QMat.sq_mul, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_pull]

lemma fits_wall (h : b.CanShear i v) (hq : b.OK Q) (hw : b.Row w) :
    b.Fits (Q.pull S) (s • (w*S).sq) ↔ b.Fits Q (s • w.sq) := by
  constructor
  · intro hf
    have k := h.neg.fits hf
    rw [h.unshear hq.on, wall_pull, QMat.mul_assoc, h.mul_eq,
      (hw.cols.mono b.mark_sub).mul_diagId] at k
    exact k
  · rw [← wall_pull]
    exact h.fits

variable [Coh.MarkerAPI] [Arithmetic] [Pen.Laws]
    {T : Tower} [T.Laws] [T.CoreBridge] {W : Coh} [W.Coords]
    {M : Mix T W a} [M.Core] {f : HMat ℕ → W.C.Arr}

lemma ShearIso.map_wall (g : M.ShearIso b S f) (h : b.CanShear i v)
    (hw : b.Row w) (P : T.E.dyadic) (hs : 0 ≤ s)
    (hf : b.Fits Q (s • w.sq)) :
    (W.η.arr (f Q)).map (M.wallMult b Q w P s).im =
      (M.wallMult b (Q.pull S) (w*S) P s).im := by
  have hP : IsOfFinAddOrder P.val := T.E.dyadic_le_tors P.property
  have hm := adm_wall T.E hw.integral hP hs

  rw [wallMult, wallMult, ← im_comp, g.action h hf hm,
    (W.η.iso_arrT (g.iso hf.sub)).epi.im_comp,
    M.mult_congr (h.fits hf) (hm.pull h.integral)
      (pull_wall T.E hw.integral hP hs h.integral), wall_pull]
  rw [(g.genTyped hf.sub).tgt, M.src_mult, HMat.sub_pull]

lemma ShearIso.map_packet (g : M.ShearIso b S f) (h : b.CanShear i v)
    (hq : b.OK Q) (hw : b.Row w) (P : T.E.dyadic) (r) :
    (W.η.arr (f Q)).map (M.packet b Q w P r) =
      M.packet b (Q.pull S) (w*S) P r := by
  have ty : W.η.arr (f Q) :ₒ W.η.ob (M.obj b Q) ⟶ W.η.ob (M.obj b (Q.pull S)) := g.genTyped hq
  have iso := W.η.iso_arrT (g.iso hq)
  rw [packet, iso.mono.map_meets, Arr.map_full ty.src, iso.epi.im, ty.tgt]
  refine eq_of_forall_le_iff fun x => ?_
  rw [M.le_packet_iff, le_meets_iff, Subtype.forall, and_congr_right_iff]
  intro _
  refine forall_congr' fun s => ?_
  dsimp only
  rw [and_imp, and_imp, fits_wall h hq hw]
  refine forall_congr' fun hs => forall_congr' fun _ => forall_congr' fun hf => ?_
  rw [g.map_wall h hw P hs hf]

public theorem shearAPI [BackAPI] : ShearAPI where
  shear {T} _ _ _ {W} _ {_} M _ {b i v Q} h hq := by
    have := M.preliminary
    obtain ⟨f,g⟩ := M.exists_shearIso h
    refine ⟨(f Q).back, (g.typed hq).back, (iso_back _).mpr (g.iso hq),
      fun w hw P r => ?_⟩
    have ty := W.η.arr_on (g.typed hq)
    rw [Coh.Harr, Arr.front_back, dualPacket, dualPacket, ← ty.perp_comap,
      ← g.map_packet h hq hw, (W.η.iso_arrT (g.iso hq)).mono.comap_map
        (ty.src ▸ M.packet_le ..)]

end OAI.NumberTheory.BSD.RADCOM.Mix

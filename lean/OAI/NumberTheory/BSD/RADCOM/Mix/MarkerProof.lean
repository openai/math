module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-!
# Agreement at pure marker frames

First identify packets at all fit rational depths, using wall images.
At any real depth the horizontal jet cut is thus ≤ packet by monotonicity.
Strict inequality is precluded by right-continuity of packet length.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult OAI.NumberTheory.HeckeWeil.AR

section

variable {T : Tower} [T.Laws] [T.CoreBridge] {W : Coh} [W.Coords] {a : ℕ}
  (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] {b : Frame a} {Q : HMat ℕ} {i : ℕ}
  [Coh.HJetAPI] [PacketAPI] [Arithmetic]


omit [T.Laws] [M.Energy] [M.Transfer] [PacketAPI] in
private lemma im_packet
    (he : b.slots = ∅) (hd : Q.DP b.mark) (hi : i ∈ b.mark)
    (P : T.E.dyadic) {s : ℚ} (hs : 0 ≤ s) (hf : b.Fits Q (s • (QMat.unitRow i).sq)) :
    (M.wallMult b Q (QMat.unitRow i) P s).im = W.hdy T.E .E Q i P s := by
  have hc := hf.valid.color_mark i hi
  have hP : IsOfFinAddOrder P.val := T.E.dyadic_le_tors P.property
  have hl : (s : ℝ) < Q.diagonal i := by
    have := hf.sub.pd.diagonal_pos hi
    simpa [QMat.sq_unitRow, HMat.diagonal_rat_smul, HMat.diagonal_diagId] using this
  rw [wallMult, M.mult_marker hf he (adm_wall _ (hf.valid.row_unitRow hi).integral hP hs),
    QMat.sq_unitRow]
  exact W.act_axis_im _ hd hi hc hP hs hl


private lemma agreement (hb : b.Valid) (he : b.slots = ∅) (hd : Q.DP b.mark) (hi : i ∈ b.mark) :
    M.hpacket b Q i = W.hdy T.E .E Q i := by
  have hq : b.OK Q := ⟨hb, by simpa [Frame.axes,Frame.aux,he] using hd.width, hd.pd⟩
  have hv := hb.row_unitRow hi
  have fan := (W.fam_hdy T.E hd (Finset.Subset.refl _)
    (a := .E) hb.color_mark).fan hi
  funext P r
  have hle : W.hdy T.E .E Q i P r ≤ M.hpacket b Q i P r := by
    apply (M.le_packet_iff ..).mpr
    refine ⟨?_, fun s hs hsr hf => ?_⟩
    · rw [M.obj_marker hb he]
      exact (fan.mem P r).2
    · rw [im_packet M he hd hi P hs hf]
      exact fan.anti P hsr
  rcases le_total r 0 with hr|hr
  · refine le_antisymm ((M.packet_le ..).trans ?_) hle
    rw [M.obj_marker hb he, ← fan.zero P]
    exact fan.anti P hr

  apply Eq.symm
  apply eq_of_len_eq hle
  apply (len_mono hle).antisymm
  by_contra! hlt
  let f (x : ℝ) := ((Q - x • (QMat.unitRow i).sq).restr b.mark).detP
  have len_eq (x : ℝ) (hx : 0 ≤ x) :
      len (M.hpacket b Q i P x) = f x := M.packets.len_packet hq hv hx
  have hfc : Continuous f := by unfold f; fun_prop
  rw [len_eq _ hr] at hlt
  obtain ⟨l,hl,hsub⟩ := exists_Ico_subset_of_mem_nhds
    (hfc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt)) (exists_gt r)
  obtain ⟨s,hrs,hsl⟩ := exists_rat_btwn hl
  have hs : 0 ≤ s := by exact_mod_cast hr.trans hrs.le
  have hlt' : len (W.hdy T.E .E Q i P r) < f s := hsub ⟨hrs.le,hsl⟩
  have hpos := (W.hdy T.E .E Q i P r).len_nonneg.trans_lt hlt'
  unfold f at hpos
  rw [HMat.detP_pos, HMat.posDef_restr_iff] at hpos
  have hw : (s • (QMat.unitRow i).sq).Width b.mark := by
    rw [QMat.sq_unitRow]
    exact ((HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul _
  have hf : b.Fits Q (s • (QMat.unitRow i).sq) :=
    ⟨hq, ⟨hb,hq.width.sub (hw.mono b.mark_sub), by simpa only [Rat.cast_smul_eq_qsmul] using hpos⟩, hw.on⟩
  apply hlt'.not_ge
  rw [← len_eq _ (hr.trans hrs.le), hpacket, M.packets.packet_eq hv hs hf,
    im_packet M he hd hi P hs hf]
  exact len_mono (fan.anti P hrs.le)

end

public theorem markerAPI [Coh.HJetAPI] [Coh.HorizontalAPI] [PacketAPI] [Arithmetic] :
    MarkerAPI where
  hpacket_marker M := agreement M
  obj_axis {T} _ {W} _ {a} M _ {i q} hi hq := by
    rw [M.obj_marker (by simp [hi]) rfl, W.horiz_axis _ i hq]
  hpacket_axis {T} _ _ {W} _ {a} M _ _ _ {i q} hi hq P r := by
    rw [agreement M (by simp [hi]) rfl ((HMat.DP.diagId _).rat_smul hq) (by simp)]
    exact W.hjet_axis _ hi hq _ _

end OAI.NumberTheory.BSD.RADCOM.Mix

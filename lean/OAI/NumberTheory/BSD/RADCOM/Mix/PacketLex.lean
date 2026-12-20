module
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketLength
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Diagram

/-!
# Lex property for packets
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
variable {b : Frame a} {v : QRow ℕ} {Q R d e : HMat ℕ} {s t : T.A}

section
variable [W.Here] [M.Action] {m : LitMult T.E}

lemma mult_homOn (hm : Adm e m) :
    ((M.pen b).gen.shift (-e)).HomOn (M.pen b).gen (fun u => M.mult b u e m)
      {u | b.Fits u e} where
  on {u} _ := by
    change _ :ₒ (M.pen b).gen.obj (u + -e) ⟶ _
    rw [← sub_eq_add_neg]
    exact M.mult_on ..
  natural {u w t} h k hs := by
    change _ = _ ⊚ (M.pen b).gen.map (u + -e) (w + -e) _
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact M.mult_natural h k hm hs

lemma mult_map_im (hm : Adm e m) (h : b.Fits Q e) (k : b.Fits R e) (hs : s ∈ T.H (R-Q)) :
    ((M.pen b).gen.map Q R s).map (M.mult b Q e m).im ≤ (M.mult b R e m).im := by
  rw [← Arr.im_comp, (M.mult_homOn hm).natural h k hs]
  exact Arr.im_comp_le_im ..


lemma detect_mult [M.Laws] (hm : Adm e m)
    (mono : ∀ {u}, b.Fits u e → (M.mult b u e m).Mono)
    (h : b.Fits Q e) (hd : d.Width b.axes) (hs : d.Step) (hp : T.Pencil d s t) :
    (M.pen b).gen.Detect (fun u => (M.mult b u e m).im) Q (Q+d) s t := by
  have k := h.add_nonneg hd hs.nonneg
  have l := k.add_nonneg hd hs.nonneg
  have g : (M.pen b).gen.Lex := (M.ex h.valid).toLex.pushT W.η
  have on : d.On (M.pen b).supp := M.supp h.valid ▸ hd.on
  exact ((M.mult_homOn hm).lexAt_iff_detect_im h k l hp
    (g.lexAt (h.ok.mem M) on hs hp) (mono h) (mono k) (mono l)).mp
    ((g.shift _).lexAt ⟨M.supp h.valid ▸ h.ok.width,
      sub_eq_add_neg Q e ▸ h.sub.mem M⟩ on hs hp)

end

variable [Arithmetic] [W.Zonal] [M.Action] [M.Laws] [M.Transfer] [M.Energy]
  (P : T.E.dyadic) {r : ℝ}

lemma packet_lexCut (hb : b.Valid) (hv : b.Row v) :
    (M.pen b).gen.LexCut (fun Q => M.packet b Q v P r) where
  le _ := M.packet_le ..
  action {Q R s} hu _ hs := by
    have h := (M.mem_dom hb).mp hu
    by_cases n : ¬ 0 < b.mass Q v r
    · rw [M.packet_bot P h hv n, Arr.map_bot]
      exact bot_le
    refine (M.le_packet_iff ..).mpr ⟨?_, fun t ht hle hf => ?_⟩
    · simpa only [Pen.tgt_map] using! ((M.pen b).gen.map Q R s).map_le_full _
    · have k := (h.fits_iff_mass hv).mpr (Frame.mass_mono_pos (not_not.mp n) hle)
      exact (Arr.map_mono _ (M.packet_le_im _ _ _ P ht hle k)).trans
        (M.mult_map_im (hv.adm P ht) k hf hs)
  detect {Q d s t} hu hw hd hp := by
    refine (M.le_packet_iff ..).mpr ⟨inf_le_left.trans ?_, fun u h hle hf => ?_⟩
    · simpa only [Pen.src_map] using! ((M.pen b).gen.map Q (Q+d) s).comap_le_full _
    · have on : d.Width b.axes := by simpa using ((M.mem_dom hb).mp hw).width.sub hf.ok.width
      have k := M.packet_le_im _ _ _ P h hle (hf.add_nonneg on hd.nonneg)
      exact (inf_le_inf (Arr.comap_mono _ k) (Arr.comap_mono _ k)).trans
        (M.detect_mult (hv.adm P h) (M.wall_mono P hv h) hf on hd hp)

end OAI.NumberTheory.BSD.RADCOM.Mix

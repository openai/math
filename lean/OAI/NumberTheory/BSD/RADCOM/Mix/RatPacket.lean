module
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.Mix.Shorten
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Specializes
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API

/-!
# Rational-depth packets

At a fitting depth the packet is exactly the wall image. Same on
reduction (at a good prime) with specialization via `bar`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {a : ℕ}
variable {b : Frame a} {v : QRow ℕ} {Q : HMat ℕ} {r s : ℚ}

namespace Frame

lemma Row.ray (hv : b.Row v) : v.Ray .E := hv.integral.coeff

lemma Row.width (hv : b.Row v) : v.sq.Width b.mark := hv.ray.width hv.cols

lemma Row.step (hv : b.Row v) : v.sq.Step := .sq hv.ray

lemma Fits.wall_mono (hf : b.Fits Q (s • v.sq)) (hv : b.Row v) (hle : r ≤ s) :
    b.Fits Q (r • v.sq) :=
  hf.mono (hv.width.rat_smul _) (smul_le_smul_of_nonneg_right hle v.sq_nonneg)

lemma Fits.rest {d e : HMat ℕ} (h : b.Fits Q (d+e)) (k : b.Fits Q d) :
    b.Fits (Q-d) e :=
  ⟨k.sub, by rw [sub_sub]; exact h.sub, by simpa using h.on.sub k.on⟩

lemma Fits.twice {d e : HMat ℕ} (h : b.Fits Q d) (k : b.Fits Q e) :
    b.Fits (Q-d) (e-d) :=
  (show b.Fits Q (d+(e-d)) by simpa).rest h

variable [Arithmetic]

lemma Row.good (hv : b.Row v) {E : Curve} (P : E.dyadic) (hr : 0 ≤ r) :
    Good (r • v.sq) (wall E .E v P.val r) (r * wallCost E) :=
  good_wall _ hv.integral (E.dyadic_le_tors P.property) hr

lemma Row.adm (hv : b.Row v) {E : Curve} (P : E.dyadic) (hr : 0 ≤ r) :
    Adm (r • v.sq) (wall E .E v P.val r) :=
  (hv.good P hr).adm

end Frame

variable [Arithmetic] {T : Tower} {W : Coh} (M : Mix T W a)

section
variable [W.Here] [M.Action] (P : T.E.dyadic)

lemma wallMult_zero (hv : b.Row v) (hq : b.OK Q) :
    M.wallMult b Q v P 0 = (W.η.ob (M.obj b Q)).id := by
  have hz : b.Fits Q ((0 : ℚ) • v.sq) := by simpa using hq.fits_zero
  rw [wallMult, M.mult_congr hz (hv.adm P le_rfl) (wall_zero _ hv.integral
    (T.E.dyadic_le_tors P.property)), zero_smul, M.mult_one hq]

lemma wallMult_add (hv : b.Row v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : b.Fits Q ((r+s) • v.sq)) :
    M.wallMult b Q v P (r+s) =
      M.wallMult b Q v P r ⊚ M.wallMult b (Q - r • v.sq) v P s := by
  have h := hf.wall_mono hv (le_add_of_nonneg_right hs)
  rw [wallMult, M.mult_congr hf (hv.adm P (add_nonneg hr hs)) (wall_add _ hv.integral
    (T.E.dyadic_le_tors P.property) hr hs)]
  rw [add_smul] at hf ⊢
  exact M.mult_mul h (hf.rest h) (hv.adm P hr) (hv.adm P hs)

lemma wallMult_im_le (hv : b.Row v) (hr : 0 ≤ r) (hle : r ≤ s)
    (hf : b.Fits Q (s • v.sq)) :
    (M.wallMult b Q v P s).im ≤ (M.wallMult b Q v P r).im := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hle
  rw [M.wallMult_add P hv hr ht hf]
  exact Arr.im_comp_le_im ..

lemma packet_rat (hv : b.Row v) (hr : 0 ≤ r)
    (hf : b.Fits Q (r • v.sq)) :
    M.packet b Q v P r = (M.wallMult b Q v P r).im := by
  apply le_antisymm (M.packet_le_im _ _ _ _ hr le_rfl hf)
  refine (M.le_packet_iff ..).mpr ⟨?_, fun _ ht hle _ => M.wallMult_im_le P hv ht
    (by exact_mod_cast hle) hf⟩
  simpa [wallMult] using (M.wallMult b Q v P r).im_le_full

lemma packet_nonpos (hv : b.Row v) (hq : b.OK Q) {t : ℝ} (ht : t ≤ 0) :
    M.packet b Q v P t = (W.η.ob (M.obj b Q)).full := by
  apply le_antisymm (M.packet_le ..)
  have k := M.packet_anti b Q v P (by simpa using ht : t ≤ ((0:ℚ):ℝ))
  rwa [M.packet_rat P hv le_rfl (by simpa using hq.fits_zero),
    M.wallMult_zero P hv hq, Ob.im_id] at k

variable [BackAPI]

lemma dualPacket_nonpos (hv : b.Row v) (hq : b.OK Q) {t : ℝ} (ht : t ≤ 0) :
    M.dualPacket b Q v P t = ⊥ := by
  rw [dualPacket, M.packet_nonpos P hv hq ht, Ob.perp_full]

lemma dualPacket_rat (hv : b.Row v) (hr : 0 ≤ r)
    (hf : b.Fits Q (r • v.sq)) :
    M.dualPacket b Q v P r = (M.wallShort b Q v P r).ker := by
  rw [dualPacket, M.packet_rat P hv hr hf]
  exact (M.mult_on ..).perp_im

lemma wallShort_add (hv : b.Row v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : b.Fits Q ((r+s) • v.sq)) :
    M.wallShort b Q v P (r+s) =
      M.wallShort b (Q - r • v.sq) v P s ⊚ M.wallShort b Q v P r :=
  (congrArg Arr.back (M.wallMult_add P hv hr hs hf)).trans (Arr.back_comp ..)

lemma dualPacket_add_rat (hv : b.Row v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : b.Fits Q ((r+s) • v.sq)) :
    M.dualPacket b Q v P (r+s : ℚ) =
      (M.wallShort b Q v P r).comap (M.dualPacket b (Q - r • v.sq) v P s) := by
  rw [M.dualPacket_rat P hv (add_nonneg hr hs) hf, M.wallShort_add P hv hr hs hf]
  have h := hf.wall_mono hv (le_add_of_nonneg_right hs)
  rw [add_smul] at hf
  rw [M.dualPacket_rat P hv hs (hf.rest h), Arr.ker_comp]
  simp [wallShort]

end

variable [W.Zonal] [M.Action] [M.Transfer] (P : T.E.dyadic)
variable {p : Nat.Primes} {h : ℝ}

lemma bar_dualPacket_rat [BackAPI] (hp : T.E.Good p) (hh : 0 ≤ h)
    (hv : b.Row v) (hr : 0 ≤ r) (hf : b.Fits Q (r • v.sq)) :
    (W.place p).bar h (M.obj b Q) (M.dualPacket b Q v P r) =
      (M.redShort (W.place p) h b Q (r • v.sq) (wall T.E .E v P.val r)).ker := by
  rw [M.dualPacket_rat P hv hr hf]
  exact (M.spec_mult p hh hf (hv.adm P hr)).bar_back_ker_eq
    (W.extended p) (M.wall_red_mono P hp hh hv hr hf)


lemma bar_dualPacket_add_rat [BackAPI] (hp : T.E.Good p) (hh : 0 ≤ h)
    (hv : b.Row v) (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : b.Fits Q ((r+s) • v.sq)) :
    (W.place p).bar h (M.obj b Q) (M.dualPacket b Q v P (r+s : ℚ)) =
      (M.redShort (W.place p) h b Q (r • v.sq) (wall T.E .E v P.val r)).comap
        ((W.place p).bar h (M.obj b (Q - r • v.sq)) (M.dualPacket b (Q - r • v.sq) v P s)) := by
  have j := hf.wall_mono hv (le_add_of_nonneg_right hs)
  rw [M.dualPacket_add_rat P hv hr hs hf]
  exact (M.spec_mult p hh j (hv.adm P hr)).bar_back_comap
    (W.extended p) (M.wall_red_mono P hp hh hv hr j) _

lemma spec_packet_rat (hp : T.E.Good p) (hh : 0 ≤ h)
    (hv : b.Row v) (hr : 0 ≤ r) (hf : b.Fits Q (r • v.sq)) :
    (W.place p).spec h (M.obj b Q) (M.packet b Q v P r) =
      (M.redMult (W.place p) h b Q (r • v.sq) (wall T.E .E v P.val r)).im := by
  have t := M.spec_mult p hh hf (hv.adm P hr)
  have j := t.spec_map_of_mono (W.extended p) (M.wall_red_mono P hp hh hv hr hf) le_rfl
  rwₒ [Arr.map_full, (W.place p).spec_full hh t.left, Arr.map_full] at j
  rw [M.packet_rat P hv hr hf]
  exact j

end OAI.NumberTheory.BSD.RADCOM.Mix

module
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI
public import OAI.NumberTheory.BSD.RADCOM.Mix.Split
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
import OAI.NumberTheory.BSD.RADCOM.Mix.RatPacket
import OAI.NumberTheory.BSD.RADCOM.Mix.Shorten
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-! Image transfer at split widths. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {a : ℕ} {T : Tower} {W : Coh} (M : Mix T W a)

structure TransferAt [W.Zonal] (b : Frame a) (Q : HMat ℕ) : Prop where
  im_le {ι : Type} [Fintype ι] {d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    Frame.Fits b Q d → Adm d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, Adm (e i) (t i)) →
    ImgLE (Q.onSet b.mark) d m e t →
    (M.mult b Q d m).im ≤ Finset.univ.sup fun i => (M.mult b Q (e i) (t i)).im
  wall_mono {v r} (P : T.E.dyadic) :
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.wallMult b Q v P r).Mono

  im_le_at {p h} {S : Zone (some p)}
      {ι : Type} [Fintype ι] {d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    T.E.Good p → 0 ≤ h →
    Frame.Fits b Q d → Adm d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, Adm (e i) (t i)) →
    (∀ v ∈ S, ImgLEAt v h (Q.onSet b.mark) d m e t) →
    W.part S ((W.place (some p)).red h (M.obj b Q))
      (M.redMult (W.place (some p)) h b Q d m).im ≤
      Finset.univ.sup fun i => (M.redMult (W.place (some p)) h b Q (e i) (t i)).im
  wall_red_mono {p h} {v r} (P : T.E.dyadic) :
    T.E.Good p → 0 ≤ h →
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.redMult (W.place (some p)) h b Q (r • v.sq) (wall T.E .E v P.val r)).Mono


lemma transfer_iff [W.Zonal] : M.Transfer ↔ ∀ {b Q}, Frame.OK b Q → M.TransferAt b Q := by
  constructor
  · intro h b Q _
    exact ⟨M.im_le, M.wall_mono, M.im_le_at, M.wall_red_mono⟩
  · intro h
    exact {
      im_le hf := (h hf.ok).im_le hf
      im_le_at hp hh hf := (h hf.ok).im_le_at hp hh hf
      wall_mono P hv hr hf := (h hf.ok).wall_mono P hv hr hf
      wall_red_mono P hp hh hv hr hf := (h hf.ok).wall_red_mono P hp hh hv hr hf
    }

variable {b : Frame a} {Q d : HMat ℕ}

lemma Frame.OK.markPD (hq : b.OK Q) : (Q.onSet b.mark).PD b.mark :=
  hq.mark.markerPD rfl

lemma Frame.Fits.sub_markPD (hf : b.Fits Q d) : (Q.onSet b.mark - d).PD b.mark :=
  hf.mark.sub.markerPD rfl

variable [T.CoreBridge] [W.Coords] [M.Core] {m : LitMult T.E}

lemma redMult_marker (p : Nat.Primes) (h : ℝ) (hf : b.Fits Q d)
    (he : b.slots = ∅) (hm : Adm d m) :
    M.redMult (W.place p) h b Q d m = W.actAt T.E p h (Q-d) Q m := by
  rw [redMult, M.mult_marker hf he hm, M.obj_marker hf.valid he,
    M.obj_marker hf.valid he]
  rfl

lemma obj_split (hs : b.Split Q) (hq : b.OK Q) :
    M.obj b Q = W.horiz T.E (Q.onSet b.mark) * M.obj b.rear (Q.onSet b.aux) := by
  have k := M.obj_add hq.valid.apart hq.mark hq.aux
  rwa [hs, b.front_rear, M.obj_marker hq.mark.valid rfl] at k

lemma mult_split (hs : b.Split Q) (hf : b.Fits Q d) (hm : Adm d m) :
    M.mult b Q d m =
      W.act T.E (Q.onSet b.mark-d) (Q.onSet b.mark) m *
        (W.η.ob (M.obj b.rear (Q.onSet b.aux))).id := by
  have k := M.mult_tensor hf.valid.apart hf.mark hf.ok.aux.fits_zero hm .one
  rwa [add_zero, mul_one, hs, b.front_rear, M.mult_marker hf.mark rfl hm,
    M.mult_one hf.ok.aux] at k

lemma redMult_split (p : Nat.Primes) {h : ℝ} (hh : 0 ≤ h)
    (hs : b.Split Q) (hf : b.Fits Q d) (hm : Adm d m) :
    M.redMult (W.place p) h b Q d m =
      W.actAt T.E p h (Q.onSet b.mark-d) (Q.onSet b.mark) m *
        (M.obj b.rear (Q.onSet b.aux)).id := by
  have k := M.redMult_tensor p hh hf.valid.apart hf.mark hf.ok.aux.fits_zero hm .one
  rwa [add_zero, mul_one, hs, b.front_rear, M.redMult_marker p h hf.mark rfl hm,
    M.redMult_one p hh hf.ok.aux, ← Coh.Place.redArr_id,
    Coh.Place.Killed.mul_redArr_eq ((W.place p).killed_red hh _)
      ((W.place p).killed_red hh _) (W.actAt_on ..)] at k

lemma Frame.Row.horizontalRay {v} (hv : b.Row v) : v.HorizontalRay .E b.mark :=
  ⟨hv.integral, hv.cols, hv.ne⟩

lemma transferAt_split [Arithmetic] [Coh.HorizontalAPI] [Coh.HWallsAPI] (hs : b.Split Q) :
    M.TransferAt b Q where
  im_le hf hm he ht le := by
    rw [M.mult_split hs hf hm, Arr.im_mul]
    refine (mul_le_mul' (W.act_image_le hf.ok.markPD hf.sub_markPD
      (fun i => (he i).sub_markPD) hm ht le) le_rfl).trans ?_
    rw [Cut.finset_sup_mul]
    refine Finset.sup_mono_fun (fun i _ => ?_)
    rw [M.mult_split hs (he i) (ht i), Arr.im_mul]
  wall_mono P hv hr hf := by
    rw [wallMult, M.mult_split hs hf (hv.adm P hr)]
    apply (Ob.flat _).mono_mul_id
    simpa using W.act_wall_mono T.E hf.sub_markPD hv.horizontalRay P.property hr
  im_le_at {p h S} _ _ _ _ _ _ hp hh hf hm he ht le := by
    rw [M.redMult_split p hh hs hf hm, M.obj_split hs hf.ok, Coh.Place.red_mul,
      Coh.part, W.project_left S ((W.place p).killed_red hh _).isLocal,
      ← Arr.im_comp, ← Arr.comp_mul_id (by simp), Arr.im_mul, Arr.im_comp]
    refine (mul_le_mul' (W.actAt_image_le hp hh hf.ok.markPD hf.sub_markPD
      (fun i => (he i).sub_markPD) hm ht le) le_rfl).trans ?_
    rw [Cut.finset_sup_mul]
    refine Finset.sup_mono_fun (fun i _ => ?_)
    rw [M.redMult_split p hh hs (he i) (ht i), Arr.im_mul]
  wall_red_mono P hp hh hv hr hf := by
    rw [M.redMult_split _ hh hs hf (hv.adm P hr)]
    apply (M.bundle hf.ok.aux).flat.mono_mul_id
    simpa using W.actAt_wall_mono T.E hp hh hf.sub_markPD hv.horizontalRay P.property hr

end OAI.NumberTheory.BSD.RADCOM.Mix

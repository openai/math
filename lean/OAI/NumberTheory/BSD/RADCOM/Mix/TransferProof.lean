module
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferSplit
public import OAI.NumberTheory.BSD.RADCOM.C13.MatchDefs
import OAI.NumberTheory.BSD.RADCOM.Mix.Comparison
import OAI.NumberTheory.BSD.RADCOM.Mix.RatPacket
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-! Transport transfer from split widths along a displacement. -/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult C13

section

variable {a : ℕ} {T : Tower} {W : Coh} [W.Zonal] {M : Mix T W a}
variable {b : Frame a} {Q R : HMat ℕ}

lemma Comparison.map_part {ι : Type} {m : ι → LitMult T.E}
    (c : M.Comparison b Q R m) {p : Nat.Primes} {h} (hh : 0 ≤ h) (S : Zone p) (U) :
    (c.fred p h).map (W.part S ((W.place p).red h (M.obj b Q)) U) =
      W.part S ((W.place p).red h (M.obj b R)) ((c.fred p h).map U) := by
  rw [Coh.part, Coh.part, ← Arr.map_comp, ← Arr.map_comp,
    W.project_natural S ((W.place p).killed_red hh _).isLocal
      ((W.place p).killed_red hh _).isLocal (c.fred_on p h)]

lemma TransferAt.transport [M.Action] [Arithmetic] (a : M.TransferAt b Q)
    (hc : ∀ {ι : Type} (m : ι → LitMult T.E), Nonempty (M.Comparison b Q R m)) :
    M.TransferAt b R where
  im_le {ι} _ _ m _ t hf hm he ht le := by
    obtain ⟨c⟩ := hc (fun i : Option ι => i.elim m t)
    erw [← (c.conj none hf hm).im]
    refine (Arr.map_mono _ (a.im_le (c.fits.mpr hf) hm
      (fun i => c.fits.mpr (he i)) ht (c.eqm ▸ le))).trans ?_
    rw [Arr.map_finset_sup]
    exact Finset.sup_mono_fun fun i _ => (c.conj (some i) (he i) (ht i)).im.le
  wall_mono {v r} P hv hr hf := by
    obtain ⟨c⟩ := hc (fun _ : Unit => wall T.E .E v P.val r)
    exact (c.conj () hf (hv.adm P hr)).mono_iff.mp (a.wall_mono P hv hr (c.fits.mpr hf))
  im_le_at {p h S ι} _ _ m _ t hp hh hf hm he ht le := by
    obtain ⟨c⟩ := hc (fun i : Option ι => i.elim m t)
    erw [← (c.redConj p hh none hf hm).im, ← c.map_part hh]
    refine (Arr.map_mono _ (a.im_le_at hp hh (c.fits.mpr hf) hm
      (fun i => c.fits.mpr (he i)) ht (c.eqm ▸ le))).trans ?_
    rw [Arr.map_finset_sup]
    exact Finset.sup_mono_fun fun i _ => (c.redConj p hh (some i) (he i) (ht i)).im.le
  wall_red_mono {p h v r} P hp hh hv hr hf := by
    obtain ⟨c⟩ := hc (fun _ : Unit => wall T.E .E v P.val r)
    exact (c.redConj p hh () hf (hv.adm P hr)).mono_iff.mp
      (a.wall_red_mono P hp hh hv hr (c.fits.mpr hf))

end

public theorem transferAPI [Match.Service] [Arithmetic] [Coh.HorizontalAPI]
    [Coh.HWallsAPI] : TransferAPI where
  transfer M _ _ sat := by
    rw [M.transfer_iff]
    intro b R hr
    obtain ⟨Q,hq,hs,he,hm⟩ := hr.exists_split
    exact (M.transferAt_split hs).transport (M.exists_comparison sat hq hr he hm)

end OAI.NumberTheory.BSD.RADCOM.Mix

module
public import OAI.NumberTheory.BSD.RADCOM.Mix.RatPacket
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Packet length
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet OAI.NumberTheory.HeckeWeil.AR LitMult Filter Set Topology

lemma exists_right_rat {x : ℝ} {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 x, p t) :
    ∃ t : ℚ, x < t ∧ p t := by
  obtain ⟨y,hxy,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds h)
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show x < y from hxy)
  exact ⟨t, ht, k ⟨ht,ht'⟩⟩

lemma eq_of_anti {f g : ℝ → ℝ}
    (fc : Continuous f) (f0 : 0 < f 0) (fn : ∀ x, 0 ≤ f x)
    (ha : Antitone g) (gn : ∀ x, 0 ≤ g x)
    (he : ∀ x : ℚ, 0 ≤ x → 0 < f x → g x = f x)
    {r : ℝ} (hr : 0 ≤ r) : g r = f r := by
  apply le_antisymm
  · by_contra! h
    have h0 : g 0 = f 0 := by simpa using he 0 le_rfl (by simpa)
    obtain ⟨y,l,u⟩ := exists_between h
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Ioo' hr fc.continuousOn
      ⟨l, u.trans_le ((ha hr).trans_eq h0)⟩
    obtain ⟨s,hs,hs',ls,us⟩ := exists_right_rat
      ((eventually_lt_nhds ht.2).and (fc.continuousAt.eventually (Ioo_mem_nhds l u)))
    rw [← he s (by exact_mod_cast (ht.1.trans hs).le) ((fn r).trans_lt ls)] at us
    exact us.not_ge (ha hs'.le)
  · by_contra! h
    obtain ⟨s,hs,ls⟩ := exists_right_rat (fc.continuousAt.eventually (eventually_gt_nhds h))
    rw [← he s (by exact_mod_cast hr.trans hs.le) ((gn r).trans_lt ls)] at ls
    exact ls.not_ge (ha hs.le)

variable {a : ℕ} {b : Frame a} {Q : HMat ℕ} {v : QRow ℕ} {r s : ℝ}

namespace Frame

def mass (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ) (r : ℝ) : ℝ :=
  ((Q - r • v.sq).restr b.mark).detP

lemma mass_nonneg : 0 ≤ b.mass Q v r := HMat.detP_nonneg _

@[fun_prop] lemma continuous_mass : Continuous (b.mass Q v) := by unfold mass; fun_prop

lemma mass_pos : 0 < b.mass Q v r ↔ (Q - r • v.sq).PosDefOn b.mark := by
  rw [mass, HMat.detP_pos, HMat.posDef_restr_iff]

lemma mass_mono_pos (h : 0 < b.mass Q v s) (k : r ≤ s) : 0 < b.mass Q v r :=
  mass_pos.mpr ((mass_pos.mp h).of_le (sub_le_sub_left
    (smul_le_smul_of_nonneg_right k v.sq_nonneg) _))

lemma OK.mass_pos_zero (hq : b.OK Q) : 0 < b.mass Q v 0 := by
  simpa [mass_pos] using hq.pd


lemma OK.fits_iff_mass (hq : b.OK Q) (hv : b.Row v) {t : ℚ} :
    b.Fits Q (t • v.sq) ↔ 0 < b.mass Q v t := by
  rw [mass_pos, Rat.cast_smul_eq_qsmul]
  have hw := hv.width.rat_smul t
  exact ⟨fun h => h.sub.pd,
    fun h => ⟨hq, ⟨hq.valid,hq.width.sub (hw.mono b.mark_sub), h⟩, hw.on⟩⟩

end Frame

section
variable [Arithmetic] {T : Tower} {W : Coh} (M : Mix T W a)
  [W.Zonal] [M.Action] [M.Transfer] [M.Energy] (P : T.E.dyadic)

theorem len_packet (hq : b.OK Q) (hv : b.Row v) (hr : 0 ≤ r) :
    len (M.packet b Q v P r) = b.mass Q v r := by
  refine eq_of_anti Frame.continuous_mass hq.mass_pos_zero (fun _ => Frame.mass_nonneg)
    (g := fun r => len (M.packet b Q v P r))
    (fun _ _ h => strictMono_len.monotone (M.packet_anti b Q v P h))
    (fun _ => Cut.len_nonneg _) ?_ hr
  intro t ht hp
  have hf := (hq.fits_iff_mass hv).mpr hp
  rw [M.packet_rat P hv ht hf, Arr.len_im, (M.wall_mono P hv ht hf).len_eq,
    Frame.mass, Rat.cast_smul_eq_qsmul, hf.sub.pd.restr.detP_eq, ← M.rank hf.sub]
  simp [wallMult,Coh.r]

lemma packet_bot (hq : b.OK Q) (hv : b.Row v) (h : ¬ 0 < b.mass Q v r) :
    M.packet b Q v P r = ⊥ := by
  rw [← Cut.len_eq_zero, M.len_packet P hq hv (le_of_not_gt fun k =>
    h (Frame.mass_mono_pos hq.mass_pos_zero k.le))]
  exact le_antisymm (le_of_not_gt h) Frame.mass_nonneg

theorem len_dualPacket [BackAPI] (hq : b.OK Q) (hv : b.Row v) (hr : 0 ≤ r) :
    len (M.dualPacket b Q v P r) = (Q.restr b.mark).det - b.mass Q v r := by
  rw [dualPacket, Ob.len_perp (M.packet_le ..), M.len_packet P hq hv hr,
    ← M.rank hq]
  rfl

end

lemma restr_onSet {ι : Type} (A : HMat ι) (s : Finset ι) :
    (A.onSet s).restr s = A.restr s :=
  HMat.ext <| QMat.ext fun i j => by classical simp [HMat.onSet_apply]

variable {p : Post a} {w : ℚ}

namespace Post

lemma OK.restr (h : p.OK Q w) : Q.restr p.fr.mark = (w : ℝ) • (1 : HMat _) := by
  rw [← restr_onSet, h.mark, ← Rat.cast_smul_eq_qsmul ℝ w p.sq,
    HMat.smul_restr, p.sq_eq, HMat.restr_diagId]

lemma OK.det (h : p.OK Q w) : (Q.restr p.fr.mark).det = w := by
  rw [h.restr, HMat.det_smul, abs_of_pos (by exact_mod_cast h.pos), HMat.det_one]
  simp

lemma OK.mass (h : p.OK Q w) (hr : r ≤ w) :
    p.fr.mass Q (QMat.unitRow p.z) r = w - r := by
  rw [Frame.mass]
  change ((Q - r • p.sq).restr p.fr.mark).detP = _
  rw [HMat.sub_restr, h.restr, HMat.smul_restr, p.sq_eq, HMat.restr_diagId,
    ← sub_smul, HMat.detP_smul (sub_nonneg.mpr hr), HMat.detP_one]
  simp

end Post

variable {T : Tower} {W : Coh} (M : Mix T W a) [M.Energy]

theorem rank_post (h : p.OK Q w) : W.r (M.obj p.fr Q) = w :=
  (M.rank h.ok).trans h.det

variable [Arithmetic] [BackAPI] [W.Zonal] [M.Action] [M.Transfer] (P : T.E.dyadic)

theorem len_bpacket (h : p.OK Q w) (hr : 0 ≤ r) (hle : r ≤ w) :
    len (M.bpacket p.fr Q p.z P r) = r := by
  rw [bpacket, M.len_dualPacket P h.ok p.row hr, h.det, h.mass hle]
  abel

theorem bpacket_full (h : p.OK Q w) (hr : (w:ℝ) ≤ r) :
    M.bpacket p.fr Q p.z P r = (M.H p.fr Q).full := by
  have hn : ¬ 0 < p.fr.mass Q (QMat.unitRow p.z) r := by
    intro k
    have := Frame.mass_mono_pos k hr
    rw [h.mass le_rfl, sub_self] at this
    exact lt_irrefl _ this
  rw [bpacket, dualPacket, M.packet_bot P h.ok p.row hn, Ob.perp_bot]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Mix

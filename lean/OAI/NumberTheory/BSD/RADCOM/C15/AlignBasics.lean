module
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignAPI
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignWidth
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAssociated
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAPI
import OAI.NumberTheory.BSD.RADCOM.LitMult.AlignmentTests
import OAI.NumberTheory.BSD.RADCOM.Mix.Killing
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-! Unary kernels and difference stability. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
variable {p q : Post a} {d : Coord} {A B : HMat ℕ} {w w' e r s : ℚ}

section
variable [W.Zonal] [M.Transfer] [BackAPI] [Arithmetic]

/-- If a tick of wall vanishing implies literal vanishing at
all scheme-test points, the wall kernel suffices. -/
lemma wall_ker_le [SingleWall]
    {b : Frame a} {g : HMat ℕ} {m : LitMult T.E}
    {v : QRow ℕ} (hv : b.Row v) (h1 : ∃ i, v () i = 1)
    {P} (hp : IsOfFinAddOrder P)
    (hr : 0 ≤ r) (hf : b.Fits A (r • v.sq))
    (hg : b.Fits A g) (hm : Adm g m)
    (hz : ∀ᶠ D in divFilter, ∀ {R} (z : T.E.world R),
      wall T.E .E v P r D z = 0 → m D z = 0) :
    (M.short b A (r • v.sq) (wall T.E .E v P r)).ker ≤ (M.short b A g m).ker :=
  M.ker_le hg hm hf (adm_wall _ hv.integral hp hr)
    (SingleWall.imgLE hg.ok.mark.allowed hm.allowed hv.integral h1 hp hr hm.mem hz)

variable [M.Action]

lemma proof_bpacket [SingleWall] (h : p.OK A w) (hr : 0 ≤ r) (hle : d.deg*r < w)
    {P : T.E.dyadic} :
    M.bpacket p.fr A p.z P r ≤ (M.test p A d (d.label P.val) r).ker := by
  have hp := T.E.dyadic_le_tors P.property
  have hf := h.fits ((le_mul_of_one_le_left hr (by exact_mod_cast d.pos)).trans_lt hle)
  rw [bpacket, M.dualPacket_rat P p.row hr hf]
  exact M.wall_ker_le p.row ⟨p.z, by simp [QMat.unitRow_apply]⟩ hp hr hf (h.fits_coord hle)
    (d.adm_ell _ p.color_z _ hr) (d.kill_wall_label p.color_z hp hr)

variable [Pencil]

lemma proof_test_pair {x y} (h : p.OK A w) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hle : d.deg*(r+s) < w) (hne : x ≠ y) :
    (M.test p A d x r).ker ⊓ (M.test p A d y s).ker = ⊥ := by
  have h₁ := h.fits_coord ((show d.deg*r ≤ _ by gcongr; exact le_add_of_nonneg_right hs).trans_lt hle)
  have h₂ := h.fits_coord ((show d.deg*s ≤ _ by gcongr; exact le_add_of_nonneg_left hr).trans_lt hle)
  have g₁ := d.adm_ell T.E p.color_z x hr
  have g₂ := d.adm_ell T.E p.color_z y hs
  refine M.inf_ker_bot h₁ g₁ h₂ g₂
    (Pencil.cover h.ok.width_mark h₁.width h₂.width ?_ g₁.mem g₂.mem (.of_forall (d.ell_bpf hne)))
  rw [sub_sub, ← d.width_add]
  exact (h.fits_coord hle).mark.sub.pd

lemma proof_red_pair [M.Laws] {l t} (hp : T.E.Good l) (ht : 0 ≤ t)
    (h : p.OK A w) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hle : d.deg*(r+s) < w) :
    (M.redTest (W.place l) t p A d (basic false) r).ker ⊓
      (M.redTest (W.place l) t p A d (basic true) s).ker = ⊥ := by
  have h₁ := h.fits_coord ((show d.deg*r ≤ _ by gcongr; exact le_add_of_nonneg_right hs).trans_lt hle)
  have h₂ := h.fits_coord ((show d.deg*s ≤ _ by gcongr; exact le_add_of_nonneg_left hr).trans_lt hle)
  refine M.inf_ker_bot_at hp ht h₁ (d.adm_ell _ p.color_z _ hr) h₂ (d.adm_ell _ p.color_z _ hs)
    (fun v => Pencil.cover_at hp t h.ok.width_mark h₁.width h₂.width ?_
      (d.ell_small p.color_z hr v) (d.ell_small p.color_z hs v) (d.ell_unit p.color_z hr hs hp v))
  rw [sub_sub, ← d.width_add]
  exact (h.fits_coord hle).mark.sub.pd

end


section
variable [W.Here] [M.Action] [BackAPI]

lemma map_le_ker_short {b : Frame a} {Q d e : HMat ℕ} {m n : LitMult T.E}
    (hd : b.Fits Q d) (he : b.Fits Q e) (hs : b.Fits (Q-d) e)
    (hm : Adm d m) (hn : Adm e n)
    {X} (hx : X ≤ (M.short b Q e n).ker) :
    (M.short b Q d m).map X ≤ (M.short b (Q-d) e n).ker := by
  have h := hd.trans hs
  rw [add_comm] at h
  refine Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans ?_)
  rw [← Arr.ker_comp (by simp), ← M.short_mul hd hs hm hn, add_comm, mul_comm,
    M.short_mul he (h.rest he) hn hm]
  exact hx.trans (Arr.ker_le_ker_comp ..)

end

variable {M} {U V : W.G.Back.Cut}

lemma proof_short [W.Here] [M.Laws] [M.Action] [BackAPI] [Arithmetic]
    (ha : M.Align p q A B U V e) (h : p.OK A w) (k : q.OK B w')
    (he : 0 ≤ e) (hr : 0 ≤ r) (hw : 2*e+r < w) (hw' : 2*e < w')
    {m} (hm : Adm (r • p.sq) m) :
    M.Align p q (A-r • p.sq) B ((M.short p.fr A (r • p.sq) m).map U) V e := by
  have lt : r < w := by linarith
  refine ⟨ha.apart, ?_, ha.right, ?_⟩
  · rw [← M.tgt_short p.fr A _ m]
    exact Arr.map_le_full ..
  · have hf := ha.apart.fits_diff (h.sub_sq lt) k he (by linarith) hw'
    rw [sub_add_eq_add_sub] at hf ⊢
    rw [← Arr.map_mul_id (by simpa using ha.le) ha.right,
      ← M.short_left ha.apart.fr (h.fits lt) k.ok hm]
    exact M.map_le_ker_short ((h.fits lt).add_right k.ok ha.apart.fr)
      (ha.apart.fits_diff h k he (by linarith) hw') hf hm
      (adm_wall _ ha.apart.row_diff.integral .zero he) ha.kill

variable [W.Zonal] [M.Transfer] [BackAPI] [Arithmetic] [SingleWall]

lemma proof_symm [M.Laws]
    (ha : M.Align p q A B U V e) (h : p.OK A w) (k : q.OK B w')
    (he : 0 ≤ e) (hw : 2*e < w) (hw' : 2*e < w') :
    M.Align q p B A V U e where
  apart := ha.apart.symm
  le := ha.right
  right := ha.le
  kill := by
    have hf := ha.apart.symm.fits_diff k h he hw' hw
    rw [sup_comm, add_comm] at hf ⊢
    rw [← ((M.apart_H ha.apart.fr h.ok k.ok).commute_cut ha.le ha.right).eq]
    exact ha.kill.trans (M.wall_ker_le ha.apart.row_diff ⟨_,ha.apart.diff_one⟩ .zero he
      (ha.apart.fits_diff h k he hw hw') hf
      (adm_wall _ ha.apart.symm.row_diff.integral .zero he)
      (kill_wall_flip p.color_z q.color_z he))

end OAI.NumberTheory.BSD.RADCOM.Mix

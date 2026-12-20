module
public import OAI.NumberTheory.BSD.RADCOM.C15.Align
public import OAI.NumberTheory.BSD.RADCOM.Mix.RatPacket
import OAI.NumberTheory.BSD.RADCOM.HMat.CS
import OAI.NumberTheory.BSD.RADCOM.Mix.Shorten

/-! Width bounds for alignment and pencil tests. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {a : ℕ} {p q : Post a} {A B : HMat ℕ} {w w' e r s : ℚ} {d : Coord}

namespace Post

lemma OK.fits_coord (h : p.OK A w) (hr : d.deg * r < w) :
    p.fr.Fits A (d.width p.z r) :=
  h.fits hr

lemma OK.sub_coord (h : p.OK A w) (hr : d.deg * r < w) :
    p.OK (A - d.width p.z r) (w - d.deg*r) :=
  h.sub_sq hr

lemma Apart.diff_one (ha : p.Apart q) : p.diff q () p.z = 1 := by
  simp [diff, QMat.unitRow_apply, ha.z]

lemma Apart.row_diff (ha : p.Apart q) :
    (p.fr ⊔ q.fr).Row (p.diff q) where
  integral := p.row.integral.sub q.row.integral
  cols := (p.row.cols.mono Finset.subset_union_left).sub
    (q.row.cols.mono Finset.subset_union_right)
  ne h := by simpa [h] using ha.diff_one

lemma Apart.fits_diff (ha : p.Apart q) (h : p.OK A w) (k : q.OK B w')
    (he : 0 ≤ e) (hw : 2*e < w) (hw' : 2*e < w') :
    (p.fr ⊔ q.fr).Fits (A+B) (e • (p.diff q).sq) := by
  refine ((h.fits hw).add (k.fits hw') ha.fr).mono (ha.row_diff.width.rat_smul _) ?_
  rw [← smul_add, mul_comm, mul_smul]
  exact smul_le_smul_of_nonneg_left (QMat.sq_sub_le _ _) he

end Post

variable {T : Tower} {W : Coh} (M : Mix T W a)
  [W.Here] [M.Action] [BackAPI] [Arithmetic]

lemma test_add (x) (h : p.OK A w) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hle : d.deg*(r+s) < w) :
    M.test p A d x (r+s) =
      M.test p (A - d.width p.z r) d x s ⊚ M.test p A d x r := by
  have hf := h.fits_coord hle
  have hd : d.deg*r < w := lt_of_le_of_lt (by gcongr; exact le_add_of_nonneg_right hs) hle
  rw [test, M.short_congr hf (d.adm_ell _ p.color_z x (add_nonneg hr hs))
    (d.ell_add _ _ x hr hs)]
  rw [d.width_add] at hf ⊢
  exact M.short_mul (h.fits_coord hd) (hf.rest (h.fits_coord hd))
    (d.adm_ell _ p.color_z x hr) (d.adm_ell _ p.color_z x hs)

lemma ker_test_mono (x) (h : p.OK A w) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hle : d.deg*s < w) :
    (M.test p A d x r).ker ≤ (M.test p A d x s).ker := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hrs
  rw [M.test_add x h hr ht hle]
  exact Arr.ker_le_ker_comp ..

end OAI.NumberTheory.BSD.RADCOM.Mix

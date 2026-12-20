module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Winner

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

namespace Winner
variable {f : File} (w : Winner V f)

def zoom : Cube V := fun S x => (w.Z S x).scale w.gain w.mg

theorem legal_zoom : Legal w.zoom := by have l : Legal w.Z := w.raw.legal; unfold zoom; legal


theorem zoom_ex (S) (n) :
    ex (w.zoom S) (w.zoom ∅) (w.ampR * G.res (radius w.r n)) = w.ampR^2 * echo w.Z w.r S n := by
  have l : Legal w.Z := w.raw.legal
  unfold zoom echo ex; focus_sum; intro i
  unfold Flag.excess

  have n : 0 ≤ G.res w.gain := zero_le_one.trans w.size.1
  rw [← mul_neg]
  simp only [Flag.tail_def,Flag.finePt_scale, ampR,Arena.Pt.tail_smul _ _ _ n]
  ring

theorem zoom_win : ex (w.zoom w.S) (w.zoom ∅) 1 = w.mass := by
  have e : w.ampR * G.res w.amp = 1 := by
    unfold ampR gain
    rw [← G.res_mul (by trop [w.tuning,w.coarse]) (by trop [w.tuning,w.coarse])]
    rw [inv_mul_cancel₀ w.tuning.2.1.ne']; rtrop
  rw [← e]; exact w.zoom_ex ..

theorem zoom_fee (S n) (b) (h : w.ampR * G.res (radius w.r n) ≤ b) :
    (ex (w.zoom S) (w.zoom ∅) b / w.mass).val ^ 2 ≼
      ((echo w.Z w.r S n).val / (echo w.Z w.r w.S w.n).val)^2 := by
  have l : Legal w.zoom := w.legal_zoom
  have u : ex (w.zoom S) (w.zoom ∅) b ≤ _ := ex_down h
  rw [zoom_ex] at u
  have v : _ ≤ ex (w.zoom S) (w.zoom ∅) b := ex_nn _
  unfold mass
  rtrop only [u,v,w.shock,w.size.1]

theorem zoom_escape {S} (m : S ⊆ deck) {k : ℕˢ}
    (h : HFinset.card S = k * HFinset.card w.S) :
    (ex (w.zoom S) (w.zoom ∅) (1/1000000) / w.mass).val ^ 2
    ≼ₐ[pebble.v] ((k:ℝˢ)+1)^3 := by
  have a : radius w.r (w.n/4) ≤ w.amp / 1000000 := by
    unfold radius; rw [w.tuning.1]
    have tn : 0 ≤ toe w.r := by unfold toe; rtrop only [w.raw.pos]
    rw [mul_div_assoc]
    exact min_le_of_right_le (max_le (by trop [flex_ge w.n])
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mpr (flex_div _)) tn))
  have b : w.gain * radius w.r (w.n/4) ≤ 1/1000000 := by
    rw [gain,← div_eq_inv_mul,div_le_iff₀ w.tuning.2.1]
    simpa only [div_eq_inv_mul,mul_one] using a
  have c : w.n ≤ (w.n/4)*4+3 := by generalize w.n = n; standardize; push_cast; omega
  unfold pebble
  xrtrop (effort := 5000000) +cash only [w.zoom_fee S (w.n/4) (1/1000000)
    (by unfold ampR; rw [← G.res_mul w.mg (by trop)]; rtrop only [b,w.mg]),
    h,c,w.best' _ m (w.n/4)]

theorem zoom_tail {S} (m : S ⊆ deck) {k : ℕˢ}
    (h : HFinset.card S = k * HFinset.card w.S)
    {i} (ib : i ≤ 509999990) (km : (QS i).Mod k) :
    Small (QS i) w.mass (ex (w.zoom S) (w.zoom ∅) (G.res (Q (i+2))/2)) := by
  have a : w.gain * radius w.r (w.n*QN (i+1)) ≤ Q (i+2)/2 := by
    rw [gain,← div_eq_inv_mul,div_le_iff₀ w.tuning.2.1]
    unfold radius
    apply min_le_of_right_le
    apply max_le (by trop [w.tuning])
    rw [flex_mul, ← mul_assoc, ← w.tuning.1,mul_comm]
    exact mul_le_mul_of_nonneg_right (flex_Q (i+1)) w.tuning.2.1.le
  have b : w.ampR * G.res (radius w.r (w.n*QN (i+1))) ≤ G.res (Q (i+2))/2 := by
    rw [ampR, ← G.res_mul w.mg (by trop)]
    rtrop only [a,w.mg,w.coarse,Q_gap (show i+2 < 510000000 by omega)]
  unfold Small
  xrtrop (effort := 5000000) +cash only [w.zoom_fee S _ _ b,h,w.best' _ m (w.n*QN (i+1)),
    w.fits.1,km,Q_gap (show i < i+1 by omega)]

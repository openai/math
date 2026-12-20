module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TapeCuts
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TwistOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.ZoneOps

/-! # Tape cuts induced by twists -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Twist
open Sheet

variable {W : Coh} [W.Here] (T : W.Twist ⊤)
variable {r : RP} {h k : ℝ}

def Here : Prop := ∀ r t, T.line (t • Bill.atRP r) = (W.place r).line t

/-- The twist shifting the complement of S. -/
def mask (S : Zone r) (h : ℝ) : W.C.Ob := T.line ((-h) • Sᶜ.bill)

omit [W.Here] in
lemma d_mask (S : Zone r) (h : ℝ) :
    W.d (T.mask S h) = -h * (1 - S.weight) := by
  rw [mask,T.all_deg,Bill.deg_smul,Zone.deg_bill,Zone.weight_compl]

lemma mask_right (p : 0 ≤ h) (S : Zone r) : W.Below (T.mask S h) 1 :=
  T.line_nonpos (by simp) (smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (Zone.bill_nonneg _))

lemma mask_left (H : T.Here) (p : 0 ≤ h) (S : Zone r) :
    W.Below ((W.place r).line (-h)) (T.mask S h) := by
  rw [← H]
  exact T.all_mono (smul_le_smul_of_nonpos_left (Zone.bill_le _) (neg_nonpos.mpr p))

omit [W.Here] in
lemma mask_le (S : Zone r) (le : h ≤ k) : W.Below (T.mask S k) (T.mask S h) :=
  T.all_mono (smul_le_smul_of_nonneg_right (neg_le_neg le) (Zone.bill_nonneg _))

lemma mask_sup (p : 0 ≤ h) (S R : Zone r) :
    T.mask (S ⊔ R) h = W.join (T.mask S h) (T.mask R h) := by
  unfold mask
  rw [← T.all_sup, compl_sup, Zone.bill_inf]
  congr 1
  ext
  simp only [Bill.smul_apply, Bill.inf_apply, smul_eq_mul, Bill.sup_apply]
  exact (Antitone.map_min (fun _ _ l => mul_le_mul_of_nonpos_left l (neg_nonpos.mpr p)))

def zoneCut (S : Zone r) (h : ℝ) : W.C.Cut :=
  W.bandCut ((W.place r).line (-h)) 1 (T.mask S h)

lemma zoneCut_eq (S : Zone r) (h : ℝ) :
    T.zoneCut S h = ((W.place r).tapeProj h).map (W.incl (T.mask S h) 1).im := rfl

private lemma down_tapeProj (p : 0 ≤ h) (le : h ≤ k) :
    (W.place r).down k h 1 ⊚ (W.place r).tapeProj k = (W.place r).tapeProj h := by
  rw [← Place.reduce_one, Place.down_reduce _ p le, Place.reduce_one]

def tapeCuts (H : T.Here) : W.TapeCuts where
  cut := T.zoneCut
  le _ _ := W.bandCut_le ..
  sup p S R := by
    rw [zoneCut_eq, mask_sup T p, (T.mask_right p S).im_join (T.mask_right p R),
      Arr.map_sup, zoneCut_eq, zoneCut_eq]
  charge p S := by
    rw [zoneCut, (T.mask_left H p S).charge_bandCut (T.mask_right p S), d_mask,
      Place.d_line, place_weight]
    ring
  down p le S := by
    rw [zoneCut_eq, ← Arr.map_comp, down_tapeProj p le, zoneCut_eq]
    exact Arr.map_mono _ ((T.mask_le S le).im_mono (T.mask_right p S))

end OAI.NumberTheory.BSD.RADCOM.Coh.Twist

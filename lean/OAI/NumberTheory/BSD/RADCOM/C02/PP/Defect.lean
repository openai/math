module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Word
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.FinalVal

/-! # Permutation simulation at varying thresholds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Layout Filter
open scoped Topology

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

/-! ## Suffix actions -/

namespace Form

lemma gate_cancel (g : A.Gate B) (P : Form X B L) :
    im (.gate g) (im (.gate g.symm) P) = P := by
  rw [← im_comp, ← Iso.gate_hom, ← Iso.gate_inv g, Iso.hom_inv, im_id]

lemma rel_injective (r : L.Hom M) : Function.Injective (rel (X := X) (A := A) r) := by
  refine Function.LeftInverse.injective (g := rel r.symm) fun P => ?_
  rw [← rel_trans, r.trans_symm, rel_id]

lemma gate_injective (g : A.Gate B) :
    Function.Injective (im (X := X) (L := L) (.gate g)) :=
  Function.LeftInverse.injective (g := im (.gate g.symm)) (gate_cancel g.symm)

lemma suffix_fixed (g : (B.prod Z).Gate (B.prod Z)) (P : Form X A L)
    (Q : Form X B M) (R : Form X Z N)
    (h : im (.gate g) (ten Q R) = ten Q R) :
    im (.gate (onSuffix A g)) (ten (ten P Q) R) = ten (ten P Q) R := by
  apply gate_injective (.assoc A B Z)
  apply rel_injective (.assoc L M N)
  rw [onSuffix, Mat.gate_trans, im_comp, gate_cancel, Mat.gate_trans, im_comp, rel_im,
    ten_assoc, Mat.gate_prod, Mat.gate_refl, ← ten_im, h]

end Form

lemma Word.suffix {F : (B.prod Z).Gate (B.prod Z) → Prop} {h g k}
    (w : Word F h g k)
    (F' : ((A.prod B).prod Z).Gate ((A.prod B).prod Z) → Prop)
    (e : ∀ f, F f → F' (onSuffix A f)) :
    Word F' (onSuffix A h) (onSuffix A g) k := by
  induction w with
  | free hf => exact .free (e _ hf)
  | letter => exact .letter
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

variable [Nonempty ι]

/-! ## Rank defect -/

open Form

def wg (r : Rank X) (P Q : Form X A L) := w r (P ⊔ Q) - w r P

def err (r : Rank X) (P Q : Form X A L) (t : ℝ) :=
  wg r P (Q.lift (-t)) + wg r Q (P.lift (-t))

lemma err_symm (r : Rank X) (P Q : Form X A L) (t) :
    err r P Q t = err r Q P t := add_comm ..

lemma err_self (r : Rank X) (P : Form X A L) : err r P P 0 = 0 := by
  simp [err, lift_zero, wg]

namespace IsRank

variable {J : ℝ} {r : Rank X} (hr : IsRank X J r)
variable {P Q R : Form X A L}
include hr

lemma wg_nonneg (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q) :
    0 ≤ wg r P Q :=
  sub_nonneg.mpr (hr.w_mono hp (hp.sup hq hr.kit) le_sup_left)

lemma wg_triangle (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    (hk : Valid (FiniteTopic r) R) :
    wg r P R ≤ wg r P Q + wg r Q R := by
  have a := hp.sup hq hr.kit
  have b := hq.sup hk hr.kit
  have h := hr.w_mono (hp.sup hk hr.kit) (a.sup b hr.kit) (sup_le_sup le_sup_left le_sup_right)
  have k := hr.w_mono hq (a.inf b hr.kit) (le_inf le_sup_right le_sup_left)
  unfold wg
  linarith only [hr.w_modular a b, h, k]

lemma wg_gate (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    (g : A.Gate B) :
    wg r (im (.gate g) P) (im (.gate g) Q) = wg r P Q := by
  rw [wg, ← im_sup, ← Iso.gate_hom, hr.w_iso (hp.sup hq hr.kit), hr.w_iso hp, wg]

lemma wg_lift (hJ : 0 < J) (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    {t} (ht : 0 ≤ t) :
    wg r (P.lift (-t)) (Q.lift (-t)) ≤ wg r P Q := by
  rw [wg, ← lift_sup, hr.w_lift (hp.sup hq hr.kit), hr.w_lift hp, ← mul_sub]
  exact mul_le_of_le_one_left (hr.wg_nonneg hp hq)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hJ.le))

lemma wg_shift_triangle (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    (hq : Valid (FiniteTopic r) Q) (hk : Valid (FiniteTopic r) R)
    {s} (hs : 0 ≤ s) (t) :
    wg r P (R.lift (-(s+t))) ≤ wg r P (Q.lift (-s)) + wg r Q (R.lift (-t)) := by
  refine (hr.wg_triangle hp (hq.lift hr.kit (-s)) (hk.lift hr.kit _)).trans
    (add_le_add le_rfl ?_)
  rw [neg_add_rev, ← lift_lift]
  exact hr.wg_lift hJ hq (hk.lift hr.kit _) hs

lemma err_triangle (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    (hq : Valid (FiniteTopic r) Q) (hk : Valid (FiniteTopic r) R)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    err r P R (s+t) ≤ err r P Q s + err r Q R t := by
  have a := hr.wg_shift_triangle hJ hp hq hk hs t
  have b := hr.wg_shift_triangle hJ hk hq hp ht s
  rw [add_comm t] at b
  unfold err
  refine (add_le_add a b).trans_eq ?_
  ac_rfl

lemma err_gate (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    (g : A.Gate B) (t) :
    err r (im (.gate g) P) (im (.gate g) Q) t = err r P Q t := by
  rw [err, lift_im, lift_im, hr.wg_gate hp (hq.lift hr.kit _),
    hr.wg_gate hq (hp.lift hr.kit _), err]

lemma err_word (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) P = P) h g k)
    {t : ℝ} (ht : 0 ≤ t) :
    err r P (im (.gate g) P) (k*t) ≤ k * err r P (im (.gate h) P) t := by
  induction w with
  | free e => rw [e, Nat.cast_zero, zero_mul, zero_mul, err_self]
  | letter => simp
  | @symm f _ _ ih =>
    rw [← hr.err_gate hp (hp.gate f.symm) f, gate_cancel, err_symm]
    exact ih
  | @trans f g k l _ _ ih ih' =>
    rw [Nat.cast_add, add_comm (k : ℝ), add_mul, add_mul, Mat.gate_trans, im_comp]
    refine (hr.err_triangle hJ hp (hp.gate g) ((hp.gate f).gate g)
      (mul_nonneg (Nat.cast_nonneg _) ht) (mul_nonneg (Nat.cast_nonneg _) ht)).trans ?_
    rw [hr.err_gate hp (hp.gate f)]
    exact add_le_add ih' ih

variable {r' : Rank X} (hr' : IsRank X J r') (z : X Z N)
variable (hz : ∀ ⦃A L⦄ (x : X A L), r' (X.ten x z) = r x)
include hr' hz

lemma boost_wg (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q) :
    wg r' (ten P (atom z)) (ten Q (atom z)) = wg r P Q := by
  rw [wg, ← sup_ten_atom, (hr.boost (hp.sup hq hr.kit) hr' z hz).2, (hr.boost hp hr' z hz).2, wg]

lemma boost_err (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q) (t) :
    err r' (ten P (atom z)) (ten Q (atom z)) t = err r P Q t := by
  rw [err, ← lift_ten, ← lift_ten, hr.boost_wg hr' z hz hp (hq.lift hr.kit _),
    hr.boost_wg hr' z hz hq (hp.lift hr.kit _), err]

lemma err_word_boost (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) (ten P (atom z)) = ten P (atom z))
      (h.prod (.refl _)) (g.prod (.refl _)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    err r P (im (.gate g) P) (k*t) ≤ k * err r P (im (.gate h) P) t := by
  have d := hr'.err_word hJ (hr.boost hp hr' z hz).1 w ht
  rw [Mat.gate_prod, Mat.gate_prod, Mat.gate_refl, ← im_ten_atom, ← im_ten_atom,
    hr.boost_err hr' z hz hp (hp.gate g), hr.boost_err hr' z hz hp (hp.gate h)] at d
  exact d

end IsRank

/-! ## Passing to valuations -/

variable {E : Env X} [E.Laws]

/-- Two-direction cost at a threshold. -/
def fee (v : Value E) (P Q : Obj E A L) (t : ℝ) :=
  δ v P (Q.lift (-t)) + δ v Q (P.lift (-t))

lemma wg_lim (P Q : Obj E A L) :
    Tendsto (fun J => J * wg (E.rank J) P.val Q.val / mass A)
      atTop (𝓝 (δ (firstVal E) P Q)) := by
  refine ((score_div_lim (P ⊔ Q)).sub (score_div_lim P)).congr' ?_
  filter_upwards with J
  rw [← sub_div, score, score, ← mul_sub, sub_sub_sub_cancel_right, Obj.sup_val, wg]

lemma err_lim (P Q : Obj E A L) (t) :
    Tendsto (fun J => J * err (E.rank J) P.val Q.val t / mass A)
      atTop (𝓝 (fee (firstVal E) P Q t)) := by
  refine ((wg_lim P (Q.lift (-t))).add (wg_lim Q (P.lift (-t)))).congr' ?_
  filter_upwards with J
  rw [← add_div, ← mul_add, Obj.lift_val, Obj.lift_val, err]

lemma fee_first (P : Obj E A L) {z : X Z N} (hz : E.Boost z)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) (ten P.val (atom z)) = ten P.val (atom z))
      (h.prod (.refl _)) (g.prod (.refl _)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    fee (firstVal E) P (P.iso (.gate g)) (k*t) ≤ k * fee (firstVal E) P (P.iso (.gate h)) t := by
  refine le_of_tendsto_of_tendsto (err_lim ..) ((err_lim ..).const_mul (k : ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  obtain ⟨r,hr,e⟩ := hz hJ
  have d := (Env.Laws.isRank hJ).err_word_boost hr z e hJ (P.valid.finite hJ) w ht
  rw [← mul_div_assoc, mul_left_comm (k : ℝ) J]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d hJ.le) (mass_pos A).le

lemma continuous_fee (P Q : Obj E A L) (t) :
    Continuous (fun v : Value E => fee v P Q t) :=
  (continuous_δ ..).add (continuous_δ ..)

lemma fee_spin (v : Value E) (R : Obj E C M) (P Q : Obj E A L) (t) :
    fee (spin R v) P Q t = fee v (R.ten P) (R.ten Q) t := by
  rw [fee, δ_spin, δ_spin, Obj.ten_lift, Obj.ten_lift, fee]

lemma ten_iso_gate (R : Obj E C M) (g : A.Gate B) (P : Obj E A L) :
    R.ten (P.iso (.gate g)) = (R.ten P).iso (.gate ((Rows.Gate.refl C).prod g)) := by
  refine Obj.ext ?_
  simp [Iso.gate_hom, Mat.gate_prod, ten_im]

lemma Reach.fee_word {v : Value E} (hv : Reach v)
    (P : Obj E A L) {z : X Z N} (hz : E.Boost z)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) (ten P.val (atom z)) = ten P.val (atom z))
      (h.prod (.refl _)) (g.prod (.refl _)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    fee v P (P.iso (.gate g)) (k*t) ≤ k * fee v P (P.iso (.gate h)) t := by
  refine hv.elim_closed (R := fun v => fee v P (P.iso (.gate g)) (k*t) ≤
    k * fee v P (P.iso (.gate h)) t)
    (isClosed_le (continuous_fee ..) (continuous_const.mul (continuous_fee ..))) ?_
  intro C M R
  rw [fee_spin, fee_spin, ten_iso_gate, ten_iso_gate]
  refine fee_first _ hz ?_ ht
  exact w.suffix _ (fun f hf => suffix_fixed f R.val P.val (atom z) hf)

lemma Reach.fee_sim {v : Value E} (hv : Reach v)
    (P : Obj E A L) {y : X B M} (hy : E.Gen y) {z : X Z N} (hz : E.Boost z)
    {h g : (A.prod B).Gate (A.prod B)} {k}
    (w : Simulation Z (fun f => X.push (.gate f) (X.ten y z) = X.ten y z) h g k)
    {t : ℝ} (ht : 0 ≤ t) :
    let Y := P.ten (.atom hy)
    fee v Y (Y.iso (.gate g)) (k*t) ≤ k * fee v Y (Y.iso (.gate h)) t := by
  refine hv.fee_word _ hz (Word.mono w ?_) ht
  rintro _ ⟨f,hf,rfl⟩
  refine suffix_fixed f P.val (atom y) (atom z) ?_
  rw [atom_ten_atom, ← Iso.gate_hom, im_iso_atom, Iso.gate_hom, hf]

end OAI.NumberTheory.BSD.RADCOM.PP

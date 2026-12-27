module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Residual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Growth


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

open TopologicalSpace ArcCat
variable {U : Opens ℂ} {A B : ArcCat U S}
    {f : A ⟶ B} {P Q : Idx} (r : Reg f P) (s : Reg f Q)

lemma Con.self (P : Idx) : Con P P := ⟨rfl,.inl rfl⟩

lemma Con.opp_ge (h : Con P Q) : 1 ≤ Q.relR P := by
  rw [← rel_inv]; exact (one_le_inv₀ (P.relR_pos Q)).mpr h.rel_le

lemma Con.widen (h : Con P Q) {n : ℕ} {x : (JetObj n X).E} {t : ℝ} (hx : x.Bd t) :
    ((jump Q P n n X).act x).Bd ((Q.relR P)^n * t) := by
  rw [← E.smul_bd_iff (pow_pos (P.relR_pos Q) n), ← mul_assoc, ← mul_pow, Idx.radius_trans,
    Idx.relR_self, one_pow, one_mul]
  simpa using hx.contract (h.ocost_widen X n)

/-- Re-express a mixture, moving low terms to the larger radius. -/
lemma Con.prepare (h : Con P Q) (n : ℕ) {x y : (box X).E} {a b : ℝ}
    (hx : x.Bd ((P.relR Q)^n * a)) (hy : y.Bd b) :
    ∃ z : (box X).E, z.Bd (a+b) ∧ (x = 0 → z = y) ∧
      x + (move P Q X).act y =
        (shift n X).act ((drop n X).act x) + (move P Q X).act z := by
  have hw := h.widen (hx.contract (ocost_cut n X))
  rw [← mul_assoc, ← mul_pow, Idx.radius_trans, Idx.relR_self, one_pow, one_mul] at hw
  refine ⟨_,(hw.contract (ocost_enter n X)).add hy,by simp +contextual,?_⟩
  simp [← comp_act, enter_move h.into (le_refl n), jump_trans_assoc _ _ _ (le_refl n),
    ← add_assoc]
  rw [add_comm, ← add_act, cut_enter_add, id_act]

@[simp] lemma forward_zero (P : Idx) (f : A ⟶ B) : forward P f 0 = 𝟙 _ := by
  rw [← cancel_epi (K P f).π,π_forward]
  simp

lemma forward_add (P : Idx) (f : A ⟶ B) (m n : ℕ) :
    forward P f (m+n) = forward P f m ≫ forward P f n := by
  rw [← cancel_epi (K P f).π,π_forward,π_forward_assoc,π_forward,shift_shift_assoc]

namespace Reg

def fee (r : Reg f P) (n : ℕ) (t : ℝ) := ocost (r.jinv n) t

/-- Jet Jensen estimate at the given radius. -/
structure At (r : Reg f P) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  upper {b : ℝ≥0∞} : ENNReal.ofReal J < b → ∃ t : ℝ, 0 ≤ t ∧ ∀ n,
    r.fee n t ≤ n * b
  lower (t : ℝ) : ENNReal.ofReal J ≤ liminf (fun n => r.fee n t / n) atTop

lemma back_zero : r.back 0 = 𝟙 _ := by simpa using r.back_forward 0

lemma back_add (m n : ℕ) :
    r.back (m+n) = r.back m ≫ r.back n := by
  have := epi_of_epi_fac (r.back_forward (m+n))
  apply (cancel_epi (forward P f (m+n))).mp
  · rw [forward_back,add_comm m n,forward_add,Category.assoc,r.forward_back_assoc,r.forward_back]

lemma raise_back (n : ℕ) : raise (r.back 1) n = r.back n := by
  induction n with
  | zero => rw [raise,back_zero]
  | succ n ih => rw [raise,ih,← back_add]

lemma expansive_back (n : ℕ) : Expansive (r.back n) :=
  expansive _ _ (r.forward_back n) (r.back_forward n) (ocost_forward ..)

/-- Growth rate parametrized by radius ratio (desired t / chart radius). -/
def G (r : Reg f P) (a : ℝ) := rate (a • r.back 1)

lemma asym_G (hfin : (M P f).Finite) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Asym (fun n => ocost (r.back n) (t - n*log a)) (ENNReal.ofReal (r.G a)) := by
  simpa [raise_back,G] using rate_scale hfin (r.back 1) ha t

lemma asym_G_one (hfin : (M P f).Finite) (t : ℝ) :
    Asym (fun n => ocost (r.back n) t) (ENNReal.ofReal (r.G 1)) := by
  simpa using r.asym_G hfin zero_lt_one t

/-! ## Inner estimate -/

/-- Bound the residual via the inverse jet on a smaller disk. -/
lemma pay_err (h : Con P Q) (u : Mult P f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n (t : ℝ), 0 ≤ t → ∀ x : (box B.base).E, x.Bd 3 →
      Pay (s.fee n t) (fun p : S.Operator =>
        ((r.err n).act (p • x)).Bd (exp (c+t-n*log (P.relR Q)))) := by
  obtain ⟨b,hb⟩ := u.bounded
  have hl : 1 ≤ 3*(1 + exp b) := by linarith [exp_pos b]
  refine ⟨_,log_nonneg hl, fun n t ht x hx => ?_⟩
  refine (((hx.contract (h.ocost_move _)).contract (ocost_cut n _)).pay
    (s.jinv n) t).map fun p hp => ?_
  have hp' : ((r.p n).act (p • x)).Bd ((Q.relR P)^n * (exp t * 3)) := by
    rw [op_act, op_act, ← comp_act, ← Reg.p] at hp
    simpa [← comp_act, r.move_p_assoc s h, jump_trans _ _ _ le_rfl] using h.widen hp
  rw [err,comp_act,sub_act,id_act,comp_act,← u.enter_map,comp_act]
  refine (((hx.op p).sub ((hp'.contract (ocost_enter ..)).act hb)).contract
    (ocost_drop ..)).mono ?_
  rw [sub_eq_add_neg,← mul_neg,← log_inv,Con.rel_inv,
    exp_add,exp_add,exp_log (zero_lt_one.trans_le hl),exp_nat_mul,exp_log (Q.relR_pos P)]
  have := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ h.opp_ge (n := n)) (one_le_exp_iff.mpr ht)
  linarith

lemma back_fee (h : Con P Q) (u : Mult P f) :
    ∃ c : ℝ, ∀ n (t : ℝ), 0 ≤ t →
      ocost (r.back n) (c+t-n*log (P.relR Q)) ≤ s.fee n t := by
  obtain ⟨c,-,hc⟩ := r.pay_err s h u
  refine ⟨c,fun n t ht => ocost_le_iff_pay.mpr fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := E.mem_image.mp (hx.mem.mono ((K P f).quot_le_image
    (show (1:ℝ) < 3 by norm_num)))
  refine (hc n _ ht _ (hy.bd (by norm_num))).map fun p hp => ?_
  rw [op_act,← comp_act,π_back,comp_act]
  exact hp.contract (Space.ocost_π _)

variable {J : ℝ}

lemma inner (h : Con P Q) (u : Mult P f) (hj : s.At J) (hfin : (M P f).Finite) :
    r.G (P.relR Q) ≤ J := by
  rw [← ENNReal.ofReal_le_ofReal_iff hj.nonneg]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨t,ht,hb⟩ := hj.upper hb
  obtain ⟨c,hc⟩ := r.back_fee s h u
  exact asym_le (r.asym_G hfin (P.relR_pos Q) (c+t)) (asym_mul b)
    (fun n => (hc n t ht).trans (hb n))

/-! ## Outer estimate -/

private lemma mix (f : Y ⟶ X) (b : X ⟶ X)
    (hu : ∀ x : X.E, ∀ t, (b.act x).Bd t → x.Bd t)
    {a t : ℝ} (ht : 0 ≤ t) {d : ℝ≥0∞}
    (test : ∀ (x : X.E), x.Bd (exp (-a)) → ∀ (y : Y.E), y.Bd 1 →
      Pay d (fun p : S.Operator =>
        (b.act (p • (x + f.act y))).Bd (exp (-a) * exp t))) :
    ocost f (-(a - (t+1))) + ocost b t ≤ d := by
  rw [ocost_eq, ocost_scaled_preimage _ _ (exp_pos (-a)), mul_comm (exp t)]
  refine le_trans (add_le_add (h_anti_right _ ?_) le_rfl) (le_trans (h_shear ..) ?_)
  · rw [le_iff_emem]
    intro z hz
    obtain ⟨w,hw,x,hx,rfl⟩ := E.mem_sub.mp hz
    have hw := hu _ _ ((E.mem_preimage.mp hw).bd (by positivity))
    refine ((hw.sub (hx.bd (exp_pos _).le)).mono ?_).mem
    rw [show -(a - (t+1)) = -a + (t+1) by ring, exp_add, exp_add, ← mul_add_one]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    nlinarith [one_le_exp_iff.mpr ht, add_one_le_exp 1]
  · rw [h_le_iff_payE]
    intro z hz
    obtain ⟨w,hw,x,hx,rfl⟩ := E.mem_add.mp hz
    obtain ⟨y,hy,rfl⟩ := E.mem_image.mp hw
    rw [add_comm]
    exact (test x (hx.bd (exp_pos _).le) y (hy.bd zero_le_one)).map fun _ h =>
      E.mem_preimage.mpr h.mem

lemma paying (u : Mult P f) (hj : r.At J) {b : ℝ≥0∞} (hb : ENNReal.ofReal J < b) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ (n : ℕ) (x : (box B.base).E), x.Bd 3 →
      Pay (n * b) (fun p : S.Operator => ((r.err n).act (p • x)).Bd (exp t)) := by
  obtain ⟨t,ht,hb⟩ := hj.upper hb
  obtain ⟨c,hc,k⟩ := r.pay_err r (.self P) u
  refine ⟨c+t,by positivity,fun n x hx => ?_⟩
  simpa using (k n t ht x hx).mono (hb n)

/-- Financed by the inverse jet at P, bound the backward shift
at Q on mixed inputs. The budget then has to cover both the backward
shift cost and a digit term, by shear. -/
private lemma shared (h : Con P Q) (u : Mult P f) (hj : r.At J)
    {b : ℝ≥0∞} (hb : ENNReal.ofReal J < b) :
    ∃ t : ℝ, ∀ n : ℕ,
      ocost (move P Q _ ≫ (K Q f).π) (-(n*log (Q.relR P) - (t+1))) +
        ocost (s.back n) t ≤ n*b := by
  obtain ⟨c,hc,k⟩ := r.paying u hj hb
  refine ⟨log 3+c,fun n => mix _ _ ?_ (add_nonneg (log_nonneg (by norm_num)) hc) ?_⟩
  · intro x t hx
    simpa [← comp_act,back_forward] using hx.contract (ocost_forward Q f n)
  rw [← mul_neg,← log_inv,Con.rel_inv,exp_nat_mul,exp_log (P.relR_pos Q)]
  intro x hx y hy
  have hl := pow_pos (P.relR_pos Q) n
  obtain ⟨x,hx0,rfl⟩ := E.mem_image.mp (hx.mem.mono ((K Q f).quot_le_image
    (show _ < P.relR Q ^ n * 2 by linarith)))
  have hx := hx0.bd (by positivity)
  obtain ⟨z,hz,-,e⟩ := h.prepare n hx hy
  refine (k n _ (hz.mono (by norm_num))).map fun p hp => ?_
  rw [comp_act, ← map_add, op_act, ← comp_act, π_back, comp_act]
  apply E.Bd.contract _ (Space.ocost_π _)
  rw [e, smul_add, op_act, op_act, op_act, map_add, ← comp_act,
    s.shift_err, id_act, ← comp_act, r.move_err s h, smul_real_act, comp_act]
  refine (((hx.op p).contract (ocost_drop ..)).add
    ((hp.contract (h.ocost_move _)).smul_nonneg hl.le)).mono ?_
  rw [← mul_add, exp_add, exp_log (by norm_num : (0:ℝ)<3)]
  exact mul_le_mul_of_nonneg_left (by linarith [one_le_exp hc]) hl.le

lemma outer (h : Con P Q) (hL : 1 < Q.relR P) (u : Mult P f) (hj : r.At J) :
    (M Q f).Finite ∧ (M Q f).dim * log (Q.relR P) + s.G 1 ≤ J := by
  have d : range (move P Q _ ≫ (K Q f).π) = ⊤ := by
    rw [range_comp,dense_move h.into,Space.push_top,range_eq_top_of_epi]
  have hl := log_pos hL
  have fin : (M Q f).Finite := by
    obtain ⟨b,hb,bf⟩ := exists_between (ENNReal.ofReal_lt_top (r := J))
    obtain ⟨t,ht⟩ := r.shared s h u hj hb
    have e := asym_le (asym_dense _ d hl (-(t+1))) (asym_mul b)
      (fun n => le_self_add.trans (ht n))
    apply Ban.finite_iff.mpr
    intro g
    rw [g,ENNReal.top_mul (by positivity)] at e
    exact bf.not_ge e
  refine ⟨fin,?_⟩
  unfold G
  rw [← ENNReal.ofReal_le_ofReal_iff hj.nonneg,
    ENNReal.ofReal_add (mul_nonneg (dim_nonneg _) hl.le) (rate_nonneg fin _),
    ENNReal.ofReal_mul (dim_nonneg _),fin.ofReal_dim]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨t,ht⟩ := r.shared s h u hj hb
  exact asym_le ((asym_dense _ d hl (-(t+1))).add (s.asym_G_one fin t)) (asym_mul b) ht

end Reg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

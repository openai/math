module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Send
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Ren
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Deck
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.BlockLA
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

/-!
# Substitutions on the horizontal system

Pullback and deck actions; part of MarkerAPI.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame
open Filter Sheet CategoryTheory AG Space Curve

variable (W : Coh) [W.Coords] (E : Curve)
variable {s t : Finset ℕ} {A B : HMat ℕ} {P Q : QMat ℕ ℕ}

variable [Kit] [FrameAPI]

lemma validPull (hp : Coh.CanPull A P) :
    Valid E A (A.pull P) (pull E A P) := by
  obtain ⟨_, _, ha, hb, h⟩ := hp.pd
  exact valid_pull E ha hb h hp.integral

variable [Curve.WidthRank]

private lemma pull_int (hp : Coh.CanPull A P) :
    W.Integral (W.horiz E A) (W.horiz E (A.pull P))
      (W.hsend E A (A.pull P) (pull E A P)) := by
  obtain ⟨_, _, ha, hb, _⟩ := hp.pd
  exact (validPull E hp).integral_zero W (Kit.pull E ha hb hp.integral).2

lemma eta_hpull (hp : Coh.CanPull A P) :
    W.η.arr (W.hpull E A P) = W.hsend E A (A.pull P) (pull E A P) :=
  (pull_int W E hp).eta_lift

private lemma deck_int (ha : A.PD s) {x : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) :
    W.Integral (W.horiz E A) (W.horiz E A)
      (W.hsend E A A (deck E A x)) :=
  (valid_deck E ha hx).integral_zero W (Kit.deck E ha hx).2

lemma eta_deck (ha : A.PD s) {x : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) :
    W.η.arr (W.deck E A x) = W.hsend E A A (deck E A x) :=
  (deck_int W E ha hx).eta_lift

lemma bundle (ha : A.PD s) : W.Bundle (W.horiz E A) := (neutral_horiz W E ha).bundle

section
variable {W} {V : Coh} [V.Coords] (F : W.Map V) [F.Coords]

lemma arr_hpull (hp : Coh.CanPull A P) :
    F.c.arr (W.hpull E A P) = V.hpull E A P := by
  obtain ⟨_, _, ha, hb, _⟩ := hp.pd
  change F.c.arr (W.lift _ _ (W.hsend E A _ (pull E A P))) = _
  rw [F.arr_lift (pull_int W E hp), (validPull E hp).arr_send F,
    ob_horiz E F ha, ob_horiz E F hb]
  rfl

lemma arr_deck (ha : A.PD s) {x : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) :
    F.c.arr (W.deck E A x) = V.deck E A x := by
  change F.c.arr (W.lift _ _ (W.hsend E A A (deck E A x))) = _
  rw [F.arr_lift (deck_int W E ha hx), (valid_deck E ha hx).arr_send F, ob_horiz E F ha]
  rfl

end

variable [CubeLaw]

lemma hpull_comp (hp : Coh.CanPull A P) (hq : Coh.CanPull (A.pull P) Q) :
    W.hpull E (A.pull P) Q ⊚ W.hpull E A P = W.hpull E A (P * Q) := by
  obtain ⟨s, t, ha, hb, hst⟩ := hp.pd
  obtain ⟨t', u, hb', hc, htu⟩ := hq.pd
  obtain rfl : t = t' := hb.epsilon.symm.trans hb'.epsilon
  have hpq : Coh.CanPull A (P*Q) :=
    ⟨hp.integral.mul hq.integral, s, u, ha, by rwa [HMat.pull_mul], hst.trans htu⟩
  have ty := W.hpull_on E A (P*Q)
  rw [HMat.pull_mul] at ty
  apply (bundle W E hc).ext _ ty
  · rwₒ [W.η.arr_compT, eta_hpull W E hq, eta_hpull W E hp,
      (validPull E hq).send_comp W (validPull E hp), eta_hpull W E hpq, HMat.pull_mul]
    apply ((validPull E hq).comp (validPull E hp)).send_congr W
    filter_upwards [ha.allowed.eventually_doubled_sq] with D hd x _
    rw [comp, pull, pull, pull, LinearMap.comp_apply, ← width_nsmul_pull]
    exact E.widthPull_widthPull kbI hd hp.integral hq.integral x
  · wt

omit [CubeLaw] in
lemma hpull_diagId (ha : A.PD s) :
    W.hpull E A (.diagId s) = (W.horiz E A).id := by
  have h : Coh.CanPull A (.diagId s) :=
    ⟨QMat.Graded.diagId s, s, s, ha, by rw [ha.on.pull_diagId]; exact ha, rfl⟩
  have ty := W.hpull_on E A (.diagId s)
  rw [ha.on.pull_diagId] at ty
  apply (bundle W E ha).ext ty (by wt)
  rw [eta_hpull W E h, ha.on.pull_diagId, W.η.arr_idT, ← send_id W E ha]
  symm
  apply (valid_id E ⟨_, ha⟩).send_congr W
  filter_upwards with D x hx
  rw [pull, E.widthPull_diagId, E.width_sect_diagId _ _ _ hx]
  · rfl
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ha.on.smul _

omit [Kit] [FrameAPI] [Curve.WidthRank] in
private lemma pull_mul (ha : A.Allowed) (hb : B.Allowed) (hp : P.Integral True color color) :
    ∀ᶠ D in divFilter, ∀ x y,
      pull E (A+B) P D (x*y) = pull E A P D x * pull E B P D y := by
  filter_upwards [ha.eventually_doubled_sq, hb.eventually_doubled_sq] with D h k x y
  rw [pull, smul_add]
  exact E.widthPull_mul kbI h k hp x y

lemma hpull_tensor {s' t'} (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t)
    (hp : P.Integral True color color)
    (ha' : (A.pull P).PD s') (hb' : (B.pull P).PD t') (h' : Disjoint s' t')
    (hs : s.card = s'.card) (ht : t.card = t'.card) :
    W.hpull E (A+B) P = W.hpull E A P * W.hpull E B P := by
  have pa : Coh.CanPull A P := ⟨hp, _, _, ha, ha', hs⟩
  have pb : Coh.CanPull B P := ⟨hp, _, _, hb, hb', ht⟩
  have pab : Coh.CanPull (A+B) P := by
    refine ⟨hp, _, s' ∪ t', ha.add_union hb, ?_, ?_⟩
    · rw [HMat.add_pull]; exact ha'.add_union hb'
    · rw [Finset.card_union_of_disjoint h, Finset.card_union_of_disjoint h', hs, ht]
  have ty := W.hpull_on E (A+B) P
  have vv := validPull E pab
  rw [HMat.add_pull] at ty vv
  refine (bundle W E (ha'.add_union hb')).ext ty ?_ ?_
  · rw [horiz_add W E ha hb h, horiz_add W E ha' hb' h']
    wt
  · rw [W.η.arr_mulT, eta_hpull W E pab, eta_hpull W E pa, eta_hpull W E pb, HMat.add_pull]
    apply vv.send_tensor W (validPull E pa) (validPull E pb) ha hb h ha' hb' h'
    exact (pull_mul E ha.allowed hb.allowed hp).mono fun _ eq x _ y _ => eq x y

variable {x y : pt KB ⟶ E.world}

lemma deck_hpull (hp : Coh.CanPull A P) (hx : IsOfFinAddOrder x) :
    W.deck E (A.pull P) x ⊚ W.hpull E A P =
      W.hpull E A P ⊚ W.deck E A (x ≫ E.lin kbI color color P) := by
  obtain ⟨_, _, ha, hb, _⟩ := hp.pd
  obtain ⟨n, hn, hx'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have hy : IsOfFinAddOrder (x ≫ E.lin kbI color color P) := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
    rw [← (E.lin_additive ..).nsmul_comp, hx', (E.lin_additive ..).zero_comp]
  apply (bundle W E hb).ext (A := W.horiz E A) (by wt) (by wt)
  rwₒ [W.η.arr_compT, W.η.arr_compT, eta_hpull W E hp, eta_deck W E hb hx,
    eta_deck W E ha hy, (valid_deck E hb hx).send_comp W (validPull E hp),
    (validPull E hp).send_comp W (valid_deck E ha hy)]
  apply ((valid_deck E hb hx).comp (validPull E hp)).send_congr W
  filter_upwards [HMat.eventually_lower_doubled ha.allowed.eventually_doubled_sq hn] with D h z _
  rw [comp, deck, ← width_nsmul_pull]
  exact (E.widthPull_deck kbI hn h hp.integral hx' z).symm

omit [Kit] [FrameAPI] [Curve.WidthRank] in
private lemma deck_mul (ha : A.Allowed) (hb : B.Allowed) (hx : IsOfFinAddOrder x) :
    ∀ᶠ D in divFilter, ∀ a b,
      deck E (A+B) x D (a*b) = deck E A x D a * deck E B x D b := by
  obtain ⟨n, hn, hx'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  filter_upwards [HMat.eventually_lower_doubled ha.eventually_doubled_sq hn,
    HMat.eventually_lower_doubled hb.eventually_doubled_sq hn] with D h k a b
  rw [deck, smul_add]
  exact E.deck_mul kbI hn h.standard k.standard hx' a b

lemma deck_tensor (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) (hx : IsOfFinAddOrder x) :
    W.deck E (A+B) x = W.deck E A x * W.deck E B x := by
  have hc := ha.add_union hb
  refine (bundle W E hc).ext (W.deck_on ..) ?_ ?_
  · rw [horiz_add W E ha hb h]; wt
  · rw [W.η.arr_mulT, eta_deck W E hc hx, eta_deck W E ha hx, eta_deck W E hb hx]
    apply (valid_deck E hc hx).send_tensor W (valid_deck E ha hx) (valid_deck E hb hx) ha hb h ha hb h
    exact (deck_mul E ha.allowed hb.allowed hx).mono fun _ eq a _ b _ => eq a b

omit [CubeLaw] in
lemma deck_zero (ha : A.PD s) : W.deck E A 0 = (W.horiz E A).id := by
  have h : IsOfFinAddOrder (0 : pt KB ⟶ E.world) := .zero
  apply (bundle W E ha).ext (W.deck_on ..) (by wt)
  rw [eta_deck W E ha h, W.η.arr_idT, ← send_id W E ha]
  apply (valid_deck E ha h).send_congr W
  filter_upwards with D z _
  exact E.deck_zero ..

lemma deck_add (ha : A.PD s) (hx : IsOfFinAddOrder x) (hy : IsOfFinAddOrder y) :
    W.deck E A (x+y) = W.deck E A x ⊚ W.deck E A y := by
  apply (bundle W E ha).ext (W.deck_on ..) (by wt)
  have hs := hx.add hy
  rwₒ [W.η.arr_compT, eta_deck W E ha hs, eta_deck W E ha hx, eta_deck W E ha hy,
    (valid_deck E ha hx).send_comp W (valid_deck E ha hy)]
  apply (valid_deck E ha hs).send_congr W
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  obtain ⟨m, hm, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  filter_upwards [HMat.eventually_lower_doubled ha.allowed.eventually_doubled_sq
    (mul_pos hn hm)] with D h z _
  exact E.deck_add kbI (mul_pos hn hm) h.standard
    (by rw [mul_comm, mul_smul, hx, smul_zero])
    (by rw [mul_smul, hy, smul_zero]) z

lemma deck_iso (ha : A.PD s) (hx : IsOfFinAddOrder x) :
    (W.deck E A x).Iso := by
  refine ⟨Arr.mono_of_left_inv (g := W.deck E A (-x)) ?_,
    Arr.epi_of_right_inv (g := W.deck E A (-x)) ?_⟩
  · rw [← deck_add W E ha hx.neg hx, neg_add_cancel, deck_zero W E ha, W.src_deck]
  · rw [← deck_add W E ha hx hx.neg, add_neg_cancel, deck_zero W E ha, W.tgt_deck]

variable [LitMult.Arithmetic] {m : LitMult E}

omit [Kit] [FrameAPI] [WidthRank] [CubeLaw] [LitMult.Arithmetic] in
lemma act_eq (A B m) : W.act E A B m = W.hsend E A B (mul m) := rfl

lemma deck_act (ha : A.PD s) (hb : B.PD s) (hm : LitMult.Adm (B-A) m)
    (hx : IsOfFinAddOrder x) :
    W.η.arr (W.deck E B x) ⊚ W.act E A B m =
      W.act E A B (LitMult.deck (B-A) x m) ⊚ W.η.arr (W.deck E A x) := by
  rw [eta_deck W E ha hx, eta_deck W E hb hx, act_eq, act_eq,
    (valid_deck E hb hx).send_comp W (valid_mul ha hb hm),
    (valid_mul ha hb (hm.deck hx)).send_comp W (valid_deck E ha hx)]
  apply ((valid_deck E hb hx).comp (valid_mul ha hb hm)).send_congr W
  filter_upwards [deck_mul E (hb.allowed.sub ha.allowed) ha.allowed hx] with D h z _
  rw [sub_add_cancel] at h
  exact h (m D) z

lemma hpull_act (ha : A.PD s) (hb : B.PD s) (hm : LitMult.Adm (B-A) m)
    (hp : P.Integral True color color) (h : s.card = t.card)
    (ha' : (A.pull P).PD t) (hb' : (B.pull P).PD t) :
    W.η.arr (W.hpull E B P) ⊚ W.act E A B m =
      W.act E (A.pull P) (B.pull P) (LitMult.pull (B-A) P m) ⊚ W.η.arr (W.hpull E A P) := by
  have pa : Coh.CanPull A P := ⟨hp, _, _, ha, ha', h⟩
  have pb : Coh.CanPull B P := ⟨hp, _, _, hb, hb', h⟩
  have k := hm.pull hp
  rw [HMat.sub_pull] at k
  rw [eta_hpull W E pa, eta_hpull W E pb, act_eq, act_eq,
    (validPull E pb).send_comp W (valid_mul ha hb hm),
    (valid_mul ha' hb' k).send_comp W (validPull E pa)]
  apply ((validPull E pb).comp (valid_mul ha hb hm)).send_congr W
  filter_upwards [pull_mul E (hb.allowed.sub ha.allowed) ha.allowed hp] with D h z _
  rw [sub_add_cancel] at h
  exact h (m D) z

end OAI.NumberTheory.BSD.RADCOM.HFrame

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

/-! ## Axis renaming -/

open AG Space Curve

variable (E : Curve) {i : ℕ} {f : ℕ → ℕ} {q : ℚ}

private lemma axis_mat [BandBasis] (hq : 0 < q) (hf : Coh.CanRen {i} f) :
    axMat E i (f i) q q (pull E (axis i q) (.selectOn {i} f)) = (Mold.unary q).id := by
  funext D
  let n := usize q D
  have hon : (D^2 • axis i q).On {i} := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (pd_axis i hq).on.smul _
  have e (j) : pull E (axis i q) (.selectOn {i} f) D ((E.axisFrame i n).sec j)
      = (E.axisFrame (f i) n).sec j := by
    rw [E.axisFrame_sec, E.axisFrame_sec, pull, Curve.widthPull,
      ← E.pull_width_selectOn kbI color color hon hf.inj hf.color, Line.cpull_pull,
      ← comp_comap, E.lin_axis_selectOn _ _ _ _ (Finset.mem_singleton_self i),
      ← hf.color i (Finset.mem_singleton_self i), E.axisAt_self]
  refine Eq.trans (b := (E.axisFrame (f i) n).proj) ?_ (E.axisFrame_proj ..)
  ext k j
  exact congrFun (congrArg (E.axisFrame (f i) n).coord (e j)) k

open Sheet

theorem renTagAPI [Kit] [FrameAPI] [WidthRank] [BandBasis] :
    Coh.HRenTagAPI where
  hren_axis := by
    intro W _ E i f q h hq
    have hf : Coh.CanRen {i} f := by
      exact ⟨by simpa using h, by simp⟩
    have e : (axis i q).ren f = axis (f i) q := by
      rw [axis, HMat.ren_rat_smul, HMat.ren_diagId hf.inj, Finset.image_singleton]
    have a := pd_axis i hq
    change W.hren E (axis i q) f = _
    rw [Coh.hren, a.epsilon, e, eta_hpull W E (hf.pull a), ← a.on.ren_eq, e,
      horiz_axis W E i hq, horiz_axis W E (f i) hq]
    refine W.lift_eq (W.bundle_unary ..) (W.bundle_unary ..) (W.unaryTag_on ..) ?_
    have c := conj_axis W E i (f i) hq hq (pull E (axis i q) (.selectOn {i} f))
    apply c.leftIso.epi.cancel (by wt) c.on'.src.symm
    rwₒ [← W.η.arr_compT, W.unaryTag_unaryIn, ← c.eq, axis_mat E hq hf,
      W.lit.map_id (Mold.good_unary ..), Arr.comp_id]

end OAI.NumberTheory.BSD.RADCOM.HFrame

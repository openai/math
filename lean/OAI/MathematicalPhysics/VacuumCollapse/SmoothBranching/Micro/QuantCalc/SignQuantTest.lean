module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignQuant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.QuantCalc.SignQuantCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRequant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignProxy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Gårding and weak sequences for Quant

This file finishes the proof of `QuantAPI` from `QTAPI`.
Here is the strategy for testing raw symbols on weak sequences:

* Upper bound for a quadratic form with a nonpositive principal
  symbol: by sharp Gårding in the larger budget, the positive part
  of the form is tiny (`weak_neg`).
* If the sign only holds up to a tiny error in a smaller budget,
  subtract ε times the weight (ε a positive unit in that budget)
  and apply this result to `form_shift`. Conclude since this is
  true for every such ε (`squeeze`, `weak_upper`).
* Apply to a positive sandwich to test the action on vectors
  (`weak_tiny`, and `weak_bound` follows by scaling).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.QuantCalc

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open scoped RealArith Ultra.Grow

variable {n : ℕ} {I J : Type} {b b₀ : Budget} {m g s t r : ℝ} {full : Bool}

private lemma weakProd {A : Hy (FOp n I J)} (ha : OrdOp b m A)
    {x : Hy (FSeq n I)} (hx : WeakSeq b s x) (hle : t + m ≤ s) :
    WeakSeq b t (A x) where
  bound := (ha.bd_le hle).ap_one hx.bound
  tiny {r} hr := by simpa only [mul_one] using (ha.bd r).ap_right (hx.tiny (by rarith [hr, hle]))

variable [Fintype I] [Fintype J]

private def form (a : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (star v ⬝ᵥ (a *ᵥ v)).re

private lemma form_sub (a c : Matrix I I ℂ) (v : I → ℂ) :
    form (a-c) v = form a v - form c v := by
  simp only [form, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private lemma dot_le (u v : I → ℂ) :
    ‖u ⬝ᵥ v‖ ≤ Fintype.card I * (‖u‖ * ‖v‖) := by
  simpa [dotProduct] using norm_sum_le_of_le Finset.univ (fun i _ =>
    (norm_mul_le (u i) (v i)).trans
      (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)))

private lemma redot (u v : Hy (I → ℂ)) :
    max 0 (star u ⬝ᵥ v).re ≲[b] ‖u‖ * ‖v‖ := by
  have h : Ev (max 0 (star u ⬝ᵥ v).re ≤ Fintype.card I * (‖u‖ * ‖v‖)) :=
    .of_forall (max_le (by positivity) ((Complex.re_le_norm _).trans (by
      simpa only [norm_star] using dot_le (star u) v)))
  exact (Budget.Bound.of_le (.of_forall (le_max_left ..)) h).trans (by ugrow [])

private lemma mv (a : Hy (Matrix J I ℂ)) (v : Hy (I → ℂ)) :
    ‖a *ᵥ v‖ ≲[b] ‖a‖ * ‖v‖ := by
  have h : Ev (‖a *ᵥ v‖ ≤ Fintype.card I * (‖a‖ * ‖v‖)) := by
    refine .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
    refine (dot_le (a i) v).trans ?_
    gcongr
    exact norm_le_pi_norm (fun j => a j) i
  ugrow [h]

private lemma sq_le_re (v : I → ℂ) : ‖v‖ ^ 2 ≤ (star v ⬝ᵥ v).re := by
  have e (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, e]
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))

private lemma transfer (a c : Hy (Matrix I I ℂ)) (v : Hy (I → ℂ)) (r : Hy ℝ)
    (h : max 0 (form a v) ≲[b] r * ‖v‖ ^ 2) (hc : ‖c-a‖ ≲[b] r) :
    max 0 (form c v) ≲[b] r * ‖v‖ ^ 2 := by
  have h' : max 0 (form (c-a) v) ≲[b] r * ‖v‖ ^ 2 :=
    (redot v ((c-a) *ᵥ v)).trans (by ugrow [mv (b := b) (c-a) v, hc])
  refine (Budget.Bound.of_le (.of_forall (le_max_left ..)) ?_).trans (h'.add h)
  exact .of_forall (max_le (add_nonneg (le_max_left ..) (le_max_left ..)) (by
    rw [form_sub]
    exact (sub_add_cancel _ (form a v)).ge.trans (add_le_add (le_max_right ..) (le_max_right ..))))

attribute [local instance] base composition input

section

variable {a : Hy (MSym n I I)} {A : Hy (FOp n I I)} {x : Hy (FSeq n I)}

private lemma gard [QTAPI] (ha : Quant b m g a A full)
    (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
      max 0 (form (a z) v) ≲[b] brk z.2 ^ r * ‖v‖ ^ 2)
    (hg : m - g ≤ r) (hr : m - 99/100 ≤ r) :
    FormUpper b (vsob (m/2)) (vsob (r/2)) A := by
  obtain ⟨_, ⟨_, hd, hs, hc⟩, hi, ho⟩ := ha.approx _ (.inr hg)
  exact hc.garding_perturb (.proxy hd hs) (by rarith [hs, hr])
    (fun z hz v => transfer _ _ _ _ (upper z hz v) (hi.mono_order hg z hz)) ho

private lemma weak_neg [QTAPI] (ha : Quant b m g a A full)
    (hw : WeakSeq b s x) (hf : Ev (Fits (vsob (m/2)) x))
    (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
      Ev (form (a z) v ≤ 0))
    (hg : m - g < 2*s) (hm : m - 99/100 < 2*s) :
    max 0 (pair x (A x)).re ≺[b] 1 := by
  obtain ⟨r, h, hr⟩ := exists_between (max_lt hg hm)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h.le
  have g := gard ha (fun z hz v =>
    .trans (.of_ev_eq ((upper z hz v).mono fun hv => max_eq_left hv)) .zero) h₁ h₂
  obtain ⟨R, hR, ht⟩ := hw.tiny (show r/2 < s by rarith [hr])
  have h := g.ap hf (R := R) ⟨_, hR, .rfl⟩
  ugrow [h, ht]

private lemma little_le {x y : Hy ℝ} (h : x ≺₀[b] y) (hy : Ev (0 ≤ y)) : Ev (x ≤ y) := by
  rcases h with h | h
  · filter_upwards [h, hy] with _ e g using e.le.trans g
  · by_contra e
    exact h (.of_le hy ((ev_not.mpr e).mono fun h => (not_le.mp h).le))

private lemma squeeze {y q : Hy ℝ} (hq : q ≲[b] 1)
    (h : ∀ ε : Hy ℝ, ε ≐[b] 1 → Ev (0 < ε) →
      max 0 (y - ε * q^2) ≺[b] 1) :
    max 0 y ≺[b] 1 := by
  rintro ⟨C, hc, hp, hy⟩
  let d : Hy ℝ := (1 + 2*C) * (1 + q^2)
  have hd : Ev (1 ≤ d) := hp.mono fun h' =>
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [sq_nonneg q])
  have bd : d ≐[b] 1 :=
    ⟨by unfold d; ugrow [b.bound_one.mpr hc, hq], .of_le (.of_forall zero_le_one) hd⟩
  apply h d⁻¹ (by ugrow [bd]) (hd.mono fun g => inv_pos.mpr (one_pos.trans_le g))
  refine b.of_at (b.mul (b.const 2) hc) ?_
  filter_upwards [hp, hy] with _ hp hy
  rw [abs_one, abs_of_nonneg (le_max_left ..)] at hy ⊢
  have z : max 0 y = y := by
    by_contra hn
    rw [max_eq_left (le_of_not_ge (mt max_eq_right hn)), mul_zero] at hy
    exact (not_le.mpr one_pos) hy
  rw [z] at hy
  have small : 2*C * (d⁻¹ * q^2) ≤ 1 := by
    rw [inv_mul_eq_div, ← mul_div_assoc, div_le_one (by unfold d; positivity)]
    apply mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)
  exact le_trans (by rw [mul_sub]; linarith only [hy, small])
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))

omit [Fintype I] in
private lemma pairwt {u : FSeq n I} (hu : Fits (vsob s) u) :
    pair u (weightOp (vsob (2*s)) u) = (↑(wnorm (vsob s) u ^ 2) : ℂ) := by
  rw [two_mul, vsob_add, pair_weightOp, ← wpair_eq]
  exact hu.wpair_self

private lemma form_shift [DecidableEq I] (a : Hy (Matrix I I ℂ)) (v : Hy (I → ℂ))
    {r ε : Hy ℝ} (hr : Ev (0 < r)) (h : max 0 (form a v) ≺₀[b] r * ‖v‖ ^ 2)
    (he : ε ≐[b] 1) (hp : Ev (0 < ε)) :
    Ev (form (a - (ε : ℂ) • (r • (1 : Matrix I I ℂ))) v ≤ 0) := by
  have h' : Ev (max 0 (form a v) ≤ ε * (r * ‖v‖^2)) := by
    refine little_le (b := b) (by ugrow [h, he]) ?_
    filter_upwards [hp, hr] with i h₁ h₂ using by positivity
  filter_upwards [hp, hr, h'] with i hp hr le
  rw [form_sub, sub_nonpos]
  refine (le_max_right ..).trans (le.trans ?_)
  simp only [form, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  rw [smul_eq_mul, Complex.re_ofReal_mul, Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sq_le_re v) hr.le) hp.le

private lemma weak_upper [QTAPI] (ha : Quant b m g a A full) (hb : b₀ ≤ b)
    (hw : WeakSeq b s x) (hx : OBall b₀ (vsob s) x 1)
    (hf : Ev (Fits (vsob (m/2)) x))
    (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
      max 0 (form (a z) v) ≺₀[b₀] brk z.2 ^ (2*s) * ‖v‖ ^ 2)
    (hg : m - g < 2*s) (hm : m - 99/100 < 2*s) :
    max 0 (pair x (A x)).re ≺[b₀] 1 := by
  classical
  let l := max m (2*s)
  have ml : m ≤ l := le_max_left ..
  have sl : 2*s ≤ l := le_max_right ..
  have hl : l - 99/100 < 2*s :=
    sub_lt_iff_lt_add.mpr (max_lt (by rarith [hm]) (by rarith))
  have hf' : Ev (Fits (vsob (l/2)) x) := by
    rcases le_total m (2*s) with h | h
    · simpa only [l, max_eq_right h, mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
        using hx.fits
    · simpa only [l, max_eq_left h] using hf
  let g' := l - (m-g)
  have pos : 0 ≤ g' := sub_nonneg.mpr (hg.le.trans sl)
  have ha' := ha.weakenTo l g' ml (sub_sub_cancel l (m-g)).ge pos
  refine squeeze hx.norm fun ε he hp => ?_
  have eb : ‖(ε : ℂ)‖ ≲[b] 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    ugrow [he.1.mono hb]
  have h := weak_neg (ha'.sub
    ((((Quant.weight (2*s) pos).asFull full).order sl).smul eb)) hw hf'
    (fun z hz v => form_shift _ v (brk_pow_pos ..) (upper z hz v) he hp)
    (by unfold g'; rarith [hg]) hl
  intro g
  refine h ((g.mono hb).trans (.of_ev_eq ?_))
  filter_upwards [hx.fits] with i hx
  rw [LinearMap.sub_apply, LinearMap.smul_apply, pair_sub_right, pair_smul_right,
    pairwt hx, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]

end

private lemma sandwich [DecidableEq J] (a : Hy (Matrix J I ℂ)) (v : Hy (I → ℂ))
    (w : Hy ℝ) (hw : Ev (0 < w))
    (ha : ‖a‖ ≺[b] w ^ (s-t)) :
    max 0 (form (aᴴ * (((w ^ (2*t)) • (1 : Matrix J J ℂ)) * a)) v)
      ≺₀[b] w ^ (2*s) * ‖v‖ ^ 2 := by
  let u : Hy (J → ℂ) := a *ᵥ v
  have bd := redot (b := b) u (w^(2*t) • u)
  simp only [norm_smul, Real.norm_eq_abs] at bd
  simp only [form, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.dotProduct_mulVec _ _ (_ • _), ← Matrix.star_mulVec]
  have eq : Ev (w^(2*s) = w^(2*t) * (w^(s-t) * w^(s-t))) :=
    hw.mono fun h => by rw [← Real.rpow_add h, ← Real.rpow_add h,
      show 2*t+((s-t)+(s-t))=2*s by rarith]
  unfold u at bd
  ugrow [eq, ha, bd, mv (b := b) a v]

variable [QTAPI]
variable {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {x : Hy (FSeq n I)}

private lemma weak_tiny (ha : Quant b m g a A full) (hb : b₀ ≤ b)
    (hw : WeakSeq b s x) (hx : OBall b₀ (vsob s) x 1)
    (size : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ‖a z‖ ≺[b₀] brk z.2 ^ (s-t))
    (hg : m-g < s-t) : RBall b₀.Little (vsob t) (A x) 1 := by
  classical
  obtain ⟨g', hp, h⟩ := exists_between (lt_min (sub_pos.mpr hg) (show (0:ℝ)<99/100 by rarith))
  obtain ⟨h, h'⟩ := le_min_iff.mp h.le
  have ha := ha.improve (m' := s-t) (fun z hz => (size z hz).bound.mono hb) (by rarith [h]) hp.le
  have W := (Quant.weight (n := n) (I := J) (b := b) (2*t) hp.le).asFull full
  have q := (ha.adj.comp (W.comp ha h') h').order (m' := 2*s)
  have p := weak_upper q hb hw hx
    (by rw [show 2*s/2=s by rarith]; exact hx.fits)
    (fun z hz v => sandwich _ v _ (brk_ev _) (size z hz))
    (by rarith [hp]) (by rarith)
  have hy : OBall b (vsob t) (A x) 1 := (ha.ord.bd_le (by rarith)).ap_one hw.bound
  have hz := (W.ord.bd_le (s := -t) (by rarith)).ap_one hy
  refine RBall.iff.mpr ⟨hy.fits, ?_⟩
  have sq : (wnorm (vsob t) (A x)) ^ 2 ≺[b₀] 1 := by
    intro hs
    refine p (hs.trans (.of_ev_eq ?_))
    filter_upwards [ha.ord.pair_adj (show s-t ≤ s + -t by rarith),
      hx.fits, hy.fits, hz.fits] with i e hx hy hz
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e _ _ hx hz,
      pairwt hy, Complex.ofReal_re, max_eq_right (sq_nonneg _)]
  ugrow [sq]

private lemma weak_bound (ha : Quant b m g a A full) (hb : b₀ ≤ b)
    (hw : WeakSeq b s x) (hx : OBall b₀ (vsob s) x 1)
    (size : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ‖a z‖ ≲[b₀] brk z.2 ^ (s-t))
    (hg : m-g < s-t) : OBall b₀ (vsob t) (A x) 1 := by
  have h := ha.improve (m' := s-t) (fun z hz => (size z hz).mono hb) (by rarith [hg]) le_rfl
  refine RBall.iff.mpr ⟨((h.ord.bd_le (by rarith)).ap_one hw.bound).fits, ?_⟩
  let q : Hy ℝ := wnorm (vsob t) (A x)
  change q ≲[b₀] 1
  by_contra hq
  change 1 ≺[b₀] q at hq
  have hb' : ‖((q⁻¹ : ℝ) : ℂ)‖ ≺[b₀] 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    ugrow [hq]
  have tiny : RBall b₀.Little (vsob t) (A x) (q * 1) := by
    refine ((weak_tiny (ha.smul (hb'.bound.mono hb)) hb hw hx ?_ hg).rsmul .rfl).congr ?_
    · intro z hz
      simp only [Pi.smul_apply, norm_smul]
      ugrow [hb', size z hz, brk_pow_pos z.2 (s-t)]
    · exact hq.nz.mono fun hn => by
        rw [LinearMap.smul_apply, Complex.coe_smul, smul_inv_smul₀ hn]
  have ht : q ≺₀[b₀] q * 1 := tiny.norm
  apply hq
  ugrow [ht, hq]

theorem test : QuantTestAPI where
  weakSeq_of_lower hb ht := ⟨hb, fun hr => ht.little_vsob_lower hb hr⟩
  weakSeq ha _ := weakProd ha
  garding := gard
  weak_upper ha hb _ := weak_upper ha hb
  weak_tiny ha hb _ := weak_tiny ha hb
  weak_bound ha hb _ := weak_bound ha hb

theorem allAPI : QuantAPI where
  toQuantBaseAPI := base
  toQuantCompAPI := composition
  toQuantInputAPI := input
  toRequantAPI := requantAPI
  toQuantMoreAPI := more
  toQuantTestAPI := test

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.QuantCalc.allAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.QuantCalc

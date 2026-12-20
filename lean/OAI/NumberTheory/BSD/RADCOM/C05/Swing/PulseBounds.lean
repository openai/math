module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Params
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Graph

/-!
# Pulse bounds

Recasting the forward/back witness inequalities; uniform bounds.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy OAI.NumberTheory.HeckeWeil.AR Filter

variable {B : Blocks} {v : Dims B} {b : B} {O : Orchard v} {P : O.Path} {H : P.Hull}

lemma Weights.size_nonneg (w : Weights) : 0 ≤ w.size :=
  Finset.sum_nonneg (fun i _ => w.nonneg i)

namespace Path.Hull.Prize

variable (Q : H.Prize)

lemma pay_bot : Q.pay ⊥ = 0 := by simp [pay]

lemma pay_le (hO : O.Basic) (x : H.L) : Q.pay x ≤ Q.size + |Q.b| := by
  apply add_le_add
  · exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (Q.nonneg i) (H.len_le hO _))
  · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (len_nonneg x)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (H.len_le hO x))

@[fun_prop]
lemma continuous_pay : Continuous Q.pay := by unfold pay; fun_prop

lemma score_bot (D : Form v) (t : ℝ) : Q.score D t (⊥, 0) = 0 := by
  simp [score, Q.pay_bot]

lemma score_add (D E : Form v) (t : ℝ) (x : H.L × Form v) :
    Q.score (D + E) t x = Q.score D t x + E.dot x.2 := by
  simp only [score, map_add, LinearMap.add_apply]; ring

lemma score_sub (D E : Form v) (t : ℝ) (x : H.L × Form v) :
    Q.score (D - E) t x = Q.score D t x - E.dot x.2 := by
  simp only [score, map_sub, LinearMap.sub_apply]; ring

lemma score_le (hO : O.Basic) {D : Form v} (hD : 0 ≤ D) {l t : ℝ} (ht : l ≤ t)
    {x : H.L × Form v} (hx : H.Limits x.1 x.2) :
    Q.score D t x ≤ D.dot O.ceiling + (Q.size + |Q.b|) + |l| := by
  rw [score, sub_eq_add_neg, ← neg_mul]
  refine add_le_add (add_le_add (Form.monotone_dot hD (hx.bound hO)) (Q.pay_le hO _)) ?_
  exact (mul_le_mul_of_nonneg_right ((neg_le_neg ht).trans (neg_le_abs _)) (len_nonneg _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (H.len_le hO _))

end Path.Hull.Prize

namespace Pulse

variable {Q : H.Prize} {D : Form v} {k : Params v b} {ε t : ℝ}

namespace Witness

variable {a z r : ℝ} (w : Witness Q D k t a z r ε)
include w

lemma upper (hk : Valid D k) {x : H.L} {d} (hx : H.Limits x d) {δ : ℝ} (hd : 0 ≤ δ)
    (h : Q.score (D + bend k) t w.y + ε ≤ Q.score (D + bend k) t (x, d) + δ) :
    a ≤ (quad k).dot d + δ := by
  have h' := (w.forward (candidate := (x,d)) hx).trans h
  rw [Q.score_add] at h'
  rw [← hk.scale_dot]
  rw [add_assoc, add_le_add_iff_left, div_le_iff₀ hk.pos, add_mul,
    mul_comm _ k.2] at h'
  exact h'.trans (add_le_add le_rfl (mul_le_of_le_one_right hd hk.one))

lemma lower (hk : Valid D k) {x : H.L} {d} (hx : H.Limits x d) {δ : ℝ} (hd : 0 ≤ δ)
    (h : Q.score (D - bend k) t w.u + ε ≤ Q.score (D - bend k) t (x, d) + δ) :
    (quad k).dot d ≤ z + δ := by
  have h' := (w.back (candidate := (x,d)) hx).trans h
  rw [Q.score_sub] at h'
  have h'' : (bend k).dot d - δ ≤ z / k.2 := by linear_combination h'
  rw [le_div_iff₀ hk.pos, sub_mul, mul_comm _ k.2, hk.scale_dot, sub_le_iff_le_add] at h''
  exact h''.trans (add_le_add le_rfl (mul_le_of_le_one_right hd hk.one))

lemma ceiling (hO : O.Basic) (hk : Valid D k) (he : 0 ≤ ε) :
    a ≤ (quad k).dot O.ceiling + ε :=
  (w.upper hk w.ly he le_rfl).trans
    (add_le_add (Form.monotone_dot (quad_nonneg k) (w.ly.bound hO)) le_rfl)

end Witness

lemma tilted_zero (p : Pulse v b) (t : ℝ) : p.tilted D k 0 t = p.q k t := by
  simp [tilted, tilt_zero]

namespace Laws

variable {l h : ℝ} {p : Pulse v b} (hp : p.Laws Q D l h ε)
include hp

lemma accuracy : 0 < ε := hp.pos.trans_le hp.small

lemma release_zero (hk : Valid D k) {t t' : ℝ} (ht : l ≤ t) (htt : t ≤ t') (ht' : t' ≤ h) :
    p.q k t - p.q k t' ≤ (∫ r in t..t', p.a k r) + ε := by
  simpa only [tilted_zero] using
    hp.release (w := 0) hk (by rw [tilt_zero]; exact hk) t t' ht htt ht'

lemma integral (hk : Valid D k) (hlh : l ≤ h) :
    base Q D l k ≤ (∫ r in l..h, p.a k r) + 2 * ε := by
  have h0 := hp.release_zero hk le_rfl hlh le_rfl
  rw [hp.high hk, sub_zero] at h0
  linear_combination hp.low hk + h0

lemma ceiling (hO : O.Basic) (hk : Valid D k) (ht : t ∈ Set.Icc l h) :
    p.a k t ≤ (quad k).dot O.ceiling + ε :=
  let ⟨w⟩ := hp.trident hk t ht
  w.ceiling hO hk hp.accuracy.le

lemma bound (hO : O.Basic) (hD : D.PD) (hk : Valid D k) (ht : t ∈ Set.Icc l h) :
    max |p.a k t| |p.z k t| ≤ D.dot O.ceiling + (Q.size + |Q.b|) + |l| + 2 * ε := by
  obtain ⟨w⟩ := hp.trident hk t ht
  let C := D.dot O.ceiling + (Q.size + |Q.b|) + |l|
  have hC : D.dot O.ceiling ≤ C :=
    le_add_of_nonneg_right (add_nonneg Q.size_nonneg (abs_nonneg _)) |>.trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hc : 0 ≤ C := (Form.dot_nonneg hD.nonneg O.ceiling_nonneg).trans hC
  have upper : p.a k t ≤ C + ε :=
    (hp.ceiling hO hk ht).trans (add_le_add
      ((Form.dot_le_dot hk.quad_le O.ceiling_nonneg).trans hC) le_rfl)
  have lower := w.lower hk (H.limits_bot hO) (add_nonneg hc hp.accuracy.le) (by
    rw [Q.score_bot, zero_add]
    apply add_le_add _ le_rfl
    refine (Q.score_le hO (hk.sub_pd hD).nonneg ht.1 w.lu).trans ?_
    exact add_le_add (add_le_add (Form.dot_le_dot (sub_le_self _ hk.bend_nonneg)
      O.ceiling_nonneg) le_rfl) le_rfl)
  rw [map_zero] at lower
  change _ ≤ C + 2 * ε
  rw [max_le_iff, abs_le, abs_le]
  constructor <;> constructor <;>
    linarith only [hp.close hk t ht, hp.accuracy, upper, lower]

end Laws
end Pulse
end OAI.NumberTheory.BSD.RADCOM.Orchard

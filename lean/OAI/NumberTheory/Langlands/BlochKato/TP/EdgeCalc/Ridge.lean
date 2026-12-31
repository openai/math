module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Pilot
public import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Stable ridge of a plume and its dual
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open scoped NNReal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections FundamentalCurve
open scoped ENNReal

open Real Filter _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}

namespace Plume

variable {R C : ℝ} (p : Plume q R C)

lemma moment (hR : 1 ≤ R) (n) : (p.U n).moment ≤ R*C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.mass n) (zero_le_one.trans hR))
  rw [Profile.moment_eq_mass_weight, Profile.mass, Profile.mass, ← integral_const_mul]
  refine integral_mono ((p.U n).weight 1).integrable ((p.U n).integrable.const_mul _) (fun x ↦ ?_)
  rw [Profile.weight_apply, one_mul]
  rcases ((p.U n).nonneg x).eq_or_lt with he|hp
  · rw [← he]; simp
  exact mul_le_mul_of_nonneg_right (p.right _ (hp.trans_le (p.major ..))) hp.le

private def back (x : TimeGroup T.K) : ℝ := exp (-x.1.toAdd) * p.u x⁻¹
private def fin (x : TimeGroup T.K) : ℝ := min (p.u x) (p.back x)

private lemma back_step (hR : 1 ≤ R) (x y : TimeGroup T.K) :
    p.back x - p.back y ≤ 2*R*C*|x.1.toAdd - y.1.toAdd| := by
  unfold back
  have := p.budget
  have : 0 ≤ R := zero_le_one.trans hR
  rcases (p.nonneg x⁻¹).eq_or_lt with hx | hx
  · apply le_trans _ (show (0 : ℝ) ≤ _ by positivity)
    rw [← hx,mul_zero]
    exact sub_nonpos.mpr (mul_nonneg (exp_pos _).le (p.nonneg _))
  have h : exp (-x.1.toAdd) ≤ R := p.right _ hx
  let d := |x.1.toAdd - y.1.toAdd|
  have e : exp (-x.1.toAdd) - exp (-y.1.toAdd) ≤ R*d := by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (x.1.toAdd-y.1.toAdd))
      (exp_pos (-x.1.toAdd)).le
    rw [← exp_add, ← add_sub_assoc, neg_add_cancel, zero_sub] at ht
    apply le_trans _ (mul_le_mul_of_nonneg h (neg_le_abs _) (exp_pos _).le (abs_nonneg _))
    linarith
  have s : p.u x⁻¹ - p.u y⁻¹ ≤ C*d := by
    apply (le_of_abs_le (p.slope x⁻¹ y⁻¹)).trans
    change C * |-x.1.toAdd - -y.1.toAdd| ≤ _
    rw [neg_sub_neg, abs_sub_comm]
  calc
    _ = exp (-x.1.toAdd) * (p.u x⁻¹-p.u y⁻¹)
        + (exp (-x.1.toAdd)-exp (-y.1.toAdd))*p.u y⁻¹ := by ring
    _ ≤ R*(C*d) + R*d*C := add_le_add
      (mul_le_mul_of_nonneg h s (exp_pos _).le (by unfold d; positivity))
      (mul_le_mul e (p.height _) (p.nonneg _) (by unfold d; positivity))
    _ = _ := by unfold d; ring

private lemma region (x) (h : 0 < p.fin x) : exp |x.1.toAdd| ≤ R := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rcases abs_choice x.1.toAdd with hx|hx
  · rw [hx]; exact p.right _ h₁
  · rw [hx]; exact p.right x⁻¹ (pos_of_mul_pos_right h₂ (exp_pos _).le)

private lemma stable :
    ∀ᶠ n in atTop, ∀ x, (p.U n ⊓ (p.U n).dual) x = p.fin x := by
  filter_upwards [p.agree R] with n h x
  have d : (p.U n).dual x = exp (-x.1.toAdd)*(p.U n) x⁻¹ := by
    simp [Profile.dual]
  change min _ _ = _
  rw [d]
  apply le_antisymm (min_le_min (p.major ..)
    (mul_le_mul_of_nonneg_left (p.major ..) (exp_pos _).le))
  by_cases hx : 0 < p.fin x
  · have hb : |x.1.toAdd| ≤ R := by linarith [p.region _ hx, add_one_le_exp |x.1.toAdd|]
    rw [h x hb,h x⁻¹ (by simpa)]
  exact (not_lt.mp hx).trans (le_min ((p.U n).nonneg _)
    (mul_nonneg (exp_pos _).le ((p.U n).nonneg _)))

private lemma slope_fin (hR : 1 ≤ R) (x y : TimeGroup T.K) :
    |p.fin x - p.fin y| ≤ 2*R*C*|x.1.toAdd - y.1.toAdd| := by
  have h : C ≤ 2*R*C := le_mul_of_one_le_left p.budget (by linarith)
  apply (abs_min_sub_min_le_max ..).trans
  refine max_le ((p.slope _ _).trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))) ?_
  exact abs_sub_le_iff.mpr ⟨p.back_step hR x y,
    (p.back_step hR y x).trans_eq (by rw [abs_sub_comm])⟩

end Plume

/-- Fleeting pair meeting eventually at a specified profile N. -/
structure LiftPair (q : LieQuotient T.K) (N : Profile T.K) (b : ℝ) where
  U : ℕ → Profile T.K
  cheap : Fleeting T U
  gentle (n) : GentleAt q (U n)
  mass (n) : (U n).mass ≤ b
  moment (n) : (U n).moment ≤ b
  overlap : ∀ᶠ n in atTop, U n ⊓ (U n).dual = N

private lemma Plume.proto {R C : ℝ} (p : Plume q R C) (hR : 1 ≤ R) :
    ∃ N : Profile T.K, (∀ x, N.toFun x = p.fin x) ∧ Bound q R (2*R*C) 1 N ∧
      Nonempty (LiftPair q N (R*C)) := by
  obtain ⟨n,hn⟩ := p.stable.exists
  have hc := p.budget
  have : 0 ≤ R := zero_le_one.trans hR
  refine ⟨_,hn,
    ⟨⟨by positivity,le_rfl, ?_, ?_⟩, hR, fun x hx ↦ p.region x (hn x ▸ hx)⟩,
    ⟨⟨p.U,p.cheap,p.gentle,
      fun i ↦ (p.mass i).trans (le_mul_of_one_le_left hc hR), p.moment hR, ?_⟩⟩⟩
  · intro x
    rw [hn]
    exact ((min_le_left ..).trans (p.height x)).trans (le_mul_of_one_le_left hc (by linarith))
  · intro x y X _
    rw [hn,hn]
    apply (p.slope_fin hR (x*y) x).trans
    apply mul_le_mul _ (by simp) (abs_nonneg _) (by positivity)
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by norm_num))
  · filter_upwards [p.stable] with i hi
    ext x; rw [hi,hn]

lemma LiftPair.shrink {b c} {N} (p : LiftPair q N b) (s : ℝ≥0) (h : s*b ≤ c) :
    Nonempty (LiftPair q (s • N) c) := by
  refine ⟨⟨_,p.cheap.smul s,fun n ↦ (p.gentle n).smul s,fun n ↦ ?_,fun n ↦ ?_,?_⟩⟩
  · rw [Profile.mass_smul]
    exact (mul_le_mul_of_nonneg_left (p.mass n) s.coe_nonneg).trans h
  · rw [Profile.moment_smul]
    exact (mul_le_mul_of_nonneg_left (p.moment n) s.coe_nonneg).trans h
  · filter_upwards [p.overlap] with n hn
    rw [Profile.dual_smul]
    conv_rhs => rw [← hn]
    ext x
    exact (mul_min_of_nonneg _ _ s.coe_nonneg).symm

structure Ridge {T : Tower B} (q : LieQuotient T.K) where
  K : ℝ
  big : 2 ≤ K
  cover (A H : ℝ) : 1 ≤ A → 0 ≤ H →
    ∃ N, Bound q (exp 2 * A) (K*A^4*H) 1 N ∧ Nonempty (LiftPair q N (K*A^4*H)) ∧
      ∀ x : TimeGroup T.K, exp |x.1.toAdd| ≤ A → 2*A*H ≤ N x

variable [B.Valid] [T.Valid] [HaveWave]

lemma ridge (q : LieQuotient T.K) : Nonempty (Ridge q) := by
  obtain ⟨k,m,hk,hm,h⟩ := plume q
  let C := (2/m)*(2*exp 2*k)
  refine ⟨⟨max 2 C,le_max_left .., fun A H ha hh ↦ ?_⟩⟩
  obtain ⟨p,hp⟩ := h A ha
  have : 0 < A := zero_lt_one.trans_le ha
  obtain ⟨M,he,hb,⟨l⟩⟩ := p.proto (one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) ha)
  let s := NNReal.mk ((2/m)*A^2*H) (by positivity)
  have le : (s:ℝ) * (2*(exp 2 * A)*(k*A)) ≤ max 2 C * A^4*H := by
    calc
      _ = C*A^4*H := by dsimp [s,C]; ring
      _ ≤ _ := by gcongr; exact le_max_right ..
  refine ⟨s • M,(hb.smul s).mono le_rfl le le_rfl,l.shrink s (le_trans ?_ le),fun x hx ↦ ?_⟩
  · rw [mul_assoc (2:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ s.coe_nonneg
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [Profile.smul_apply, he]
    have mx : A⁻¹ * m ≤ p.fin x := by
      refine le_min ((mul_le_of_le_one_left hm.le (inv_le_one_of_one_le₀ ha)).trans (hp _ hx))
        (mul_le_mul ?_ (hp _ (by simpa using hx)) hm.le (exp_pos _).le)
      rw [exp_neg]
      exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr (le_abs_self _)).trans hx)
    apply le_trans _ (mul_le_mul_of_nonneg_left mx s.coe_nonneg)
    apply le_of_eq
    dsimp [s]; field_simp

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

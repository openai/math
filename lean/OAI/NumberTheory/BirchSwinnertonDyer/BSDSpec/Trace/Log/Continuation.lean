module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Mellin.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Factor
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Continuation via smooth cancellation
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log

open Sums Real Filter Set
open scoped ContDiff Topology

namespace Mellin

def Scaling (d : ℕ → ℂ) (a b : ℝ) : Prop :=
  ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → ∀ t : ℝ, 1 ≤ t →
    ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → Function.support f ⊆ window →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ k, ∀ y, ‖iteratedDeriv j f y‖ ≤ t^j * R) →
        ‖test d x f‖ ≤ C * x ^ a * t ^ b * R

variable {d : ℕ → ℂ} {α a b ε : ℝ}

lemma scaling_mild (h : Mild d α) (hε : 0 < ε) :
    ∃ k : ℕ, Scaling d (α-1/2+ε) k := by
  obtain ⟨k,C,hC,h⟩ := h _ compact ε hε
  refine ⟨k,k,C,hC, fun x hx t ht f hf hs R hR hb ↦ ?_⟩
  rw [rpow_natCast, mul_assoc]
  apply h x hx f hf hs _ (by positivity)
  exact fun j hj y ↦ (hb j hj y).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hj) hR)

lemma scaling_coarse (h : Growth d α) (hε : 0 < ε) :
    Scaling d (α+ε) 0 := by
  obtain ⟨A,_,hA⟩ := h.witness
  obtain ⟨D,hD,h⟩ := test_local α A compact hε
  refine ⟨0,D,hD, fun x hx t _ f _ hs R hR hb ↦ ?_⟩
  rw [rpow_zero, mul_one]
  exact h x hx d hA f hs R hR fun y _ ↦ by simpa using hb 0 le_rfl y

lemma Scaling.block_bound (h : Scaling d a b) (A B : ℝ) :
    ∃ C > (0 : ℝ), ∀ m (s : ℂ), s.re ∈ Icc A B →
      ‖block d m s‖ ≤ C * (X m ^ (a+1-s.re) * height s ^ b) := by
  obtain ⟨k,C,hC,h⟩ := h
  obtain ⟨D,hD,hb⟩ := ψ_bound A B k
  refine ⟨C*D, by positivity, fun m s hs ↦ ?_⟩
  rw [block_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (X_pos m),
    Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (u_pos m).le]
  have ht := h _ (X_ge m) _ (one_le_height s) _ (ψ_smooth m s) (ψ_support m s)
    _ hD.le (hb m s hs)
  have hx := X_pos m
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (u_le m) (by positivity)) ht
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [add_sub_assoc, rpow_add hx]
  ring

lemma summable_X (hε : 0 < ε) : Summable fun m ↦ X m ^ (-ε) := by
  refine ((summable_geometric_of_lt_one (exp_pos (-ε)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hε))).mul_right (exp (-ε))).congr fun m ↦ ?_
  rw [← exp_nat_mul, X, ← exp_add, ← exp_mul]
  ring_nf

def Normal (d : ℕ → ℂ) (A B : ℝ) (g : ℂ → ℝ) : Prop :=
  ∃ w : ℕ → ℝ, Summable w ∧ (∀ m, 0 ≤ w m) ∧
    ∀ m (s : ℂ), s.re ∈ Icc A B → ‖block d m s‖ ≤ w m * g s

lemma Normal.first_bound {A B : ℝ} {g : ℂ → ℝ} (h : Normal d A B g) (hg : ∀ z, 0 ≤ g z) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ∈ Icc A B → ‖first d s‖ ≤ C * g s := by
  obtain ⟨w,hw,_,hb⟩ := h
  exact ⟨max (∑' m, w m) 1, by positivity, fun s hs ↦
    (tsum_of_norm_bounded (hw.hasSum.mul_right (g s)) (fun m ↦ hb m s hs)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (hg s))⟩

variable {A : ℝ}

lemma normal_mild (h : Mild d α) (hA : α + 1/2 < A) (B : ℝ) :
    ∃ k : ℕ, Normal d A B (fun s ↦ height s ^ k) := by
  let ε := (A - (α+1/2)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hA)
  obtain ⟨k,hk⟩ := scaling_mild h hε
  obtain ⟨C,hC,h⟩ := hk.block_bound A B
  refine ⟨k, _, (summable_X hε).mul_left C, fun m ↦ ?_, fun m s hs ↦ (h m s hs).trans ?_⟩
  · have := X_pos m; positivity
  · rw [mul_assoc, rpow_natCast]
    have := height_pos s
    have := one_le_X m
    gcongr
    unfold ε; linarith [hs.1]

lemma analytic (h : Mild d α) : AnalyticOnNhd ℂ (first d) {s | α + 1/2 < s.re} := by
  intro s hs
  change α + 1/2 < s.re at hs
  obtain ⟨A,hA,hAs⟩ := exists_between hs
  obtain ⟨B,hB⟩ := exists_gt s.re
  obtain ⟨R,hR⟩ := exists_gt (height s)
  obtain ⟨k,w,hw,hp,h⟩ := normal_mild h hA B
  have ho : IsOpen (Complex.re ⁻¹' Ioo A B ∩ {z | height z < R}) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_const.add Complex.continuous_im.abs) continuous_const)
  refine (Complex.differentiableOn_tsum_of_summable_norm (hw.mul_right (R ^ k))
    (fun m ↦ (diff_block d m).differentiableOn) ho ?_).analyticAt
    (ho.mem_nhds ⟨⟨hAs,hB⟩,hR⟩)
  exact fun m z hz ↦ (h m z (Ioo_subset_Icc_self hz.1)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (height_pos z).le (le_of_lt hz.2) k) (hp m))

/-! ## Sharper vertical bound

Split at X = height^(Z+1). We have bounds with epsilon loss
to base X (test bound via Varies, and coarse local mass bound).
Require X power decay with epsilon loss to base height.
-/

private lemma split {J t η x v : ℝ} (hJ : 0 < J) (hη : 0 < η) (hx : 1 ≤ x) (hv : 1 ≤ v)
    (ht : t + 2*η ≤ 1/2) (hε : J*(2*η) ≤ ε) :
    min (x^(t+η)) (x^(t-1/2+η) * v^(J/2)) ≤ x^(-η) * v^(J * max t 0 + ε) := by
  have hx0 : 0 < x := by positivity
  have hv0 : 0 < v := by positivity
  rcases le_total x (v^J) with h|h
  · apply (min_le_left ..).trans
    calc
      _ ≤ x ^ (-η) * x ^ (max t 0 + 2*η) := by
          rw [← rpow_add hx0]; gcongr 1; linarith [le_max_left t 0]
      _ ≤ x ^ (-η) * (v ^ J) ^ (max t 0 + 2*η) := by gcongr
      _ ≤ _ := by rw [← rpow_mul hv0.le]; gcongr; rw [mul_add]; gcongr
  · apply (min_le_right ..).trans
    rw [show t-1/2+η = -η+(t-1/2+2*η) by ring, rpow_add hx0, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (v^J)^(t-1/2+2*η) * v^(J/2) :=
        mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_nonpos (by positivity) h (by linarith)) (by positivity)
      _ = v^(J*t+J*(2*η)) := by rw [← rpow_mul hv0.le, ← rpow_add hv0]; congr 1; ring
      _ ≤ _ := by gcongr; exact le_max_left ..

lemma normal_sharp {Z : ℝ} (hg : Growth d α) (hZ : 0 ≤ Z)
    (h : ∀ η : ℝ, 0 < η → Scaling d (α-1/2+η) (Sums.B Z))
    (hA : α + 1/2 < A) (B : ℝ) (hε : 0 < ε) :
    Normal d A B (fun s ↦ height s ^ ((Z+1) * max (α+1-s.re) 0 + ε)) := by
  have hJ : 0 < Z+1 := by positivity
  let η := min (A - (α+1/2)) (ε/(Z+1)) / 2
  have hη : 0 < η := half_pos (lt_min (sub_pos.mpr hA) (by positivity))
  have hη₁ : 2*η ≤ A - (α+1/2) := by dsimp [η]; rw [mul_div_cancel₀ _ (by norm_num)]; exact min_le_left ..
  have hη₂ : (Z+1)*(2*η) ≤ ε := by
    rw [← le_div_iff₀' hJ]
    dsimp [η]; rw [mul_div_cancel₀ _ (by norm_num)]; exact min_le_right ..
  obtain ⟨C,hC,hc⟩ := (scaling_coarse hg hη).block_bound A B
  obtain ⟨D,hD,hd⟩ := (h _ hη).block_bound A B
  refine ⟨_, (summable_X hη).mul_left (max C D), fun m ↦ ?_, fun m s hs ↦ ?_⟩
  · have := X_pos m; positivity
  · rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (split hJ hη (one_le_X m) (one_le_height s) (by linarith [hs.1]) hη₂) (by positivity))
    rw [mul_min_of_nonneg _ _ (by positivity)]
    have hx := X_pos m
    have hv := height_pos s
    refine le_min ((hc m s hs).trans ?_) ((hd m s hs).trans ?_)
    · rw [rpow_zero, mul_one, show α+η+1-s.re = α+1-s.re+η by ring]
      gcongr
      exact le_max_left ..
    · rw [show α-1/2+η+1-s.re = α+1-s.re-1/2+η by ring, Sums.B]
      gcongr
      exact le_max_right ..

end Mellin

/-! ## Ratio logarithm -/

open BSD.Common Mellin

variable {ι : Type} [Euler.Base ι]

def ratio (Λ Λ' : ι → Multiset ℂ) (s : ℂ) : ℂ :=
  first (coeffs Euler.q Λ Λ') s + (tail Λ s - tail Λ' s)

variable {Λ Λ' : ι → Multiset ℂ} {α : ℝ} (g : GoodQ (Euler.q (ι := ι)))
  (h : Valid Euler.q Λ α) (h' : Valid Euler.q Λ' α)
include g h h'

lemma first_agree {s : ℂ} (hs : α + 1 < s.re) :
    HasSum (fun n ↦ coeffs Euler.q Λ Λ' n * (n:ℂ)^(-s)) (first (coeffs Euler.q Λ Λ') s) := by
  rw [agree (fun _ ↦ coeffs_small g Λ Λ') (h.hasSum_coeffs h' g hs)]
  exact h.hasSum_coeffs h' g hs

lemma ratio_agree (s : ℂ) (hs : α + 1 < s.re) :
    ratio Λ Λ' s = (euler Λ).logL s - (euler Λ').logL s := by
  rw [ratio, agree (fun _ ↦ coeffs_small g Λ Λ') (h.hasSum_coeffs h' g hs)]
  ring

lemma ratio_far :
    ∃ C > (0 : ℝ), ∀ s : ℂ, α + 2 ≤ s.re → ‖ratio Λ Λ' s‖ ≤ C := by
  obtain ⟨d,hd⟩ := h.good.degree_bdd
  obtain ⟨e,he⟩ := h'.good.degree_bdd
  refine ⟨max (d * Euler.bound ι 2 0 + e * Euler.bound ι 2 0) 1, by positivity, fun s hs ↦ ?_⟩
  rw [ratio_agree g h h' _ (by linarith)]
  exact ((norm_sub_le ..).trans (add_le_add (h.good.norm_logL_le hd (by norm_num) hs)
    (h'.good.norm_logL_le he (by norm_num) hs))).trans (le_max_left ..)

lemma ratio_bound {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℝ} (hG : ∀ s, 1 ≤ G s)
    (hn : Normal (coeffs Euler.q Λ Λ') (α + 1/2 + δ) (α + 2) G) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, α + 1/2 + δ ≤ s.re → ‖ratio Λ Λ' s‖ ≤ C * G s := by
  have hp (s) := zero_le_one.trans (hG s)
  obtain ⟨A,hA,ha⟩ := hn.first_bound hp
  obtain ⟨B,hB,hb⟩ := h.tail_bound hδ
  obtain ⟨B',hB',hb'⟩ := h'.tail_bound hδ
  obtain ⟨C,hC,hc⟩ := ratio_far g h h'
  refine ⟨max (A+(B+B')) C, by positivity, fun s hs ↦ ?_⟩
  rcases le_total s.re (α+2) with hs' | hs'
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (hp s))
    rw [ratio, add_mul]
    refine (norm_add_le ..).trans (add_le_add (ha s ⟨hs,hs'⟩) ?_)
    exact ((norm_sub_le ..).trans (add_le_add (hb s hs) (hb' s hs))).trans
      (le_mul_of_one_le_right (by positivity) (hG s))
  · exact ((hc s hs').trans (le_mul_of_one_le_right hC.le (hG s))).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (hp s))

lemma ratio_isLog (hd : Mild (coeffs Euler.q Λ Λ') α) :
    IsLog (factors Euler.q Λ / factors Euler.q Λ') α (ratio Λ Λ') := by
  refine ratio_mk h h' (ratio_agree g h h')
    ((analytic hd).add (h.tail_analytic.sub h'.tail_analytic)) ?_
  intro δ hδ
  obtain ⟨k,hk⟩ := normal_mild hd (lt_add_of_pos_right _ hδ) (α + 2)
  exact ⟨k, ratio_bound g h h' hδ (fun s ↦ one_le_pow₀ (one_le_height s)) hk⟩

lemma ratio_bound_sharp {Z δ ε : ℝ} (hZ : 0 ≤ Z) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : ∀ η : ℝ, 0 < η → Scaling (coeffs Euler.q Λ Λ') (α-1/2+η) (B Z)) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, α + 1/2 + δ ≤ s.re →
      ‖ratio Λ Λ' s‖ ≤ C * height s ^ ((Z+1) * max (α+1-s.re) 0 + ε) :=
  ratio_bound g h h' hδ (fun s ↦ one_le_rpow (one_le_height s) (by positivity))
    (normal_sharp (h.growth h' g) hZ hs (lt_add_of_pos_right _ hδ) _ hε)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log

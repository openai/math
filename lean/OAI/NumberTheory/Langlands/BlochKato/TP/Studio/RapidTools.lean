module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rapid
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Product and support jet estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w v u : ℝ → ℝ} {j : ℕ} {B C : ℝ}

theorem JetBound.product {f : ℝ → ℝ} {g : ℝ → E}
    (hf : JetBound w j f B) (hg : JetBound v j g C) (hu : ∀ x, u x = w x + v x) :
    JetBound u j (fun x => f x • g x) (2^j * (B*C)) := by
  refine ⟨hf.smooth.smul hg.smooth, fun {k} hk x => ?_⟩
  have h : iteratedDeriv k (fun x => f x • g x) x =
      ∑ i ∈ Finset.range (k+1), k.choose i • iteratedDeriv i f x • iteratedDeriv (k-i) g x := by
    simpa only [iteratedDerivWithin_univ] using!
      iteratedDerivWithin_smul (x := x) (n := k) (Set.mem_univ _) uniqueDiffOn_univ
        hf.finiteAt.contDiffWithinAt hg.finiteAt.contDiffWithinAt
  rw [h]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le)
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (B*C) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Finset.mem_range.mp hi |> Nat.lt_succ_iff.mp
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
        hu, Real.exp_add, mul_left_comm, mul_mul_mul_comm (exp _) (exp _)]

      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul (hf.est (hi'.trans hk) x) (hg.est ((Nat.sub_le ..).trans hk) x)
        (by positivity) hf.nonneg
    _ = (2:ℝ)^k * (B*C) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
      (mul_nonneg hf.nonneg hg.nonneg)

theorem JetBound.cut {f : ℝ → ℝ} {g : ℝ → E}
    (hf : JetBound 0 j f B) (hg : JetBound v j g C) :
    JetBound v j (fun x => f x • g x) (2^j * (B*C)) :=
  hf.product hg (by simp)

theorem Rapid.cut {f : ℝ → ℝ} {g : ℝ → E}
    (hf : Rapid 0 f) (hg : Rapid v g) :
    Rapid v (fun x => f x • g x) :=
  fun j => ⟨_, (hf.bound j).cut (hg.bound j)⟩

variable {f : ℝ → E}

theorem mem_tsupport_of_deriv {k : ℕ} {x : ℝ} (h : iteratedDeriv k f x ≠ 0) :
    x ∈ tsupport f := by
  by_contra hx
  apply h
  rw [(notMem_tsupport_iff_eventuallyEq.mp hx).iteratedDeriv_eq k]
  simp

theorem JetBound.on_support (h : JetBound w j f B) (b : ℝ)
    (hv : Continuous v) (hw : Continuous w)
    (hs : ∀ x, f x ≠ 0 → v x ≤ b + w x) : JetBound v j f (exp b * B) :=
  h.reweight b fun _ _ hk =>
    (isClosed_le hv (continuous_const.add hw)).closure_subset
      (closure_mono (show Function.support f ⊆ {x | v x ≤ b + w x} from fun x => hs x)
        (mem_tsupport_of_deriv hk))

theorem Rapid.of_each (hf : ContDiff ℝ ∞ f)
    (h : ∀ k : ℕ, ∃ C, ∀ x, exp (w x) * ‖iteratedDeriv k f x‖ ≤ C) : Rapid w f := by
  choose C hC using h
  intro j
  obtain ⟨M, hM⟩ := ((Finset.range (j+1)).image C).exists_le
  exact ⟨M, hf, fun hk x => (hC _ x).trans (hM _ (Finset.mem_image_of_mem _
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))))⟩

theorem Rapid.off_compact (hf : ContDiff ℝ ∞ f) (hw : Continuous w)
    {s : Set ℝ} (hs : IsCompact s)
    (h : ∀ k : ℕ, ∃ C, ∀ x ∉ s, exp (w x) * ‖iteratedDeriv k f x‖ ≤ C) : Rapid w f := by
  apply Rapid.of_each hf
  intro k
  have hc := hw.rexp.mul (hf.continuous_iteratedDeriv k (nat_le_inf k)).norm
  obtain ⟨D, hD⟩ := hs.bddAbove_image hc.continuousOn
  obtain ⟨C, hC⟩ := h k
  refine ⟨max C D, fun x => ?_⟩
  by_cases hx : x ∈ s
  · exact le_max_of_le_right (hD ⟨x, hx, rfl⟩)
  · exact le_max_of_le_left (hC x hx)

theorem Rapid.compact (hf : ContDiff ℝ ∞ f) (hw : Continuous w)
    (hs : HasCompactSupport f) : Rapid w f := by
  apply Rapid.off_compact hf hw hs
  intro k
  refine ⟨0, fun x hx => ?_⟩
  rw [(notMem_tsupport_iff_eventuallyEq.mp hx).iteratedDeriv_eq k]
  simp

theorem JetBound.dilate (hf : JetBound 0 j f B) {r m : ℝ} (hm : 1 ≤ m) (hr : |r| ≤ m) :
    JetBound 0 j (fun x => f (r*x)) (m^j * B) := by
  refine ⟨hf.smooth.comp (contDiff_const.mul contDiff_id), fun {k} hk x => ?_⟩
  rw [iteratedDeriv_comp_const_smul (hf.smooth.of_le (nat_le_inf k))]
  beta_reduce
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hr k).trans (pow_le_pow_right₀ hm hk))
    (hf.est hk (r*x)) (by positivity) (pow_nonneg (zero_le_one.trans hm) j)

theorem JetBound.one : JetBound 0 j (fun _ => (1 : ℝ)) 1 :=
  ⟨contDiff_const, fun {k} _ x => by cases k <;> simp [iteratedDeriv_const]⟩

@[fun_prop] theorem cone_cont (a : ℝ) : Continuous (cone a) :=
  continuous_const.mul continuous_id.abs

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

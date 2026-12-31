module

public import OAI.NumberTheory.Langlands.Euler.Determining
public import OAI.NumberTheory.Langlands.Euler.Taylor
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Reading a normal derivative by a growth bound in one variable

Analytic step for P4 contraction along a center. If the change in a
polynomial on increasing one fee (“order”) from zero grows like the
m-th power of that fee on all sufficiently high widths (with bound
independent of the other coordinates, and valid also near zero), the
change is a monomial and determines the readout for a normal symbol of degree m.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open Filter Topology

open Polynomial in
lemma constant_of_bound {p : Polynomial ℂ} {C : ℝ}
    (h : ∀ᶠ t : ℚ in atTop, ‖p.eval (t : ℂ)‖ ≤ C) :
    p = Polynomial.C (p.eval 0) := by
  have ht : Tendsto (fun t : ℚ => ‖(t : ℂ)‖) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨q, hq⟩ := exists_rat_gt b
    filter_upwards [eventually_ge_atTop q] with t h
    simpa using le_trans (le_trans hq.le (Rat.cast_le.mpr h)) (le_abs_self _)
  have hd : p.degree ≤ 0 := by
    by_contra! hd
    obtain ⟨t, hle, hgt⟩ := (h.and ((p.tendsto_norm_atTop hd ht)
      (eventually_gt_atTop C))).exists
    exact hle.not_gt hgt
  simpa [coeff_zero_eq_eval_zero] using eq_C_of_degree_le_zero hd

open Polynomial in
lemma monomial_of_bound {m : ℕ} {p : Polynomial ℂ} {C : ℝ}
    (h : ∀ t : ℚ, 0 < t → ‖p.eval (t : ℂ)‖ ≤ C * (t : ℝ) ^ m) :
    ∃ c : ℂ, p = Polynomial.C c * X ^ m := by
  induction m generalizing p with
  | zero =>
    refine ⟨p.eval 0, ?_⟩
    rw [pow_zero, mul_one]
    exact constant_of_bound (C := C) <|
      (eventually_gt_atTop (0 : ℚ)).mono fun t ht => by simpa using h t ht
  | succ m ih =>
    have h0 : ‖p.eval 0‖ ≤ C * 0 ^ (m + 1) := by
      have ht : Tendsto (fun t : ℚ => (t : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℚ => (t : ℝ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
      apply le_of_tendsto_of_tendsto (f := fun t : ℚ => ‖p.eval (t : ℂ)‖)
        (g := fun t => C * (t : ℝ) ^ (m + 1)) (b := 𝓝[>] 0)
      · simpa [Function.comp_def] using
          ((p.continuous.tendsto _).comp (ht.ofReal)).norm
      · exact tendsto_const_nhds.mul (ht.pow _)
      · exact eventually_nhdsWithin_of_forall h
    obtain ⟨q, rfl⟩ : X ∣ p := by simpa [X_dvd_iff, coeff_zero_eq_eval_zero] using h0
    have hq : ∀ t : ℚ, 0 < t → ‖q.eval (t : ℂ)‖ ≤ C * (t : ℝ) ^ m := by
      intro t ht
      have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
      rw [← mul_le_mul_iff_right₀ ht']
      simpa [abs_of_pos ht', pow_succ, mul_comm, mul_left_comm, mul_assoc] using h t ht
    obtain ⟨c, rfl⟩ := ih hq
    exact ⟨c, by rw [pow_succ]; ac_rfl⟩

open MvPolynomial

variable {σ : Type*}

private def cq (x : σ → ℚ) (i : σ) : ℂ := x i

private lemma cq_add_smul (x y : σ → ℚ) (t : ℚ) :
    cq (x + t • y) = cq x + (t : ℂ) • cq y := by
  funext
  simp [cq]

lemma fee_monomial {p : MvPolynomial σ ℂ} {i : σ} {k : ℝ} {m : ℕ}
    (h : ∀ x : σ → ℚ, 0 < x i → ∃ u : σ → ℚ, ∀ᶠ t : ℚ in atTop,
      ‖eval (fun j => ((x + t • u) j : ℂ)) p‖ ≤ k * (x i : ℝ) ^ m) :
    ∃ c : ℂ, p = c • X i ^ m := by
  classical
  have H (x : σ → ℚ) (hx : 0 < x i) :
      ‖eval (cq x) p‖ ≤ k * (x i : ℝ) ^ m := by
    obtain ⟨u, hu⟩ := h x hx
    let q := line (cq x) (cq u) p
    have hq : ∀ᶠ t : ℚ in atTop, ‖q.eval (t : ℂ)‖ ≤ k * (x i : ℝ) ^ m :=
      hu.mono fun t ht => by rw [eval_line, ← cq_add_smul]; exact ht
    obtain ⟨t, ht⟩ := hq.exists
    rw [constant_of_bound hq] at ht
    simpa [q, eval_line] using ht
  let e : σ → ℚ := fun _ => 1
  let q := line (cq 0) (cq e) p
  have hq (t : ℚ) (ht : 0 < t) : ‖q.eval (t : ℂ)‖ ≤ k * (t : ℝ) ^ m := by
    rw [eval_line, ← cq_add_smul]
    simpa [e] using H (0 + t • e) (by simpa [e])
  obtain ⟨c, hc⟩ := monomial_of_bound hq
  refine ⟨c, ?_⟩
  have hu : Determining (cq '' {x : σ → ℚ | 0 < x i}) :=
    determining_image_nhds Rat.cast_injective
      ((continuous_apply i).continuousAt (x := e) <| Ioi_mem_nhds zero_lt_one)
  apply hu.ext
  rintro _ ⟨x, hx, rfl⟩
  let y := 0 + x i • e
  have hv (t : ℚ) : (y + t • (x - y)) i = x i := by simp [y, e]
  let f := line (cq y) (cq (x - y)) p
  have hf : ∀ᶠ t : ℚ in atTop, ‖f.eval (t : ℂ)‖ ≤ k * (x i : ℝ) ^ m := by
    refine .of_forall fun t => ?_
    rw [eval_line, ← cq_add_smul]
    simpa [hv] using H _ (show 0 < (y + t • (x - y)) i from by rw [hv]; exact hx)
  calc
    _ = f.eval ((1 : ℚ) : ℂ) := by rw [eval_line, ← cq_add_smul]; simp
    _ = eval (cq y) p := by rw [constant_of_bound hf]; simp [f, eval_line]
    _ = q.eval (x i : ℂ) := by rw [eval_line, ← cq_add_smul]
    _ = _ := by rw [hc]; simp [cq]

variable [Finite σ]

def feePart (i : σ) (v : σ → ℂ) : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) :=
  (LinearMap.proj i).smulRight v

def feeDelta (i : σ) (v : σ → ℂ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  p - pull 0 (LinearMap.id - feePart i v) p

lemma eval_feeDelta (i : σ) (v : σ → ℂ) (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    eval x (feeDelta i v p) = eval x p - eval (x - x i • v) p := by
  simp [feeDelta, eval_pull, feePart]

/-- Behavior of a normal symbol under projection and restriction to the
pure fee axis. Normalized so that its pure fee term has coefficient `a`. -/
structure NormalSymbol (i : σ) (v : σ → ℂ) (m : ℕ) (a : ℂ)
    (A : MvPolynomial σ ℂ) : Prop where
  axis : v i = 1
  dropped : pushDir (LinearMap.id - feePart i v) A = 0
  pure : pushDir (feePart i v) A = a • dir v ^ m

lemma NormalSymbol.read {p A : MvPolynomial σ ℂ} {i : σ} {v : σ → ℂ}
    {a c : ℂ} {m : ℕ} (h : NormalSymbol i v m a A)
    (hp : feeDelta i v p = c • X i ^ m) :
    eval 0 (diff A p) = a * (m.factorial * c) := by
  have hd : diff A (feeDelta i v p) = diff A p := by
    simp [feeDelta, diff_pull, h.dropped]
  have he : pull 0 (feePart i v) (feeDelta i v p) = feeDelta i v p := by
    rw [hp]
    apply determining_univ.ext
    intros
    rw [eval_pull, eval_smul, eval_smul]
    simp [feePart, h.axis]
  rw [← hd, ← he, diff_pull, h.pure, map_smul, LinearMap.smul_apply, eval_pull, eval_smul,
    map_zero, add_zero, eval_diff_dir_pow, hp, map_smul]
  simp [line_X, h.axis]

end OAI.NumberTheory.Langlands.Euler

module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.SignFrame

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Gauss.SignMetric

variable {κ : Bool → ℝ} {A : Arena κ} {m : ℕ}

section

variable {X : Type*} [MetricSpace X] [Zero X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Finite X] [Nonempty X]

theorem umono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg (uniform X) f ≤ avg (uniform X) g :=
  avg_mono (.finite _) (.finite _) h

theorem unn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg (uniform X) f :=
  avg_nonneg (.finite _) h

end

namespace Hat

local notation "δ" => signCoeff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mean conditional on signs, in the Gaussian coupling. -/
def given (f : Param m → E) (q : Sign m) : E :=
  avg (gauss _) (fun z => f (signInput q z))

def energy (f : Param m → E) :=
  avg (signLaw m) (fun q => ‖given f q‖ ^ 2)

variable [FiniteDimensional ℝ E]

/-- Energy of conditional means ≤ full energy. -/
theorem energy_le {f : Param m → E} (hf : Pleasant f) :
    energy f ≤ avg (gauss _) (fun z => ‖f z‖ ^ 2) := by
  rw [← avg_signInput (fun z => ‖f z‖ ^ 2), energy]
  exact umono fun q => norm_avg_sq_le (f := fun z => f (signInput q z)) (by fun_prop)

private theorem variance (f : Sign m → E) :
    avg (signLaw m) (fun q => ‖f q - avg (signLaw m) f‖ ^ 2) =
      avg (signLaw m) (fun q => ‖f q‖ ^ 2) - ‖avg (signLaw m) f‖ ^ 2 := by
  simp only [norm_sub_sq_real, avg_pull, real_inner_self_eq_norm_sq]
  ring

/-- Variance of conditional expectations of a quadratic. -/
theorem energy_quad (Q : QuadraticMap ℝ (Param m) E) :
    energy (fun z => Q z) - ‖avg (gauss _) (fun z => Q z)‖ ^ 2 =
      δ ^ 2 * (avg (signLaw m) (fun q => ‖Q (signDiag q)‖ ^ 2) -
        ‖avg (signLaw m) (fun q => Q (signDiag q))‖ ^ 2) := by
  have h : avg (signLaw m) (given (fun z => Q z)) = avg (gauss _) (fun z => Q z) :=
    avg_signInput _
  rw [energy, ← h, ← variance, ← variance (fun q => Q (signDiag q)), h, ← avg_const_mul]
  refine avg_congr fun q => ?_
  rw [given, signQuad, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg signCoeff_pos.le,
    mul_pow]

end Hat

local notation "δ" => signCoeff

open Hat

namespace Shape

variable (w : Shape A m)

def hatS := avg (signLaw m) (fun q => ‖w.c (signDiag q)‖ ^ 2)

def hatC := avg (signLaw m) (fun q => w.c (signDiag q))

theorem hatS_nn : 0 ≤ w.hatS := unn fun _ => sq_nonneg _

theorem hat_energy : energy (fun z => w.c z) = δ ^ 2 * (w.hatS - ‖w.hatC‖ ^ 2) := by
  simpa [w.avg_c, hatS, hatC] using energy_quad w.c

theorem hat_bound : δ ^ 2 * (w.hatS - ‖w.hatC‖ ^ 2) ≤ w.S := by
  rw [← w.hat_energy]
  exact energy_le (by fun_prop)

end Shape

namespace Plan

variable (p : Plan A m)

/-- Compared to D, this uses g, not projection of comparison. -/
def hatD := avg (signLaw m) (fun q => ‖p.g false (signDiag q)‖ ^ 2)

def hatOff := avg (signLaw m) (fun q => p.R.off (p.pc (signDiag q)) ^ 2)

def hatGain := δ ^ 2 * (p.hatS - p.hatD - 2 * ‖p.hatC‖ ^ 2)

theorem hatOff_nn : 0 ≤ p.hatOff := unn fun _ => sq_nonneg _

theorem hatD_nn : 0 ≤ p.hatD := unn fun _ => sq_nonneg _

theorem gain_bound : p.hatGain ≤ p.S := by
  apply le_trans _ p.hat_bound
  exact mul_le_mul_of_nonneg_left
    (by linarith [p.hatD_nn, sq_nonneg ‖p.hatC‖]) (sq_nonneg _)

theorem energy_g_le : energy (fun z => p.g false z) ≤
    ‖A.g p.h (p.T false)‖ ^ 2 + δ ^ 2 * p.hatD := by
  rw [add_comm, ← p.avg_g, ← sub_le_iff_le_add, energy_quad]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

variable [A.Valid]

theorem energy_increase {h'} (t : A.Move p.h h') (i) :
    energy (fun z => (p.grade h').g i z) - energy (fun z => p.g i z) ≤
      (p.grade h').gg i - p.gg i := by
  let f := fun z => p.g i z
  let f' := fun z => (p.grade h').g i z
  have hmain := energy_le (f := fun z => f' z - t.inc (f z))
    (by unfold f f'; fun_prop)
  refine le_trans (le_of_eq ?_) (hmain.trans_eq ?_)
  · unfold energy
    rw [← avg_sub]
    refine avg_congr fun q => ?_
    have h (v) : ⟪given f' q, t.inc v⟫ = ⟪given f q, v⟫ := by
      unfold given
      rw [← avg_inner_const, ← avg_inner_const]
      exact avg_congr fun _ => t.inner_g (p.good_test ..) v
    change ‖given f' q‖ ^ 2 - ‖given f q‖ ^ 2 = _
    have hr : given (fun z => f' z - t.inc (f z)) q =
        given f' q - t.inc (given f q) := by simp only [given, avg_pull]
    rw [hr, norm_sub_sq_real, h, real_inner_self_eq_norm_sq, t.norm_inc]
    ring
  · rw [gg, gg, ← avg_sub]
    refine avg_congr fun z => ?_
    rw [← dist_eq_norm]
    exact t.dist_g_sq (p.good_test i z)

/-- Comparison via support. -/
theorem dot_error (i z) (v : A.U) (h : p.R.Z) :
    ⟪p.c z, v⟫ - ⟪p.g i z, h⟫ ≤ ‖p.G i z‖ * dist (A.p p.h v) (p.R.embed h) := by
  rw [← p.proj_G, ← embedR]
  exact (sub_le_sub_right
    ((p.d_p i z v).trans (A.d_le _ (p.good_test ..) _)) _).trans (diffR ..)

/-- The key conditional estimate. -/
theorem given_le (i) (q : Sign m) (v : A.U) :
    ‖given (fun z => p.c z) q‖ ^ 2 - ‖given (fun z => p.c z) q - v‖ ^ 2 ≤
      ‖given (fun z => p.g i z) q‖ ^ 2 +
        2 * (given (fun z => ‖p.G i z‖) q * p.R.off (A.p p.h v)) := by
  let h := p.R.proj (A.p p.h v)
  have h1 : ⟪given (fun z => p.c z) q, v⟫ - ⟪given (fun z => p.g i z) q, h⟫ ≤
      given (fun z => ‖p.G i z‖) q * p.R.off (A.p p.h v) := by
    unfold given
    rw [← avg_inner_const, ← avg_inner_const, ← avg_sub, ← avg_mul_const]
    exact amono _ fun _ => p.dot_error ..
  have h2 : ‖h‖ ≤ ‖v‖ := (norm_proj _).trans_eq (norm_p ..)
  have h3 := sq_nonneg ‖given (fun z => p.g i z) q - h‖
  rw [norm_sub_sq_real] at h3 ⊢
  linarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]

theorem given_hat_le (i) (q : Sign m) :
    ‖given (fun z => p.c z) q‖ ^ 2 - δ ^ 2 * ‖p.hatC‖ ^ 2 ≤
      ‖given (fun z => p.g i z) q‖ ^ 2 +
        2 * δ * (given (fun z => ‖p.G i z‖) q * p.R.off (p.pc (signDiag q))) := by
  let v := p.c (signDiag q)
  have hd := signCoeff_pos.le
  have hc : given (fun z => p.c z) q - δ • v = -(δ • p.hatC) := by
    rw [given, signQuad, p.avg_c, zero_add, smul_sub, Shape.hatC]
    unfold v; abel
  have ho : p.R.off (A.p p.h (δ • v)) = δ * p.R.off (p.pc (signDiag q)) := by
    rw [A.p_scale _ hd, off, proj_scale hd, embed_scale hd, dist_scale hd]
    rfl
  have h := p.given_le i q (δ • v)
  rw [hc, norm_neg, norm_smul, Real.norm_of_nonneg hd, mul_pow, ho] at h
  exact h.trans_eq (by ring)

theorem le_energy_g (i) :
    δ ^ 2 * (p.hatS - 2 * ‖p.hatC‖ ^ 2) ≤
      energy (fun z => p.g i z) +
        2 * δ * (Real.sqrt (p.GG i) * Real.sqrt p.hatOff) := by
  let f := fun z => ‖p.G i z‖
  let k := fun q => p.R.off (p.pc (signDiag q))
  have hf : avg (signLaw m) (fun q => given f q ^ 2) ≤ p.GG i := by
    simpa only [energy, Real.norm_eq_abs, sq_abs, f, GG] using
      energy_le (f := f) (by unfold f; fun_prop)
  have cs : avg (signLaw m) (fun q => given f q * k q) ≤
      Real.sqrt (p.GG i) * Real.sqrt p.hatOff :=
    (acs (signLaw m) (fun q => le_refl (given f q * k q))
        (.finite _) (.finite _) (.finite _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf) (Real.sqrt_nonneg _))
  calc
    _ = energy (fun z => p.c z) - δ ^ 2 * ‖p.hatC‖ ^ 2 := by rw [p.hat_energy]; ring
    _ ≤ energy (fun z => p.g i z) +
        2 * δ * avg (signLaw m) (fun q => given f q * k q) := by
      simpa only [avg_pull, energy, signLaw, f, k] using umono (p.given_hat_le i)
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left cs (mul_nonneg (by norm_num) signCoeff_pos.le))

/-- Gain certificate. The second line of the RHS vanishes if we have
balance before and after, and final centrality on diagonal signs. -/
theorem hat_gain {h'} (t : A.Move p.h h') :
    let p' := p.grade h'
    p.hatGain ≤ (p'.gg false - p.gg false) +
      (‖A.g p.h (p.T false)‖ ^ 2 +
        2 * δ * (Real.sqrt (p'.GG false) * Real.sqrt p'.hatOff)) := by
  unfold hatGain
  linarith only [p.energy_g_le, (p.grade h').le_energy_g false, p.energy_increase t false]

end Plan

/-- Diagonal-sign gain paid for by the increase in projected energy D. -/
theorem Balanced.hat_gain {u : Line} {a : ℕ → Arena κ} [∀ n, (a n).Valid]
    {k : ℕ → ℕ} {p : Plans a k} (b : Balanced u p)
    {h' : ∀ n, (a n).Grade} (t : ∀ n, (a n).Move (p n).h (h' n))
    (b' : Balanced u (p.grade h'))
    (hc : u.g (fun n => (p.grade h' n).hatOff) ≺ 1) :
    u.g (fun n => (p n).hatGain) ≤ᵢ
      u.g (fun n => (p.grade h' n).D) - u.g (fun n => (p n).D) := by
  gtrop u [hc, b.gg_eq false, b'.gg_eq false, b.g_T false, b'.GG false,
    fun n => (p n).hat_gain (t n)]

end OAI.NumberTheory.BSD.RADCOM.Frames

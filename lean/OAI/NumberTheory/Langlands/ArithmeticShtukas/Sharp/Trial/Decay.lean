module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Trial.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Rates

/-!
# Decay along a pulse, uniformly from any bounded starting forms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Trial

variable (t : Trial n)

/-- Apply opposite exponential shifts on the two spaces: if the sum of works
is positive, squeeze so that both separate rates give genuine decay. -/
private lemma shift {S : Space n} (a : S.Spec) {Q : ℝ} (pos : 0 < Q)
    (k : Lag n) {w : ℝ} (low : w < work k (a.weight Q)) (x : S.slot a) :
    Tendsto (fun m : ℕ => (Real.exp (Q * w) : ℂ)^m • S.step (-(m • k)) x)
      atTop (𝓝 0) := by
  simp_rw [← smul_neg]
  apply a.fade
  rw [norm_mul, a.chi_norm pos, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_lt_one_iff]
  nlinarith

lemma decay {a : t.X.Spec} {b : t.Y.Spec}
    (x : t.X.slot a) (y : t.Y.slot b)
    {k : Lag n} (h : 0 < work k (t.weightSum a b))
    {ι : Type*} {L : Filter ι} {p : ι → Pulse} (beat : Tendsto p L t.rhythm)
    (B : ι → t.Form) (small : ∀ᶠ i in L, t.Small (B i)) :
    Tendsto (fun i => t.adv (B i) (ray k (p i)) x y) L (𝓝 0) := by
  rw [weightSum, work_add] at h
  obtain ⟨w, w₁, w₂⟩ := exists_between
    (show -work k (b.weight t.P) < work k (a.weight t.Q) by linarith)
  let x' i := (Real.exp (t.Q*w) : ℂ)^(p i).1 • t.X.step (-((p i).1 • k)) x
  let y' i := (Real.exp (t.P*(-w)) : ℂ)^(p i).2 • t.Y.step (-((p i).2 • k)) y
  let fixup i := (Real.exp (t.offset (p i) * w) : ℂ)
  have cx : Tendsto x' L (𝓝 0) := (shift a t.Q_pos k w₂ x).comp (t.beat.fst.comp beat)
  have cy : Tendsto y' L (𝓝 0) :=
    (shift b t.P_pos k (neg_lt.mp w₁) y).comp (t.beat.snd.comp beat)
  have cf : Tendsto fixup L (𝓝 1) := by
    simpa only [fixup, Function.comp_apply, zero_mul, Real.exp_zero, Complex.ofReal_one] using
      ((t.beat.close.comp beat).mul_const w).rexp.ofReal
  have both : Tendsto (fun i => B i (x' i) (y' i)) L (𝓝 0) := by
    refine squeeze_zero_norm' (small.mono (fun i hi => hi (x' i) (y' i))) ?_
    simpa using (cx.norm.const_mul t.C).mul cy.norm
  have v := cf.mul both
  rw [mul_zero] at v
  refine v.congr fun i => ?_
  simp only [adv_apply, x', y', ray, map_smul, LinearMap.smul_apply, smul_eq_mul,
    fixup, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, offset]
  ring_nf
  simp

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

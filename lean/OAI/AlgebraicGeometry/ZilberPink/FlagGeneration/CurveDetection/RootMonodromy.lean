module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MovingPuncture

/-!
# Square root monodromy on half-planes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter _root_.Topology
open scoped Real unitInterval

private def phase (i : I) : ℂ := Complex.exp (π * Complex.I * i)

lemma coil_zero (c y) : tateExpression c y 0 = y := by simp [tateExpression]

lemma coil_one (c y) : tateExpression c y 1 = y := by simp [tateExpression]

lemma coil_dist (c y i) : dist (tateExpression c y i) c = dist y c := by
  rw [tateExpression,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_exp]
  simp [dist_eq_norm]

lemma coil_near {c : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 c, P z) :
    ∀ᶠ y in 𝓝 c, ∀ i, P (tateExpression c y i) := by
  obtain ⟨ε,p,r⟩ := Metric.eventually_nhds_iff.mp h
  exact Metric.eventually_nhds_iff.mpr ⟨ε,p,fun y h i => r (by rw [coil_dist]; exact h)⟩

private lemma phase_sq (c y i) : tateExpression c y i - c = (y-c) * phase i ^ 2 := by
  rw [tateExpression,add_sub_cancel_left,phase,← Complex.exp_nat_mul,Nat.cast_ofNat]
  simp only [mul_assoc]

private lemma closed {g : I → ℂ} (h : Continuous g) (e : g 1 ^ 2 = g 0 ^ 2)
    (pos : ∀ i, 0 < (g i ^ 2).re) : g 1 = g 0 := by
  have ne : 0 ∉ Set.range (fun i => (g i).re) := by
    rintro ⟨i,k⟩
    have := pos i
    dsimp only at k
    rw [sq,Complex.mul_re,k] at this
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k
  · exact k
  exfalso
  apply ne
  have q : Continuous (fun i => (g i).re) := by fun_prop
  rcases le_total 0 (g 0).re with w|w
  · exact intermediate_value_univ 1 0 q ⟨by simpa [k] using w,w⟩
  · exact intermediate_value_univ 0 1 q ⟨w,by simpa [k] using w⟩

lemma coil_root {f : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f c) (ne : f c ≠ 0) (k : ℕ) :
    ∀ᶠ y in 𝓝[≠] c, ∀ r : I → ℂ, Continuous r →
      (∀ i, r i ^ 2 = (tateExpression c y i - c)^k * f (tateExpression c y i)) →
        r 1 = (-1)^k * r 0 := by
  have h : ∀ᶠ z in 𝓝 c, 0 < (f z / f c).re :=
    (Complex.continuous_re.continuousAt.comp (hf.div_const _)).eventually
      (lt_mem_nhds (by simp [ne]))
  filter_upwards [eventually_mem_nhdsWithin, (coil_near h).filter_mono nhdsWithin_le_nhds]
    with y hy hz r hr e
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((y-c)^k * f c) (by decide : 0 < 2)
  have yn : (y-c)^k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hy)
  have an : a ≠ 0 := by
    intro h
    apply mul_ne_zero yn ne
    rw [← ha,h]
    norm_num
  let g i := r i / (phase i ^ k * a)
  have pn i : phase i ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have cg : Continuous g :=
    hr.div (by unfold phase; fun_prop) fun i => mul_ne_zero (pn i) an
  have sq i : g i ^ 2 = f (tateExpression c y i) / f c := by
    unfold g
    rw [div_pow,mul_pow,ha,e,phase_sq,mul_pow,← pow_mul, Nat.mul_comm, pow_mul]
    field_simp [yn,pn i,ne]
  have eq := closed cg (by rw [sq,sq,coil_zero,coil_one]) (fun i => by rw [sq]; exact hz i)
  unfold g at eq
  rw [div_eq_div_iff (mul_ne_zero (pn _) an) (mul_ne_zero (pn _) an)] at eq
  rw [mul_comm _ (r 0)]
  apply mul_right_cancel₀ an
  simpa [phase, Complex.exp_pi_mul_I, ← mul_assoc] using eq

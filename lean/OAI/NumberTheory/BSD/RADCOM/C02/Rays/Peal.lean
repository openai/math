module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Bell
public import OAI.NumberTheory.HeckeWeil.G.WebConvolution
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact exponential moments for repeated rays

Splitting repetitions in half (in the limit) makes the relative
mgf deficit subadditive. But considering both signs gives a
quadratic deficit bound in the variance. So the deficit vanishes.

This delivers exactly the common-displacement requirement and
the exact exponential moment in atom pricing. No CLT instance
or additional limits needed.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Filter MeasureTheory

structure Soft (μ : Measure ℝ) (v : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  int : Integrable (fun t => t^2) μ
  second : ∫ t, t^2 ∂μ = v
  mgf (s : ℝ) : Integrable (fun t => Real.exp (s*t)) μ ∧
    (∫ t, Real.exp (s*t) ∂μ) ≤ Real.exp (s^2*v/2)

/-- Exact mgf formula. -/
structure Sharp (μ : Measure ℝ) (v : ℝ) : Prop extends Soft μ v where
  eqn (s : ℝ) : ∫ t, Real.exp (s*t) ∂μ = Real.exp (s^2*v/2)

variable {μ ν : Measure ℝ} {v : ℝ}

open ProbabilityTheory in
lemma Sharp.agree (h : Sharp μ v) (g : Sharp ν v) : μ = ν := by
  have := h.prob
  have := g.prob
  apply Measure.ext_of_complexMGF_id_eq
  have mg : mgf id μ = mgf id ν := funext fun s => (h.eqn s).trans (g.eqn s).symm
  have all : integrableExpSet id μ = Set.univ :=
    Set.eq_univ_of_forall fun s => (h.mgf s).1
  exact funext fun _ => eqOn_complexMGF_of_mgf mg (by simp [all])

namespace Soft

private def gap (μ : Measure ℝ) (v s : ℝ) : ℝ :=
  1 - (∫ t, Real.exp (s*t) ∂μ) / Real.exp (s^2*v/2)

private lemma gap_nonneg (h : Soft μ v) (s : ℝ) : 0 ≤ gap μ v s :=
  sub_nonneg.mpr ((div_le_one (Real.exp_pos _)).mpr (h.mgf s).2)

open Real in
private lemma cosh_bound (x : ℝ) : 2 + x^2 ≤ exp x + exp (-x) := by
  let y := |x| / 2
  have e : y^2 ≤ sinh y ^ 2 := by
    have hy : 0 ≤ y := by unfold y; positivity
    gcongr
    exact self_le_sinh_iff.mpr hy
  have h := cosh_two_mul y
  rw [show 2*y = |x| by unfold y; ring, cosh_abs, cosh_eq, cosh_sq'] at h
  rw [div_pow, sq_abs] at e
  linarith

private lemma gap_bound (h : Soft μ v) (s : ℝ) :
    gap μ v s ≤ 2 * (s^2*v/2)^2 := by
  have := h.prob
  have hv : 0 ≤ v := h.second ▸ integral_nonneg (fun t => sq_nonneg t)
  have lb : 2 + s^2*v ≤
      (∫ t, Real.exp (s*t) ∂μ) + ∫ t, Real.exp (-s*t) ∂μ := by
    have hi := h.int.const_mul (s^2)
    calc
      _ = ∫ t, 2 + s^2*t^2 ∂μ := by
        rw [integral_add (integrable_const _) hi, integral_const_mul, h.second]
        simp
      _ ≤ _ := by
        rw [← integral_add (h.mgf s).1 (h.mgf (-s)).1]
        refine integral_mono ((integrable_const _).add hi)
          ((h.mgf s).1.add (h.mgf (-s)).1) (fun t => ?_)
        dsimp only
        rw [← mul_pow, neg_mul]
        exact cosh_bound _
  refine (le_add_of_nonneg_right (h.gap_nonneg (-s))).trans ?_
  rw [gap, gap, sub_add_sub_comm, neg_sq, ← add_div]
  let g := s^2*v/2
  refine (sub_le_sub_left (div_le_div_of_nonneg_right lb (Real.exp_pos _).le) _).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-g))
    (show 0 ≤ 2 + s^2*v by positivity)) _).trans ?_
  unfold g
  exact le_of_eq (by ring)


private lemma gap_conv (h : Soft μ (v/2)) (g : Soft ν (v/2)) (f : Soft (μ ∗ ν) v) (s : ℝ) :
    gap (μ ∗ ν) v s ≤ gap μ (v/2) s + gap ν (v/2) s := by
  have := h.prob
  have := g.prob
  have e : 1 - gap (μ ∗ ν) v s = (1 - gap μ (v/2) s) * (1 - gap ν (v/2) s) := by
    simp only [gap, sub_sub_cancel]
    rw [integral_conv (f.mgf s).1, div_mul_div_comm]
    simp only [mul_add, Real.exp_add, integral_const_mul, integral_mul_const]
    rw [← Real.exp_add]
    congr 2
    ring
  linarith [mul_nonneg (h.gap_nonneg s) (g.gap_nonneg s)]

lemma exact_of_halving (P : Measure ℝ → ℝ → Prop)
    (h : ∀ ⦃μ v⦄, P μ v → Soft μ v)
    (split : ∀ ⦃μ v⦄, P μ v → ∃ a b, P a (v/2) ∧ P b (v/2) ∧ μ = a ∗ b)
    (p : P μ v) : Sharp μ v where
  toSoft := h p
  eqn s := by
    have hb (n : ℕ) : ∀ ⦃μ v⦄, P μ v → gap μ v s ≤ 2 * (s^2*v/2)^2 / 2^n := by
      induction n with
      | zero =>
        intro μ v p
        rw [pow_zero, div_one]
        exact (h p).gap_bound s
      | succ n ih =>
        intro μ v p
        obtain ⟨a,b,ha,hb,rfl⟩ := split p
        refine ((h ha).gap_conv (h hb) (h p) s).trans
          ((add_le_add (ih ha) (ih hb)).trans ?_)
        rw [pow_succ]; exact le_of_eq (by field_simp; ring)
    have : gap μ v s ≤ 0 :=
      ge_of_tendsto' (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) (fun n => hb n p)
    exact le_antisymm ((h p).mgf s).2 ((one_le_div (Real.exp_pos _)).mp (sub_nonpos.mp this))

end Soft

open OAI.NumberTheory.HeckeWeil AR G
open OAI.NumberTheory.RankCircuits CT Fan
namespace Bell

variable {D : TPM.Deck E} {M : Tape.WeightPlan} {p : Nat.Primes} {i : ℕ}
  {τ : Type} {Δ : Stamp.Decor τ}
  (b : Bell D M p i Δ) {A : Rows ℕ} {x : Vox p A}
  [DisplAPI.{1}]

lemma soft (hx : x.Echo D M 1 v) : Soft (displ (b.pt x) 0) (CT.rate i ^ 2 * v) := by
  have : IsProbabilityMeasure (displ (b.pt x) 0) :=
    ⟨by simpa [Lat.rate_one] using congrArg ENNReal.ofReal (displ_mass (b.pt x) 0)⟩
  refine ⟨this, displ_sq .., (displ_second (bt_tight _) (bt_tight _)).trans (b.size_pt hx), ?_⟩
  intro s
  rw [show s ^ 2 * (CT.rate i ^ 2 * v) / 2 = CT.rate i ^ 2 * v / 2 * s^2 by ring]
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · simpa only [b.pt_origin, div_inv_eq_mul, mul_comm _ s, inv_pow, inv_inv] using
      b.mgf hx Vox.echo_origin hx.left (inv_pos.mpr hs)
  · simp
  · have g := b.mgf Vox.echo_origin hx hx.right (inv_pos.mpr (neg_pos.mpr hs))
    rw [b.pt_origin, ← displ_rev, integrable_map_measure (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)] at g
    simpa only [Function.comp_def, div_inv_eq_mul, neg_mul_neg, mul_comm _ s, inv_pow, neg_sq, inv_inv]
      using g

variable [StrikeAPI] [ProductDisplAPI.{1}]

lemma sharp (hx : x.Echo D M N v) : Sharp (displ (b.out x) 0) (CT.rate i ^ 2 * v) := by
  let μ d := displ (b.pt (x.rep d)) 0
  let c θ := CT.rate i ^ 2 * (θ * v)
  refine Soft.exact_of_halving (fun ν s => ∃ d θ, Fraction d θ ∧ ν = μ d ∧ s = c θ) ?_ ?_
    ⟨_,_,Fraction.full,rfl,by unfold c; rw [one_mul]⟩
  · rintro _ _ ⟨d,θ,hd,rfl,rfl⟩
    exact b.soft (hx.rep hd)
  · rintro _ _ ⟨d,θ,hd,rfl,rfl⟩
    obtain ⟨d₁,d₂,h₁,h₂,e⟩ := hd.split
    have ec : c θ / 2 = c (θ/2) := by unfold c; ring
    refine ⟨_,_,⟨_,_,h₁,rfl,ec⟩,⟨_,_,h₂,rfl,ec⟩,?_⟩
    obtain ⟨g,hg⟩ := x.like_split (D := D) e
    have k := (hx.rep h₁).tensor (hx.rep h₂)
    dsimp only [μ]
    rw [← b.pt_like (k.act g) hg (hx.rep hd).close,
      b.pt_act k, b.pt_tensor (hx.rep h₁) (hx.rep h₂), ← Web.act_zero b.web (gate g),
      act_displ]
    exact (congrArg (displ _) (b.web.ten_zero (rackReg (copies d₁ A))
      (rackReg (copies d₂ A))).symm).trans (displ_ten_pair ..)

lemma exact_out (hx : x.Echo D M N v) (J : ℝ) (hJ : 0 < J) :
    (b.desk _).R (b.key (x.rep N)) (b.F.X _).o J =
      ∫ s, Real.exp (s / J) ∂(displ (b.out x) 0) := by
  rw [← b.key_origin, b.R hx.full.close Vox.close_origin hx.full.left hJ]
  simp only [div_eq_inv_mul, (b.sharp hx).eqn]
  congr 1
  rw [inv_pow]
  ring

end Bell
end OAI.NumberTheory.BSD.RADCOM.Rays

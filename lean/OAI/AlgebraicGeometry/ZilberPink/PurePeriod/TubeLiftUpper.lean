module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLift

/-!
# Radius bound on a sector

Take logarithmically many small steps from a fixed point.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
variable {s : PureDomain} {V : PeriodQuotient s} {I : Type} [DecidableEq I] [Fintype I]

/-- Bounded arguments. -/
def narrow (z : I → ℂ) : Prop := ∀ i, |(z i).re| ≤ 1

namespace TubeLift

variable (t : TubeLift V I)

private lemma close_step :
    ∃ δ K : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ K ∧ ∀ z w, High 0 z →
      (∀ i, ‖w i - z i‖ ≤ δ * (z i).im) →
      s.radius (t.f w) ≤ s.radius (t.f z) * K := by
  obtain ⟨C,h⟩ := matrixSize_near_one (n := s.n)
  obtain ⟨D,hD,cmp⟩ := s.compare
  obtain ⟨δ,hδ,hs,p⟩ := t.variation.step (eventually_iff.mp h)
  refine ⟨δ,D*C,hδ,hs,mul_nonneg hD ((matrixSize_nonneg _).trans h.self_of_nhds),?_⟩
  intro z w hz hw
  obtain ⟨-,m,hm,g⟩ := p z w _ hz (s.gauge _) (by simpa)
  rw [mul_left_comm]
  refine (cmp _ _ g).trans (mul_le_mul_of_nonneg_left ((matrixSize_mul ..).trans ?_) hD)
  rw [PureDomain.radius, s.size_eq]
  exact mul_le_mul_of_nonneg_left hm (matrixSize_nonneg _)

lemma upper : ∃ C : ℝ, ∃ k : ℕ, ∀ᶠ z in deep I, narrow z →
    s.radius (t.f z) ≤ C * (2 + ‖z‖)^k := by
  obtain ⟨δ,K,hδ,hδ',hK,p⟩ := t.close_step
  let r := 1 + δ
  have hr : 1 < r := lt_add_of_pos_right _ hδ
  have hr0 := zero_lt_one.trans hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K hr
  let H := δ⁻¹
  have hH : 1 ≤ H := (one_lt_inv₀ hδ).mpr hδ' |>.le
  have hH0 := zero_lt_one.trans_le hH
  let w0 : I → ℂ := fun _ => ⟨0,H⟩
  let B := s.radius (t.f w0) * K
  have hB := mul_nonneg (s.radius_nonneg (t.f w0)) hK
  refine ⟨B * r^k,k,?_⟩
  filter_upwards [eventually_high H] with z hz h
  let a (n : ℕ) := H * r^n
  let w (n : ℕ) (i : I) : ℂ := ⟨(z i).re,min (z i).im (a n)⟩
  have bound (n : ℕ) : s.radius (t.f (w n)) ≤ B * (r^n)^k := by
    induction n with
    | zero =>
      rw [pow_zero,one_pow,mul_one]
      apply p _ _ (fun _ => hH0)
      intro i
      have e : w 0 i - w0 i = (z i).re := by
        apply Complex.ext <;> simp [w,w0,a,min_eq_right (hz i).le]
      rw [e,Complex.norm_real, show (w0 i).im = δ⁻¹ from rfl, mul_inv_cancel₀ hδ.ne']
      exact h i
    | succ n ih =>
      have un : 0 < a n := by unfold a; positivity
      have high : High 0 (w n) := fun i => lt_min (hH0.trans (hz i)) un
      rw [pow_succ,mul_pow, ← mul_assoc]
      refine (p _ _ high ?_).trans (mul_le_mul ih hk.le hK (by positivity))
      intro i
      have eq : a (n+1) = a n * (1+δ) := by unfold a; rw [pow_succ, ← mul_assoc]
      let u := (z i).im
      have e : w (n+1) i - w n i = ((min u (a (n+1)) - min u (a n) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [w,u]
      have le := le_min (min_le_left u (a n))
        ((min_le_right u _).trans (show a n ≤ a (n+1) by rw [eq]; nlinarith))
      rw [e,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr le)]
      change _ ≤ δ * min u (a n)
      rcases le_total u (a n) with h|h
      · exact (sub_nonpos.mpr ((min_le_left ..).trans (le_min le_rfl h))).trans
          (mul_nonneg hδ.le (high i).le)
      · rw [min_eq_right h]
        linarith [min_le_right u (a (n+1))]
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ 2 + ‖z‖ by linarith [norm_nonneg z]) hr
  have e : w (n+1) = z := by
    funext i
    have hn : (z i).im ≤ ‖z‖ := (Complex.im_le_norm _).trans (norm_le_pi_norm _ i)
    have h' : (z i).im ≤ a (n+1) := le_trans (by linarith) (le_mul_of_one_le_left
      (pow_nonneg hr0.le (n+1)) hH)
    apply Complex.ext
    · rfl
    · exact min_eq_left h'
  specialize bound (n+1)
  rw [e,pow_succ',mul_pow, ← mul_assoc] at bound
  exact bound.trans (by gcongr)

end TubeLift
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

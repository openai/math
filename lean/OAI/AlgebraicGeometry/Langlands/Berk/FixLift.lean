module

public import OAI.AlgebraicGeometry.Langlands.Berk.Dimmed
import OAI.AlgebraicGeometry.Langlands.Berk.Hensel
import OAI.AlgebraicGeometry.Langlands.FiniteSurj

/-! # Approximation respecting a simple equation -/

@[expose] public section

noncomputable section
open Set Filter Topology OAI.AlgebraicGeometry.Langlands.Affinoid

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]

open Polynomial

private theorem exists_scale {K : Type} [NontriviallyNormedField K] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (a : ℕ → ℝ) (h₀ : a 0 = 0) (h₁ : a 1 = 0) (s : Finset ℕ) :
    ∃ r : K, 0 < ‖r‖ ∧ ‖r‖ < ε ∧ ∀ i ∈ s, a i * ‖r‖^i < ‖r‖*δ := by
  have hne : ∀ᶠ r in 𝓝[≠] (0:K), 0 < ‖r‖ :=
    mem_of_superset self_mem_nhdsWithin fun _ hr => norm_pos_iff.mpr hr
  apply Eventually.exists (f := 𝓝[≠] (0:K))
  refine hne.and ((eventually_nhdsWithin_of_eventually_nhds
    (continuous_norm.tendsto _ (gt_mem_nhds (by simpa using hε)))).and
    ((eventually_all_finset _).mpr fun i _ => ?_))
  cases i with
  | zero => filter_upwards [hne] with r hr; simpa [h₀] using mul_pos hr hδ
  | succ i =>
    have : a (i+1) * ‖(0:K)‖^i < δ := by cases i <;> simpa [h₁]
    filter_upwards [hne, eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul (continuous_norm.pow i)).tendsto _ (gt_mem_nhds this))]
      with r hr h
    rw [pow_succ,← mul_assoc,mul_comm ‖r‖ δ]
    exact mul_lt_mul_of_pos_right h hr

variable {ι : Type} [Finite ι]

theorem Dimmed.fix_lift (D : Dimmed K L)
    (t : ι → L) (d : MvPolynomial ι K) (p : Polynomial (MvPolynomial ι K))
    (hd : MvPolynomial.aeval t d ≠ 0)
    (h₀ : MvPolynomial.aeval t (p.coeff 0) = 0)
    (h₁ : MvPolynomial.aeval t (p.coeff 1) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Dimmed K L) (a : ι → E.A) (x : E.A),
      (∀ i, E.Ready (a i)) ∧ (∀ i, dist (E.val (a i)) (t i) < ε) ∧
      IsUnit (MvPolynomial.aeval a d) ∧
      (p.map (MvPolynomial.aeval a).toRingHom).eval x = x ∧ ‖E.val x‖ < ε := by
  let v (z : MvPolynomial ι K) := ‖MvPolynomial.aeval t z‖
  obtain ⟨c,hc,hc'⟩ := NormedField.exists_norm_lt K zero_lt_one
  obtain ⟨r,hr,hr',h⟩ := exists_scale (K := K) hε hc (v ∘ p.coeff)
    (by simp [v,h₀]) (by simp [v,h₁]) p.support
  have hs : ∀ᶠ z in 𝓝 t, ∀ i, dist (z i) (t i) < ε :=
    eventually_all.mpr fun i => (continuous_apply i).tendsto t (Metric.ball_mem_nhds _ hε)
  have hp : ∀ᶠ z in 𝓝 v, z d ≠ 0 ∧ ∀ i ∈ p.support, z (p.coeff i) * ‖r‖^i < ‖r‖*‖c‖ :=
    ((continuous_apply d).continuousAt.eventually_ne (show v d ≠ 0 from norm_ne_zero_iff.mpr hd)).and
      ((eventually_all_finset _).mpr fun i hi =>
        ((continuous_apply (p.coeff i)).mul (continuous_const (y := ‖r‖^i))).tendsto v
          (gt_mem_nhds (h i hi)))
  obtain ⟨E,a,he,hy,hrdy⟩ := D.prepare hs hp
  obtain ⟨x,hx,hx'⟩ := weighted_fixed (p.map (MvPolynomial.aeval a).toRingHom) hc hc' hr
    (fun y i => by
      rw [coeff_map]
      by_cases hi : i ∈ p.support
      · exact ((hy y).2 i hi).le
      · simp [notMem_support_iff.mp hi]
        positivity)
  exact ⟨E,a,x,hrdy,he,isUnit K (fun y => (hy y).1),hx,
    by rw [E.norm]; exact (hx' _).trans_lt hr'⟩

end OAI.AlgebraicGeometry.Langlands.Berk

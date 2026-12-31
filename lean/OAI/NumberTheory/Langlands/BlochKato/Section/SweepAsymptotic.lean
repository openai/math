module

public import OAI.NumberTheory.Langlands.BlochKato.Square.SweepMoment
public import OAI.NumberTheory.Langlands.BlochKato.Section.SquareSweep

/-!
# Taking widths to infinity in sweep counts

After reaching the estimate before any width limits, we send both square widths
to infinity, with the first much larger. Thus we don't use the simultaneous
horizontal split calculations in the limit of vertical widths in sw-slopes §S8.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter ArithmeticIntersections.Packet Square

open scoped Topology

private theorem asymptotic {n : ℕ} {x y : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    {a b : ℕ → ℝ} {c : ℝ}
    (hx : ∀ i, Tendsto (fun p => x i p / p^2) atTop (𝓝 (a i)))
    (hy : ∀ i, Tendsto (fun p => y i p / p^2) atTop (𝓝 (b i)))
    (hz : Tendsto (fun p => z p / p^2) atTop (𝓝 c))
    (h : ∀ p q, 0 < p → 0 < q →
      ∑ i ∈ Finset.range n, x i p * y i q ≤ z (p+q) * q^2) :
    ∑ i ∈ Finset.range n, a i * b i ≤ c := by
  have hp : Tendsto (fun q : ℝ => q^2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hp' : Tendsto (fun q : ℝ => q^2 + q) atTop atTop := hp.atTop_add_atTop tendsto_id
  have hz' : Tendsto (fun q => z (q^2+q) / (q^2)^2) atTop (𝓝 (c * ((1:ℝ)+0)^2)) := by
    refine ((hz.comp hp').mul ((tendsto_inv_atTop_zero.const_add 1).pow 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    simp only [Function.comp_apply]
    field_simp
  rw [add_zero, one_pow, mul_one] at hz'
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ (fun i _ => ((hx i).comp hp).mul (hy i))) hz' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  simp only [Function.comp_apply, div_mul_div_comm, ← Finset.sum_div]
  calc
    _ ≤ (z (q^2+q) * q^2) / ((q^2)^2 * q^2) :=
      div_le_div_of_nonneg_right (h _ _ (sq_pos_of_pos hq) hq) (by positivity)
    _ = _ := mul_div_mul_right _ _ (sq_pos_of_pos hq).ne'

namespace Sweep

variable {D : DivSys} {F : Fam D} [Scene F]
variable (s : Sweep F.ell (fun d => F.cut d) (F.scalar 0) Apart)

theorem sweep_rank {r : F → ℝ}
    (hr : ∀ ⦃a⦄, a ≤ F.scalar 0 →
      Tendsto (fun p => sweepLen F.ell p a / p^2) atTop (𝓝 (r a)))
    (i : Bool) {x y z} (hx : x ≤ F.scalar 0) (hy : y ≤ F.scalar 0) (hz : z ≤ F.scalar 0)
    (h : x ⊓ y ≤ z) (ha : Apart x y) :
    SweepLe (r ∘ s.gen i x) (r ∘ s.gen i y) (r ∘ s.gen i z) := by
  intro n t u hu
  simp only [Function.comp_apply]
  refine asymptotic (x := fun k p =>
      sweepLen F.ell p (s.gen i x (u (k+1))) - sweepLen F.ell p (s.gen i x (u k)))
    (y := fun k p => sweepLen F.ell p (s.gen i y (t - u (k+1))))
    (z := fun p => sweepLen F.ell p (s.gen i z t)) ?_
    (fun k => hr ((s.le i hy _).trans hy)) (hr ((s.le i hz _).trans hz))
    (fun _ _ hp hq => s.count i hx hy hz h ha hp hq n t u hu)
  intro k
  simp only [sub_div]
  exact (hr ((s.le i hx _).trans hx)).sub (hr ((s.le i hx _).trans hx))

private theorem len_full {p u : ℝ} (i : Bool) {x} (hx : x ≤ F.scalar 0) (hu : p < u) :
    sweepLen F.ell p (s.gen i x u) = sweepLen F.ell p x := by
  unfold sweepLen
  rw [(F.ell _).congr_left ((F.ell _).zero (s.le i hx _)) (s.full i hx _ hu)]

include s in
theorem rank_mul_le {r : F → ℝ}
    (hr : ∀ ⦃a⦄, a ≤ F.scalar 0 →
      Tendsto (fun p => sweepLen F.ell p a / p^2) atTop (𝓝 (r a)))
    {x y z} (hx : x ≤ F.scalar 0) (hy : y ≤ F.scalar 0) (hz : z ≤ F.scalar 0)
    (h : x ⊓ y ≤ z) (ha : Apart x y) :
    r x * r y ≤ r z := by
  suffices ∑ _k ∈ Finset.range 1, r x * r y ≤ r z by simpa
  refine asymptotic (x := fun _ p => sweepLen F.ell p x)
    (y := fun _ p => sweepLen F.ell p y) (z := fun p => sweepLen F.ell p z)
    (fun _ => hr hx) (fun _ => hr hy) (hr hz) ?_
  intro p q hp hq
  have hu : Monotone (fun k : ℕ => (k : ℝ) * (p+1)) := by
    intro i j hij; dsimp; gcongr
  have hc := s.count false hx hy hz h ha hp hq 1 (p+1 + (q+1)) _ hu
  simp only [Finset.sum_range_one, Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero,
    zero_mul, s.zero false hx, add_sub_cancel_left, s.len_full false hx (lt_add_one p),
    s.len_full false hy (lt_add_one q),
    s.len_full false hz (add_lt_add (lt_add_one p) (lt_add_one q))] at hc
  simpa [sweepLen] using hc

end Sweep

end OAI.NumberTheory.Langlands.BlochKato.Section

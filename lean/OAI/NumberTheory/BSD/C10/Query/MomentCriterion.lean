module
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
open Filter Topology

namespace OAI.NumberTheory.BSD.C10.Query

/-- Bounded loss at arbitrarily high probe width forces exact agreement
of imposed rank `l` and comparison rank `v`. -/
private theorem rank_eq {W : ℝ → ℝ} {M v L l d : ℝ}
    (h : Tendsto (fun t => W t - t*l) atTop (𝓝 d))
    (g : ∀ᶠ t in atTop, (t+M)*v - W t ∈ Set.Icc 0 L) :
    l = v ∧ M*v - L ≤ d := by
  have e : l = v := by
    by_contra ne
    let T := (|M*v| + |d| + |L| + 1) / |l - v|
    obtain ⟨t, ⟨hp,hn⟩, hlo,hhi,hT⟩ := (g.and
      ((h.eventually (lt_mem_nhds (show d-1 < d by cash))).and
        ((h.eventually (gt_mem_nhds (show d < d+1 by cash))).and
          (eventually_ge_atTop T)))).exists
    have ha := (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp hT
    rcases le_total l v with hl | hl
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at ha; cash
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at ha; cash
  refine ⟨e, ge_of_tendsto h ?_⟩
  filter_upwards [g] with t ht using by rcases ht with ⟨_,_⟩; cash

/-- Criterion used for impositions:
`W` is shifted pressure; `l,d` are rank and shifted degree, i.e.
slope and intercept of its high-width asymptote. The renormalization
parameter `M` (part of shift beyond wave cost) is fixed.
Assume:

* absolute shifted moment `2 * W(0) - d` nonnegative; pressure
  nondecreasing; stated asymptote at each index;
* `W(t)` tends to `t*r` along the filter for each fixed positive `t`;
* comparison rank `v` tends to `r`;
* for every strict upper bound on `M*r`, eventually along the filter
  the loss `(t + M)*v - W(t)` is between zero and that bound for all
  sufficiently high `t` (e.g. via the centered-volume secant bound).

Then rank `l` tends to `r` and absolute shifted moment tends to zero.
-/
public theorem moment_criterion {ι : Type*} {f : Filter ι} {W : ι → ℝ → ℝ}
    {l d v : ι → ℝ} {M r : ℝ}
    (h0 : ∀ i, 0 ≤ 2 * W i 0 - d i)
    (hmono : ∀ i, Monotone (W i))
    (hd : ∀ i, Tendsto (fun t => W i t - t*l i) atTop (𝓝 (d i)))
    (hw : ∀ t : ℝ, 0 < t → Tendsto (fun i => W i t) f (𝓝 (t*r)))
    (hv : Tendsto v f (𝓝 r))
    (hloss : ∀ L > M*r, ∀ᶠ i in f,
      ∀ᶠ t in atTop, (t+M)*v i - W i t ∈ Set.Icc 0 L) :
    Tendsto l f (𝓝 r) ∧ Tendsto (fun i => 2 * W i 0 - d i) f (𝓝 0) := by
  constructor
  · refine hv.congr' ?_
    filter_upwards [hloss _ (show M*r < M*r+1 by cash)] with i hi
    exact (rank_eq (hd i) hi).1.symm
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun i => h.trans_le (h0 i), fun ε hε => ?_⟩
  let t := ε / (8 * (|r| + 1))
  have ht : 0 < t := by cash
  have hb : t * r < ε / 8 := by cash
  filter_upwards [
    (hw t ht).eventually (gt_mem_nhds hb),
    (hv.const_mul M).eventually (lt_mem_nhds (show M*r - ε/4 < M*r by cash)),
    hloss _ (show M*r < M*r + ε/4 by cash)] with i h₁ h₂ h₃
  cash only [h₁, h₂, hmono i ht.le, (rank_eq (hd i) h₃).2, hε]

/-- Pick a small secant testing the spreading polynomial, to feed
into `moment_criterion` through the large-width loss bound. -/
public theorem exists_secant_lt {ι : Type*} {f : Filter ι} {V : ι → ℝ → ℝ}
    {r c L : ℝ} {a : ℕ}
    (hV : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun i => V i s) f (𝓝 ((1 + s * c)^a * r)))
    (hL : a * c * r < L) :
    ∃ s > (0 : ℝ), ∀ᶠ i in f, (V i s - V i 0) / s < L := by
  have hd : HasDerivAt (fun s : ℝ => (1 + s*c)^a * r) (a*c*r) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add 1).pow a).mul_const r
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  obtain ⟨s, hs, hb⟩ :=
    ((eventually_mem_nhdsWithin (α := ℝ)).and
      ((hd.tendsto_slope.mono_left hn).eventually (gt_mem_nhds hL))).exists
  refine ⟨s, hs, ((hV _ (le_of_lt hs)).sub (hV _ le_rfl) |>.div_const s).eventually
    (gt_mem_nhds ?_)⟩
  simpa only [slope_def_field, sub_zero] using hb

end OAI.NumberTheory.BSD.C10.Query

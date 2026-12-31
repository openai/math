module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairBasic
import OAI.Probability.Langlands.Thermal

/-!
# Pair formula: upper inequality

Exponential moment controls all calls in the sense needed for the old-vertical
relaxed-test estimate, including along changing scrolls.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

open Dress

variable {k : Kit C} {s : Scroll C} {A B : C}

open Real

variable {I : Type} {t : Timer I} {o : Observation I C} {p : I → Shape}
variable {c e : ℝ≥0} {f : Mor A B}

theorem Observation.Law.moment (ho : o.Law t k)
    {A B : Dress C} (ha : A.Valid k) (hb : B.Valid k) (f) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun j => thermalZ ((o.read j).law A B f) d) o.fl
      (𝓝 (thermalZ (o.base.law A B f) d)) := by
  obtain ⟨z,hz⟩ := Scroll.common_cap ha hb f
  exact tendsto_thermalZ hd (ho.base.capped ha hb f) (fun j => (ho.reads j).capped ha hb f)
    (ho.scan ha hb f) (ho.base.mass_src ha hb f) (fun j => (ho.reads j).mass_src ha hb f)
    (hz _ ho.base) (fun j => hz _ (ho.reads j))

namespace PairTest

private theorem step
    (g : PairTest A B) (gt : g.Good k) (h : s.Law k)
    (ha : k.good A) (hb : k.good B)
    {d : ℝ} (hd : 0 < d) (w : ℝ) :
    g.right k * exp (w/d) * callPayoff (g.law s c e f) w ≤
      d * g.target k * Fintype.card g.L *
        thermalZ (s.law (.leaf A c) (.leaf B e) f) d := by
  let μ := s.law (.leaf A c) (.leaf B e) f
  refine (mul_le_mul_of_nonneg_left (gt.call_bound h ha hb c e f w)
    (mul_pos gt.right_pos (exp_pos _)).le).trans ?_
  have ht := gt.target_pos
  calc
    _ = g.target k * Fintype.card g.L * (exp (w/d) * callPayoff μ w) := by
      have := gt.pos_Y
      dsimp [right, target, μ]
      field_simp
    _ ≤ g.target k * Fintype.card g.L * (d * thermalZ μ d) :=
      mul_le_mul_of_nonneg_left
        ((h.capped (valid_leaf ha _) (valid_leaf hb _) _).exp_call_le hd w) (by positivity)
    _ = _ := by unfold μ; ring

/-- If the rate wins (even weakly), the gain bound costs the entire n factor. -/
private theorem consume {n u d η b δ M : ℝ} (hn : 0 < n) (hd : 0 < d)
    (g : PairTest A B) (gt : g.Good k) (h : s.Law k)
    (ha : k.good A) (hb : k.good B)
    (ratio : g.ratio k ≤ M)
    (beta : b ≤ Real.log (g.right k) / n)
    (labels : Fintype.card g.L ≤ exp (n * η))
    (moment : thermalZ (s.law (.leaf A c) (.leaf B e) f) d ≤ exp (n * (u/d+b-η)))
    (gain : δ * n * g.source k ≤ callPayoff (g.law s c e f) (n*u)) :
    δ * n ≤ d * M := by
  have hp := gt.source_pos
  have hr := gt.right_pos
  have ht := gt.target_pos
  have ht' : g.target k ≤ M * g.source k := (div_le_iff₀ hp).mp ratio
  have hm := gt.ratio_pos.trans_le ratio
  apply (mul_le_mul_iff_right₀ hp).mp
  have h0 := mul_pos hr (exp_pos (n*u/d))
  calc
    _ = δ * n * g.source k := by ring
    _ ≤ _ := gain
    _ ≤ d * (M * g.source k) := by
      apply (mul_le_mul_iff_right₀ h0).mp
      calc
        _ ≤ _ := step g gt h ha hb hd _
        _ ≤ d * (M * g.source k) * exp (n * η) * exp (n * (u/d+b-η)) := by
          have : 0 ≤ thermalZ (s.law (.leaf A c) (.leaf B e) f) d := thermalZ_nonneg
          gcongr
        _ = exp (b*n) * exp (n*u/d) * (d * (M * g.source k)) := by
          rw [mul_assoc _ (exp _), ← exp_add, ← exp_add,
            show n*η + n*(u/d+b-η) = b*n + n*u/d by ring, mul_comm]
        _ ≤ _ := by
          have := (le_log_iff_exp_le hr).mp ((le_div_iff₀ hn).mp beta)
          gcongr
    _ = _ := by ring

variable (ho : o.Law t k) (hp : ∀ i, Fintype.card (p i).pos = t.n i)
variable (ha : k.good A) (hb : k.good B)
variable {d u β ε : ℝ} {T : ∀ i, PairTest (powers p A i) (powers p B i)}

include ho hp ha hb

private theorem upper_pos (hd : 0 < d)
    (test : RelaxBound t k T β ε)
    (gain : Gain t k o c e (powersMap p f) T u) :
    ↑(u + d * (β - ε)) ≤ thermal (o.base.law (.leaf A c) (.leaf B e) f) d := by
  rw [le_thermal_pos hd, show (u+d*(β-ε))/d = u/d + β - ε by field_simp; ring]
  by_contra! h
  have ct : Continuous (fun r => exp (u/d + (β-r) - (ε+r))) := by fun_prop
  have lt : thermalZ (o.base.law (.leaf A c) (.leaf B e) f) d <
      exp (u/d + (β-0) - (ε+0)) := by simpa using h
  obtain ⟨r, hr, hr0⟩ := (((ct.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (lt_mem_nhds lt)).and self_mem_nhdsWithin).exists
  let b := β - r
  let η := ε + r
  have hm := (ho.moment (valid_leaf ha c) (valid_leaf hb e) f hd).eventually
    (gt_mem_nhds (show _ < exp (u/d+b-η) from hr))
  obtain ⟨δ, hδ, hg⟩ := gain
  obtain ⟨_, M, _, ratio⟩ := test.ratio
  have top : Tendsto t.N t.fl atTop := tendsto_natCast_atTop_atTop.comp t.top
  have rate := test.rate.eventually (lt_mem_nhds (sub_lt_self β hr0))
  suffices ∀ᶠ _ in o.fl, False by obtain ⟨_,hf⟩ := this.exists; exact hf
  filter_upwards [hm, hg, ho.tendsto.eventually test.good, ho.tendsto.eventually ratio,
    ho.tendsto.eventually rate,
    ho.tendsto.eventually (test.slack η (lt_add_of_pos_right ε hr0)),
    (top.comp ho.tendsto).eventually (eventually_gt_atTop (d * M / δ))]
      with j hm hg gt ratio rate slack big
  let i := o.proj j
  have size : 0 < t.N i := by exact_mod_cast t.pos i
  have win : d * M < δ * t.N i := (div_lt_iff₀' hδ).mp big
  apply win.not_ge
  refine consume size hd (T i) gt (ho.reads j) (ha.pow _) (hb.pow _) ratio.2
    (le_of_lt (show b < _ from rate)) slack ?_ hg
  change thermalZ ((o.read j).power (p i) c e f) d ≤ _
  rw [(ho.reads j).power_moment ha hb, hp, exp_nat_mul]
  exact pow_le_pow_left₀ thermalZ_nonneg (le_of_lt hm) _

theorem upper (hd : 0 ≤ d)
    (test : RelaxBound t k T β ε)
    (gain : Gain t k o c e (powersMap p f) T u) :
    ↑(u + d * (β - ε)) ≤ thermal (o.base.law (.leaf A c) (.leaf B e) f) d := by
  rcases hd.eq_or_lt with rfl|hd
  · rw [zero_mul, add_zero]
    exact (ho.base.capped (valid_leaf ha _) (valid_leaf hb _) f).le_zero_of_le_pos (β - ε)
      (fun _ hd => upper_pos ho hp ha hb hd test gain)
  · exact upper_pos ho hp ha hb hd test gain

end PairTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

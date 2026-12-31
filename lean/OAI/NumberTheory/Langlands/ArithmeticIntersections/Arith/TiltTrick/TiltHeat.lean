module

public import OAI.NumberTheory.Langlands.Degree.HN
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Numerical tilt estimate by discrete heat flow

For a c-Lipschitz perturbation, small on the old chain of optimizers,
the new profit is bounded from below by the old one minus small.
For the upper bound use a second difference, as in Proposition `amb:tilts`;
we rewrite this as a discrete heat bound (by convexity).
Iterate the bound using quadratic barriers rather than integration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick

open Filter
open scoped Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (D E : Degree L)

/-- One step of heat comparison. -/
structure Hot (c η : ℝ) : Prop where
  lower (t : ℝ) : D.profit t ≤ E.profit t + η
  upper (t : ℝ) : E.profit t ≤ (D.profit (t-2*c) + D.profit (t+2*c)) / 2 + η

/-- Uniform closeness of profits. -/
def Near (ε : ℝ) : Prop := ∀ t, |D.profit t - E.profit t| ≤ ε

omit [CutOK L] in
theorem Near.refl {ε : ℝ} (h : 0 ≤ ε) : Near D D ε := fun _ => by rwa [sub_self, abs_zero]

variable {D E}

omit [CutOK L] in
theorem Near.trans {F : Degree L} {ε : ℝ} (h : Near D E (ε/2))
    (k : Near E F (ε/2)) : Near D F ε :=
  fun t => (abs_sub_le ..).trans ((add_le_add (h t) (k t)).trans_eq (add_halves _))

private theorem support (D : Degree L) (t u : ℝ) :
    D.profit t + (t-u) * rk (D.hn.ge t) ≤ D.profit u := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← D.net_hn_ge, ← D.net_shift]
  exact D.net_le_profit ..

private theorem mid (D : Degree L) (t c : ℝ) :
    D.profit (t-c) + D.profit (t+c) ≤
      D.profit t + (D.profit (t-2*c) + D.profit (t+2*c)) / 2 := by
  linarith only [support D (t-c) t, support D (t-c) (t-2*c),
    support D (t+c) t, support D (t+c) (t+2*c)]

theorem hot {c η : ℝ} (g : L → ℝ) (e : ∀ X, E X = D X + ↑(g X))
    (lip : ∀ X Y, g X - g Y ≤ c * rdist X Y)
    (small : ∀ t, |g (D.hn.ge t)| ≤ η) : Hot D E c η := by
  have j (t : ℝ) (X : L) : E.net t X = D.net t X + ↑(g X) := by
    rw [Degree.net, Degree.net, e, sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
  constructor
  · intro t
    have k := E.net_le_profit t (D.hn.ge t)
    rw [j, D.net_hn_ge, ← EReal.coe_add, EReal.coe_le_coe_iff] at k
    linarith only [k, (abs_le.mp (small t)).1]
  · intro t
    let X := D.hn.ge t
    let Y := E.hn.ge t
    have h (Z : L) (u : ℝ) :
        D.net t Z ≤ ↑(D.profit u + (u-t) * rk Z) := by
      rw [D.net_shift t u, EReal.coe_add]
      exact add_le_add (D.net_le_profit ..) le_rfl
    have k := add_le_add ((D.net_supermod t Y X).trans
      (add_le_add (h _ (t-c)) (h _ (t+c)))) (le_refl (↑(g Y) : EReal))
    rw [add_right_comm, ← j, D.net_hn_ge, E.net_hn_ge] at k
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at k
    have l := lip Y X
    rw [rdist_eq] at l
    have b : g X ≤ η := (abs_le.mp (small t)).2
    linarith only [b,k,l,mid D t c]

theorem eventually_hot {c η : ℝ} (hc : 0 ≤ c) (he : 0 < η) (D : Degree L) (E : ℕ → Degree L)
    (g : ℕ → L → ℝ) (e : ∀ i X, E i X = D X + ↑(g i X))
    (lip : ∀ i X Y, g i X - g i Y ≤ c * rdist X Y)
    (lim : ∀ X, Tendsto (fun i => g i X) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Hot D (E i) c η := by
  let r t := rk (D.hn.ge t)
  have tb : TotallyBounded (Set.range r) := isCompact_Icc.totallyBounded.subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨rk_nonneg _, rk_mono le_top⟩)
  obtain ⟨δ,hδ,d⟩ : ∃ δ : ℝ, 0 < δ ∧ c * δ ≤ η/2 :=
    ⟨η/2 / (c+1), by positivity, by
     rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
     linarith⟩
  obtain ⟨s,sub,fs,cov⟩ := Metric.finite_approx_of_totallyBounded tb δ hδ
  have k : ∀ᶠ i in atTop, ∀ x ∈ s, ∃ t, r t = x ∧ |g i (D.hn.ge t)| ≤ η/2 := by
    refine (eventually_all_finite fs).mpr fun x hx => ?_
    obtain ⟨t,rfl⟩ := sub hx
    filter_upwards [Metric.tendsto_nhds.mp (lim (D.hn.ge t)) _ (half_pos he)] with i hi
    rw [Real.dist_eq, sub_zero] at hi
    exact ⟨t,rfl,hi.le⟩
  filter_upwards [k] with i hi
  refine hot _ (e i) (lip i) (fun t => ?_)
  obtain ⟨x,hx,kx⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_range_self t))
  obtain ⟨u,rfl,hu⟩ := hi x hx
  have dr : rdist (D.hn.ge t) (D.hn.ge u) ≤ δ := by
    rw [Metric.mem_ball] at kx
    rcases le_total t u with h|h
    · rw [rdist_comm, rdist_of_le (D.hn.ge_antitone h)]
      exact (le_abs_self _).trans kx.le
    · rw [rdist_of_le (D.hn.ge_antitone h)]
      rw [dist_comm] at kx
      exact (le_abs_self _).trans kx.le
  have k1 := lip i (D.hn.ge t) (D.hn.ge u)
  have k2 := lip i (D.hn.ge u) (D.hn.ge t)
  rw [rdist_comm] at k2
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hu,k1,k2,mul_le_mul_of_nonneg_left dr hc,d]

variable {S : Type*} (u : S → ℕ → S)

/-- Many steps, choosing places successively far out. -/
def run : ℕ → S → Filter S
| 0 => pure
| n+1 => fun x => atTop.bind (fun i => run n (u x i))

instance (n) (x : S) : (run u n x).NeBot := by
  induction n generalizing x with
  | zero => rw [run]; infer_instance
  | succ n ih =>
    refine ⟨fun h => ?_⟩
    have k : ∀ᶠ _ in run u (n+1) x, False := by rw [h]; simp
    rw [run, eventually_bind] at k
    obtain ⟨i,hi⟩ := k.exists
    have := ih (u x i)
    exact hi.exists.choose_spec

variable {c η : ℝ} (d : ℕ → S → Degree L)

omit [CutOK L] in
private theorem run_heat (hot : ∀ n x, ∀ᶠ i in atTop, Hot (d (n+1) x) (d n (u x i)) c η)
    (A : ℝ) (n : ℕ) (x : S) :
    ∀ᶠ y in run u n x, ∀ t,
      (d n x).profit t ≤ (d 0 y).profit t + n*η ∧
      ∀ B, (∀ s, (d n x).profit s ≤ B + A * (s-t)^2) →
        (d 0 y).profit t ≤ B + n * (A*(2*c)^2 + η) := by
  induction n generalizing x with
  | zero =>
    rw [run, eventually_pure]
    exact fun t => ⟨by simp, fun B h => by simpa using h t⟩
  | succ n ih =>
    rw [run, eventually_bind]
    filter_upwards [hot n x] with i hi
    filter_upwards [ih (u x i)] with y hy
    intro t
    rw [Nat.cast_succ]
    constructor
    · linarith only [(hy t).1, hi.lower t]
    intro B hB
    apply ((hy t).2 (B + (A*(2*c)^2 + η)) _).trans
    · linarith
    · intro s
      linarith only [hi.upper s, hB (s-2*c), hB (s+2*c)]

private theorem quad (D : Degree L) (s t : ℝ) {a : ℝ} (ha : 0 < a) :
    D.profit s ≤ (D.profit t + a) + ((rk (⊤ : L))^2 / a) * (s-t)^2 := by
  suffices |s-t| * rk (⊤ : L) ≤ a + ((rk (⊤ : L))^2 / a) * (s-t)^2 by
    have k := (le_abs_self _).trans (D.abs_profit_sub_le s t)
    linarith
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ ha, ← sq_abs (s-t)]
  nlinarith [sq_nonneg (2 * (|s-t| * rk (⊤ : L)) - a)]

/-- Uniform heat iteration for n steps with step size C/n.
Applicable eventually for fixed C and ε, regardless of state space/update. -/
theorem eventually_run_near {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : S → ℕ → S) (d : ℕ → S → Degree L),
      (∀ k x (η : ℝ), 0 < η →
        ∀ᶠ i in atTop, Hot (d (k+1) x) (d k (u x i)) (C/n) η) →
      ∀ x, ∀ᶠ y in run u n x, Near (d n x) (d 0 y) ε := by
  let A := (rk (⊤ : L))^2 / (ε/3)
  have ep : 0 < ε/3 := by positivity
  have lim : Tendsto (fun n : ℕ => A * (2*C)^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, lim.eventually (ge_mem_nhds ep)] with n np hn
  intro u d hot x
  let η := ε/3 / n
  have nr : 0 < (n : ℝ) := by positivity
  have ne : (n : ℝ) * η = ε/3 := mul_div_cancel₀ _ nr.ne'
  filter_upwards [run_heat u d (fun k z => hot k z η (by dsimp [η]; positivity))
    A n x] with y h
  intro t
  have l := (h t).1
  rw [ne] at l
  have b := (h t).2 _ (fun s => quad (d n x) s t ep)
  rw [mul_add (n : ℝ), ne,
    show (n : ℝ) * (A * (2*(C/n))^2) = A * (2*C)^2 / n by field_simp] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick

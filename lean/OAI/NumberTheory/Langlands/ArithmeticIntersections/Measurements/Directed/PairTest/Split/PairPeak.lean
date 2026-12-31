module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.Split.PairStep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SafeBasic

/-!
# Quantitative extraction from the bin inequality

Provided the error is small, find a bin with high stable-test call and
sufficient right rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

open Dress

variable {k : Kit C} {s : Scroll C} {A B : C}


namespace PairTest.Split

open Probability.Langlands

variable {c e : ℝ≥0} {f : Mor A B} {T : PairTest A B}

variable {S : PairTest A B} {x w : ℝ}

/-- Call, normalized by clock size and source rank. -/
def normCall (T : PairTest A B) (s : Scroll C) (k : Kit C)
    (c e : ℝ≥0) (f : Mor A B) (x n : ℝ) : ℝ :=
  callPayoff (T.law s c e f) x / (n * T.source k)

private theorem norm_bin {n E H : ℝ} (hn : 0 < n) (he : 0 < E)
    (g : T.Good k) (v : S.Good k) :
    ceiling s k c e f T S w x (n*H) / (E * (n * T.source k)) =
      min (S.source k / E * (1 + T.ratio k) * normCall S s k c e f x n)
        (S.source k / E * (T.ratio k * H) *
          ((Fintype.card T.L / T.right k) * w * S.right k)) := by
  have := g.source_pos
  have := v.source_pos
  have := g.right_pos
  unfold ceiling normCall ratio
  rw [← min_div_div_right (by positivity)]
  congr 1
  · field_simp
  · field_simp


/-- Total allowance for errors in the (unnormalized) sum bound. -/
def penalty (k : Kit C) (T : PairTest A B) (E δ z : ℝ) : ℝ :=
  Fintype.card T.L * (T.target k / T.right k) * E * δ * z

private theorem norm_penalty {n E δ H : ℝ} (hn : 0 < n) (he : 0 < E)
    (g : T.Good k) :
    penalty k T E δ (n*H) / (E * (n * T.source k)) =
      T.ratio k * H * ((Fintype.card T.L / T.right k) * δ) := by
  have := g.source_pos
  have := g.right_pos
  unfold penalty ratio
  field_simp

private theorem peel {ι : Type} [Fintype ι] {η p : ℝ} {a : ι → ℝ}
    (h : η * (Fintype.card ι + 1) ≤ (∑ i, a i) + p)
    (hp : p < η) : ∃ i, η ≤ a i := by
  by_contra! fail
  have le : (∑ i, a i) ≤ Fintype.card ι * η := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => (fail i).le
  linarith

theorem peak {ι : Type} [Fintype ι] {S : ι → PairTest A B} {w : ι → ℝ}
    {n E δ H q : ℝ} (hn : 0 < n) (he : 0 < E) (hd : 0 ≤ δ)
    (hH : 0 < H) (hw : ∀ i, 0 ≤ w i)
    {K R η : ℝ}
    (g : T.Good k) (v : ∀ i, (S i).Good k)
    (size : ∀ i, (S i).source k / E ≤ K)
    (ratio : T.ratio k ≤ R)
    (err : R * H * ((Fintype.card T.L / T.right k) * δ) < η)
    (high : η * (Fintype.card ι + 1) ≤ q * normCall T s k c e f x n)
    (sum : q * E * callPayoff (T.law s c e f) x ≤
      (∑ i, ceiling s k c e f T (S i) (w i) x (n*H)) + penalty k T E δ (n*H)) :
    ∃ i,
      η / (K * (1 + R)) ≤ normCall (S i) s k c e f x n ∧
      η / (K * (R * H)) ≤ (Fintype.card T.L / T.right k) * w i * (S i).right k := by
  have := g.source_pos
  have := g.right_pos
  have := g.ratio_pos
  have : 0 < R := g.ratio_pos.trans_le ratio
  replace sum := div_le_div_of_nonneg_right sum
    (show 0 ≤ E * (n * T.source k) by positivity)
  rw [show q * E * callPayoff (T.law s c e f) x / (E * (n * T.source k)) =
      q * normCall T s k c e f x n by unfold normCall; field_simp,
    add_div, norm_penalty hn he g, Finset.sum_div] at sum
  obtain ⟨i, hi⟩ := peel (high.trans sum) (lt_of_le_of_lt (by gcongr) err)
  have := (v i).right_pos
  have := (v i).source_pos
  have : 0 < K := (div_pos (v i).source_pos he).trans_le (size i)
  rw [norm_bin hn he g (v i), le_min_iff] at hi
  refine ⟨i, (div_le_iff₀' (by positivity)).mpr (hi.1.trans ?_),
    (div_le_iff₀' (by positivity)).mpr (hi.2.trans ?_)⟩
  · have : 0 ≤ normCall (S i) s k c e f x n :=
      div_nonneg (callPayoff_nonneg ..) (by positivity)
    gcongr
    exact size i
  · have := hw i
    gcongr
    exact size i

/-! ## Limiting congestion -/

section
open Real

variable {I : Type} {t : Timer I} {o : Observation I C}
variable {A B : I → C} {T S : ∀ i, PairTest (A i) (B i)} {β ε σ α : ℝ}

def jam (k : Kit C) {A B : C} (T : PairTest A B) : ℝ :=
  Fintype.card T.L / T.right k

theorem jam_bound (g : RelaxBound t k T β ε) {q : ℝ} (hq : ε - β < q) :
    ∀ᶠ i in t.fl, jam k (T i) ≤ exp (t.N i * q) := by
  obtain ⟨b,hb,h⟩ := exists_between (show ε - q < β by linarith)
  filter_upwards [g.good, g.slack (q+b) (by linarith), g.rate.eventually (lt_mem_nhds h)]
    with i u n l
  have low := (log_lt_log_iff (exp_pos (t.N i * b)) u.right_pos).mp
    (by rw [log_exp]; exact (lt_div_iff₀' (t.N_pos i)).mp l)
  rw [mul_add, exp_add] at n
  exact (div_le_iff₀ u.right_pos).mpr
    (n.trans (mul_le_mul_of_nonneg_left low.le (exp_pos _).le))

theorem tiny (g : RelaxBound t k T β ε) {d : ℝ} (hd : ε - β < d)
    (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in t.fl, a * (jam k (T i) * exp (-d * t.N i)) < η := by
  obtain ⟨q,hq,h⟩ := exists_between hd
  have b := Real.tendsto_exp_atBot.comp
    (t.N_top.atTop_mul_const_of_neg (sub_neg.mpr h))
  have v : Tendsto (fun i => jam k (T i) * exp (-d * t.N i)) t.fl (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
    · filter_upwards [g.good] with i u
      have := u.right_pos
      unfold jam
      positivity
    · filter_upwards [jam_bound g hq] with i j
      apply (mul_le_mul_of_nonneg_right j (exp_pos _).le).trans
      rw [← exp_add, show t.N i * q + -d * t.N i = t.N i * (q-d) by ring]
      exact le_rfl
  exact (v.const_mul a).eventually (gt_mem_nhds (by simpa using hη))

theorem rate_transfer (ho : o.Law t k)
    (g : RelaxBound t k T β ε) (v : RelaxBound t k S α σ)
    {η : ℝ} (hη : 0 < η)
    (full : ∀ᶠ j in o.fl,
      let i := o.proj j
      η ≤ jam k (T i) * exp (t.N i * σ) * (S i).right k) :
    β - ε - σ ≤ α := by
  by_contra! h
  obtain ⟨d,hd,hd'⟩ := exists_between (show ε - β < -α - σ by linarith)
  suffices ∀ᶠ i in t.fl, jam k (T i) * exp (t.N i * σ) * (S i).right k < η by
    obtain ⟨_,a,b⟩ := (full.and (ho.tendsto.eventually this)).exists
    exact b.not_ge a
  filter_upwards [tiny g hd 1 hη, g.good, v.good,
    v.rate.eventually (gt_mem_nhds (show α < -d - σ by linarith))] with i low u e r
  rw [one_mul] at low
  have rp := u.right_pos
  have : (S i).right k ≤ exp (t.N i * (-d - σ)) :=
    (log_le_iff_le_exp e.right_pos).mp ((div_lt_iff₀' (t.N_pos i)).mp r).le
  apply lt_of_le_of_lt _ low
  rw [mul_assoc, show -d * t.N i = t.N i * σ + t.N i * (-d - σ) by ring, exp_add]
  unfold jam
  gcongr

end

end PairTest.Split
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

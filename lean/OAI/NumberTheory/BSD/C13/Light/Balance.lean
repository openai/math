module
public import OAI.NumberTheory.BSD.C13.Light.Lamp
public import OAI.NumberTheory.BSD.C13.Light.Scalar
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Add

import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.FMat.Order

section
noncomputable section

open scoped Quaternion ComplexOrder RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C13.Lamp
open FMat

variable (l : Lamp)

theorem tune (h : Uniform l.refs .E) (s : ℍ)
    {U : Set ℍ} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ w, GoodRowIn l.refs .E w ∧ dotV (l.vec s) w ∈ U := by
  let φ (a : Fin 4 → ℝ) := ∑ i, a i • qb i
  have hc : Continuous φ :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hn : (φ ⁻¹' U).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    refine ⟨(fun i => ⟪qb i, y⟫), ?_⟩
    show ∑ i, ⟪qb i, y⟫ • qb i ∈ U
    rwa [qb.sum_repr']
  obtain ⟨a, ha⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast).exists_mem_open
    (ho.preimage hc) hn
  choose j hj hj' using l.surj
  refine ⟨∑ i, a i • (j i).row, GoodRowIn.sum (fun i _ => ?_), ?_⟩
  · exact (GoodRowIn.axis (hj i) (h.1 (hj i)) (h.2 (hj i))).qsmul _
  · rw [map_sum]
    change ∑ i, (a i : ℝ) • qb i ∈ U at ha
    convert ha using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_rat_smul, dotV_row, l.vec_ref _ (hj i), hj', Rat.cast_smul_eq_qsmul]

private theorem nonneg_qouter {q : ℚ} (hq : 0 ≤ q) (x : MarkRow) : 0 ≤ q • outer x := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_nonneg (Rat.cast_nonneg.mpr hq) (outer_nonneg _)

private theorem slack (q δ : ℚ) (hδ : 0 < δ) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ x y : MarkRow,
      q • outer x ≤ (q + δ) • outer y + C • outer (x - y) := by
  obtain ⟨a, rfl⟩ : ∃ a, q = δ * a := ⟨q/δ, by field_simp⟩
  let c := δ * a + δ * a^2
  refine ⟨max c 0, le_max_right .., fun x y => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, x = y + z := ⟨x - y, by abel⟩
  rw [add_sub_cancel_left]
  calc
    _ ≤ (δ * a + δ) • outer y + c • outer z := by
      apply sub_nonneg.mp
      have eq : (δ * a + δ) • outer y + c • outer z - (δ * a) • outer (y + z)
          = δ • outer (y - a • z) := by
        rw [outer_add, outer_sub, outer_smul_of_trivial, crossW_smul_right]
        unfold c
        module
      rw [eq]
      exact nonneg_qouter hδ.le _
    _ ≤ _ := by
      apply add_le_add_right
      rw [← sub_nonneg, ← sub_smul]
      exact nonneg_qouter (sub_nonneg.mpr (le_max_left ..)) _

lemma g_qouter (s : ℍ) {x : MarkRow} (hx : GoodRow .E x) (q : ℚ) :
    l.g s (q • outer x) = q * ‖dotV (l.vec s) x‖ ^ 2 := by
  rw [map_rat_smul, g, gram_outer _ (hx.real rfl), Rat.smul_def]

lemma aim (u : Uniform l.scope .E) {x : MarkRow} (hx : GoodRowIn l.scope .E x)
    (q : ℚ) {ε : ℝ} (hε : 0 < ε) (s : ℍ) :
    ∃ R P : Width, GoodWidthIn l.refs R ∧ GoodWidthIn l.scope P ∧
      0 ≤ P ∧ q • outer x ≤ R + P ∧
      l.g s R < l.g s (q • outer x) + ε ∧ l.g s P < ε := by
  let v := dotV (l.vec s) x
  have hp : 0 < ‖v‖ ^ 2 + 1 := by positivity
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn (div_pos hε hp)
  obtain ⟨C, hC, hb⟩ := slack q δ (by exact_mod_cast hδ)
  let U : Set ℍ := {w | ((q : ℝ) + δ) * ‖w‖ ^ 2 < q * ‖v‖ ^ 2 + ε} ∩ {w | C * ‖v-w‖ ^ 2 < ε}
  have ho : IsOpen U := by
    unfold U
    apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) continuous_const
  have hv : v ∈ U := by
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨by linarith only [(lt_div_iff₀ hp).mp hδε, hδ], by simpa⟩
  have ur := u.mono l.refs_sub
  obtain ⟨y, hy, h₁, h₂⟩ := l.tune ur s ho ⟨_, hv⟩
  have hxy := hx.sub (hy.mono l.refs_sub)
  refine ⟨_, _, hy.outer.qsmul ur.2 (q + δ), hxy.outer.qsmul u.2 C,
    nonneg_qouter hC _, hb x y, ?_, ?_⟩
  · rw [l.g_qouter s hy.1, l.g_qouter s hx.1, Rat.cast_add]
    exact h₁
  · rw [l.g_qouter s hxy.1, map_sub]
    exact h₂

/-- Signed square to reference width comparison, uniform on the cells of a
sufficiently fine mesh. -/
theorem focus (u : Uniform l.scope .E) {x : MarkRow} (hx : GoodRowIn l.scope .E x)
    (q : ℚ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ δ > 0, ∀ s : ℍ, ‖s‖ ≤ B →
      ∃ R P : Width, GoodWidthIn l.refs R ∧ GoodWidthIn l.scope P ∧
        0 ≤ P ∧ q • outer x ≤ R + P ∧
        l.g s R ≤ l.g s (q • outer x) + ε ∧
        ∀ t, dist t s ≤ δ → l.g t P ≤ ε := by
  choose R P hR hP pplus dom near small using l.aim u hx q hε
  let U (s : ℍ) :=
    {t | l.g t (R s) < l.g t (q • outer x) + ε} ∩ {t | l.g t (P s) < ε}
  have ho (s) : IsOpen (U s) := by
    unfold U
    exact (isOpen_lt (l.continuous_g _) ((l.continuous_g _).add continuous_const)).inter
      (isOpen_lt (l.continuous_g _) continuous_const)
  obtain ⟨δ, hδ, hd⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall 0 B) ho
    (fun s _ => Set.mem_iUnion.mpr ⟨s, near s, small s⟩)
  refine ⟨δ/2, by positivity, fun s hs => ?_⟩
  obtain ⟨v, hv⟩ := hd s (by simpa)
  exact ⟨_, _, hR v, hP v, pplus v, dom v, (hv (Metric.mem_ball_self hδ)).1.le,
    fun t ht => (hv (Metric.mem_ball.mpr (ht.trans_lt (half_lt_self hδ)))).2.le⟩

end OAI.NumberTheory.BSD.C13.Lamp

end
end

namespace OAI.NumberTheory.BSD

/-- Secant bound, including along negative steps. -/
public theorem WideConvex.secant {J : Scope} {d : Width → ℝ} (h : WideConvex J d)
    {b v : Width} (hb : GoodWidthIn J b) (hv : EStep J v ∨ EStep J (-v)) (n : ℕ) :
    n * (d (b + v) - d b) ≤ d (b + n • v) - d b := by
  have cv (k : ℕ) :
      2 * d (b + (k+1) • v) ≤ d (b + k • v) + d (b + (k+1+1) • v) := by
    simp only [add_smul, one_smul, ← add_assoc]
    rcases hv with hp | hp
    · exact h (hb.add (hp.good.nsmul k)) hp
    · have hp' : GoodWidthIn J v := by simpa using hp.good.neg
      have hc := h (((hb.add (hp'.nsmul k)).add hp').add hp') hp
      rw [add_neg_cancel_right, add_neg_cancel_right] at hc
      rw [add_comm (d _)]
      exact hc
  simpa only [one_smul, zero_smul, add_zero] using
    C13.convex_ray (fun k => d (b + k • v)) cv n

end OAI.NumberTheory.BSD

noncomputable section

open Filter
open scoped Quaternion ComplexOrder Topology

namespace OAI.NumberTheory.BSD.C13.Lamp

@[expose] public section

/-- Ability to estimate `grade` (a portion of the degree), with the quaternions
localized near `s`. `T` is a fixed overhead; estimates apply whenever the input
twist plus overhead is dominated by a reference twist `R` plus a PSD twist `P`. -/
def Paid (l : Lamp) (T : Width) (diam : ℝ) (s : ℍ) (m r : ℝ) (grade : Width → ℝ) :=
  ∃ C : ℝ, ∀ ⦃v R P : Width⦄,
    GoodWidthIn l.scope v →
    GoodWidthIn l.refs R →
    GoodWidthIn l.scope P →
    0 ≤ P →
    T + v ≤ R + P →
    ∀ c : ℝ, (∀ t, dist t s ≤ diam → l.g t P ≤ c) →
    grade v ≤ C + c * r + l.g 0 R * m

/-- Scalar hypotheses. For the grade estimates, even the ambient weights
`r` may change with base `b`. -/
structure Balanced (l : Lamp) (d : Width → ℝ)
    {n : ℕ → ℕ} (diam : ℕ → ℝ) (pt : ∀ k, Fin (n k) → ℍ)
    (m : ∀ k, Fin (n k) → ℝ) : Prop where
  uniform : Uniform l.scope .E
  convex : WideConvex l.scope d
  fine : Tendsto diam atTop (𝓝 0)
  bounded : ∃ B, ∀ k i, ‖pt k i‖ ≤ B
  nonneg : ∀ k i, 0 ≤ m k i
  total : ∃ a, ∀ k, ∑ i, m k i = a
  grades {b} (hb : GoodWidthIn l.scope b) :
    ∃ T : Width, GoodWidthIn l.scope T ∧ 0 ≤ T ∧
    ∃ rank : ℝ, ∀ k, ∃ (r : Fin (n k) → ℝ) (grade : Fin (n k) → Width → ℝ),
      ∑ i, r i = rank ∧
      (∀ v, GoodWidthIn l.scope v → ∑ i, grade i v = d (b + v)) ∧
      ∀ i, l.Paid T (diam k) (pt k i) (m k i) (r i) (grade i)

end

variable {l : Lamp}

/-- One cell. The choice of reference twist depends only on the square and
the cell, not on how far we go. -/
lemma Paid.bound {T v : Width} (hT : GoodWidthIn l.scope T) (hT0 : 0 ≤ T)
    (hv : GoodWidthIn l.scope v) {diam : ℝ} {s : ℍ} {m r : ℝ} {grade : Width → ℝ}
    (h : l.Paid T diam s m r grade) (hm : 0 ≤ m)
    {ε : ℝ} {R P : Width} (hR : GoodWidthIn l.refs R) (hP : GoodWidthIn l.scope P)
    (hP0 : 0 ≤ P) (dom : v ≤ R + P) (near : l.g s R ≤ l.g s v + ε)
    (small : ∀ t, dist t s ≤ diam → l.g t P ≤ ε) :
    ∃ A : ℝ, ∀ n : ℕ, grade (n • v) ≤ A + n * (l.g s v * m + ε * (m + r)) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨K, hK⟩ := ((isCompact_closedBall s diam).image (l.continuous_g T)).bddAbove
  refine ⟨C + K * r, fun n => ?_⟩
  have dm : T + n • v ≤ n • R + (T + n • P) := by
    rw [add_left_comm (n • R), ← smul_add]
    exact add_le_add_right (nsmul_le_nsmul_right dom _) _
  have cap (t : ℍ) (ht : dist t s ≤ diam) : l.g t (T + n • P) ≤ K + n * ε := by
    rw [map_add, map_nsmul, nsmul_eq_mul]
    exact add_le_add (hK ⟨t, ht, rfl⟩)
      (mul_le_mul_of_nonneg_left (small t ht) (Nat.cast_nonneg _))
  apply (h (hv.nsmul _) (hR.nsmul _) (hT.add (hP.nsmul _))
      (add_nonneg hT0 (nsmul_nonneg hP0 _)) dm _ cap).trans
  rw [map_nsmul, nsmul_eq_mul, l.g_of_refs 0 s hR.2]
  linear_combination (n : ℝ) * m * near

namespace Balanced

variable {d : Width → ℝ} {n : ℕ → ℕ} {diam : ℕ → ℝ}
  {pt : ∀ k, Fin (n k) → ℍ} {m : ∀ k, Fin (n k) → ℝ}

lemma lower (h : Balanced l d diam pt m)
    {b v : Width} (hb : GoodWidthIn l.scope b)
    (hv : EStep l.scope v ∨ EStep l.scope (-v))
    {α : ℝ} (hα : α < d (b + v) - d b) :
    ∀ᶠ k in atTop, α < ∑ i, l.g (pt k i) v * m k i := by
  obtain ⟨T, hT, hT0, r, grades⟩ := h.grades hb
  obtain ⟨a, ha⟩ := h.total
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨ε, hε, hα'⟩ : ∃ ε > 0, α + ε * (a+r) < d (b + v) - d b := by
    apply (frequently_gt_nhds 0).and_eventually ?_ |>.exists
    exact ((continuous_const.add (continuous_id'.mul continuous_const)).continuousAt
      |>.eventually (gt_mem_nhds <| by simpa using hα))
  have gv : GoodWidthIn l.scope v :=
    hv.elim (fun hp => hp.good) (fun hp => by simpa using hp.good.neg)
  obtain ⟨δ, hδ, foc⟩ : ∃ δ > 0, ∀ s : ℍ, ‖s‖ ≤ B →
      ∃ R P : Width, GoodWidthIn l.refs R ∧ GoodWidthIn l.scope P ∧
        0 ≤ P ∧ v ≤ R + P ∧ l.g s R ≤ l.g s v + ε ∧
        ∀ t, dist t s ≤ δ → l.g t P ≤ ε := by
    rcases hv with ⟨x, q, hx, _, rfl⟩ | ⟨x, q, hx, _, he⟩
    · exact l.focus h.uniform hx q hε B
    · rw [← neg_neg v, he, ← neg_smul]
      exact l.focus h.uniform hx (-q) hε B
  filter_upwards [h.fine.eventually (ge_mem_nhds hδ)] with k hk
  obtain ⟨rk, cost, hrk, total, paid⟩ := grades k
  have cell (i) : ∃ A : ℝ, ∀ p : ℕ, cost i (p • v) ≤
      A + p * (l.g (pt k i) v * m k i + ε * (m k i + rk i)) := by
    obtain ⟨R, P, hR, hP, hP0, dom, near, small⟩ := foc _ (hB k i)
    exact (paid i).bound hT hT0 gv (h.nonneg k i) hR hP hP0 dom near
      (fun t ht => small t (ht.trans hk))
  choose A hA using cell
  apply lt_of_add_lt_add_right
  refine hα'.trans_le (secular_le (c := ∑ i, A i - d b) ?_)
  intro p _
  rw [mul_sub]
  apply sub_le_iff_le_add.mpr
  rw [sub_add_eq_add_sub]
  apply (h.convex.secant hb hv p).trans
  apply sub_le_sub_right
  rw [← total _ (gv.nsmul p)]
  apply (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hA i p)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, ha, hrk]

public theorem tendsto_step (h : Balanced l d diam pt m)
    {b v : Width} (hb : GoodWidthIn l.scope b)
    (hv : EStep l.scope v) :
    Tendsto (fun k => ∑ i, l.g (pt k i) v * m k i) atTop (𝓝 (d (b + v) - d b)) := by
  refine tendsto_order.2 ⟨fun _ hα => h.lower hb (.inl hv) hα, ?_⟩
  intro α hα
  have ha : -α < d (b + v + -v) - d (b + v) := by
    simpa using neg_lt_neg hα
  simpa only [map_neg, neg_mul, Finset.sum_neg_distrib, neg_lt_neg_iff] using
    h.lower (hb.add hv.good) (.inr (by simpa)) ha

end Balanced

end OAI.NumberTheory.BSD.C13.Lamp

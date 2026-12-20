module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Predict
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stable finite rounding on a compact metric space
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset
open scoped Classical BigOperators

/-- Coarse discretization parameters. The numerical margins cover five
rounded factors (and six triangle defects), and up to four operator
changes on each final cell. -/
structure Grid (K : Type) [MetricSpace K] where
  ε : ℝ
  n : ℕ
  pos : 0 < n
  v : Fin n → K
  δ : ℝ
  ρ : ℝ
  hδ : 0 < δ
  small : δ ≤ ε / 20
  hρ : 0 < ρ
  budget : ρ + (n : ℝ)^5 * (4 * (20 * ρ)) ≤ ε
  classify {Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → K) :
    ∃ q : K → Fin n, (∀ x, dist x (v (q x)) ≤ ε / 10) ∧
      (P.avg fun w ↦ mark (∃ y, dist y (f w) ≤ 12*δ ∧ q y ≠ q (f w))) ≤ ρ

variable {K : Type} [MetricSpace K]


private lemma net [CompactSpace K] {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∃ v : Fin n → K, ∀ x, ∃ i, dist x (v i) ≤ r := by
  obtain ⟨s,_,hf,h⟩ := Metric.finite_approx_of_totallyBounded
    (α := K) isCompact_univ.totallyBounded r hr
  let := hf.fintype
  let e := Fintype.equivFin s
  refine ⟨_, fun i ↦ e.symm i, fun x ↦ ?_⟩
  obtain ⟨y,hy,hm⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ x))
  refine ⟨e ⟨y,hy⟩, ?_⟩
  simpa using (Metric.mem_ball.mp hm).le

private lemma classify_aux {ε δ ρ : ℝ} {n b : ℕ}
    [Nonempty (Fin n)] [Nonempty (Fin b)]
    {v : Fin n → K} (cov : ∀ x, ∃ i, dist x (v i) ≤ ε / 20)
    (hb : (n : ℝ) ≤ ρ*b) (hδ : 0 < δ) (hs : b * (25 * δ) ≤ ε / 20)
    {Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → K) :
    ∃ q : K → Fin n, (∀ x, dist x (v (q x)) ≤ ε / 10) ∧
      (P.avg fun w ↦ mark (∃ y, dist y (f w) ≤ 12*δ ∧ q y ≠ q (f w))) ≤ ρ := by
  let r (j : Fin b) := ε / 20 + j.val * (25 * δ)
  let near x i j := |dist x (v i) - r j| ≤ 12*δ
  have count x i : ∑ j, mark (near x i j) ≤ 1 := by
    rw [sum_mark]
    norm_cast
    apply card_le_one.mpr
    simp only [mem_filter_univ]
    have h (j k : Fin b) (hj : near x i j) (hk : near x i k) : ¬ j < k := by
      intro hjk
      have a : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from hjk)
      have a' := mul_le_mul_of_nonneg_right a hδ.le
      have hj' := (abs_le.mp hj).2
      have hk' := (abs_le.mp hk).1
      unfold r at hj' hk'
      linarith only [a',hj',hk',hδ]
    exact fun j hj k hk ↦ le_antisymm (not_lt.mp (h k j hk hj)) (not_lt.mp (h j k hj hk))
  have frac x : 𝔼 j, mark (∃ i, near x i j) ≤ ρ := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity), Fintype.card_fin]
    have a j : mark (∃ i, near x i j) ≤ ∑ i, mark (near x i j) :=
      mark.sum fun ⟨i,h⟩ ↦ ⟨i,mem_univ _,h⟩
    refine le_trans (sum_le_sum fun j _ ↦ a j) ?_
    rw [sum_comm]
    exact (sum_le_sum fun i _ ↦ count x i).trans (by simpa using hb)
  have h := P.mono (fun w ↦ frac (f w))
  rw [P.expect, P.const] at h
  obtain ⟨j,_,hj⟩ := exists_le_of_expect_le univ_nonempty h
  let ball x i := dist x (v i) ≤ r j
  refine ⟨fun x ↦ Classical.epsilon (ball x), fun x ↦ ?_, le_trans (P.mono ?_) hj⟩
  · have a : ∃ i, ball x i :=
      let ⟨i,hi⟩ := cov x; ⟨i, hi.trans (le_add_of_nonneg_right (by positivity))⟩
    have hr : r j ≤ ε / 10 := by
      have h : j.val * (25 * δ) ≤ ε / 20 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by positivity)) hs
      unfold r; linarith only [h]
    exact le_trans (Classical.epsilon_spec a) hr
  intro w
  refine mark.mono fun ⟨y, hy, hne⟩ ↦ ?_
  by_contra! hnone
  apply hne
  apply congrArg Classical.epsilon
  funext i
  apply propext
  unfold ball
  have ha := abs_le.mp ((abs_dist_sub_le y (f w) (v i)).trans hy)
  constructor <;> intro h <;> by_contra! h'
  all_goals exact hnone i (abs_le.mpr ⟨by linarith only [h,h',ha], by linarith only [h,h',ha]⟩)

lemma Grid.exists_grid [CompactSpace K] [Nonempty K] {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Grid K, g.ε = ε := by
  have he : 0 < ε / 20 := by positivity
  obtain ⟨n,v,cov⟩ := net (K := K) he
  obtain ⟨i,_⟩ := cov (Classical.ofNonempty)
  have hn : 0 < n := i.pos
  obtain ⟨ρ,hρ,h⟩ := (Tiny.mul (1 + (n : ℝ)^5 * 80) hε).pick
  obtain ⟨b,hb⟩ := exists_nat_gt (n / ρ)
  have bp : (0:ℝ) < b := lt_of_le_of_lt (by positivity) hb
  obtain ⟨δ,hδ,hs,hb'⟩ := ((Tiny.le he).and (Tiny.mul (b * 25) he)).pick
  have : Nonempty (Fin n) := ⟨i⟩
  have : Nonempty (Fin b) := ⟨⟨0, Nat.cast_pos.mp bp⟩⟩
  rw [mul_assoc] at hb'
  have hc : (n : ℝ) ≤ ρ * b := (div_le_iff₀' hρ).mp hb.le
  exact ⟨⟨ε, n, hn, v, δ, ρ, hδ, hs, hρ, by linarith only [h],
    fun P f ↦ classify_aux cov hc hδ hb' P f⟩, rfl⟩


class Bi (K : Type) [MetricSpace K] [Group K] : Prop where
  left (a b c : K) : dist (a*b) (a*c) = dist b c
  right (a b c : K) : dist (a*c) (b*c) = dist a b

variable [Group K] [Bi K]

namespace Bi

lemma inv (a b : K) : dist a⁻¹ b⁻¹ = dist a b := by
  rw [← left a, ← right _ _ b, mul_inv_cancel, one_mul, inv_mul_cancel_right, dist_comm]

lemma mul {a b c d : K} {x y : ℝ} (h₁ : dist a b ≤ x) (h₂ : dist c d ≤ y) :
    dist (a*c) (b*d) ≤ x+y := by
  apply le_trans (dist_triangle _ (b*c) _)
  rw [right,left]
  exact add_le_add h₁ h₂

/-- Metric consequence of the three readout tests. -/
lemma glue {a a' b b' c c' u v g : K} {δ : ℝ}
    (h : dist (c*v) (u*c') ≤ 2*δ)
    (h₁ : dist (a*c) (g*b) ≤ 2*δ)
    (h₂ : dist (a'*c') (g*b') ≤ 2*δ) :
    dist (a*u*a'⁻¹) (g*(b*v*b'⁻¹)*g⁻¹) ≤ 6*δ := by
  let m := (a*c) * v * (a'*c')⁻¹
  rw [show 6*δ = 2*δ + (2*δ + 2*δ) by ring]
  refine (dist_triangle _ m _).trans (add_le_add ?_ ?_)
  · rw [show a*u*a'⁻¹ = a*(u*c')*(a'*c')⁻¹ by group]
    unfold m
    rw [right, mul_assoc a c, left, dist_comm]
    exact h
  · rw [show g*(b*v*b'⁻¹)*g⁻¹ = (g*b)*v*(g*b')⁻¹ by group]
    exact mul (by rw [right]; exact h₁) (by rw [inv]; exact h₂)

/-- Two samples obeying the same transport relation. -/
lemma jump {a b a' b' g : K} {δ : ℝ}
    (h : dist a (g*b*g⁻¹) ≤ 6*δ)
    (h' : dist a' (g*b'*g⁻¹) ≤ 6*δ) :
    (a = a' → dist b b' ≤ 12*δ) ∧
    (b = b' → dist a a' ≤ 12*δ) := by
  rw [show 12*δ = 6*δ + 6*δ by ring]
  constructor
  · rintro rfl
    rw [← left g, ← right _ _ g⁻¹]
    exact (dist_triangle _ a _).trans (add_le_add (by rw [dist_comm]; exact h) h')
  · rintro rfl
    exact (dist_triangle _ (g*b*g⁻¹) _).trans (add_le_add h (by rw [dist_comm]; exact h'))

end Bi

lemma Grid.decode (g : Grid K) {q : K → Fin g.n}
    (hq : ∀ x, dist x (g.v (q x)) ≤ g.ε / 10)
    {a a' b b' u v : K}
    (h : dist (a*u*a'⁻¹) (b*v*b'⁻¹) ≤ 6*g.δ) :
    dist u ((g.v (q a))⁻¹ * (g.v (q b) * g.v (q v) * (g.v (q b'))⁻¹) * g.v (q a')) ≤ g.ε := by
  rw [← Bi.left a⁻¹, ← Bi.right _ _ a', show a⁻¹ * (a*u*a'⁻¹) * a' = u by group] at h
  have hi (x) : dist x⁻¹ (g.v (q x))⁻¹ ≤ g.ε / 10 := by rw [Bi.inv]; exact hq _
  have err := Bi.mul (Bi.mul (hi a) (Bi.mul (Bi.mul (hq b) (hq v)) (hi b'))) (hq a')
  exact ((dist_triangle ..).trans (add_le_add h err)).trans (by linarith only [g.hδ,g.small])

end OAI.NumberTheory.BSD.RADCOM.C08.Approx

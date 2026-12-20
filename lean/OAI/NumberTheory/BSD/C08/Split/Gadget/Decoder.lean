module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Probability
public import Mathlib.Topology.MetricSpace.IsometricSMul

import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Tactic.Group

/-!
# Classical part of coarse recovery

Propagation, fixing the coarse decoder and fixing a good site as anchor.
We don't need any measurability here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof
open Finset
open scoped BigOperators

variable {K : Type} [MetricSpace K] {ε ξ δ σ : ℝ} {N L : ℕ}

/-- Randomized rounding (with a finite uniform seed). -/
structure Rounding (d : Fin N → K) (mesh δ err : ℝ) where
  seeds : ℕ
  [nonzero : NeZero seeds]
  bucket : Fin seeds → K → Fin N
  close (s x) : dist (d (bucket s x)) x ≤ mesh
  separates {x y} : dist x y ≤ 6*δ →
    𝔼 s, ind (bucket s x ≠ bucket s y) ≤ err

attribute [instance] Rounding.nonzero

/-- Choose the centres before the separation error. -/
theorem rounding (K : Type) [MetricSpace K] [CompactSpace K] [Nonempty K]
    (mesh : ℝ) (hm : 0 < mesh) :
    ∃ N, 0 < N ∧ ∃ d : Fin N → K, ∀ err : ℝ, 0 < err →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ mesh ∧ Nonempty (Rounding d mesh δ err) := by
  classical
  obtain ⟨t, -, fin, cov⟩ := (isCompact_univ (X := K)).finite_cover_balls
    (show 0 < mesh/2 by positivity)
  let := fin.fintype
  let N := Fintype.card t
  let eqv : t ≃ Fin N := Fintype.equivFin t
  let d (i) : K := eqv.symm i
  have net (x) : ∃ i, dist (d i) x ≤ mesh / 2 := by
    obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
    refine ⟨eqv ⟨y, hy⟩, ?_⟩
    rw [dist_comm]
    simpa [d] using (Metric.mem_ball.mp hyx).le
  obtain ⟨i, -⟩ := net (Classical.ofNonempty : K)
  have hN : 0 < N := (Nat.zero_le i.val).trans_lt i.isLt
  refine ⟨N, hN, d, fun err herr => ?_⟩
  obtain ⟨S, hS⟩ := exists_nat_gt (N / err)
  have hS0 : 0 < S := Nat.cast_pos.mp (lt_trans (by positivity) hS)
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS0
  have : NeZero S := ⟨hS0.ne'⟩
  let δ := mesh / (40*S)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, by cash, ?_⟩
  let r (s : Fin S) := mesh / 2 + s.val * (20*δ)
  let cells (s) (x) : Set (Fin N) := {j | dist (d j) x ≤ r s}
  let pick (a : Set (Fin N)) := if h : a.Nonempty then h.choose else i
  let b (s x) := pick (cells s x)
  have close (s x) : dist (d (b s x)) x ≤ mesh := by
    have h : (cells s x).Nonempty := by
      obtain ⟨j, hj⟩ := net x
      exact ⟨j, hj.trans (le_add_of_nonneg_right (by positivity))⟩
    unfold b pick
    rw [dite_eq_left h]
    have hs : (s.val : ℝ) ≤ S := by exact_mod_cast s.isLt.le
    exact (show dist (d h.choose) x ≤ r s from h.choose_spec).trans (by cash)
  refine ⟨{ seeds := S, bucket := b, close := close, separates := ?_ }⟩
  intro x y hxy
  let near (j s) := |dist (d j) x - r s| ≤ 6*δ
  have step (s) : ind (b s x ≠ b s y) ≤ ∑ j, ind (near j s) := by
    by_cases h : ∃ j, near j s
    · obtain ⟨j, hj⟩ := h
      refine le_trans ?_ (single_le_sum (fun _ _ => ind_nonneg _) (mem_univ j))
      rw [ind_pos hj]
      exact ind_le_one _
    push Not at h
    have same : cells s x = cells s y := by
      ext j
      change dist (d j) x ≤ r s ↔ dist (d j) y ≤ r s
      have hj := h j
      unfold near at hj
      constructor <;> intro a <;> cash -zeta only [dist_triangle (d j) x y,
        dist_triangle (d j) y x, dist_comm x y, hj, hxy, a]
    have hb : b s x = b s y := congrArg pick same
    rw [ind_neg (not_not.mpr hb)]
    exact sum_nonneg fun _ _ => ind_nonneg _
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (sum_le_sum (fun s _ => step s)).trans ?_
  rw [sum_comm]
  have clash {j s u} (h : s < u) (hs : near j s) (hu : near j u) : False := by
    have : (s.val : ℝ) + 1 ≤ u.val := by exact_mod_cast (show s.val + 1 ≤ u.val from h)
    unfold near r at hs hu
    cash -zeta only [this, hs, hu, hd]
  calc
    _ ≤ ∑ _ : Fin N, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      unfold ind
      rw [sum_ite_zero]
      · split <;> norm_num
      · intro s _ u _ hs hu
        exact le_antisymm (not_lt.mp fun h => clash h hu hs)
          (not_lt.mp fun h => clash h hs hu)
    _ ≤ _ := by
      simpa using ((div_lt_iff₀' herr).mp hS).le

variable [Group K]

def predict (g a b d : K) : K := g⁻¹ * (a*b⁻¹) * g * d

section geometry
variable [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]

private lemma mul_close {a b c d : K} {x y : ℝ} (h : dist a c ≤ x) (g : dist b d ≤ y) :
    dist (a*b) (c*d) ≤ x+y := by
  refine (dist_triangle _ (c*b) _).trans ?_
  rw [dist_mul_right, dist_mul_left]
  exact add_le_add h g

private lemma inv_close {a b : K} {x : ℝ} (h : dist a b ≤ x) :
    dist a⁻¹ b⁻¹ ≤ x := by rwa [dist_inv_inv]

/-- On graph edges with compatible values, the prediction is close to the true link value.
The two prescribed internal-edge values agree. -/
lemma predict_close {a b c d g ai aj bi bj h u : K}
    (ha : dist a (ai⁻¹*h) ≤ δ) (hb : dist b (bi⁻¹*h) ≤ δ)
    (hc : dist c (aj⁻¹*u) ≤ δ) (hd : dist d (bj⁻¹*u) ≤ δ)
    (hg : dist g (ai⁻¹*aj) ≤ δ) (hg' : dist g (bi⁻¹*bj) ≤ δ) :
    dist (predict g a b d) c ≤ 6*δ := by
  have H := mul_close (mul_close
    (mul_close (inv_close hg) (mul_close ha (inv_close hb))) hg') hd
  rw [show (ai⁻¹*aj)⁻¹ * (ai⁻¹*h*(bi⁻¹*h)⁻¹) * (bi⁻¹*bj) * (bj⁻¹*u) = aj⁻¹*u by group] at H
  unfold predict
  refine (dist_triangle _ (aj⁻¹*u) _).trans ?_
  rw [dist_comm _ c]
  cash only [H, hc]

/-- Final test: reading the U→V value from four link buckets. -/
lemma return_close (hε : 0 < ε) (hδ : δ ≤ ε/20)
    (f : K → K) (hf : ∀ x, dist (f x) x ≤ ε/20)
    {a b c d z aj bj h u v : K}
    (ha : dist a (aj⁻¹*u) ≤ δ) (hb : dist b (aj⁻¹*h) ≤ δ)
    (hc : dist c (bj⁻¹*h) ≤ δ) (hd : dist d (bj⁻¹*v) ≤ δ)
    (hz : dist z (u⁻¹*v) ≤ δ) :
    dist ((f a)⁻¹ * f b * (f c)⁻¹ * f d) z < ε := by
  have step {x y} (hxy : dist x y ≤ δ) : dist (f x) y ≤ ε/10 :=
    (dist_triangle _ x _).trans (by cash only [hf x, hxy, hδ])
  have H := mul_close (mul_close
    (mul_close (inv_close (step ha)) (step hb)) (inv_close (step hc))) (step hd)
  rw [show (aj⁻¹*u)⁻¹ * (aj⁻¹*h) * (bj⁻¹*h)⁻¹ * (bj⁻¹*v) = u⁻¹*v by group] at H
  refine (dist_triangle _ (u⁻¹*v) _).trans_lt ?_
  rw [dist_comm _ z]
  cash only [H, hz, hδ, hε]

end geometry

variable {n m D : ℕ}

/-- Two link values observed at a site in the classical model. -/
abbrev Obs (L : ℕ) := Fin L × Fin L

def bad (val : Fin L → K) (δ : ℝ) (l : Fin L) (a b : Obs L) : Prop :=
  ¬ dist (predict (val l) (val a.1) (val a.2) (val b.2)) (val b.1) ≤ 6*δ

def wrong (val : Fin L → K) (bucket : K → Fin N) (g : K) (a b : Obs L) : Prop :=
  bucket (predict g (val a.1) (val a.2) (val b.2)) ≠ bucket (val b.1)

/-- Decoding property of the graph. A common law supplies observations at each site.
The output picks site j and coarse rounding with small average cost
(missing mass × L + probability of wrong bucket prediction). -/
def Decodes (G : Fin D → Matching n m) (val : Fin L → K)
    (d : Fin N → K) (ε ξ δ κ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] (p : Weights X) (y : Fin n → X → Obs L)
    (g : Fin D → Fin m → Fin L),
    (∀ d, 𝔼 k, p.prob (fun x =>
      bad val δ (g d k) (y ((G d).e k).i x) (y ((G d).e k).j x)) ≤ κ) →
    ∀ miss : Fin n → Fin n → ℝ,
    (∀ i j, 0 ≤ miss i j) → (∀ i j, miss i j ≤ 1) → (∀ i, miss i i = 1) →
    (∀ M : Matching n m, 𝔼 k, miss (M.e k).i (M.e k).j ≤ κ) →
    ∃ (j : Fin n) (bucket : K → Fin N) (conj : Fin n → K),
      (∀ x, dist (d (bucket x)) x ≤ ε/20) ∧
      (∃ i, i ≠ j ∧ miss i j ≤ ε) ∧
      𝔼 i, (L * miss i j + p.prob (fun x =>
        wrong val bucket (conj i) (y i x) (y j x))) ≤ ξ

private lemma decodes_of_samples [NeZero L] [NeZero n] [NeZero m]
    {G : Fin D → Matching n m} {val : Fin L → K} {d : Fin N → K}
    {μ τ κ : ℝ} (hτ : 0 < τ)
    (hs : Sparse n m μ)
    (hsamp : Samples G (replica (bad val δ)) μ)
    (r : Rounding d (ε/20) δ τ)
    (hcost : L * (κ + μ) + ((τ + (μ + D * κ) / τ^L) + τ) ≤ min ξ (min ε (1/2))) :
    Decodes G val d ε ξ δ κ := by
  intro X _ p y g hg miss nn le diag matchings
  obtain ⟨c, hc⟩ := hsamp.propagate p y g κ hg hτ
  rw [Fintype.card_fin] at hc
  let B (i j x) := bad val δ (c i j) (y i x) (y j x)
  let W (i j s x) := wrong val (r.bucket s) (val (c i j)) (y i x) (y j x)
  have wrong_avg (i j) : 𝔼 s, p.prob (W i j s) ≤ p.prob (B i j) + τ := by
    conv_rhs => rw [← p.avg_const τ]
    unfold Weights.prob
    rw [← p.avg_add, ← p.avg_expect]
    apply p.avg_mono
    intro x
    by_cases h : B i j x
    · rw [ind_pos h]
      exact expect_le univ_nonempty fun _ _ =>
        (ind_le_one _).trans (le_add_of_nonneg_right hτ.le)
    · rw [ind_neg h, zero_add]
      exact r.separates (not_not.mp h)

  let cost (i j s) := L * miss i j + p.prob (W i j s)
  have avg : 𝔼 j, 𝔼 s, 𝔼 i, cost i j s ≤ min ξ (min ε (1/2)) := by
    calc
      _ = 𝔼 i, 𝔼 j, 𝔼 s, cost i j s := by
        symm
        rw [expect_comm]
        exact expect_congr rfl fun _ _ => expect_comm ..
      _ ≤ 𝔼 i, 𝔼 j, (L * miss i j + (p.prob (B i j) + τ)) :=
        expect_le_expect fun i _ => expect_le_expect fun j _ => by
          unfold cost
          rw [expect_add_distrib, Fintype.expect_const]
          exact add_le_add le_rfl (wrong_avg i j)
      _ ≤ _ := by
        simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]
        exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
          (pair_le hs miss nn le matchings) (Nat.cast_nonneg L)) (add_le_add hc le_rfl)) hcost

  obtain ⟨j, -, hj⟩ := exists_le_of_expect_le univ_nonempty avg
  obtain ⟨s, -, h⟩ := exists_le_of_expect_le univ_nonempty hj
  refine ⟨j, r.bucket s, fun i => val (c i j), r.close s, ?_, h.trans (min_le_left ..)⟩
  obtain ⟨i, -, hi⟩ := exists_le_of_expect_le univ_nonempty h
  have hL : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hmiss : miss i j ≤ cost i j s := le_trans
    (le_mul_of_one_le_left (nn i j) hL)
    (le_add_of_nonneg_right (p.prob_nonneg _))
  obtain ⟨_, he, hlt⟩ := (le_min_iff.trans (and_congr_right' le_min_iff)).mp (hmiss.trans hi)
  refine ⟨i, ?_, he⟩
  rintro rfl
  rw [diag] at hlt
  norm_num at hlt

/-- Classical decoder theorem with the required parameter order.
In particular the layer count D and aspect ratio P are chosen before seeing
the alphabet *values*, to permit a uniform choice of the Good7 threshold α. -/
theorem decoder (K : Type) [Group K] [MetricSpace K] [CompactSpace K]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, 0 < N ∧ ∃ d : Fin N → K, ∀ ξ : ℝ, 0 < ξ →
      ∃ δ, 0 < δ ∧ δ ≤ ε/20 ∧
      ∀ L : ℕ, 0 < L →
      ∃ P D : ℕ, 0 < P ∧ 0 < D ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ (n m : ℕ), 0 < m → n = P*m →
      ∀ val : Fin L → K, ∃ G : Fin D → Matching n m, Decodes G val d ε ξ δ κ := by
  obtain ⟨N, hN, d, hd⟩ := rounding K (ε/20) (by positivity)
  refine ⟨N, hN, d, fun ξ hξ => ?_⟩
  let τ := min ξ (min ε (1/2)) / 6
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨δ, δpos, δle, ⟨r⟩⟩ := hd τ hτ
  refine ⟨δ, δpos, δle, fun L hL => ?_⟩
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have : NeZero L := ⟨hL.ne'⟩
  let μ := min (τ * τ^L) (τ / L)
  have μpos : 0 < μ := by unfold μ; positivity
  have μ₁ : μ ≤ τ * τ^L := min_le_left ..
  have μ₂ : μ ≤ τ / L := min_le_right ..
  have μle : μ ≤ 1 := by cash only [hL', μ₂]
  obtain ⟨P, hP, D, hD, existsG⟩ := exists_graph (Fin L → Obs L) μpos μle
  let κ := μ / D
  refine ⟨P, D, hP, hD, κ, by unfold κ; positivity, fun n m hm hn val => ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨(show 0 < n by rw [hn]; positivity).ne'⟩
  obtain ⟨hs, ex⟩ := existsG n m hm hn
  obtain ⟨G, hG⟩ := ex (replica (bad val δ))
  refine ⟨G, decodes_of_samples hτ hs hG r ?_⟩
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have κ₁ : κ ≤ μ := div_le_self μpos.le hD'
  have κ₂ : D * κ = μ := mul_div_cancel₀ _ (by positivity)
  have left : L * (κ + μ) ≤ 2*τ := by cash -zeta only [κ₁, μ₂, hL']
  have right : (μ + D * κ) / τ^L ≤ 2*τ := by
    rw [κ₂, div_le_iff₀ (by positivity)]
    cash -zeta only [μ₁]
  cash only [left, right]

end OAI.NumberTheory.BSD.C08.Split.GadgetProof

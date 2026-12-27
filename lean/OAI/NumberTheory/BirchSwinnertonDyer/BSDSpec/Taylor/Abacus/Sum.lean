module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Euler

/-!
# The count estimator is a computable real given the finite data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open Page FP

def logA (N : ℕ) :=
  Real.log (Real.sqrt (max 1 (N:ℝ)) / (2 * Real.pi))

def part (N a j : ℕ) : ℝ :=
  if j = 0 then a*logA N + Real.log a.factorial
  else if j = 1 then
    -(a : ℝ) * (logA N + harmonic a - Real.eulerMascheroniConstant)
  else (a : ℝ)^j/j * tail a (max 2 j)

def trace (N : ℕ) (c : List ℕ) (p : ℕ) : ℤ :=
  p + (if p ∣ N then 0 else 1) - (c[p]?.getD 0 : ℕ)

def summand (N a j : ℕ) (c : List ℕ) (p k : ℕ) : ℝ :=
  let q : ℕ := p^k
  powerSum (trace N c p) (if p ∣ N then 0 else p) k * (a * Real.log q)^j /
    ((k * q^(a+1) * j.factorial:ℕ):ℝ)

def forecast (N a j X : ℕ) (c : List ℕ) : ℝ :=
  part N a j +
    ∑ p ∈ Finset.range (X+1),
      if Nat.Prime p then
        ∑ k ∈ Finset.Icc 1 X, if p^k ≤ X then summand N a j c p k else 0
      else 0

lemma part_arch (P : Page) (h : 0 < P.N) (a j : ℕ) :
    part P.N a j = P.arch a j := by
  unfold part logA arch A
  rw [max_eq_right (by exact_mod_cast h : 1 ≤ (P.N:ℝ))]
  split
  · rfl
  split
  · rfl
  rw [max_eq_right (by omega)]

def Counts (W : WeierstrassCurve ℤ) (c : List ℕ) (X : ℕ) : Prop :=
  ∀ p : Nat.Primes, p.val ≤ X → c[p.val]?.getD 0 = count W p

lemma forecast_eq (P : Page) (h : 0 < P.N) (a j X : ℕ) {W : WeierstrassCurve ℤ}
    {c : List ℕ} (hc : Counts W c X) :
    forecast P.N a j X c = P.estimate a (fun p => P.traceFromCount p (count W p)) j X := by
  unfold forecast estimate
  rw [part_arch P h,← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx : p.val ≤ X := by simpa using hp
  unfold summand trace
  rw [hc p hx]
  push_cast
  rfl

variable {α : Type} [Code α] {N a j X p k : α → ℕ} {c : α → List ℕ}

@[fun_prop] lemma logA_CR (h : R N) : CR (fun x => logA (N x)) := by
  unfold logA
  refine CR.log (CR.div ?_ (CR.inv ?_ (fun _ => by positivity))) (fun _ => by positivity)
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop

@[fun_prop] lemma part_CR (h : R N) (ha : R a) (hj : R j) :
    CR (fun x => part (N x) (a x) (j x)) := by
  unfold part
  with_reducible_and_instances fun_prop

@[fun_prop] lemma powerSum_R {t d : α → ℤ} (ht : R t) (hd : R d) (hk : R k) :
    R (fun x => powerSum (t x) (d x) (k x)) := by
  refine (R.rec_of_step
    (fun x i => (powerSum (t x) (d x) i, powerSum (t x) (d x) (i+1)))
    (fun x _ v => (v.2,t x*v.2 - d x*v.1)) ?_ ?_ hk (fun x i _ => ?_)).fst
  · with_reducible_and_instances fun_prop
  · simp only [powerSum]
    with_reducible_and_instances fun_prop
  · simp only [powerSum]

@[fun_prop] lemma trace_R (h : R N) (hc : R c) (hp : R p) :
    R (fun x => trace (N x) (c x) (p x)) := by
  unfold trace
  with_reducible_and_instances fun_prop

@[fun_prop] lemma summand_CR (h : R N) (ha : R a) (hj : R j) (hc : R c) (hp : R p) (hk : R k) :
    CR (fun x => summand (N x) (a x) (j x) (c x) (p x) (k x)) := by
  unfold summand
  dsimp only
  with_reducible_and_instances fun_prop

@[fun_prop] lemma forecast_CR (h : R N) (ha : R a) (hj : R j) (hX : R X) (hc : R c) :
    CR (fun x => forecast (N x) (a x) (j x) (X x) (c x)) := by
  unfold forecast
  with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus

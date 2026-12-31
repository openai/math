module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Quote
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Crate

/-!
# Low product quote against fixed reference
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable {ι : Type}

/-- Fresh relative to width: for any schedule of finite exclusions. -/
def Refill (l : Filter ι) (w : ι → Window) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ s : ℝ → Finset Nat.Primes,
  ∀ᶠ i in l, ∃ r : ℝ, 0 < r ∧ Disjoint (w i).s (s r) ∧ c * (w i).mass ∈ Set.Icc r 2

lemma Refill.fresh {w : ι → Window} {l : Filter ι}
    (h : Refill l w) {c : ℝ} (hc : 0 < c) {p : ι → Prop} (hp : ∃ᶠ i in l, p i) :
    ∃ r, 0 < r ∧ ∀ s : Finset Nat.Primes, ∃ i, Disjoint (w i).s s ∧
      c * (w i).mass ∈ Set.Icc r 2 ∧ p i := by
  by_contra! b
  choose! f hf using b
  obtain ⟨i,hi,r,hr,d,bound⟩ := (hp.and_eventually (h c hc f)).exists
  exact hf r hr i d bound hi

variable [R.Coherent] {P : PrimePlaces R} {k : ℕ}

/-- Offers decline against all fixed cuts. -/
def Safe (l : Filter ι) (w : ι → Window) (P : PrimePlaces R) (f : ι → Stair V.Cut k) : Prop :=
  ∀ x, Falling l w (fun i => (w i).offer P (f i) x)

variable {l : Filter ι} {w : ι → Window}
  {f : ι → Stair V.Cut k} {g : ι → Stair T.Cut k}

private lemma paid_quote {m : Stamp R} (hp : P.Valid) (h : m.Sound P)
    (hk : 0 < k) (hw : Refill l w) (hf : Safe l w P f) (hg : Safe l w P g)
    {z : (V.tensor T).Cut} (hz : Paid z) (A : ι → (V.tensor T).Cut) :
    Falling l w (fun i => (w i).ask P (f i) (g i) (A i) z) := by
  intro δ hd
  obtain ⟨ε,he,n,hn,small,tuned⟩ := tune V T k (half_pos hd)
  by_contra! freq
  apply (h.book hp hk V T).crash hz hn he small
  intro x y
  have b : Falling l w (fun i => (w i).bid P (f i) (g i) n x y) :=
    Falling.bid hn (fun _ => hf _) (fun _ => hg _)
  obtain ⟨r,hr,fr⟩ := hw.fresh (by positivity : (0:ℝ) < 2*k)
    (freq.and_eventually (b _ (half_pos hd)))
  refine ⟨r,hr,fun s => ?_⟩
  obtain ⟨i,d,bound,big,low⟩ := fr s
  refine ⟨_, m.sale (w i) (f i) (g i), d.symm, ⟨_,rfl⟩, ?_⟩
  rw [Stamp.Sound.cost_sale]
  refine ⟨bound, le_trans ?_ (h.bid hk _ _ _ (A i) z n x y)⟩
  linarith only [mul_le_mul_of_nonneg_right tuned (w i).mass_nn,big,low]

omit [R.Coherent] in
lemma split_change (hp : P.Valid) (w : Window) {a : ℝ} (ha : 0 ≤ a) (x y z : V.Cut) :
    w.split P a x z ≤ w.split P a x y + a * dist y z * w.mass := by
  rw [Window.split, Window.split, Window.mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_right_comm]
  exact (dist_triangle _ _ _).trans (add_le_add le_rfl
    (split_le hp p (mul_nonneg ha (w.pos p).le) y z))

lemma low_quote [R.IsDense] {m : Stamp R} (hp : P.Valid) (h : m.Sound P)
    (hk : 0 < k) (hw : Refill l w) (hf : Safe l w P f) (hg : Safe l w P g)
    (z : (V.tensor T).Cut) (A : ι → (V.tensor T).Cut) :
    Falling l w (fun i => (w i).ask P (f i) (g i) (A i) z) := by
  apply Falling.close
  intro δ hd
  have a : 0 < ((k+k : ℕ) : ℝ) := by positivity
  obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.mp (IsDense.dense _ z)
    (δ / (2 * (k+k : ℕ))) (by positivity)
  rw [lt_div_iff₀' (by positivity)] at near
  apply (paid_quote hp h hk hw hf hg (z := y) hy A).mono
  refine .of_forall fun i => ?_
  simp only [Window.ask]
  linarith only [split_change hp (w i) a.le (A i) z y,
    mul_le_mul_of_nonneg_right near.le (w i).mass_nn]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

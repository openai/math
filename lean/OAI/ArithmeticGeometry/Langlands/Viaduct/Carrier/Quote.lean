module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Falling
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Bid

/-!
# Tuning quote bounds
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


lemma tune (V T : R.Bundle) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 0 < n ∧
      Trade.noise V T n ≤ ε ∧ 2 * ε * (2*k) ≤ δ := by
  let ε := δ / (2 * (2*k + 1))
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * V.rank * T.rank / ε))
  rw [max_lt_iff, div_lt_iff₀ e] at hn
  have npos : 0 < n := by exact_mod_cast hn.1
  have b : Trade.noise V T n ≤ ε := (div_le_iff₀ hn.1).mpr (by linarith [hn.2])
  refine ⟨ε, e, n, npos, b, ?_⟩
  have : ε * (2 * (2*k + 1)) = δ := div_mul_cancel₀ _ (by positivity)
  linarith


variable {ι : Type} {l : Filter ι} {w : ι → Window}

lemma Falling.average {n : ℕ} (hn : 0 < n) {a : ι → ℕ → ℝ}
    (ha : ∀ j, Falling l w (fun i => a i j)) :
    Falling l w (fun i => avg n (a i)) := by
  intro ε he
  filter_upwards [eventually_all.mpr fun j : Fin n => ha j ε he] with i hi
  exact avg_le hn fun j hj => hi ⟨j,hj⟩

lemma Falling.bid [R.Coherent] {P : PrimePlaces R} {k n : ℕ}
    {f : ι → Stair V.Cut k} {g : ι → Stair T.Cut k}
    {x : ι → ℕ → V.Cut} {y : ι → ℕ → T.Cut}
    (hn : 0 < n)
    (hx : ∀ j, Falling l w (fun i => (w i).offer P (f i) (x i j)))
    (hy : ∀ j, Falling l w (fun i => (w i).offer P (g i) (y i j))) :
    Falling l w (fun i => (w i).bid P (f i) (g i) n (x i) (y i)) :=
  ((average hn hx).scale (rank_nn T)).add ((average hn hy).scale (rank_nn V))

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

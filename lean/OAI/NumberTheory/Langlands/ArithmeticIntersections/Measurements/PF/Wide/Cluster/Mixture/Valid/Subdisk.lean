module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster.Mixture

/-!
If a gauge only uses some of the variables in its cluster, its polydisk
maximum is also the maximum on their disk alone (other variables arbitrary
or fixed to centers).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster.Mixture

variable {N L : Type} {r : Cluster N L} {u : r.Mixture} {E : Finset Nat.Primes} {v : r.Move}

theorem Valid.max_on (h : u.Valid E v) (i σ x) (S : Set r.I)
    (hs : ∀ m, (u.g.Q i).coeff m ≠ 0 → ∀ j ∈ m.support, j ∈ S) :
    (∀ z : r.I → ℂ, (∀ j ∈ S, ‖z j - σ (r.y j x)‖ ≤ u.L j * Real.exp (u.D j σ)) →
      u.value i σ z ≤ u.maximum i σ x) ∧
    ∃ z ∈ u.zone σ x, (∀ j ∉ S, z j = σ (r.y j x)) ∧ u.value i σ z = u.maximum i σ x := by
  classical
  let z' (z : r.I → ℂ) (j) := if j ∈ S then z j else σ (r.y j x)
  have hz' z (hz : ∀ j ∈ S, ‖z j - σ (r.y j x)‖ ≤ u.L j * Real.exp (u.D j σ)) :
      z' z ∈ u.zone σ x := by
    intro j
    by_cases hj : j ∈ S
    · simpa [z', hj] using hz j hj
    · simpa [z', hj] using (h.radius_pos j σ).le
  have eq z : u.value i σ (z' z) = u.value i σ z := by
    simp only [value, MvPolynomial.eval_map]
    exact congrArg norm (MvPolynomial.eval₂_congr _ _ _ fun {j m} hj hn =>
      ite_eq_left (hs m hn j hj))
  constructor
  · exact fun z hz => (h.max_spec i σ x).2 ⟨_, hz' z hz, eq z⟩
  obtain ⟨z, hz, hm⟩ := (h.max_spec i σ x).1
  exact ⟨_, hz' z (fun j _ => hz j), fun j hj => ite_eq_right hj, (eq z).trans hm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster.Mixture

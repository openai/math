module

public import OAI.NumberTheory.Langlands.AG.Grading

/-!
# Triangular systems

For use in projective bundle decompositions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- A system of maps `put j : M → N`, paired antitriangularly with
`get i : N → M`. Indices count up to `r-1`. -/
structure Triangular (r : ℕ) (put : ℕ → M →ₗ[ℚ] N) (get : ℕ → N →ₗ[ℚ] M) : Prop where
  pair {i j : ℕ} (h : i+j < r) (x : M) :
    get i (put j x) = if i+j+1 = r then x else 0

/-- A triangular system that spans (equivalently, detects). -/
structure TriangularBasis (r : ℕ) (put : ℕ → M →ₗ[ℚ] N) (get : ℕ → N →ₗ[ℚ] M) :
    Prop extends Triangular r put get where
  spanning (x : N) : ∃ a : ℕ → M, ∑ j ∈ Finset.range r, put j (a j) = x

variable {r : ℕ} {put : ℕ → M →ₗ[ℚ] N} {get : ℕ → N →ₗ[ℚ] M}

namespace Triangular

lemma get_top (h : Triangular r put get) {i n : ℕ} (hi : i+n+1 = r) (a : ℕ → M) :
    get i (∑ j ∈ Finset.range (n+1), put j (a j)) = a n := by
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    h.pair (by omega), ite_eq_left hi]
  intro j hj
  have := Finset.mem_range.mp hj
  rw [h.pair (by omega), ite_eq_right (by omega)]

lemma moments_inj (h : Triangular r put get) {n : ℕ} (hn : n ≤ r) {a b : ℕ → M}
    (e : ∀ i < r, get i (∑ j ∈ Finset.range n, put j (a j)) =
      get i (∑ j ∈ Finset.range n, put j (b j))) :
    ∀ j < n, a j = b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : r-1-n+n+1 = r := by omega
    have et := e (r-1-n) (by omega)
    rw [h.get_top hi, h.get_top hi] at et
    have el : ∀ j < n, a j = b j := by
      apply ih (by omega)
      intro i hi
      specialize e i hi
      rwa [Finset.sum_range_succ, Finset.sum_range_succ, et, map_add, map_add,
        add_left_inj] at e
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · exact el j hj
    · exact et

lemma injective (h : Triangular r put get) {a b : ℕ → M}
    (e : ∑ j ∈ Finset.range r, put j (a j) = ∑ j ∈ Finset.range r, put j (b j)) :
    ∀ j < r, a j = b j :=
  h.moments_inj le_rfl fun _ _ => by rw [e]

lemma moments_surj (h : Triangular r put get) {n : ℕ} (hn : n ≤ r) (b : ℕ → M)
    (hb : ∀ i, i+n < r → b i = 0) :
    ∃ a : ℕ → M, ∀ i < r, get i (∑ j ∈ Finset.range n, put j (a j)) = b i := by
  induction n generalizing b with
  | zero => exact ⟨0, fun i hi => by simp [hb i (by omega)]⟩
  | succ n ih =>
    let t := b (r-1-n)
    let c i := b i - get i (put n t)
    obtain ⟨a, ha⟩ := ih (by omega) c (by
      intro i hi
      dsimp [c,t]
      rw [h.pair hi]
      split
      · rw [show r-1-n = i by omega, sub_self]
      · rw [hb i (by omega), sub_self])
    refine ⟨fun j => if j = n then t else a j, fun i hi => ?_⟩
    have e :
        ∑ j ∈ Finset.range n, put j (if j = n then t else a j) =
          ∑ j ∈ Finset.range n, put j (a j) :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_range.mp hj).ne]
    dsimp only
    rw [Finset.sum_range_succ, ite_eq_left rfl, e, map_add, ha i hi]
    exact sub_add_cancel _ _

lemma basis_of_detect (h : Triangular r put get)
    (detect : ∀ x y : N, (∀ i < r, get i x = get i y) → x = y) :
    TriangularBasis r put get := by
  refine ⟨h, fun x => ?_⟩
  obtain ⟨a, ha⟩ := h.moments_surj le_rfl (fun i => get i x) (by omega)
  exact ⟨a, detect _ _ ha⟩

end Triangular

namespace TriangularBasis

lemma detect (h : TriangularBasis r put get) {x y : N}
    (e : ∀ i < r, get i x = get i y) : x = y := by
  obtain ⟨a, rfl⟩ := h.spanning x
  obtain ⟨b, rfl⟩ := h.spanning y
  have h' := h.toTriangular.moments_inj le_rfl e
  exact Finset.sum_congr rfl fun j hj => congrArg (put j) (h' j (Finset.mem_range.mp hj))

lemma shorter (h : TriangularBasis r put get) {n : ℕ} (hn : n ≤ r) {x : N}
    (hx : ∀ i, i+n < r → get i x = 0) :
    ∃ a : ℕ → M, ∑ j ∈ Finset.range n, put j (a j) = x := by
  obtain ⟨a, ha⟩ := h.toTriangular.moments_surj hn (fun i => get i x) hx
  exact ⟨a, h.detect ha⟩

end TriangularBasis

/-- Membership compatibility (e.g., grading) of the expansion coefficients. -/
lemma Triangular.coeff_mem (h : Triangular r put get)
    (P : Submodule ℚ N) (Q : ℕ → Submodule ℚ M)
    (hp : ∀ j < r, ∀ x ∈ Q j, put j x ∈ P)
    (hq : ∀ i j, i+j+1 = r → ∀ y ∈ P, get i y ∈ Q j)
    {n : ℕ} (hn : n ≤ r) (a : ℕ → M)
    (ha : ∑ j ∈ Finset.range n, put j (a j) ∈ P) :
    ∀ j < n, a j ∈ Q j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : r-1-n+n+1 = r := by omega
    have ht := hq _ _ hi _ ha
    rw [h.get_top hi] at ht
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · rw [Finset.sum_range_succ] at ha
      exact ih (by omega) ((P.add_mem_iff_left (hp n (by omega) _ ht)).mp ha) j hj
    · exact ht

end OAI.NumberTheory.Langlands.AG

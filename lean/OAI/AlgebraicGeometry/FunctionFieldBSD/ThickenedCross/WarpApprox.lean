module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.WarpSpan

/-!
# Approximating a graph by products

Suppose each slot has a meromorphic subspace in its jet space, satisfying
uniform interpolation modulo jets of bounded pole K. Suppose products of
slot meromorphic elements lie in a given meromorphic subspace V for the
graph. Then proving *equality* (span of products of meromorphic inside the
horizontal lattice = graph-meromorphic inside the graph lattice) reduces
to showing that graph-meromorphic elements of uniformly bounded pole are
in the span.

Idea: thin all margins simultaneously by one step. In this layer all jets
can be obtained as products (linearly), approximating each factor with
precision given by total graph weight.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

open Jet

variable {k S J ι : Type} [Field k] [Fintype J] [Fintype ι]
  {n q : ℕ} (G : Warp J q)
variable {U : J → Submodule k (ι → Jet k S n)} {K : ℤ}
  (interp : ∀ j z, ∃ u ∈ U j, z - u ∈ inside (fun _ => K))

include interp

lemma approx_step {m : ι → ℤ} (hm : ∀ i, K + G.weight ≤ m i) :
    inside (G.merge m) ≤ G.span (fun j => U j ⊓ inside m) ⊔
      inside (G.merge (fun i => m i - 1)) := by
  let t := G.weight.toNat
  have ht : (t : ℤ) = G.weight := Int.toNat_of_nonneg G.weight_nonneg
  rw [← G.span_inside m]
  apply G.span_le
  intro z hz
  choose u hu hx using fun j => interp j (z j)

  have hxm (j) : z j - u j ∈ inside m :=
    inside_mono (fun i => by have := hm i; omega) (hx j)
  have hum (j) : u j ∈ inside m := by
    simpa using (inside m).sub_mem (hz j) (hxm j)
  have hxt (j) : tip m t (z j) = tip m t (u j) := by
    rw [← sub_eq_zero, ← map_sub, tip_eq_zero t (hxm j)]
    exact fun i => (hx j i).mono (by dsimp only; have := hm i; omega)
  have hgt : tip (G.merge m) t (G.graph z - G.graph u) = 0 := by
    rw [map_sub, G.tip_graph t hz, G.tip_graph t hum, funext hxt, sub_self]
  refine Submodule.mem_sup.mpr ⟨G.graph u, G.mem_span (fun j => ⟨hu j, hum j⟩),
    G.graph z - G.graph u, ?_, add_sub_cancel ..⟩
  rw [tip_eq_zero t ((inside _).sub_mem (G.graph_inside hz) (G.graph_inside hum))] at hgt
  intro a
  simpa [merge, mul_sub, Finset.sum_sub_distrib, ht, weight] using hgt a

lemma approx_iter {m : ι → ℤ} (s : ℕ) (hm : ∀ i, K + G.weight + s ≤ m i) :
    inside (G.merge m) ≤ G.span (fun j => U j ⊓ inside m) ⊔
      inside (G.merge (fun i => m i - s)) := by
  induction s with
  | zero =>
    simp only [Nat.cast_zero, sub_zero]
    exact le_sup_right
  | succ s ih =>
    refine (ih (fun i => by have := hm i; omega)).trans (sup_le le_sup_left ?_)
    refine (G.approx_step interp (m := fun i => m i - s)
      (fun i => by have := hm i; omega)).trans ?_
    rw [show (fun i => m i - s - 1) = fun i => m i - (s.succ : ℤ) by funext; omega]
    refine sup_le_sup ?_ le_rfl
    exact G.span_le fun z hz => G.mem_span fun j => ⟨(hz j).1,
      inside_mono (fun i => by omega) (hz j).2⟩

/-- Low-pole generation suffices. -/
theorem span_eq_of_low {V : Submodule k ((J → ι) → Jet k S n)}
    (hprod : ∀ z, (∀ j, z j ∈ U j) → G.graph z ∈ V)
    {b : ℕ} (hb : K + G.weight ≤ b) {m : ι → ℤ} (hm : Margins b m)
    (low : V ⊓ inside (fun _ => G.weight * (K + G.weight + 1)) ≤
      G.span (fun j => U j ⊓ inside m)) :
    G.span (fun j => U j ⊓ inside m) = V ⊓ inside (G.merge m) := by
  have sub : G.span (fun j => U j ⊓ inside m) ≤ V :=
    G.span_le fun z hz => hprod z (fun j => (hz j).1)
  apply le_antisymm (le_inf sub (G.span_le fun z hz => G.graph_inside fun j => (hz j).2))
  let s := ((b : ℤ) - (K + G.weight)).toNat
  have hs : (s : ℤ) = b - (K + G.weight) := Int.toNat_of_nonneg (by omega)
  rintro z ⟨hz, hzm⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp <|
    G.approx_iter interp s (fun i => by have := hm i; omega) hzm
  refine Submodule.add_mem _ hx (low ⟨(V.add_mem_iff_right (sub hx)).mp hz,
    inside_mono (G.merge_hi ?_) hy⟩)
  intro i
  have := hm i
  omega

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.WarpApprox
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Split
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Splitting on a graph

Combine the splittings of each slot. A low-pole meromorphic element on
the graph can be expanded as a sum of scalar multiples of the resulting
columns. But these columns are products, and the scalars are meromorphic
of bounded pole, so can be absorbed in an untwisted slot while staying
inside the final margins.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

open Jet Matrix OAI.NumberTheory.Transcendence.MatrixApprox

variable {k S J ι : Type} [Field k] [Fintype J] [Fintype ι]
  {n q : ℕ}
variable {R : Submodule k (Jet k S n)}
  {U D : J → Submodule k (ι → Jet k S n)}
  {U' D' : Submodule k ((J → ι) → Jet k S n)}

variable [DecidableEq J]
structure Law (G : Warp J q) (R : Submodule k (Jet k S n))
    (U D : J → Submodule k (ι → Jet k S n))
    (U' D' : Submodule k ((J → ι) → Jet k S n)) : Prop where
  pair : ∀ j, DualPair R (U j) (D j)
  pair' : DualPair R U' D'
  graph : ∀ z, (∀ j, z j ∈ U j) → G.graph z ∈ U'
  dual : ∀ z, (∀ j, z j ∈ D j) → G.graph z ∈ D'

namespace Law

variable [DecidableEq ι]
  {G : Warp J q} {C K : ℤ}
  (h : G.Law R U D U' D')
  (s : ∀ j, Split (U j) (D j) C)

def split : Split U' D' (G.weight * C) where
  τ := ∀ j, (s j).τ
  A := piKronecker fun j => (s j).A.map (G.act j)
  B := piKronecker fun j => (s j).B.map (G.act j)
  mul := by
    rw [← piKronecker_mul]
    simp only [← Matrix.map_mul, (s _).mul]
    have he (j) : (1 : Matrix ι ι (Jet k S n)).map (G.act j) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    simp only [he]
    exact piKronecker_one
  col_mem a := h.graph _ (fun j => (s j).col_mem (a j))
  row_mem a := h.dual _ (fun j => (s j).row_mem (a j))
  col_hor a i := by
    rw [← mul_neg]
    exact G.bound_graph (fun j => (s j).col_hor (a j)) i
  row_hor a i := by
    rw [← mul_neg]
    exact G.bound_graph (fun j => (s j).row_hor (a j)) i

include h s

lemma low {m : ι → ℤ} {L : ℤ} (hc : ∀ i, C ≤ m i)
    (hl : ∀ i, G.weight * C + L + C ≤ m i) :
    U' ⊓ inside (fun _ => L) ≤ G.span (fun j => U j ⊓ inside m) := by
  let t := h.split s
  rintro z ⟨hz, hi⟩
  rw [← t.expansion z]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  have hR : t.B.row a ⬝ᵥ z ∈ R := h.pair'.dot _ (t.row_mem a) _ hz
  have hH : (t.B.row a ⬝ᵥ z).Hor (-(G.weight * C) + -L) := t.hor_dot a hi
  refine G.smul_mem_span (z := fun j => (s j).A.col (a j)) ?_ ?_
  · exact fun j => ⟨(s j).col_mem _, fun i => ((s j).col_hor _ i).mono (by have := hc i; omega)⟩
  · exact fun j => ⟨(h.pair j).smul _ hR _ ((s j).col_mem _),
      fun i => (hH.mul ((s j).col_hor _ i)).mono (by have := hl i; omega)⟩

end Law

/-- One sufficient lower bound on b for both graph spanning and interpolation. -/
@[expose]
def threshold (G : Warp J q) (K C : ℤ) : ℤ :=
  let W := G.weight
  max (max (K + C + W) C) (max (W*C + W*(K+C+W+1) + C) (K + W*C))

omit [DecidableEq J] in
lemma weight_ge (G : Warp J q) : 1 ≤ G.weight := by
  obtain ⟨j, _⟩ := G.pivot
  exact (G.scale_ge j).trans (Finset.single_le_sum (f := G.scale)
    (fun i _ => G.scale_nonneg i) (Finset.mem_univ j))

theorem Law.at_threshold [DecidableEq ι]
    {G : Warp J q} {C K : ℤ}
    (h : G.Law R U D U' D')
    (hs : ∀ j, Nonempty (Split (U j) (D j) C)) (hR : ScalarBounds R K)
    {b : ℕ} (hb : G.threshold K C ≤ b)
    {m : ι → ℤ} (hm : Margins b m) :
    G.span (fun j => U j ⊓ inside m) = U' ⊓ inside (G.merge m) ∧
      ∀ z, ∃ y ∈ U', z - y ∈ inside (G.merge m) := by
  simp only [threshold, max_le_iff] at hb
  let s j := (hs j).some
  constructor
  · refine G.span_eq_of_low ?_ h.graph hb.1.1 hm ?_
    · exact fun j => ((s j).interpolates (h.pair j) hR).approximate
    · exact h.low s (fun i => hb.1.2.trans (hm i).1) (fun i => hb.2.1.trans (hm i).1)

  · apply ((h.split s).interpolates h.pair' hR).at_margins
    intro a
    exact hb.2.2.trans <| (le_mul_of_one_le_left (by omega) G.weight_ge).trans <|
      G.merge_lo (fun i => (hm i).1) a

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

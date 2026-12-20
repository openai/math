module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warp
public import Mathlib.LinearAlgebra.Span.Basic
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-!
# Graph spans

Products of unrestricted horizontal lattices span the corresponding graph
lattice, and likewise vertical; this uses an untwisted slot to carry arbitrary
jet scalars. Projection carries spans to spans.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

open Jet

variable {k S J ι : Type} [Field k] [Fintype J] {n q w : ℕ} (G : Warp J q)

/-- k-span of products on a graph. -/
def span (U : J → Submodule k (ι → Jet k S n)) :
    Submodule k ((J → ι) → Jet k S n) :=
  Submodule.span k { v | ∃ z, (∀ j, z j ∈ U j) ∧ G.graph z = v }

def bandSpan (U : J → Submodule k (ι → Band k S n w)) :
    Submodule k ((J → ι) → Band k S n w) :=
  Submodule.span k { v | ∃ z, (∀ j, z j ∈ U j) ∧ G.bandGraph z = v }

variable {m : ι → ℤ} {U : J → Submodule k (ι → Jet k S n)}
variable {z : J → ι → Jet k S n}

lemma mem_span (hz : ∀ j, z j ∈ U j) : G.graph z ∈ G.span U :=
  Submodule.subset_span ⟨_, hz, rfl⟩

lemma span_le {V : Submodule k ((J → ι) → Jet k S n)}
    (h : ∀ z, (∀ j, z j ∈ U j) → G.graph z ∈ V) :
    G.span U ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_, hz, rfl⟩
  exact h _ hz

lemma bandSpan_map_tip (w : ℕ) (h : ∀ j, U j ≤ inside m) :
    G.bandSpan (fun j => (U j).map (tip m w)) =
      (G.span U).map (tip (G.merge m) w) := by
  rw [bandSpan, span, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [Submodule.mem_map] at hz
    choose x hx e using hz
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [G.tip_graph w (fun j => h j (hx j)), funext e]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [G.tip_graph w (fun j => h j (hx j))]
    exact ⟨_, fun j => ⟨_, hx j, rfl⟩, rfl⟩

lemma smul_mem_span {c : Jet k S n} (hz : ∀ j, z j ∈ U j)
    (hc : ∀ j, c • z j ∈ U j) :
    c • G.graph z ∈ G.span U := by
  classical
  obtain ⟨p, hp⟩ := G.pivot
  have eq : c • G.graph z = G.graph (fun j => if j = p then c • z j else z j) := by
    funext a
    rw [graph, Pi.smul_apply, smul_eq_mul, graph]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    rw [ite_eq_left rfl, ← mul_assoc]
    congr 1
    · simp [act, hp]
    · exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [eq]
  exact G.mem_span fun j => by split; exact hc j; exact hz j

open OAI.NumberTheory.Transcendence.MatrixApprox in
lemma graph_single [DecidableEq ι] (a : J → ι) (f : J → Jet k S n) :
    G.graph (fun j => Pi.single (a j) (f j)) =
      Pi.single a (∏ j, G.act j (f j)) := by
  rw [← piKVec_single]
  funext b
  simp [graph, piKVec_apply, Pi.single_apply, apply_ite (G.act _)]

variable [Fintype ι]

lemma span_vertical :
    G.span (fun _ => (vertical : Submodule k (ι → Jet k S n))) = vertical := by
  classical
  apply le_antisymm
  · exact G.span_le fun _ => G.graph_vertical
  intro z hz
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  have h : ∀ j : J, Pi.single (a j) (1 : Jet k S n) ∈ vertical := by
    intro j i
    rw [Pi.single_apply]
    split
    · exact Bound.one
    · exact Bound.zero
  simpa [G.graph_single, ← Pi.single_smul] using
    G.smul_mem_span h (fun j => smul_vertical (hz a) (h j))

lemma bandSpan_vertSide (w : ℕ) (hm : ∀ i, 0 ≤ m i) :
    G.bandSpan (fun _ => (vertSide m w : Submodule k (ι → Band k S n w))) =
      vertSide (G.merge m) w := by
  unfold vertSide
  rw [G.bandSpan_map_tip w (fun _ => vertical_le_inside hm), G.span_vertical]

lemma span_inside (m : ι → ℤ) :
    G.span (fun _ => (inside m : Submodule k (ι → Jet k S n))) =
      inside (G.merge m) := by
  classical
  apply le_antisymm
  · exact G.span_le fun _ => G.graph_inside
  intro z hz
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  have h : ∀ j, Pi.single (a j) (t (-m (a j)) : Jet k S n) ∈ inside m := by
    intro j i
    rw [Pi.single_apply]
    split
    · subst i; exact hor_t
    · exact Bound.zero
  have h' := G.smul_mem_span h (fun j => smul_inside (inside_iff.mp hz a) (h j))
  rw [G.graph_single, ← Pi.single_smul, smul_eq_mul, mul_comm] at h'
  simpa only [G.act_t, ← t_sum, mul_neg, Finset.sum_neg_distrib, merge, ← mul_assoc,
    t_mul, neg_add_cancel, t_zero, one_mul] using h'

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

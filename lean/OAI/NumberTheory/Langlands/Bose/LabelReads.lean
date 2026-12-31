module

public import OAI.NumberTheory.Langlands.Bose.ReadOps
public import OAI.NumberTheory.Langlands.Tensor.WidthDefs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Labels for the function algebra -/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open scoped RealInnerProductSpace

theorem mem_convexHull_of_supp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {t : Finset E} (ht : t.Nonempty)
    {q : E} (h : ∀ z, ⟪z, q⟫ ≤ suppFun t z) :
    q ∈ convexHull ℝ (t : Set E) := by
  by_contra hn
  obtain ⟨f,u,h₁,h₂⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ..) (t.finite_toSet.isCompact_convexHull ℝ).isClosed hn
  obtain ⟨z,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
  apply h₂.not_ge
  refine (h z).trans ?_
  rw [suppFun, dite_eq_left ht]
  exact Finset.sup'_le _ _ fun a ha => (h₁ _ (subset_convexHull _ _ ha)).le

namespace ReadLaw

variable {K L ι κ : Type} [Field K] [Finite ι] [Finite κ]
  {p : Price Space K} {τ b} {s : Back Space K (L → K)} (H : ReadLaw p τ b s)
  {x : Sheet Space (L → K)} {t : Finset Space} {f : L → ι}

include H

theorem label_del' (z : Space) (f : L → ι) :
    Under p s 1 (label z f) := by
  simpa using H.label_del (AlgHom.id K (L → K)) z f

theorem label_self' (z : Space) (f : L → ι) :
    Free p s (label z f) (label z f) := by
  simpa using H.label_self (AlgHom.id K (L → K)) z f

theorem label_hull' (f : L → ι) (x : Sheet Space (L → K)) :
    Convex ℝ {z | Free p s x (label z f)} := by
  simpa using H.label_hull (AlgHom.id K (L → K)) f x

theorem label_compute' {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (f : ∀ i, L → J i) {z : Space} (h : ∀ i, Free p s x (label z (f i))) (g : L → κ)
    (hg : ∀ l l', (∀ i, f i l = f i l') → g l = g l') :
    Free p s x (label z g) := by
  have a := H.label_compute (AlgHom.id K (L → K)) f (z := z) (x := x)
  simp only [AlgHom.coe_id, Sheet.map_id] at a
  exact a h g hg

theorem label_of {z} (h : Free p s x (label z f)) (g : L → κ)
    (hg : ∀ l l', f l = f l' → g l = g l') : Free p s x (label z g) :=
  H.label_compute' (J := fun _ : Unit => ι) (fun _ => f) (fun _ => h) g
    (fun l l' hh => hg l l' (hh ()))

theorem label_read' (z : Space) (f : L → ι) (y : L → K)
    (hy : ∀ l l', f l = f l' → y l = y l')
    (d : ℝ) (hd : ∀ l, τ.charge (y l) ≤ ↑(-d / b)) :
    Reads p b s (label z f) y (aff (z, d)) := by
  simpa using H.label_read (AlgHom.id K (L → K)) z f y hy d hd

theorem labels_del (t : Finset Space) (f : L → ι) : Under p s 1 (labels t f) :=
  Under.del_finset_prod fun _ _ => H.label_del' _ _

theorem label_mem {z} (hz : z ∈ t) (f : L → ι) : Free p s (labels t f) (label z f) :=
  Free.of_mem hz (H.label_self' _ _)

theorem labels_self (t : Finset Space) (f : L → ι) : Free p s (labels t f) (labels t f) :=
  Free.finset_prod fun _ hz => H.label_mem hz _

theorem labels_iff : Free p s x (labels t f) ↔ ∀ z ∈ t, Free p s x (label z f) :=
  ⟨fun h _ hz => h.trans_del (H.labels_del _ _) (H.label_mem hz _),
   fun h => Free.finset_prod h⟩

theorem labels_of (h : Free p s x (labels t f)) (g : L → κ)
    (hg : ∀ l l', f l = f l' → g l = g l') : Free p s x (labels t g) :=
  H.labels_iff.mpr fun _ hz => H.label_of (H.labels_iff.mp h _ hz) g hg

theorem label_of_supp (ht : t.Nonempty) (h : Free p s x (labels t f)) (q : Space)
    (hq : ∀ z, ⟪z, q⟫ ≤ suppFun t z) : Free p s x (label q f) :=
  convexHull_min (fun _ hz => H.labels_iff.mp h _ hz) (H.label_hull' f x)
    (mem_convexHull_of_supp ht hq)

theorem labels_of_supp (ht : t.Nonempty) (h : Free p s x (labels t f))
    (u : Finset Space) (hu : suppFun u ≤ suppFun t) :
    Free p s x (labels u f) := by
  apply H.labels_iff.mpr
  intro q hq
  apply H.label_of_supp ht h q
  intro z
  refine le_trans ?_ (hu z)
  rw [suppFun, dite_eq_left (show u.Nonempty from ⟨_,hq⟩)]
  exact Finset.le_sup' _ hq

theorem labels_read (ht : t.Nonempty) (h : Free p s x (labels t f))
    (y : L → K) (hy : ∀ l l', f l = f l' → y l = y l')
    (d : ℝ) (hd : ∀ l, τ.charge (y l) ≤ ↑(-d / b)) :
    Reads p b s x y (fun z => suppFun t z + d) := by
  have eqn : (fun z => suppFun t z + d) = fun z => t.sup' ht (fun q => aff (q,d) z) := by
    funext z
    rw [suppFun, dite_eq_left ht]
    obtain ⟨q,hq,eq⟩ := Finset.exists_mem_eq_sup' ht (fun q => ⟪z,q⟫)
    apply le_antisymm
    · rw [eq, real_inner_comm]
      exact Finset.le_sup' (fun q => aff (q,d) z) hq
    · refine Finset.sup'_le _ _ fun u hu => ?_
      change ⟪u,z⟫ + d ≤ _
      rw [real_inner_comm]
      exact add_le_add_left (Finset.le_sup' _ hu) _
  rw [eqn]
  exact H.sup' ht fun q hq => (H.labels_iff.mp h q hq).of_reads
    (H.label_read' _ _ _ hy d hd) (H.label_del' _ _)

end ReadLaw
end OAI.NumberTheory.Langlands.Bose

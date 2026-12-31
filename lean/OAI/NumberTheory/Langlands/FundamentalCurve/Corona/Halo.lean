module

public import OAI.NumberTheory.Langlands.ED.Scalar.Space
import OAI.NumberTheory.Langlands.ED.WidthReal

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division]


variable {R : Arith} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Just marked vectors. -/
abbrev Ray (R : Arith) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ∀ {d : Type} [Fintype d], Diagram d R.B → (d → ℂ) →ₗ[ℂ] H

def halo (s : Scalar R) (v : Ray R H) : Submodule ℂ H :=
  (Submodule.span ℂ {u |
    ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B) (x : d → ℂ),
      s.Horizontal A ∧ u = v A x}).topologicalClosure

lemma halo_closed (s : Scalar R) (v : Ray R H) :
    IsClosed (halo s v : Set H) := isClosed_closure

variable {s : Scalar R} {v : Ray R H}
variable {d e : Type} [Fintype d] [Fintype e]
variable {A : Diagram d R.B} {B : Diagram e R.B}

lemma mem_halo (ha : s.Horizontal A) (x) : v A x ∈ halo s v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨d,_,A,x,ha,rfl⟩)

lemma halo_le {M : Submodule ℂ H} (cl : IsClosed (M : Set H))
    (h : ∀ {d : Type} [Fintype d] {A : Diagram d R.B}, s.Horizontal A → ∀ x, v A x ∈ M) :
    halo s v ≤ M := by
  refine Submodule.topologicalClosure_minimal _ ?_ cl
  apply Submodule.span_le.mpr
  rintro _ ⟨_,_,_,_,ha,rfl⟩
  exact h ha _

lemma halo_unique {x y} (hx : x ∈ halo s v) (hy : y ∈ halo s v)
    (h : ∀ {d : Type} [Fintype d] {A : Diagram d R.B},
      s.Horizontal A → ∀ a, ⟪v A a,x⟫_ℂ = ⟪v A a,y⟫_ℂ) :
    x = y := by
  let f := innerSL ℂ (x-y)
  have le : halo s v ≤ LinearMap.ker f.toLinearMap := by
    apply halo_le f.isClosed_ker
    intro d _ A ha a
    change ⟪x-y,v A a⟫_ℂ = 0
    rw [← inner_conj_symm,inner_sub_right,h ha,sub_self,map_zero]
  have e : ⟪x-y,x-y⟫_ℂ = 0 := le ((halo s v).sub_mem hx hy)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp e)

structure Shine (s : Scalar R) (v : Ray R H) : Prop where
  valid : s.Valid
  inner {d e : Type} [Fintype d] [Fintype e] {A : Diagram d R.B} {B : Diagram e R.B} :
    s.Horizontal A → s.Horizontal B → ∀ x y, ⟪v B y,v A x⟫_ℂ = s.pair A B x y

variable [Division.Laws] [PencilExtension.{0}]

namespace Shine

variable (h : Shine s v)
include h

lemma sum {X : Diagram (d ⊕ e) R.B}
    (ha : s.Horizontal A) (hb : s.Horizontal B) (p : s.Product A B X)
    (x) (y) :
    v X (leftRow x + rightRow y) = v A x + v B y := by
  apply halo_unique (mem_halo (ha.product hb p) _)
    ((halo s v).add_mem (mem_halo ha x) (mem_halo hb y))
  intro _ _ _ hc z
  rw [h.inner (ha.product hb p) hc,inner_add_right,h.inner ha hc,h.inner hb hc]
  exact ha.pair_sum h.valid hb p hc x y z

lemma solo (ha : s.Horizontal A) (x : d → GaussRat) :
    v (A.subst (row x)) 1 = v A (GaussRat.toComplex ∘ x) := by
  have f := ha.subst h.valid (row x)
  apply halo_unique (mem_halo (v := v) f _) (mem_halo ha _)
  intro _ _ _ hc z
  rw [h.inner f hc,h.inner ha hc]
  exact ha.pair_row h.valid hc _ _

theorem dense : Dense {u : halo s v |
    ∃ A : Diagram Unit R.B, s.Horizontal A ∧ u.val = v A 1} := by
  let X := {u : halo s v | ∃ A : Diagram Unit R.B, s.Horizontal A ∧ u.val = v A 1}
  have cl : IsClosed (Subtype.val '' closure X) :=
    (halo_closed s v).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
  let D := {u |
    ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B) (x : d → ℂ),
      s.Horizontal A ∧ u = v A x}
  have sub : (halo s v : Set H) ⊆ Subtype.val '' closure X := by
    refine closure_minimal (Set.Subset.trans (b := D) ?_ ?_) cl
    · intro y hy
      induction hy using Submodule.span_induction with
      | mem x h => exact h
      | zero =>
        obtain ⟨A,a⟩ := h.valid.exists_horizontal Unit
        exact ⟨_,_,A,0,a,(map_zero _).symm⟩
      | add _ _ _ _ ih jh =>
        obtain ⟨_,_,_,x,a,rfl⟩ := ih
        obtain ⟨_,_,_,y,b,rfl⟩ := jh
        have p := a.product_cross h.valid b
        exact ⟨_,_,_,_,a.product b p,(h.sum a b p x y).symm⟩
      | smul r _ _ ih =>
        obtain ⟨_,_,A,x,a,rfl⟩ := ih
        exact ⟨_,_,A,r • x,a,(map_smul _ _ _).symm⟩
    · rintro _ ⟨_,_,A,x,a,rfl⟩
      refine GaussRat.denseRange_row.induction_on x
        (cl.preimage (v A).continuous_of_finiteDimensional) (fun y => ?_)
      rw [← h.solo a y]
      have b := a.subst h.valid (row y)
      exact ⟨⟨_,mem_halo b 1⟩,subset_closure ⟨_,b,rfl⟩,rfl⟩
  intro u
  obtain ⟨w,e,k⟩ := sub u.property
  exact (Subtype.ext k : w = u) ▸ e

end Shine
end OAI.NumberTheory.Langlands.FundamentalCurve.Corona

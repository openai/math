module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Loom
public import OAI.NumberTheory.Langlands.Shutter.Cover

/-! Shapes in a rack -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {ι : Type}

namespace Rack
variable (h : Rack X ι)

abbrev Holds (U : Sb X) := ∀ i, (h.ax i).Stable U

lemma holds_top : h.Holds ⊤ := fun _ _ _ _ _ => keeps_top _

section
variable {α : ι → Type} [∀ i, Fintype (α i)] (s : ∀ i, Stencil (h.width i) (α i))

lemma compatible : Facets.Compatible (fun i => (h.ax i).tiles (s i)) := by
  intro i j a b
  by_cases n : i = j
  · subst j
    exact ((h.ax i).tiles (s i)).cohere a b
  exact ((h.cross n).tiles (s i) a).tiles (s j) b

variable [Finite ι]

def facets : Facets X (∀ i, α i) := (h.compatible s).product

lemma part (j) : (h.facets s).part j =
    h.shape (fun i => (s i).pt (j i)) (fun i => (s i).d (j i)) := rfl

lemma holds {U} (k : h.Holds U) : (h.facets s).Holds U :=
  (h.compatible s).holds fun i => k i (s i)

end

variable [Fintype ι]

def share (z : ι → ℝ) := ∏ i, (h.ax i).rel (z i)

lemma rank_inf {U} (k : h.Holds U) (P z) :
    rk (h.shape P z ⊓ U) = h.share z * rk U := by
  classical
  rw [shape,← Finset.inf_univ_eq_iInf,share]
  induction Finset.univ (α:=ι) using Finset.induction_on with
  | empty => rw [Finset.inf_empty,top_inf_eq,Finset.prod_empty,one_mul]
  | @insert i s n ih =>
    have t : (h.ax i).Stable (s.inf fun j => (h.ax j).pkt (P j) (z j)) := by
      rw [Finset.inf_eq_iInf]
      exact stable_iInf fun j => stable_iInf fun m =>
        h.cross (ne_of_mem_of_not_mem m n).symm ..
    rw [Finset.inf_insert,Finset.prod_insert n,inf_assoc,(t.inf (k i)).share,ih,mul_assoc]

lemma rank (P z) : rk (h.shape P z) = h.share z * rk (⊤ : Sb X) := by
  simpa using h.rank_inf h.holds_top P z

lemma share_eq (z : ι → ℝ) (l : ∀ i, z i ∈ Set.Icc 0 (h.width i)) :
    h.share z = (∏ i, z i) / ∏ i, h.width i := by
  rw [share,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rel,(h.ax i).clip_eq (l i).1 (l i).2]

end Rack

variable (v : Loom X ι)

lemma Loom.holds_age (u) : v.Holds (v.base.age u) :=
  fun i => (v.fit i).age _

lemma Loom.foot_rank [Fintype ι] (u P y) :
    rk (v.foot u P y) = v.share y * rk (v.base.age u) :=
  v.rank_inf (v.holds_age u) ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp

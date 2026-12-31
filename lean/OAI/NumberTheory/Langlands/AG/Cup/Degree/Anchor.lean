module

public import OAI.NumberTheory.Langlands.AG.Cup.Base

import OAI.NumberTheory.Langlands.AG.Cup.Use
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Cup.Slim

/-!
# Extending mass to stage images
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace Cup

open Space GD

namespace Degree

variable {k : Type} [Field k]
variable {O X Y Z : Space k} {G : GD O} {H : GD X} {d : ℤ} {f : X ⟶ O}

/-- An admissible image. -/
structure Anchor (G : GD O) (d : ℤ) (f : X ⟶ O) where
  space : Space k
  i : space ⟶ O
  thin : Thin G d i
  a : X ⟶ space
  eq : a ≫ i = f
  proper : PQPProper a

variable [ChartDimAPI k]

lemma anchor (ho : Charted O) (h : Stage G H f) (hd : DimLE X d) :
    Nonempty (Anchor G d f) := by
  obtain ⟨_,_,t,_,a,e⟩ := h.thin_image ho hd
  exact ⟨_,_,t,a,e,proper_of_factor h.proper t.closed.mono e⟩

private lemma unionThin (ho : Charted O) {i : X ⟶ O} {j : Y ⟶ O}
    (ti : Thin G d i) (tj : Thin G d j) :
    ∃ (Z : Space k) (m : Z ⟶ O), Thin G d m ∧
      Set.range (ptMap i) ∪ Set.range (ptMap j) ⊆ Set.range (ptMap m) := by
  have hc := ti.closed.pt.isClosed_range.union tj.closed.pt.isClosed_range
  have s := (Slim.range ti.charted ho ti.dim i).union (Slim.range tj.charted ho tj.dim j)
  refine ⟨_,_,⟨ho.red hc.isLocallyClosed,s.dim_red ho hc,ho.red_closed hc,?_⟩,
    (range_red _).ge⟩
  rw [range_red]
  exact ti.stable.union tj.stable

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] {μ : Degree G d}

open Classical in
def broad (μ : Degree G d) : Degree G d where
  mass f := if h : Nonempty (Anchor G d f) then
    (μ.mass h.some.i).comp (ECy.push h.some.a)
  else 0

namespace Valid

variable [ECyAPI k] (h : μ.Valid)
include h

private lemma enlarge (b : Anchor G d f) {m : Z ⟶ O} (t : Thin G d m)
    (sub : Set.range (ptMap b.i) ⊆ Set.range (ptMap m)) (z : ECy X d) :
    ∃ r : X ⟶ Z, r ≫ m = f ∧
      μ.mass m (ECy.push r z) = μ.mass b.i (ECy.push b.a z) := by
  obtain ⟨u,e⟩ := t.closed.exists_lift b.thin.charted.reduced _ sub
  have c : ClosedImm u := ClosedImm.of_comp (e.symm ▸ b.thin.closed) (.of_closedImm t.charted h.charted t.closed : PQPProper _).separated
  refine ⟨b.a ≫ u, by rw [Category.assoc,e,b.eq],?_⟩
  rw [ECy.push_comp b.proper (.of_closedImm b.thin.charted t.charted c),
    h.push t u c (e.symm ▸ b.thin),e]

lemma broad_eq (a : Anchor G d f) (z : ECy X d) :
    μ.broad.mass f z = μ.mass a.i (ECy.push a.a z) := by
  have n := Nonempty.intro a
  simp only [broad,dite_eq_left n,LinearMap.comp_apply]
  obtain ⟨Z,m,t,s⟩ := unionThin h.charted n.some.thin a.thin
  obtain ⟨_,e,r⟩ := h.enlarge n.some t (Set.subset_union_left.trans s) z
  obtain ⟨_,e',r'⟩ := h.enlarge a t (Set.subset_union_right.trans s) z
  have := t.closed.mono
  rw [← r, ← r', (cancel_mono m).1 (e.trans e'.symm)]

lemma broad_thin (t : Thin G d f) :
    μ.broad.mass f = μ.mass f := by
  ext z
  exact (h.broad_eq ⟨X,f,t,𝟙 _,Category.id_comp _,.of_isIso _⟩ z).trans
    (congrArg _ (ECy.push_id z))

lemma broad_push (hx : Stage G H f) (hd : DimLE X d)
    {g : Y ⟶ X} (hg : PQPProper g) (z : ECy Y d) :
    μ.broad.mass f (ECy.push g z) = μ.broad.mass (g ≫ f) z := by
  obtain ⟨a⟩ := anchor h.charted hx hd
  rw [h.broad_eq a, ← ECy.push_comp hg a.proper]
  exact (h.broad_eq ⟨_,_,a.thin,g ≫ a.a,
    by rw [Category.assoc,a.eq],hg.comp a.proper⟩ z).symm

lemma broad_nonneg (hx : Stage G H f) (hd : DimLE X d)
    {z : ECy X d} (hz : z.Effective) :
    0 ≤ μ.broad.mass f z := by
  obtain ⟨a⟩ := anchor h.charted hx hd
  rw [h.broad_eq a]
  exact h.nonneg a.thin (hz.push a.thin.charted hx.charted a.proper a.thin.dim hd)

end Valid
end Degree
end Cup
end OAI.NumberTheory.Langlands.AG

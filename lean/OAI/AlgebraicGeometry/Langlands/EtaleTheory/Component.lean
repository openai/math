module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ComponentTrace
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
import OAI.NumberTheory.Langlands.AG.NoetherianConnected
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-!
# Component support of the trace

If there is a locally constant finite labelling of points with `f`
sending each label away from itself, the trace of pullback by `f` is
zero. Use indicators on the coefficients to partition cohomology.
Application to the étale input `ComponentTrace`, labelling by the
components of the variety before extension of scalars.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space

set_option autoImplicit false

attribute [local instance] etaleCohomology

namespace Cut

variable [Concrete]
variable {X : Spc}
variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]
  (w : X.Pt → I) (hw : Continuous w) (a : I)

include hw

private def cut (F : Sh etale X) : F.Hom F where
  pt p := if w p.loc = a then .id _ else 0
  mem {U} {u} {s} h := by
    refine F.mem_local _ fun p => ?_
    let t (q : etale.Pt U) := w (q.map u).loc
    obtain ⟨V,v,hv,he,hp⟩ := (p.near_iff_loc {q | t q = t p}).mpr (by
      simp only [t,Site.Pt.loc_map]
      exact ⟨_,((hw.comp (continuous_ptMap u)).continuousAt
        ((isOpen_discrete {_}).mem_nhds rfl)),Set.Subset.refl _⟩)
    refine ⟨V,v,hv,?_,hp⟩
    change ∀ q : etale.Pt V, t (q.map v) = t p at he
    by_cases e : t p = a
    · have ht (q : etale.Pt V) : w ((q.map v).map u).loc = a := (he q).trans e
      simp only [ht, ite_true]
      exact F.mem_pull h v
    · have ht (q : etale.Pt V) : w ((q.map v).map u).loc ≠ a :=
        fun u => e ((he q).symm.trans u)
      simp only [ite_eq_right (ht _)]
      exact F.zero_mem _

variable {l : ℕ} (A : Adic l etale X)

private def e : A.Hom A where
  app _ := cut w hw a _
  comm _ := by
    ext p x
    by_cases h : w p.loc = a <;> simp [cut,h]

private lemma idem : (e w hw a A).comp (e w hw a A) = e w hw a A := by
  ext n p x
  by_cases h : w p.loc = a <;> simp [e,cut,h]

private lemma off (f : X ⟶ X) (hf : ∀ x, w (ptMap f x) ≠ w x) :
    (e w hw a (A.pull f)).comp ((e w hw a A).pull f) = 0 := by
  ext n p x
  change ((if w p.loc = a then AddMonoidHom.id _ else 0)
    ((if w (p.map f).loc = a then AddMonoidHom.id _ else 0) x)) = 0
  rw [p.loc_map]
  by_cases h : w p.loc = a
  · simp [h, show w (ptMap f p.loc) ≠ a by rw [← h]; apply hf]
  · simp [h]

private lemma total [Fintype I] : ∑ a, e w hw a A = A.id := by
  ext n p x
  let ev : A.Hom A →+ (A.obj n).pt p := {
    toFun := fun z => (z.app n).pt p x
    map_zero' := rfl
    map_add' _ _ := rfl }
  change ev (∑ a, e w hw a A) = x
  rw [map_sum, Finset.sum_eq_single_of_mem (w p.loc) (Finset.mem_univ _)]
  · simp [ev,e,cut]
  · intro a _ h
    simp [ev,e,cut,Ne.symm h]


variable (l) [Fact l.Prime] (i : ℕ)

omit hw in
private def op :
    (Adic.unit l etale X).Hom (Adic.unit l etale X) →+
      Module.End ℚ_[l] (Cohomology.space l i X) where
  toFun z := (z.H i).Q
  map_zero' := by erw [Adic.Hom.zero_H, Tower.Hom.zero_Q]
  map_add' z y := by erw [Adic.Hom.add_H, Tower.Hom.add_Q]

omit hw [Concrete] in
private lemma op_id : op l i (Adic.unit l etale X).id = 1 := by
  simp only [op, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  erw [Adic.id_H, Tower.id_Q]
  rfl

omit hw [Concrete] in
private lemma op_comp (z y : (Adic.unit l etale X).Hom (Adic.unit l etale X)) :
    op l i (z.comp y) = op l i z * op l i y := by
  simp only [op, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  erw [Adic.Hom.comp_H, Tower.Hom.comp_Q]
  rfl

omit hw [Concrete] in
private lemma op_pull (f : X ⟶ X) (z : (Adic.unit l etale X).Hom (Adic.unit l etale X)) :
    Cohomology.act l i f * op l i z = op l i (z.pull f) * Cohomology.act l i f := by
  have := congrArg Tower.Hom.Q (z.pullH f i)
  rw [Tower.Hom.comp_Q, Tower.Hom.comp_Q] at this
  exact this


set_option backward.isDefEq.respectTransparency.types false in
omit [DecidableEq I] in
lemma trace_zero [Finite I] (f : X ⟶ X) (hf : ∀ x, w (ptMap f x) ≠ w x) :
    LinearMap.trace _ _ (Cohomology.act l i f) = 0 := by
  classical
  let := Fintype.ofFinite I
  rw [← mul_one (Cohomology.act l i f), ← op_id,
    ← total w hw, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← idem, op_comp, ← mul_assoc, LinearMap.trace_mul_comm, op_pull,
    ← mul_assoc, ← op_comp]
  let T := Adic.unit l etale X
  have h : (e w hw a T).comp ((e w hw a T).pull f) = 0 :=
    off w hw a T f hf
  erw [h, map_zero, zero_mul, map_zero]

end Cut

open Var

public theorem componentTraceOf [Concrete] [FiniteDimensionality] : ComponentTrace where
  vanishes {K} _ _ X l _ i g _ h σ := by
    have := X.fp.locallyFinitePresentation.locallyFiniteType.locNoetherian
    have := X.qcSep
    change X.twistTrace l i (AlgClosure K) g σ = 0
    rw [X.twistTrace_eq]
    let a : X.fiber (AlgClosure K) ⟶ X.obj.left := pb.fst ..
    let w (x) := ConnectedComponents.mk (ptMap a x)
    have hw : Continuous w := ConnectedComponents.continuous_coe.comp (continuous_ptMap _)
    rw [Cut.trace_zero w hw, map_zero]
    intro x hx
    apply h
    refine ⟨ptMap a x, ?_⟩
    rw [← ConnectedComponents.coe_eq_coe.mp hx]
    rw [← ptMap_comp, ← ptMap_comp]
    exact mem_connectedComponent

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

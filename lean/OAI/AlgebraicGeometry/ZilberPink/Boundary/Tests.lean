module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Sparse
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineCover
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Countable families of closure tests

Any Zariski closed subset can be separated by tests in countably many families.
A family closure is intersection over parameters passing on the given set.
We build tests from polynomial families on charts, but make them global closed.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

structure ClosureTest (X : Type) [Var X] where
  Par : Type
  [inst : Var Par]
  set : Set (X × Par)
  zc : ZC set

attribute [instance] ClosureTest.inst

namespace ClosureTest

variable {X : Type} [Var X]

/-- Globalize a test: admit all points outside the chart. -/
private def extend (s : Set X) [Fact (ZLC s)] (op : ZO s) (D : ClosureTest s) :
    ClosureTest X where
  Par := D.Par
  set := (Prod.map Subtype.val id '' D.setᶜ)ᶜ
  zc := (D.zc.compl.image (op.openImm_val.prodMap OpenImm.id)).compl

def cuts (D : ClosureTest X) (S : Set X) (x : X) : Prop :=
  ∃ p, (∀ y ∈ S, (y,p) ∈ D.set) ∧ (x,p) ∉ D.set

private lemma cuts_extend (s : Set X) [Fact (ZLC s)] (op : ZO s) (D : ClosureTest s)
    (S : Set X) (x : s) (h : D.cuts (Subtype.val ⁻¹' S) x) :
    (extend s op D).cuts S x.val := by
  obtain ⟨p,hp,hx⟩ := h
  refine ⟨p,?_, not_not.mpr ⟨(x,p),hx,rfl⟩⟩
  rintro y hy ⟨⟨z,q⟩,hz,h⟩
  change (z.val,q) = (y,p) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact hz (hp z hy)

def separating {ι : Type} (F : ι → ClosureTest X) : Prop :=
  ∀ S : Set X, ZC S → ∀ x ∉ S, ∃ i, (F i).cuts S x

open MvPolynomial

section

variable {n : Type} [Finite n] {f : X → n → ℂ}

private def polynomial (hf : Morph f) (I : Finset (n →₀ ℕ)) : ClosureTest X where
  Par := I → ℂ
  set := {p | ∑ d : I, p.2 d * eval (f p.1) (monomial d.val (1:ℂ)) = 0}
  zc := by
    refine zc_singleton.preimage (Morph.finset_sum _ ?_)
    intro d _
    exact (morph_snd.apply d).mul (Morph.mvPolynomial_eval (hf.comp morph_fst).apply _)

private lemma poly_sep (hf : Imm f) : separating (polynomial hf.morph) := by
  intro S hS x hx
  obtain ⟨p,hx,hy⟩ := hf.sep_poly hS hx
  let c (d : p.support) := p.coeff d.val
  have e (z : X) : (z,c) ∈ (polynomial hf.morph p.support).set ↔ eval (f z) p = 0 := by
    change (∑ d : p.support, c d * eval (f z) (monomial d.val (1:ℂ))) = 0 ↔ _
    simp only [eval_monomial,one_mul]
    rw [eval_eq,← p.support.sum_attach]
    rfl
  exact ⟨p.support,c,fun y h => (e y).mpr (hy y h),fun h => hx ((e x).mp h)⟩

end

lemma exists_separating (X : Type) [Var X] :
    ∃ (ι : Type) (_ : Countable ι) (F : ι → ClosureTest X), separating F := by
  obtain ⟨J,hJ,s,hs,op,aff,cover⟩ := exists_affine_cover X
  have localSep (j : J) :
      ∃ (ι : Type) (_ : Countable ι) (F : ι → ClosureTest (s j)), separating F := by
    have := aff j
    obtain ⟨n,hn,f,hf⟩ := exists_closedImm (X := (s j))
    have : Countable (n →₀ ℕ) := DFunLike.coe_injective.countable
    exact ⟨_,inferInstance,_,poly_sep hf.imm⟩
  choose ι hι D hD using localSep
  refine ⟨Sigma ι,inferInstance,fun ij => extend _ (op ij.1) (D ij.1 ij.2),?_⟩
  intro S hS x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cover.ge (mem_univ x))
  obtain ⟨i,hi⟩ := hD j _ (hS.preimage morph_val) ⟨x,hj⟩ hx
  exact ⟨⟨j,i⟩, cuts_extend _ (op j) _ _ _ hi⟩

end ClosureTest

lemma zc_finite_test {I : Type*} {X : Type} [Var X] {P : I → X → Prop}
    (h : ∀ i, ZC {x | P i x}) :
    ∃ t : Finset I, ∀ x, (∀ i ∈ t, P i x) → ∀ i, P i x := by
  let := zar X
  obtain ⟨t,ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact
    (⋃ i, {x | P i x}ᶜ)).elim_finite_subcover _ (fun i => (h i).compl) Subset.rfl
  refine ⟨t,fun x hx i => ?_⟩
  by_contra e
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (ht (mem_iUnion.mpr ⟨i,e⟩))
  exact h (hx j hj)

namespace ClosureTest

variable {X : Type} [Var X] (D : ClosureTest X)

def hull (S : Set X) : Set X :=
  {x | ∀ p, (∀ y ∈ S, (y,p) ∈ D.set) → (x,p) ∈ D.set}

lemma hull_mono {S T : Set X} (h : S ⊆ T) : D.hull S ⊆ D.hull T :=
  fun _ hx p hp => hx p (fun y hy => hp y (h hy))

lemma zc_hull (S) : ZC (D.hull S) := by
  simp only [hull,ofPred_forall]
  exact zc_iInter fun p => zc_iInter fun _ =>
    D.zc.preimage (Morph.id.prodMk (.const p))

lemma zcl_subset (S) : zcl S ⊆ D.hull S :=
  zcl_minimal (fun _ hx _ hp => hp _ hx) (D.zc_hull S)

lemma hull_finite (S : Set X) :
    ∃ t : Set X, t.Finite ∧ t ⊆ S ∧ D.hull S ⊆ D.hull t := by
  obtain ⟨t,h⟩ := zc_finite_test (P := fun y : S => fun p => (y.val,p) ∈ D.set)
    (fun _ => D.zc.preimage ((Morph.const _).prodMk .id))
  exact ⟨_, t.finite_toSet.image Subtype.val,
    image_subset_iff.mpr (fun y _ => y.property),
    fun _ hx p hp => hx p (fun y hy => h p (fun _ hi => hp _ ⟨_,hi,rfl⟩) ⟨y,hy⟩)⟩

variable {ι : Type} {F : ι → ClosureTest X}

lemma finite_recipe (hf : separating F) (S : Set X) :
    ∃ J : Finset ι, ∃ n : ℕ, ∃ f : Fin n → X, (∀ j, f j ∈ S) ∧
      zcl S = {x | ∀ i ∈ J, x ∈ (F i).hull (range f)} := by
  obtain ⟨J,hJ⟩ := zc_finite_test (P := fun i x => x ∈ (F i).hull S)
    (fun i => (F i).zc_hull _)
  choose t ht sub h using fun i => (F i).hull_finite S
  let U := ⋃ i ∈ J, t i
  have hu : U.Finite := J.finite_toSet.biUnion (fun i _ => ht i)
  have hus : U ⊆ S := iUnion₂_subset fun i _ => sub i
  obtain ⟨n,f,rflU⟩ : ∃ n : ℕ, ∃ f : Fin n → X, range f = U := by
    have := hu.fintype
    exact ⟨_,Subtype.val ∘ (Fintype.equivFin U).symm,by simp⟩
  refine ⟨J,n,f,fun j => hus (rflU.le (mem_range_self _)),?_⟩
  rw [rflU]
  refine Subset.antisymm (fun x hx i hi => ?_) ?_
  · exact (F i).hull_mono (subset_biUnion_of_mem hi) (h i ((F i).zcl_subset _ hx))
  · intro x hx
    by_contra e
    obtain ⟨i,p,hp,hxp⟩ := hf _ zc_zcl _ e
    exact hxp ((hJ x (fun j hj => (F j).hull_mono hus (hx j hj)) i) p
      (fun y hy => hp y (subset_zcl hy)))

lemma zk_hull (I : Type) [Finite I] :
    ZK {q : (I → X) × X | q.2 ∈ D.hull (range q.1)} := by
  have e (f : I → X) (x : X) : x ∈ D.hull (range f) ↔
      ∀ p, (∀ i, (f i,p) ∈ D.set) → (x,p) ∈ D.set := by simp [hull]
  simp only [e]
  apply zk_all
  apply zk_imp
  · simp only [ofPred_forall]
    exact zk_iInter fun i => D.zc.zk.preimage
      (((morph_fst.comp morph_fst).apply i).prodMk morph_snd)
  exact D.zc.zk.preimage ((morph_snd.comp morph_fst).prodMk morph_snd)

end ClosureTest
end OAI.AlgebraicGeometry.ZilberPink.AG

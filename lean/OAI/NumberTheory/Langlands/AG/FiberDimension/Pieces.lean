module

public import OAI.NumberTheory.Langlands.AG.FiberDimension.Uniform
public import Mathlib.Topology.Constructible
import OAI.NumberTheory.Langlands.Algebra.FiniteExpansion.Relative
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Uniform pieces of morphisms

Through a point of the source, choose affine charts here and at the
target, take the closure in the source chart, relative projection over
the closure in target, and find a dense open over a polynomial space.
-/

@[expose] public section

open CategoryTheory Topology

namespace OAI.NumberTheory.Langlands.AG.FiberDimension
open Space AffSpace

variable {k : Type} [Field k] {X Y : Space k} {A B : CommAlgCat.{0} k}

noncomputable def η (B : CommAlgCat.{0} k) [IsDomain B] : (Spec B).Pt :=
  (ptSpec B).symm ⊥

lemma generic [IsDomain B] (x : (Spec B).Pt) : η B ≤ x :=
  (ptSpec_le B).mp (by rw [η, Homeomorph.apply_symm_apply]; exact bot_le)

lemma η_map [IsDomain A] [IsDomain B] (g : A ⟶ B) (hg : Function.Injective g) :
    ptMap (Spec.map g) (η B) = η A := by
  apply (ptSpec A).injective
  rw [ptSpec_ptMap, η, η, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply le_bot_iff.mp
  intro x hx
  exact hg ((show g x = 0 from hx).trans (map_zero g.hom).symm)

lemma η_away [IsDomain B] {r : B} (h : r ≠ 0) :
    η B ∈ Set.range (ptMap (Spec.map (toAway r))) := by
  rw [range_ptMap_Spec_map, range_primeMap_toAway, Set.mem_preimage, η, Homeomorph.apply_symm_apply]
  exact h

private lemma surj [IsDomain A] [IsDomain B] (g : A ⟶ B) (hg : Function.Injective g)
    (r : A) (hr : g r ≠ 0) (hi : IntegralMap (Spec.map (awayMap g r))) :
    Function.Surjective (ptMap (Spec.map (awayMap g r))) := by
  obtain ⟨b,eq⟩ := η_away hr
  intro a
  have h : ptMap (Spec.map (awayMap g r)) b ≤ a := by
    apply (openImm_toAway r).pt.isInducing.specializes_iff.mp
    rw [← ptMap_comp, ← Spec.map_comp, toAway_awayMap, Spec.map_comp, ptMap_comp, eq, η_map _ hg]
    exact generic _
  change a ∈ Set.range _
  exact Specializes.mem_closed h hi.universallyClosed.isClosedMap.isClosed_range (Set.mem_range_self _)

lemma affine_piece [IsDomain A] [IsDomain B] (f : A ⟶ B) (inj : Function.Injective f)
    (hx : Small (Spec B)) (hy : Small (Spec A)) :
    ∃ (Z : Space k) (i : Z ⟶ Spec B) (n : ℕ),
      Emb i ∧ η B ∈ Set.range (ptMap i) ∧ Uniform (i ≫ Spec.map f) n := by
  let := f.hom.toRingHom.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun x => (f.hom.commutes x).symm)
  have fe : Algebra.FiniteExpansion A B := locally_spec.mp (lfe (Spec.map f) hx hy)
  obtain ⟨ι,inst,h,r,inj,r0,int⟩ := fe.relative
  let g : Poly A ι ⟶ B := CommAlgCat.ofHom (h.restrictScalars k)
  have hf : f = polyMap A ι ≫ g :=
    ConcreteCategory.hom_ext _ _ (fun x => (h.commutes x).symm)
  have hr : g r ≠ 0 := (map_ne_zero_iff _ inj).mpr r0
  have hi : IntegralMap (Spec.map (awayMap g r)) :=
    (integralMap_spec _).mpr (int _ fun _ => ConcreteCategory.congr_hom (toAway_awayMap g r) _)
  refine ⟨_,_,Nat.card ι,Emb.ofOpen (openImm_toAway _), η_away hr, ?_⟩
  obtain ⟨u,s⟩ := uniform_poly A ι hy (openImm_toAway r)
  rw [hf, Spec.map_comp, ← Category.assoc, ← Spec.map_comp, ← toAway_awayMap,
    Spec.map_comp, Category.assoc]
  exact u.pre hi (surj g inj r hr hi) s

private lemma near {s : Set X.Pt} (hs : IsConstructible s) (x : X.Pt) :
    ∃ U : Set X.Pt, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, x ≤ y → (y ∈ s ↔ x ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U h _ =>
    by_cases a : x ∈ U
    · exact ⟨U,h,a,fun y b _ => iff_of_true b a⟩
    · exact ⟨_,isOpen_univ,Set.mem_univ _,fun y _ e => iff_of_false
        (fun b => a (Specializes.mem_open e h b)) a⟩
  | union _ _ _ _ ih ih' =>
    obtain ⟨_,h,a,m⟩ := ih
    obtain ⟨_,h',a',m'⟩ := ih'
    exact ⟨_,h.inter h',⟨a,a'⟩,fun y b e => or_congr (m y b.1 e) (m' y b.2 e)⟩
  | compl _ _ ih =>
    obtain ⟨_,h,a,m⟩ := ih
    exact ⟨_,h,a,fun y b e => not_congr (m y b e)⟩

lemma source [IsScheme X] {s : Set X.Pt} (hs : IsConstructible s)
    {x : X.Pt} (hx : x ∈ s) {U : Set X.Pt} (hU : IsOpen U) (h : x ∈ U) :
    ∃ (B : CommAlgCat.{0} k) (_ : IsDomain B) (i : Spec B ⟶ X), Emb i ∧
      ptMap i (η B) = x ∧ Set.range (ptMap i) ⊆ s ∩ U := by
  obtain ⟨_,hV,v,m⟩ := near hs x
  obtain ⟨A,t,ht,⟨p,ep⟩,sub⟩ := IsScheme.exists_chart_subset (hU.inter hV) ⟨h,v⟩
  let B := CommAlgCat.of k (A ⧸ p.asIdeal)
  have : IsDomain B := inferInstanceAs (IsDomain (A ⧸ p.asIdeal))
  let q : A ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p.asIdeal)
  let i := Spec.map q ≫ ofPoint t
  have e : ptMap i (η B) = x := by
    have eq : primeMap q ⊥ = p := by
      ext z
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [ptMap_comp, ptMap_ofPoint, ptSpec_ptMap, η, Homeomorph.apply_symm_apply, eq, ep]
  refine ⟨B,inferInstance,i,(Emb.ofClosed ((closedImm_spec q).mpr Ideal.Quotient.mk_surjective)).comp
    (Emb.ofOpen ht), e, ?_⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨a,b⟩ := sub (show ptMap i y ∈ Set.range (point t) by
    rw [ptMap_comp, ptMap_ofPoint]; exact Set.mem_range_self _)
  exact ⟨(m _ b (e ▸ ptMap_mono i (generic y))).mpr hx,a⟩

theorem piece (hx : Small X) (hy : Small Y) (f : X ⟶ Y)
    {s : Set X.Pt} (hs : IsConstructible s)
    {x : X.Pt} (mem : x ∈ s) :
    ∃ (Z : Space k) (i : Z ⟶ X) (n : ℕ),
      Emb i ∧ x ∈ Set.range (ptMap i) ∧ Set.range (ptMap i) ⊆ s ∧ Uniform (i ≫ f) n := by
  have := hx.scheme
  have := hy.scheme
  obtain ⟨A,t,ht,h⟩ := IsScheme.exists_chart (ptMap f x)
  rw [← range_ptMap_ofPoint] at h
  obtain ⟨B,inst,j,hj,e,sub⟩ := source hs mem ((OpenImm.isOpen ht).preimage (continuous_ptMap f)) h
  obtain ⟨a,ea⟩ := OpenImm.exists_lift ht (j ≫ f) (by
    rintro _ ⟨b,rfl⟩
    rw [ptMap_comp]
    exact (sub (Set.mem_range_self b)).2)
  let φ : A ⟶ B := a.app (𝟙 B)
  have eφ : Spec.map φ = a := by
    ext C b
    change a.app (𝟙 B) ≫ b = a.app b
    exact (a.naturality b (𝟙 B)).symm.trans (congrArg a.app (Category.id_comp b))
  let R := φ.hom.range
  let C := CommAlgCat.of k R
  have : IsDomain C := inferInstanceAs (IsDomain R)
  let q : A ⟶ C := CommAlgCat.ofHom φ.hom.rangeRestrict
  let g : C ⟶ B := CommAlgCat.ofHom R.val
  have k := (Emb.ofClosed ((closedImm_spec q).mpr φ.hom.rangeRestrict_surjective)).comp
    (Emb.ofOpen ht)
  obtain ⟨Z,i,n,hi,hit,u⟩ := affine_piece g Subtype.val_injective (inheritSmall hj.lfe hx)
    (inheritSmall k.lfe hy)
  refine ⟨Z,i ≫ j,n,hi.comp hj,?_,?_,?_⟩
  · rw [range_comp]; exact ⟨_,hit,e⟩
  · rw [range_comp]; rintro _ ⟨_,_,rfl⟩; exact (sub (Set.mem_range_self _)).1
  · rw [Category.assoc, ← ea, ← eφ, show φ = q ≫ g from rfl, Spec.map_comp, Category.assoc,
      ← Category.assoc]
    exact u.comp k hy

end OAI.NumberTheory.Langlands.AG.FiberDimension

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EZTensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Finite type via Mayer–Vietoris. -/

open Topology


variable {A B C : DG} {i j : ℤ}

private theorem fg_exact {f : A.Hom B i} {g : B.Hom C j} (h : Function.Exact f g)
    (ha : Module.Finite ℤ A) (hc : Module.Finite ℤ C) : Module.Finite ℤ B :=
  Module.Finite.of_exact (f := f.linear_int.map) (fun x => Subtype.ext_iff.trans (h x))
    g.linear_int.map.surjective_rangeRestrict

private theorem fg_prod :
    Module.Finite ℤ (DG.prod A B) ↔ Module.Finite ℤ A ∧ Module.Finite ℤ B := by
  change Module.Finite ℤ (A × B) ↔ _
  constructor
  · intro h
    exact ⟨Module.Finite.of_surjective (LinearMap.fst ℤ A B) Prod.fst_surjective,
      Module.Finite.of_surjective (LinearMap.snd ℤ A B) Prod.snd_surjective⟩
  · rintro ⟨_,_⟩; infer_instance

variable {W U V X Y : Type} [TopologicalSpace W] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*}

namespace MV

variable {p : W → U} {s : W → V} {a : U → X} {b : V → X}
variable (h : MV p s a b)
include h

theorem finiteType (hw : FiniteType W) (hu : FiniteType U) (hv : FiniteType V) :
    FiniteType X :=
  fg_exact h.ch.les.right (fg_prod.mpr ⟨hu,hv⟩) hw

theorem finiteType_left (hu : FiniteType U) (hv : FiniteType V) (hx : FiniteType X) :
    FiniteType W :=
  fg_exact h.ch.les.left hx (fg_prod.mpr ⟨hu,hv⟩)

theorem finiteType_middle (hw : FiniteType W) (hx : FiniteType X) :
    FiniteType U ∧ FiniteType V :=
  fg_prod.mp (fg_exact h.ch.les.middle hw hx)

end MV

namespace FiniteType

variable {u v : Set X}

theorem of_cover (h : interior u ∪ interior v = Set.univ)
    (hu : FiniteType u) (hv : FiniteType v) (hi : FiniteType ↥(u ∩ v : Set X)) :
    FiniteType X :=
  (MV.cover h).finiteType hi hu hv

theorem union (ou : IsOpen u) (ov : IsOpen v)
    (hu : FiniteType u) (hv : FiniteType v) (hi : FiniteType ↥(u ∩ v : Set X)) :
    FiniteType ↥(u ∪ v : Set X) :=
  (MV.union ou ov).finiteType hi hu hv

theorem biUnion (u : ι → Set X) {s : Set ι} (hs : s.Finite)
    (o : ∀ i ∈ s, IsOpen (u i))
    (h : ∀ t ⊆ s, t.Nonempty → FiniteType ↥(⋂ i ∈ t, u i)) :
    FiniteType ↥(⋃ i ∈ s, u i) := by
  induction s, hs using Set.Finite.induction_on generalizing u with
  | empty => rw [Set.biUnion_empty]; exact subsingleton _
  | @insert i s _ _ ih =>
    have oi := o i (Set.mem_insert ..)
    have oo : ∀ j ∈ s, IsOpen (u j) := fun j hj => o j (Set.mem_insert_of_mem _ hj)
    rw [Set.biUnion_insert]
    refine union oi (isOpen_biUnion oo) ?_ (ih u oo fun t ht => h t (ht.trans (Set.subset_insert ..))) ?_
    · rw [← Set.biInter_singleton i u]
      exact h {i} (by simp) (by simp)
    · rw [Set.inter_iUnion₂]
      refine ih (fun j => u i ∩ u j) (fun j hj => oi.inter (oo j hj)) ?_
      intro t ht ne
      rw [Set.inter_biInter ne, ← Set.biInter_insert]
      exact h _ (Set.insert_subset_insert ht) (Set.insert_nonempty ..)

theorem iUnion [Finite ι] (u : ι → Set X) (o : ∀ i, IsOpen (u i))
    (h : ∀ t : Set ι, t.Nonempty → FiniteType ↥(⋂ i ∈ t, u i)) :
    FiniteType ↥(⋃ i, u i) := by
  rw [← Set.biUnion_univ]
  exact biUnion u (Set.finite_univ) (fun i _ => o i) (fun t _ => h t)

theorem of_iUnion [Finite ι] (u : ι → Set X) (o : ∀ i, IsOpen (u i)) (c : ⋃ i, u i = Set.univ)
    (h : ∀ t : Set ι, t.Nonempty → FiniteType ↥(⋂ i ∈ t, u i)) :
    FiniteType X := by
  apply homeomorph (Homeomorph.Set.univ X)
  rw [← c]
  exact iUnion u o h

theorem iUnion_disjoint [Finite ι] (u : ι → Set X) (o : ∀ i, IsOpen (u i))
    (d : Pairwise (Function.onFun Disjoint u)) (h : ∀ i, FiniteType (u i)) :
    FiniteType ↥(⋃ i, u i) := by
  apply iUnion u o
  rintro t ⟨i,hi⟩
  rcases (⋂ i ∈ t, u i).eq_empty_or_nonempty with e | ⟨x,hx⟩
  · rw [e]; exact subsingleton _
  · have : t = {i} := Set.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
      by_contra n
      exact Set.disjoint_left.mp (d n) (Set.mem_iInter₂.mp hx j hj) (Set.mem_iInter₂.mp hx i hi)⟩
    rw [this, Set.biInter_singleton]
    exact h i

theorem disjoint [Finite ι] {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, Y i → X) (o : ∀ i, IsOpenEmbedding (f i))
    (d : Pairwise (Function.onFun Disjoint (fun i => Set.range (f i))))
    (c : ⋃ i, Set.range (f i) = Set.univ) (h : ∀ i, FiniteType (Y i)) :
    FiniteType X := by
  apply homeomorph (Homeomorph.Set.univ X)
  rw [← c]
  exact iUnion_disjoint _ (fun i => (o i).isOpen_range) d
    (fun i => (h i).homeomorph (o i).isEmbedding.toHomeomorph)

theorem clopen (h : FiniteType X) (ou : IsClopen u) : FiniteType u := by
  have mv := MV.opens ou.isOpen ou.compl.isOpen (Set.union_compl_self _)
  refine (mv.finiteType_middle ?_ h).1
  rw [Set.inter_compl_self]
  exact subsingleton _

theorem union_disjoint (ou : IsOpen u) (ov : IsOpen v) (d : Disjoint u v)
    (hu : FiniteType u) (hv : FiniteType v) :
    FiniteType ↥(u ∪ v : Set X) := by
  refine union ou ov hu hv ?_
  rw [Set.disjoint_iff_inter_eq_empty.mp d]
  exact subsingleton _

theorem sigma {ι : Type} [Finite ι] {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (h : ∀ i, FiniteType (Y i)) : FiniteType ((i : ι) × Y i) := by
  refine disjoint Sigma.mk (fun _ => .sigmaMk) ?_ ?_ h
  · intro i j n
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,rfl⟩ ⟨_,e⟩
    exact n (congrArg Sigma.fst e.symm)
  · ext ⟨i,x⟩; simp

theorem sum (hx : FiniteType X) (hy : FiniteType Y) : FiniteType (X ⊕ Y) := by
  apply homeomorph (Homeomorph.Set.univ _)
  have hi : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := .inl
  have hj : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := .inr
  have : Set.range Sum.inl ∪ Set.range Sum.inr = (Set.univ : Set (X ⊕ Y)) := by
    ext (x|x) <;> simp
  rw [← this]
  refine union_disjoint hi.isOpen_range hj.isOpen_range ?_
    (hx.homeomorph hi.isEmbedding.toHomeomorph) (hy.homeomorph hj.isEmbedding.toHomeomorph)
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,rfl⟩ ⟨_,e⟩
  cases e

open scoped unitInterval

private theorem weak_point_contractible (x : X)
    (h : ∀ u : Set X, x ∈ u → IsOpen u → u = Set.univ) : ContractibleSpace X := by
  classical
  let f : I × X → X := fun p => if p.1 = 1 then x else p.2
  have cf : Continuous f := by
    refine continuous_def.mpr ?_
    intro u hu
    by_cases hx : x ∈ u
    · rw [h _ hx hu]
      exact isOpen_univ
    · have : f ⁻¹' u = ({1}ᶜ : Set I) ×ˢ u := by
        ext p
        by_cases e : p.1 = 1 <;> simp [f,e,hx]
      rw [this]
      exact isClosed_singleton.isOpen_compl.prod hu
  exact (contractible_iff_id_nullhomotopic _).mpr
    ⟨x, ⟨⟨⟨f,cf⟩, by simp [f], by simp [f]⟩⟩⟩

private theorem finite_aux (X : Type) [TopologicalSpace X] [Fintype X] : FiniteType X := by
  classical
  induction n : Fintype.card X using Nat.strong_induction_on generalizing X with
  | _ m ih =>
    by_cases h : ∃ x : X, ∀ u : Set X, x ∈ u → IsOpen u → u = Set.univ
    · obtain ⟨x,hx⟩ := h
      let := weak_point_contractible x hx
      exact contractible _
    push Not at h
    choose u hu ou nu using h
    refine of_iUnion u ou (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hu x⟩) ?_
    rintro t ⟨x,hx⟩
    obtain ⟨y,hy⟩ := not_forall.mp (fun ha => nu x (Set.eq_univ_of_forall ha))
    refine ih _ ?_ _ rfl
    rw [← n]
    exact Fintype.card_subtype_lt (x := y) (fun h => hy (Set.mem_iInter₂.mp h x hx))

theorem of_finite (X : Type) [TopologicalSpace X] [Finite X] : FiniteType X := by
  let := Fintype.ofFinite X
  exact finite_aux _

theorem prod (hx : FiniteType X) (hy : FiniteType Y) : FiniteType (X × Y) :=
  let a : (Ch X).HasFiniteFreeModel ℤ := .of_finite_H hx
  let b : (Ch Y).HasFiniteFreeModel ℤ := .of_finite_H hy
  ((a.tensor b).of_he (ez_he X Y)).finite_H

private theorem pi_aux {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, FiniteType (X i)) : FiniteType (∀ i, X i) := by
  classical
  induction n : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ m ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => exact subsingleton _
    | inr h' =>
      obtain ⟨i⟩ := h'
      apply homeomorph (Homeomorph.piSplitAt i X).symm
      refine (h i).prod (ih _ ?_ (fun j => h j) rfl)
      rw [← n]
      exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)

theorem pi {ι : Type} [Finite ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, FiniteType (X i)) : FiniteType (∀ i, X i) := by
  let := Fintype.ofFinite ι
  exact pi_aux h

end FiniteType
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

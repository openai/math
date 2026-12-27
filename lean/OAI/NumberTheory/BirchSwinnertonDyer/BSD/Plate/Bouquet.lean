module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.Trivial

/-!
A space with a two-open-set cover by finite disjoint unions of
contractible opens, overlap of same form. Stable on finite covers.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Function _root_.Topology Topology
namespace BSD.Plate

@[expose] public section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def IsBeaded (s : Set X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (u : I → Set X),
    (∀ i, IsOpen (u i) ∧ ContractibleSpace (u i)) ∧ Pairwise (Disjoint on u) ∧ (⋃ i, u i) = s

def IsBouquet (X : Type) [TopologicalSpace X] : Prop :=
  ∃ s t : Set X, IsBeaded s ∧ IsBeaded t ∧ IsBeaded (s ∩ t) ∧ s ∪ t = univ

theorem IsBeaded.isOpen {s : Set X} (hs : IsBeaded s) : IsOpen s := by
  obtain ⟨_,_,_,h,_,rfl⟩ := hs
  exact isOpen_iUnion (fun i ↦ (h i).1)

theorem IsBeaded.singleton {s : Set X} (hs : IsOpen s) [ContractibleSpace s] : IsBeaded s :=
  ⟨Unit, inferInstance, fun _ ↦ s, fun _ ↦ ⟨hs, inferInstance⟩,
    fun _ _ h ↦ (h (Subsingleton.elim ..)).elim, iUnion_const _⟩

theorem IsBeaded.iUnion {I : Type} [Finite I] {s : I → Set X}
    (hs : ∀ i, IsBeaded (s i)) (hd : Pairwise (Disjoint on s)) :
    IsBeaded (⋃ i, s i) := by
  choose J _ u hu hd' e using hs
  refine ⟨Σ i, J i, inferInstance, fun j ↦ u j.1 j.2, fun j ↦ hu _ _, ?_, ?_⟩
  · have sub i j : u i j ⊆ s i := (subset_iUnion _ j).trans (e i).subset
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    by_cases p : i = i'
    · subst i'; exact hd' i (fun (q : j = j') ↦ h (by rw [q]))
    · exact (hd p).mono (sub i j) (sub i' j')
  · simp [iUnion_sigma, e]

theorem Bow.isBouquet {x : X} (B : Bow x) : IsBouquet X :=
  ⟨B.U, B.V, .singleton B.openU, .singleton B.openV,
    ⟨B.Part, inferInstance, B.W, (fun i ↦ ⟨B.openW i, B.contractibleW i⟩), B.disjoint, B.iUnion⟩,
    B.cover⟩

theorem PlaneLike.isBouquet (h : PlaneLike X) : IsBouquet X :=
  (h.exists_bow h.nonempty.some).some.isBouquet

theorem IsBeaded.of_prod [ContractibleSpace Y] {s : Set X}
    (hs : IsOpen s) {F : Type} [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (e : s ≃ₜ Y × F) :
    IsBeaded s := by
  let u (i : F) (y : Y) := (e.symm (y, i)).val
  refine ⟨F, inferInstance, fun i ↦ range (u i), ?_, ?_, ?_⟩
  · intro i
    have : IsOpenEmbedding (fun y : Y ↦ (y,i)) := by
      refine ⟨.of_comp (by fun_prop) continuous_fst .id, ?_⟩
      rw [show range (fun y : Y ↦ (y,i)) = Prod.snd ⁻¹' {i} by ext ⟨_,_⟩; simp [eq_comm]]
      exact (isOpen_discrete _).preimage continuous_snd
    have h : IsOpenEmbedding (u i) := hs.isOpenEmbedding_subtypeVal.comp
      (e.symm.isOpenEmbedding.comp this)
    exact ⟨h.isOpen_range, h.isEmbedding.toHomeomorph.symm.contractibleSpace⟩
  · intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨y,rfl⟩ ⟨z,w⟩
    exact h (congrArg Prod.snd (e.symm.injective (Subtype.ext w.symm)))
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,y,rfl⟩; exact Subtype.property _
    · intro hx
      let z := e ⟨x,hx⟩
      exact ⟨z.2, z.1, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

theorem IsBeaded.preimage {s : Set Y} (hs : IsBeaded s)
    {p : X → Y} (hp : IsFiniteCover p) :
    IsBeaded (p ⁻¹' s) := by
  obtain ⟨I,_,u,h,hd,rfl⟩ := hs
  rw [preimage_iUnion]
  apply IsBeaded.iUnion _ (fun _ _ e ↦ (hd e).preimage _)
  intro i
  have f := hp.restrictPreimage (u i)
  have := (h i).2
  obtain ⟨x⟩ : Nonempty (u i) := inferInstance
  have := (f.finite x).to_subtype
  obtain ⟨e,_⟩ := f.isCoveringMap.isProduct.exists_trivialization x
  have := (f.isCoveringMap x).1
  exact .of_prod ((h i).1.preimage hp.continuous) e

theorem IsBouquet.of_cover (h : IsBouquet Y) {p : X → Y} (hp : IsFiniteCover p) :
    IsBouquet X := by
  obtain ⟨s,t,hs,ht,hi,e⟩ := h
  exact ⟨_,_,hs.preimage hp, ht.preimage hp, hi.preimage hp,
    by rw [← preimage_union, e, preimage_univ]⟩

theorem IsBouquet.of_homeomorph (h : IsBouquet Y) (e : X ≃ₜ Y) :
    IsBouquet X :=
  h.of_cover e.isHomeomorph.isFiniteCover

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

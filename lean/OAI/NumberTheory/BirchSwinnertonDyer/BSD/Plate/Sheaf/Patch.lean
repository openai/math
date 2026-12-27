module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull
public import Mathlib.Topology.Compactness.Paracompact

/-!
# Patchable families and flexible extension systems

For a family of subsets, `Patch` says that at each point of the union, membership
in a filter of neighborhoods within the union can be detected piecewise among the
sets containing that point. Then sections (with joint grading bound) can be glued
over the family. Examples: open sets; locally finite family of closed sets.

`Cohort P`: family of sets permitting an inductive patching argument. Examples:
opens; closed sets in a paracompact Hausdorff space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {U : Set X} {P : Set X → Prop}

open Set
variable {I J : Type} {V : I → Set X}

/-- At points of the union, neighborhoods on the union can be detected piecewise. -/
def Patch (V : I → Set X) : Prop :=
  ∀ x ∈ ⋃ i, V i, ∀ p : X → Prop,
    (∀ i, x ∈ V i → ∀ᶠ z in 𝓝 x, z ∈ V i → p z) →
      ∀ᶠ z in 𝓝 x, z ∈ (⋃ i, V i) → p z

namespace Patch

theorem of_open (o : ∀ i, IsOpen (V i)) : Patch V := by
  intro x hx p e
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ((e i hi).and ((o i).mem_nhds hi)).mono fun _ h _ => h.1 h.2

theorem of_closed (c : ∀ i, IsClosed (V i)) (lf : LocallyFinite V) : Patch V := by
  intro x _ p e
  rw [← eventually_nhdsWithin_iff,lf.nhdsWithin_iUnion,eventually_iSup]
  intro i
  rw [eventually_nhdsWithin_iff]
  by_cases h : x ∈ V i
  · exact e i h
  exact (eventually_mem_set.mpr ((c i).isOpen_compl.mem_nhds h)).mono
    fun _ hz hz' => (hz hz').elim

theorem reindex (h : Patch V) {f : J → I} (s : Function.Surjective f) :
    Patch (fun i => V (f i)) := by
  unfold Patch
  rw [s.iUnion_comp V]
  intro x hx p e
  apply h x hx
  intro i
  obtain ⟨j,rfl⟩ := s i
  exact e j

theorem good (h : Patch V) (cov : U = ⋃ i, V i) (z : U)
    (s : (x : U) → (A.restrict U).stalk x)
    (g : ∀ i, ∀ h : z.val ∈ V i, (A.restrict (V i)).Good ⟨z,h⟩
      (fun x => s ⟨x,cov.symm ▸ mem_iUnion.mpr ⟨i,x.property⟩⟩)) :
    (A.restrict U).Good z s := by
  subst U
  obtain ⟨t,gt,e⟩ := A.realize (s z)
  refine restrict_good.mpr ⟨_,gt,?_⟩
  refine (h z z.property (fun x => ∀ hx, t x = s ⟨x,hx⟩) ?_).mono
    (fun _ e' hx => e' hx hx)
  intro i hz
  obtain ⟨w,gw,E⟩ := restrict_good.mp (g i hz)
  exact (E.and (gt.eq gw (e.trans (E.self_of_nhds hz).symm))).mono
    fun _ f hx _ => f.2.trans (f.1 hx)

theorem glue (h : Patch V) (cov : U = ⋃ i, V i)
    (s : ∀ i, A.ΓOn (V i)) (js : DG.Joint _ s)
    (compat : ∀ i j x, ∀ hx kx, s i ⟨x,hx⟩ = s j ⟨x,kx⟩) :
    ∃ t : A.ΓOn U, ∀ i, A.resOn (cov.symm ▸ subset_iUnion _ i) t = s i := by
  subst U
  choose i hi using fun z : ↥(⋃ i, V i) => mem_iUnion.mp z.property
  refine ⟨Γ.mk (fun z => s (i z) ⟨z,hi z⟩) (fun z => h.good rfl z _ ?_) ?_,
    fun _ => Γ.ext fun _ => compat ..⟩
  · intro j hz
    exact ((s j).good ⟨z,hz⟩).congr (.of_forall fun _ => compat ..)
  · obtain ⟨S,j⟩ := DG.joint_iff.mp js
    refine DG.joint_iff.mpr ⟨S,fun k hk z => ?_⟩
    exact DFunLike.congr_fun (j k hk (i z)) ⟨z,hi z⟩

theorem glue_deg {n} (h : Patch V) (cov : U = ⋃ i, V i)
    (s : ∀ i, A.ΓOn (V i)) (ds : ∀ i, (A.ΓOn (V i)).Deg n (s i))
    (compat : ∀ i j x, ∀ hx kx, s i ⟨x,hx⟩ = s j ⟨x,kx⟩) :
    ∃ t : A.ΓOn U, (A.ΓOn U).Deg n t ∧
      ∀ i, A.resOn (cov.symm ▸ subset_iUnion _ i) t = s i := by
  obtain ⟨t,ht⟩ := h.glue cov s (DG.joint_of_deg n ds) compat
  refine ⟨t,(Γ.deg_iff t).mpr (fun z => ?_),ht⟩
  obtain ⟨i,hz⟩ := mem_iUnion.mp (cov.subset z.property)
  have di := ds i
  rw [← ht i] at di
  exact (Γ.deg_iff _).mp di ⟨z,hz⟩

end Patch

theorem ext_cover (cov : U = ⋃ i, V i) (s t : A.ΓOn U)
    (e : ∀ i, A.resOn (cov.symm ▸ subset_iUnion V i) s =
      A.resOn (cov.symm ▸ subset_iUnion V i) t) :
    s = t := by
  refine Γ.ext fun z => ?_
  obtain ⟨i,hz⟩ := mem_iUnion.mp (cov.subset z.property)
  exact DFunLike.congr_fun (e i) ⟨z,hz⟩

/-- Patchable refinements, including arbitrary subfamilies. -/
structure PatchAll (P : Set X → Prop) (V : I → Set X) : Prop where
  each : ∀ i, P (V i)
  all : ∀ {J : Type} (f : J → I), Function.Injective f →
    P (⋃ j, V (f j)) ∧ Patch (fun j => V (f j))

theorem PatchAll.any (h : PatchAll P V) (f : J → I) :
    P (⋃ j, V (f j)) ∧ Patch (fun j => V (f j)) := by
  obtain ⟨p,g⟩ := h.all (@Subtype.val I (· ∈ Set.range f)) Subtype.val_injective
  have s := Set.rangeFactorization_surjective (f := f)
  exact ⟨(s.iUnion_comp (fun i => V i.val)).symm ▸ p, g.reindex s⟩

/-- Family of sets admitting strong refinements. -/
structure Cohort (P : Set X → Prop) : Prop where
  univ : P univ
  inter : ∀ ⦃U V⦄, P U → P V → P (U ∩ V)
  refine : ∀ ⦃U⦄, P U → ∀ O : U → Set X, (∀ z : U, O z ∈ 𝓝 (z : X)) →
    ∃ V : U → Set X, U = (⋃ z, V z) ∧ (∀ z, V z ⊆ O z) ∧ PatchAll P V

namespace Cohort

theorem opens : Cohort (IsOpen (X := X)) where
  univ := isOpen_univ
  inter _ _ := IsOpen.inter
  refine U o O h := by
    let V (z) := interior (O z) ∩ U
    have oV (z) : IsOpen (V z) := isOpen_interior.inter o
    refine ⟨V, ?_, fun _ => inter_subset_left.trans interior_subset,
      oV, fun _ _ => ⟨isOpen_iUnion (fun _ => oV _), Patch.of_open (fun _ => oV _)⟩⟩
    exact Subset.antisymm (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr
      (h ⟨x,hx⟩),hx⟩) (iUnion_subset (fun _ => inter_subset_right))

theorem closed [RegularSpace X] [ParacompactSpace X] : Cohort (IsClosed (X := X)) where
  univ := isClosed_univ
  inter _ _ := IsClosed.inter
  refine U c O h := by
    choose C nC cC sub using fun z => exists_mem_nhds_isClosed_subset (h z)
    obtain ⟨W,_,cov,lf,sub'⟩ := precise_refinement_set c (fun z => interior (C z))
      (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (nC ⟨x,hx⟩)⟩)
    let V (z) := closure (W z) ∩ U
    have cV (z) : IsClosed (V z) := isClosed_closure.inter c
    have lfV : LocallyFinite V := lf.closure.subset (fun _ => inter_subset_left)
    refine ⟨V, ?_, ?_, cV, ?_⟩
    · refine Subset.antisymm ?_ (iUnion_subset (fun _ => inter_subset_right))
      intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp (cov hx)
      exact mem_iUnion.mpr ⟨z,subset_closure hz,hx⟩
    · intro z
      exact inter_subset_left.trans
        ((closure_minimal ((sub' z).trans interior_subset) (cC z)).trans (sub z))
    · intro J f hf
      have lf' : LocallyFinite (fun j => V (f j)) := lfV.comp_injective hf
      exact ⟨lf'.isClosed_iUnion (fun _ => cV _), Patch.of_closed (fun _ => cV _) lf'⟩

end Cohort

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

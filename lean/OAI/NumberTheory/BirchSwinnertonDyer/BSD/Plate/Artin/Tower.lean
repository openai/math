module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ArtinSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Bundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

/-!
# Iterated towers

For a bundle of punctured planes over an erasing space, the total
space erases. To handle a given finite cover of the total space,
view it as a bundle over the same base. Its fibers (covers of
punctured planes) have cohomology concentrated in degrees zero and
one. Classes of higher degrees vanish on fibers; apply the bundle
lemma. Classes in low degrees are handled independently: reduce to
a path component and kill H¹ classes by covers (torsors).
-/

open Sing Set TopologicalSpace

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {M : Type} [AddCommGroup M] [Finite M]

private lemma nice (h : ArtinSpace X) : Nice X :=
  ⟨h.openLC,h.secondCountableTopology,h.metrizableSpace⟩

private lemma finite_exact {A B C : DG} {i j : ℤ} {f : A.Hom B i} {g : B.Hom C j}
    (h : Function.Exact f g) (ha : Finite A) (hc : Finite C) : Finite B := by
  choose k hk using fun c : range g => c.property
  refine Finite.of_surjective (fun t : range g × A => f t.2 + k t.1) ?_
  intro b
  let c : range g := ⟨_,b,rfl⟩
  obtain ⟨a,e⟩ := (h (b - k c)).mp (by rw [map_sub,hk]; exact sub_self _)
  exact ⟨(c,a), by change f a + _ = b; rw [e,sub_add_cancel]⟩

variable (M) in
private lemma beaded {s : Set X} (h : IsBeaded s) : Finite (Betti s M) := by
  obtain ⟨I,_,u,h,d,rfl⟩ := h
  have (i : I) : Finite (Betti (u i) M) := by
    have := (h i).2
    exact Finite.of_injective _ (bAtPt_bijective (u i) M Classical.ofNonempty).1
  exact Finite.of_injective _
    (bInc_bijective_disjoint (fun i => (h i).1) d rfl (subset_iUnion u) M).1

private lemma graph (M : Type) [AddCommGroup M] [Finite M]
    (h : PlaneLike X) {p : E → X} (hp : IsFiniteCover p) :
    Finite (Betti E M) ∧ (Betti E M).LE 1 := by
  refine ⟨?_,h.cover_betti_le hp M⟩
  obtain ⟨s,t,hs,ht,m,e⟩ := h.isBouquet.of_cover hp
  refine finite_exact ((MV.opens hs.isOpen ht.isOpen e).co M).les.left (beaded M m) ?_
  have := beaded M hs; have := beaded M ht
  exact inferInstanceAs (Finite (Betti s M × Betti t M))

private lemma one [OpenLC X] [PathConnectedSpace X]
    (x : X) (a : Betti X M) (da : (Betti X M).Deg 1 a) :
    Killed x a := by
  obtain ⟨E,_,_,p,hp,s,e⟩ := exists_cover_killing da
  exact ⟨E,_,p,hp,s x,e⟩

private lemma clopen [T2Space X] {U : Set X} (h : IsClopen U) :
    IsFiniteCover (Subtype.val : U → X) := by
  have f (x) : ((Subtype.val : U → X) ⁻¹' {x}).Finite :=
    (finite_singleton _).preimage Subtype.val_injective.injOn
  exact ⟨isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (h.isClosed.isClosedMap_subtype_val.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => f x)
      h.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn), f⟩

/-- Enough to kill classes vanishing in low degrees. -/
private lemma reduce (h : Nice X)
    (k : ∀ {Y : Type} [TopologicalSpace Y] {q : Y → X}, IsFiniteCover q →
      ∀ (y : Y) (a : Betti Y M), (Betti Y M).part 0 a = 0 →
        (Betti Y M).part 1 a = 0 → Killed y a)
    (x : X) (a : Betti X M) (ha : bAtPt x a = 0) :
    Killed x a := by
  obtain ⟨_,_,_⟩ := h
  let y : pathComponent x := ⟨x,mem_pathComponent_self x⟩
  have hpc := clopen (IsClopen.pathComponent x)
  have := hpc.openLC
  have : PathConnectedSpace (pathComponent x) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  let b := bPull hpc.continuous M a
  have b0 : (Betti _ M).part 0 b = 0 := by
    apply bAtPt_ext (DG.deg_part ..) (DG.deg_zero ..)
    intro z
    rw [bAtPt_eq (PathConnectedSpace.joined z y),bAtPt_part,_root_.ite_eq_left rfl,map_zero,bAtPt_bPull]
    exact ha
  obtain ⟨T,_,q,hq,⟨t,ht⟩,e⟩ := one y _ (DG.deg_part _ 1 b)
  apply Killed.pull hpc y a
  rw [← ht]
  apply Killed.pull hq t b
  exact k (hpc.comp hq) _ _
    (by rw [DG.Hom.part_apply₀,b0,map_zero])
    (by rw [DG.Hom.part_apply₀]; exact e)

omit [Finite M] in
private lemma high (h : Erases X) (he : Nice E) {p : E → X} (hp : IsBundle p)
    (hf : ∀ x, Finite (Betti (p ⁻¹' {x}) M) ∧ (Betti (p ⁻¹' {x}) M).LE 1)
    (z : E) (a : Betti E M)
    (h0 : (Betti E M).part 0 a = 0) (h1 : (Betti E M).part 1 a = 0) :
    Killed z a := by
  have r : bRes (p ⁻¹' {p z}) M a = 0 := by
    apply DG.part_ext
    intro i
    rw [map_zero]
    rcases lt_trichotomy i 0 with hi|rfl|hi
    · exact Betti_GE _ _ hi (DG.deg_part ..)
    · rw [DG.Hom.part_apply₀,h0,map_zero]
    · by_cases e : i = 1
      · rw [e,DG.Hom.part_apply₀,h1,map_zero]
      · exact (hf _).2 (by omega) (DG.deg_part ..)
  obtain ⟨c,hc,rfl⟩ := relCycle_exists (res_surjective _ _) r
  obtain ⟨Y,_,q,y,hq,e,kill⟩ := bundle h he hp (fun x => (hf x).1) _ _ hc
  have sq := TopPB.obj hp.continuous hq.continuous
  have proj := hq.pull sq.flip
  refine ⟨_,_,_,proj,⟨⟨(z,y),e.symm⟩,rfl⟩,?_⟩
  rw [DG.Hom.H_cl,DG.cl_eq_zero]
  exact (kill (he.pull proj) (hp.pull sq) proj.continuous (funext sq.w)).boundary

private lemma step (h : Erases X) (he : Nice E) {p : E → X} (hp : IsBundle p)
    (hf : ∀ x, PlaneLike (p ⁻¹' {x})) :
    Erases E := by
  have := h.nice.lc
  have := he.lc
  refine ⟨he,?_⟩
  intro F _ q hq N _ _ z a ha
  refine reduce (he.pull hq) ?_ z a ha
  intro T _ r hr
  have g := hq.comp hr
  exact high h (he.pull g) (hp.comp_cover g.isCoveringMap) fun x =>
    graph N (hf x) (g.restrictPreimage (p ⁻¹' {x}))

private lemma point [Subsingleton X] : Erases X := by
  refine ⟨nice .point,?_⟩
  intro Y _ p hp N _ _ y a ha
  have := (hp.isCoveringMap (p y)).1
  rw [show p ⁻¹' {p y} = univ from eq_univ_of_forall (fun _ => Subsingleton.elim _ _)] at this
  have := (Homeomorph.Set.univ Y).discreteTopology
  have f : IsFiniteCover (fun _ : Unit => y) :=
    ⟨.of_discreteTopology _,fun _ => toFinite _⟩
  exact ⟨_,_,_,f,⟨(),rfl⟩, by rw [bPull_const,ha,map_zero]⟩

/-- Artin towers erase. -/
theorem tower (h : ArtinSpace X) : Erases X := by
  induction h with
  | point => exact point
  | finite _ hp _ ih => exact ih.pull hp
  | plane p hp hf h ih => exact step ih (nice (.plane p hp hf h)) hp hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

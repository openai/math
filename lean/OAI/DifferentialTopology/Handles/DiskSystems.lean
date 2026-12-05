module

public import OAI.DifferentialTopology.Transversality
public import OAI.DifferentialTopology.CircleCoordinates
public import OAI.DifferentialTopology.DimensionBounds

/-! Generic disk systems, their transverse double points and relative perturbations. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev complexTwoSpace := ℂ × ℂ
def closedUnitDisk : Set ℂ := closedBall 0 1
@[simp] lemma mem_closedUnitDisk_iff {z} : z ∈ closedUnitDisk ↔ ‖z‖ ≤ 1 := mem_closedBall_zero_iff

@[simp] lemma localDim_complex (z : ℂ) : localDim z = 2 := Eq.trans (localDim_eq_finrank z) Complex.finrank_real_complex
@[simp] lemma localDim_complexTwoSpace (w : complexTwoSpace) : localDim w = 4 := by simp [localDim_split]
lemma dimension_complexTwoSpace : HasDimension complexTwoSpace 4 := localDim_complexTwoSpace

lemma isCompact_closedUnitDisk : IsCompact closedUnitDisk := isCompact_closedBall ..

abbrev ambientSelfMap := complexTwoSpace → complexTwoSpace
def diskMap (d : ambientSelfMap) : ℂ → complexTwoSpace := fun z => d (z, 0)

variable {I : Type}

def diskParameters (A : Set I) : Set (I× ℂ) := A ×ˢ closedUnitDisk
def evaluateDiskFamily (d : I → ambientSelfMap) : I× ℂ → complexTwoSpace := fun s => diskMap (d s.1) s.2
def diskImages (d : I → ambientSelfMap) (A : Set I) : Set complexTwoSpace :=
    (evaluateDiskFamily d) '' diskParameters A

/-- Clause at distinct preimages: transverse pair and no triple. -/
def DoublePointCondition (d : I → ambientSelfMap) (A : Set I) (p q : I× ℂ) :=
   TransverseAt (diskMap (d p.1)) (diskMap (d q.1)) p.2 q.2 ∧
   ∀ r ∈ diskParameters A, evaluateDiskFamily d r = evaluateDiskFamily d p → (r = p ∨ r = q)

structure GenericDiskFamily (d : I → ambientSelfMap) (A : Set I) (V : Set complexTwoSpace) :
    Prop where
   localDiffeoAt :∀ p ∈ diskParameters A, LocalDiffeoAt (d p.1) (p.2, 0)
   doublePoints :∀ {p q}, p ∈ diskParameters A → q ∈ diskParameters A → p ≠ q → evaluateDiskFamily d p ∈ V → evaluateDiskFamily d p = evaluateDiskFamily d q →
       DoublePointCondition d A p q

def BoundaryOutside (d : I → ambientSelfMap) (A : Set I) (V : Set complexTwoSpace) :=
   ∀ p ∈ diskParameters A, evaluateDiskFamily d p ∈ V → ‖p.2‖ < 1

variable {d : I → ambientSelfMap} {A B : Set I} {U V : Set complexTwoSpace}

lemma diskParameters_mono (h : A ⊆ B) : diskParameters A ⊆ diskParameters B := prod_mono h le_rfl

lemma diskImages_mono (d : I → ambientSelfMap) (h : A ⊆ B) : diskImages d A ⊆ diskImages d B :=
    image_mono (diskParameters_mono h)
lemma diskImages_eq (d : I → ambientSelfMap) (A : Set I) : diskImages d A =⋃i ∈ A, diskMap
    (d i) '' closedUnitDisk := by
 ext; simp [diskImages, evaluateDiskFamily, diskParameters, and_assoc]

lemma GenericDiskFamily.mono (b : GenericDiskFamily d A V) (h : B ⊆ A) (l : U ⊆ V) :
    GenericDiskFamily d B U := by
 refine ⟨fun _ k => b.localDiffeoAt _ (diskParameters_mono h k),?_⟩
 intro p q i j n u e
 have t := b.doublePoints (diskParameters_mono h i) (diskParameters_mono h j) n (l u) e
 exact ⟨t.1, fun r k => t.2 r (diskParameters_mono h k)⟩

lemma BoundaryOutside.mono (e : BoundaryOutside d A V) (h : B ⊆ A) (l : U ⊆ V) :
    BoundaryOutside d B U :=
 fun p i u => e p (diskParameters_mono h i) (l u)

lemma immersionAt_column (z : ℂ) : ImmersionAt (fun x : ℂ => (x, (0 : ℂ))) z :=
 (show LeftInverseGerm _ Prod.fst z from ⟨by fun_prop, by fun_prop, Eventually.of_forall fun _ => rfl⟩).immersionAt

lemma GenericDiskFamily.immersionAt (b : GenericDiskFamily d A V) {i z} (x : i ∈ A)
    (y : z ∈ closedUnitDisk) : ImmersionAt (diskMap (d i)) z :=
 (immersionAt_column z).join (b.localDiffeoAt (i, z) ⟨x, y⟩).toImmersionAt
lemma GenericDiskFamily.continuousOn_diskMap (b : GenericDiskFamily d A V) {i} (x : i ∈ A) :
    ContinuousOn (diskMap (d i)) closedUnitDisk :=
 fun _ y => (b.immersionAt x y).smoothAt.continuousAt.continuousWithinAt

lemma GenericDiskFamily.parametrizedDimension [Countable I] (b : GenericDiskFamily d A V) :
    CountablyParametrized 2 (diskImages d A) := by
 rw[diskImages_eq]
 exact countablyParametrized_biUnion (to_countable A) fun _ i => countablyParametrized_source _
    (fun _ j => (b.immersionAt i j).smoothAt) (by simp)
lemma GenericDiskFamily.isCompact_diskImages [Finite I] (b : GenericDiskFamily d A V) :
    IsCompact (diskImages d A) := by
 rw[diskImages_eq]
 exact (toFinite A).isCompact_biUnion fun _ i => isCompact_closedUnitDisk.image_of_continuousOn (b.continuousOn_diskMap i)

variable {f g : I → ambientSelfMap}

def SameDiskGerm (d f:I→ambientSelfMap)(p:I× ℂ) := f p.1 =ᶠ[𝓝 (p.2, (0:ℂ))] d p.1

lemma SameDiskGerm.eval_eq {p} (e : SameDiskGerm d f p) :
    evaluateDiskFamily f p = evaluateDiskFamily d p :=
 (show _ =ᶠ[𝓝 (p.2,(0:ℂ))] _ from e).eq_of_nhds
lemma SameDiskGerm.eventuallyEq_diskMap {p}(e:SameDiskGerm d f p):diskMap
    (f p.1)=ᶠ[𝓝 p.2] diskMap (d p.1):=
 EventuallyEq.comp_tendsto e (continuousAt_id.prodMk_nhds continuousAt_const)

/-- Change supported over V. -/
structure RelativeDiskPerturbation (d f : I → ambientSelfMap) (A : Set I)
    (V : Set complexTwoSpace) : Prop where
 fixedOutside :∀ p ∈ diskParameters A, evaluateDiskFamily d p ∉ V → SameDiskGerm d f p
 movesInside :∀ p ∈ diskParameters A, evaluateDiskFamily f p ∉ V → SameDiskGerm f d p

lemma RelativeDiskPerturbation.refl (d : I → ambientSelfMap) (A : Set I)
    (V : Set complexTwoSpace) : RelativeDiskPerturbation d d A V :=
 ⟨fun _ _ _ =>.rfl, fun _ _ _ =>.rfl⟩
lemma RelativeDiskPerturbation.symm (t : RelativeDiskPerturbation d f A V) :
    RelativeDiskPerturbation f d A V :=
 ⟨t.movesInside, t.fixedOutside⟩
lemma RelativeDiskPerturbation.mono (t : RelativeDiskPerturbation d f A V) (h : B ⊆ A)
    (l : V ⊆ U) : RelativeDiskPerturbation d f B U :=
 ⟨fun _ i v => t.fixedOutside _ (diskParameters_mono h i) (compl_subset_compl.mpr l v),
 fun _ i v => t.movesInside _ (diskParameters_mono h i) (compl_subset_compl.mpr l v)⟩

lemma RelativeDiskPerturbation.mem_iff (t : RelativeDiskPerturbation d f A V) {p : I× ℂ}
    (i : p ∈ diskParameters A) :
 evaluateDiskFamily f p ∈ V ↔ evaluateDiskFamily d p ∈ V :=
  not_iff_not.mp ⟨fun u => by rwa[ (t.movesInside p i u).eval_eq], fun u => by rwa[(t.fixedOutside p i u).eval_eq]⟩
lemma RelativeDiskPerturbation.trans (t : RelativeDiskPerturbation d f A V)
    (s : RelativeDiskPerturbation f g A V) : RelativeDiskPerturbation d g A V :=
 ⟨fun p i v => EventuallyEq.trans (s.fixedOutside p i ((t.mem_iff i).not.mpr v)) (t.fixedOutside p i v),
  fun p i v => EventuallyEq.trans (t.movesInside p i ((s.mem_iff i).not.mp v)) (s.movesInside p i v)⟩
lemma RelativeDiskPerturbation.mem_diskImages_of_not_mem (t : RelativeDiskPerturbation d f A V)
    {x} (v : x ∉ V) (i : x ∈ diskImages f A) : x ∈ diskImages d A := by
 obtain ⟨p, m, rfl⟩ := i
 exact ⟨p, m, (t.movesInside p m v).eval_eq⟩

lemma RelativeDiskPerturbation.preserves_disjoint (t : RelativeDiskPerturbation d f A V) {P}
    (l : Disjoint P V) (h : Disjoint P (diskImages d A)) : Disjoint P (diskImages f A) :=
 disjoint_left.mpr fun _ i j => disjoint_left.mp h i (t.mem_diskImages_of_not_mem (disjoint_left.mp l i) j)

lemma RelativeDiskPerturbation.preserves_doublePointCondition (t : RelativeDiskPerturbation d f A V)
   {p q : I× ℂ} (i : p ∈ diskParameters A) (j : q ∈ diskParameters A)
   (v : evaluateDiskFamily f p ∉ V) (e : evaluateDiskFamily f p = evaluateDiskFamily f q)
   (a : evaluateDiskFamily d p = evaluateDiskFamily f p → evaluateDiskFamily d p = evaluateDiskFamily d q → DoublePointCondition d A p q) :
   DoublePointCondition f A p q := by
 have g := t.movesInside p i v
 have h := t.movesInside q j (e ▸ v)
 have b := a g.eval_eq (g.eval_eq.trans <| e.trans h.eval_eq.symm)
 exact ⟨b.1.congrNear g.eventuallyEq_diskMap.symm h.eventuallyEq_diskMap.symm,
   fun _ k x => b.2 _ k ((t.movesInside _ k (x ▸ v)).eval_eq.trans <| x.trans g.eval_eq.symm)⟩

lemma RelativeDiskPerturbation.extend_genericity (t : RelativeDiskPerturbation d f A V)
    (a : GenericDiskFamily d A U) (b : GenericDiskFamily f A V) : GenericDiskFamily f A U :=
 ⟨b.localDiffeoAt, fun {p _} i j n u e => by
     by_cases v : evaluateDiskFamily f p ∈ V
     · exact b.doublePoints i j n v e
     exact t.preserves_doublePointCondition i j v e fun h => a.doublePoints i j n (h ▸ u)⟩

lemma RelativeDiskPerturbation.extend_boundaryOutside (t : RelativeDiskPerturbation d f A V)
    (a : BoundaryOutside d A U) (b : BoundaryOutside f A V) : BoundaryOutside f A U := by
 intro p i h
 by_cases v : evaluateDiskFamily f p ∈ V
 · exact b _ i v
 exact a _ i ((t.movesInside _ i v).eval_eq.symm ▸ h)

lemma RelativeDiskPerturbation.eq_off_support {i z} (t : RelativeDiskPerturbation d f A V)
  (h : i ∈ A) (s :‖z‖= 1)
  (v : diskMap (d i) z ∉ V) :
    diskMap (f i) z = diskMap (d i) z :=
 (t.fixedOutside (i, z) ⟨h, mem_closedUnitDisk_iff.mpr s.le⟩ v).eval_eq

lemma closedUnitDisk_nhds {z : ℂ} (h :‖z‖<1) : closedUnitDisk ∈ 𝓝 z :=
  closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr h)

end DifferentialTopology.Handles

end

end

end OAI

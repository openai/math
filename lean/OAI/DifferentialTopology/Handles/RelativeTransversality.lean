module

public import OAI.DifferentialTopology.Handles.DiskSystems
public import OAI.DifferentialTopology.GeneralPosition
public import OAI.DifferentialTopology.DiscreteSources
public import OAI.DifferentialTopology.NormalProjections

/-! Perturbations into general position with fixed boundary data. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {K L : Set X} {V : Set complexTwoSpace}
   {f g : X → complexTwoSpace}
structure GenericImmersion (f : X → complexTwoSpace) (K : Set X) (V : Set complexTwoSpace) :
    Prop where
 immersionAt :∀ x ∈ K, ImmersionAt f x
 doublePoints :∀ x ∈ K,∀ y ∈ K, x ≠ y → f x ∈ V → f x = f y → TransverseAt f f x y ∧ (∀ z ∈ K, f z = f x → z = x ∨ z = y)

lemma GenericImmersion.of_fixed_jet (b : GenericImmersion g L V) (j : FixedFirstJet f g L) :
    GenericImmersion f L V := by
 refine ⟨fun _ i => j.immersionAt i (b.immersionAt _ i),?_⟩
 intro x p y q n u e
 obtain ⟨i, r⟩ := b.doublePoints x p y q n (j.eqOn p ▸ u)
    ((j.eqOn p).symm.trans (e.trans (j.eqOn q)))
 exact ⟨((i.congr_firstJet (j.smoothAt _ p) (j.eqOn p) (j.sameDifferential _ p)).swap.congr_firstJet
       (j.smoothAt _ q) (j.eqOn q) (j.sameDifferential _ q)).swap, fun z k t =>
        r z k ((j.eqOn k).symm.trans (t.trans (j.eqOn p)))⟩

variable {N : Set (ParametrizedMap complexTwoSpace)}
lemma GenericImmersion.of_general_position (j : FixedFirstJet f g L) (m : GeneralPosition f K L N)
   (b : GenericImmersion g L V) (d : HasDimension X 2) : GenericImmersion f K V := by
 have nss : ∀ x : X, localDim x = 2 := d
 have t := b.of_fixed_jet j
 have h :∀ x ∈ K,∀ y ∈ K, x ≠ y → f x ∈ V → f x = f y → TransverseAt f f x y := by
   intro x p y q n u e
   by_cases i:x∈L
   · by_cases w:y∈L
     · exact (t.doublePoints _ i _ w n u e).1
     exact (m.transversePairs _ q _ p w n.symm (by simp[nss]) e.symm).swap
   exact m.transversePairs _ p _ q i n (by simp[nss]) e
 refine ⟨m.immersionAt j b.immersionAt d localDim_complexTwoSpace le_rfl,?_⟩
 intro x p y q n v e
 refine ⟨h _ p _ q n v e,?_⟩
 intro z a eq
 by_contra! r
 have t1:x∈L:=not_not.mp fun w=> m.avoidsTriples _ p _ q _ a w n r.1.symm
      (by simp[nss]) (h _ q _ a r.2.symm (e ▸ v) (by rw[eq, e])) e
 have t2:y∈L:=not_not.mp fun w=> m.avoidsTriples _ q _ p _ a w n.symm r.2.symm
      (by simp[nss]) (h _ p _ a r.1.symm v eq.symm) e.symm
 have t3:z∈L:=not_not.mp fun w=>m.avoidsTriples _ a _ p _ q w r.1 r.2
      (by simp[nss]) (h _ p _ q n v e) eq
 exact ((t.doublePoints _ t1 _ t2 n v e).2 _ t3 eq).elim r.1 r.2

lemma frequently_genericImmersion (k : IsCompact K) (l : IsCompact L)
 (a : ContinuousOn f K) (d : HasDimension X 2) (m : GenericImmersion g L V) (e : EqOn g f (L ∩ K)) :
 ∃ᶠh in compactOpenNhds K f, FixedFirstJet h g L ∧ GenericImmersion h K V:=
 (generalPosition_position k l countable_empty a (fun _ i => (m.immersionAt _ i).smoothAt) e).mono fun _ q =>
     ⟨q.1, GenericImmersion.of_general_position q.1 q.2 m d⟩

section
variable {I : Type} {A : Set I} {d : I → ambientSelfMap}

variable [TopologicalSpace I][SmoothRetract I][DiscreteTopology I]

lemma dimension_indexed_planes : HasDimension (I× ℂ) 2 := fun x => by rw[localDim_split, dimension_discrete, localDim_complex]

lemma GenericImmersion.of_generic_immersion
    (c : GenericImmersion (evaluateDiskFamily d) (diskParameters A) V)
   (h :∀ p ∈ diskParameters A, LocalDiffeoAt (d p.1) (p.2, 0)) : GenericDiskFamily d A V :=
 ⟨h, fun {p q} i j n u v => by
     obtain ⟨a, b⟩ := c.doublePoints _ i _ j n u v
     have z := inverseGerms_prod_discrete p.1 p.2
     have w := inverseGerms_prod_discrete q.1 q.2
     exact ⟨(show TransverseAt ((evaluateDiskFamily d) ∘ fun u => (p.1, u)) ((evaluateDiskFamily d) ∘ fun u => (q.1, u)) _ _ from ((a.front z.smoothAt z.localDiffeoAt.surjectiveDifferential).swap.front w.smoothAt w.localDiffeoAt.surjectiveDifferential).swap), b⟩⟩

lemma GenericDiskFamily.genericImmersion_of_diskFamily (b : GenericDiskFamily d A V) :
    GenericImmersion (evaluateDiskFamily d) (diskParameters A) V := by
 refine ⟨fun p i => immersionAt_discrete_slice_iff.mpr (show ImmersionAt (diskMap (d p.1)) p.2 from b.immersionAt i.1 i.2),
    fun p i q j n u e =>?_⟩
 obtain ⟨a, t⟩ := b.doublePoints i j n u e
 have z :∀ s : I× ℂ, InverseGerms Prod.snd (fun x => (s.1, x)) s := fun s => (inverseGerms_prod_discrete ..).flip
 have w:∀s,evaluateDiskFamily d=ᶠ[𝓝 s] diskMap (d s.1) ∘ Prod.snd:=
    fun s => ((z s).leftInverseNear.mono fun _ h => congr_arg (evaluateDiskFamily d) h.symm)
 exact ⟨((a.front (z p).smoothAt (z p).localDiffeoAt.surjectiveDifferential).swap.front (z q).smoothAt (z q).localDiffeoAt.surjectiveDifferential).swap.congrNear (w _) (w _), t⟩

variable {R : I× ℂ → complexTwoSpace}
lemma GenericImmersion.of_extension (c : GenericImmersion R (diskParameters A) V)
    (h :∀ u ∈ diskParameters A, LocalDiffeoAt (d u.1) (u.2, 0))
    (m : FixedFirstJet (evaluateDiskFamily d) R (diskParameters A)) : GenericDiskFamily d A V :=
 GenericImmersion.of_generic_immersion (c.of_fixed_jet m) h

omit [SmoothRetract I] [DiscreteTopology I] in
lemma diskParameters_compact [Finite I] : IsCompact (diskParameters A) :=
    (toFinite A).isCompact.prod isCompact_closedUnitDisk
end

lemma closedUnitDisk_homotopicOn : HomotopicOn (fun _ => 0) id closedUnitDisk closedUnitDisk := by

 refine ⟨fun w => w.1 • w.2, by fun_prop, fun w i => ?_, fun _ _ => zero_smul .., fun _ _ => one_smul ..,
    fun _ _ _ _ h => h.elim⟩
 rw [mem_closedUnitDisk_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg i.1.1]
 exact (mul_le_of_le_one_left (norm_nonneg _) i.1.2).trans (mem_closedUnitDisk_iff.mp i.2)

lemma exists_thickening_of_immersion {f : ℂ → complexTwoSpace}
    (a :∀ x ∈ closedUnitDisk, ImmersionAt f x) :
 ∃ d : ambientSelfMap, ∀ x ∈ closedUnitDisk, ThickeningAt d f x :=
 frame_thickeningAt _ isCompact_closedUnitDisk a (by simp) closedUnitDisk_homotopicOn

end DifferentialTopology.Handles

end

end

end OAI

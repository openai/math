module

public import OAI.DifferentialTopology.Handles.RelativeTransversality

namespace OAI

@[expose] public section

/-! Adding auxiliary disks to the system. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} {A : Set I} {d : I → ambientSelfMap} {U V : Set complexTwoSpace}

section
variable [TopologicalSpace I][DiscreteTopology I]
         {R : I× ℂ → complexTwoSpace}
lemma index_locally_constant {p : I× ℂ} :
   ∀ᶠq in 𝓝[diskParameters A] p,q.1=p.1:=
  Eventually.filter_mono nhdsWithin_le_nhds (continuousAt_fst.eventually
      (show ∀ᶠx in 𝓝 p.1,x=p.1 by simp))

lemma continuity_diskParameters (t :∀ i ∈ A, ContinuousOn (fun z => R (i, z)) closedUnitDisk) :
  ContinuousOn R (diskParameters A) := by
 intro x i
 refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun p => R (x.1, p.2)) ?_ ?_ ?_
 · exact ((t x.1 i.1).comp continuousOn_snd (fun _ j => j.2)) _ i
 · exact index_locally_constant.mono (by rintro ⟨i, y⟩ e; simp_all)
 · rfl

variable [SmoothRetract I]

lemma GenericImmersion.exists_diskFamily_extension (b : GenericDiskFamily d A V)
  (m : FixedFirstJet R (evaluateDiskFamily d) (diskParameters A))
  (t : GenericImmersion R (diskParameters univ) V) :
  ∃ g : I → ambientSelfMap, EqOn g d A ∧ GenericDiskFamily g univ V ∧
   EqOn (evaluateDiskFamily g) R (diskParameters univ) := by
 classical
 choose h a using fun i : I => exists_thickening_of_immersion (fun z y =>
      immersionAt_discrete_slice_iff.mp (t.immersionAt (i, z) ⟨trivial, y⟩))
 let g i := if i ∈ A then d i else h i
 have hd :∀ p, p ∈ diskParameters (univ : Set I) →
      (LocalDiffeoAt (g p.1) (p.2, 0) ∧ evaluateDiskFamily g p = R p ∧ differential (evaluateDiskFamily g) p = differential R p) := by
    intro p v
    by_cases i : p.1 ∈ A
    · have j : p ∈ diskParameters A := ⟨i, v.2⟩
      have j' :evaluateDiskFamily g=ᶠ[𝓝 p] evaluateDiskFamily d :=
        (continuousAt_fst.eventually (show ∀ᶠk in 𝓝 p.1,k∈A by simp[i])).mono
          fun _ e => by simp [evaluateDiskFamily, g, e]
      exact ⟨by simpa [g, i] using b.localDiffeoAt _ j,
          j'.eq_of_nhds.trans (m.eqOn j).symm, (differential_congrNear j').trans (m.sameDifferential _ j).symm⟩

    have w := a p.1 _ v.2
    have e:evaluateDiskFamily g =ᶠ[𝓝 p] R:=by
       filter_upwards[(inverseGerms_prod_discrete p.1 p.2).rightInverseNear,
          continuousAt_snd.eventually w.agreesOnZero]
       rintro ⟨k, u⟩ j f
       have k': p.1 = k := congr_arg Prod.fst j
       subst k
       simpa[evaluateDiskFamily, diskMap, g, i] using f
    exact ⟨by simpa[g, i] using w.localDiffeoAt, e.eq_of_nhds, differential_congrNear e⟩
 have cl : FixedFirstJet (evaluateDiskFamily g) R (diskParameters univ) :=
    ⟨fun _ j => (immersionAt_discrete_slice_iff.mpr ((immersionAt_column _).join (hd _ j).1.toImmersionAt)).smoothAt,
       fun _ j => (hd _ j).2.1, fun _ j => (hd _ j).2.2⟩
 exact ⟨_, fun _ j => ite_eq_left j,
      t.of_extension (fun _ j => (hd _ j).1) cl, cl.eqOn⟩

end

/-- Perturb and add arbitrary auxiliaries (complementary indices) in general position. -/
lemma GenericDiskFamily.exists_generic_diskFamily [Finite I]
  (b : GenericDiskFamily d A V)
  {R : I× ℂ → complexTwoSpace} {goal : I → (ℂ → complexTwoSpace) → Prop}
  (e : EqOn R (evaluateDiskFamily d) (diskParameters A))
  (c :∀ i, ContinuousOn (R ∘ fun z => (i, z)) closedUnitDisk)
  (s:∀i,∀ᶠt in compactOpenNhds closedUnitDisk (R ∘ fun z=>(i,z)),goal i t):
 ∃ g : I → ambientSelfMap, EqOn g d A ∧ GenericDiskFamily g univ V ∧ ∀ i, goal i (diskMap (g i)) := by
 let : TopologicalSpace I :=⊥
 let : DiscreteTopology I := ⟨rfl⟩
 let := discreteRetract I
 have m := frequently_genericImmersion diskParameters_compact diskParameters_compact
    (continuity_diskParameters (A := univ) (R := R) fun i _ => c i)
    dimension_indexed_planes b.genericImmersion_of_diskFamily (fun _ j => (e j.1).symm)
 have r (i) := (compactOpenNhds_pull (f := R) (K := diskParameters univ) (fun z : ℂ => (i, z))
     (by fun_prop) (fun _ v => ⟨trivial, v⟩)).eventually (eventually_eventually_compactOpen (s i))
 obtain ⟨h, ⟨l, q⟩, t⟩ := (m.and_eventually (eventually_all.mpr r)).exists
 obtain ⟨g, z, d, w⟩ := q.exists_diskFamily_extension b l
 exact ⟨_, z, d, fun i =>
   of_eventually_compactOpen ((t i).filter_mono (compactOpenNhds_mono le_rfl
       (fun _ k => w (x := (i, _)) ⟨trivial, k⟩)))⟩

variable {J : Type} {r : J → I} {c : J → ambientSelfMap}
def reindexSamples (r : J → I) (p : J× ℂ) : I× ℂ := (r p.1, p.2)

lemma diskParameters_cast (r : J → I) : diskParameters
    (range r) = reindexSamples r '' diskParameters univ := by
 ext x; rcases x with ⟨x, z⟩; simp [diskParameters, range, reindexSamples, and_comm]

lemma GenericDiskFamily.reindex (b : GenericDiskFamily d A V) (h : Injective r)
  (m : range r ⊆ A) (t : d ∘ r = c) : GenericDiskFamily c univ V := by
 subst c
 have w := fun {p} (i : p ∈ diskParameters univ) => show reindexSamples r p ∈ diskParameters A from ⟨m (mem_range_self _), i.2⟩
 have k : Injective (reindexSamples r) := fun _ _ e => Prod.ext (h (Prod.mk.inj e).1) (Prod.mk.inj e).2
 refine ⟨fun _ i => b.localDiffeoAt _ (w i),?_⟩
 intro p q i j n v e
 have y := b.doublePoints (w i) (w j) (mt (fun e => k e) n) v e
 exact ⟨y.1, fun _ l f => (y.2 _ (w l) f).imp (@k _ _) (@k _ _)⟩

/-- Push along an index injection. -/
lemma GenericDiskFamily.of_reindex_range (b : GenericDiskFamily c univ V) (e : d ∘ r = c) :
  GenericDiskFamily d (range r) V := by
 subst c
 constructor
 · rw[diskParameters_cast]; rintro _ ⟨_, i, rfl⟩; exact b.localDiffeoAt _ i
 rintro p q i j
 rw[diskParameters_cast] at i j
 obtain ⟨p, i, rfl⟩ := i; obtain ⟨q, j, rfl⟩ := j
 intro n v u
 have x := b.doublePoints i j (mt (congr_arg _) n) v u
 refine ⟨x.1,?_⟩
 rw [diskParameters_cast]
 rintro _ ⟨_, t, rfl⟩ z
 exact (x.2 _ t z).imp (congr_arg _) (congr_arg _)

lemma GenericDiskFamily.extend_with_vanishing_disks [Finite I][Finite J]
    (b : GenericDiskFamily d univ V)
 {r : J → ℂ → complexTwoSpace} {goal : J → (ℂ → complexTwoSpace) → Prop}
 (t :∀ j, ContinuousOn (r j) closedUnitDisk)
 (s:∀j,∀ᶠf in compactOpenNhds closedUnitDisk (r j),goal j f):
 ∃ g : I⊕J → ambientSelfMap, g ∘ Sum.inl = d ∧ GenericDiskFamily g univ V ∧ ∀ j, goal j (diskMap (g (.inr j))) := by
 let y : I⊕J → ambientSelfMap := Sum.elim d (fun _ _ => 0)
 let A := range (Sum.inl (β := J) (α := I))
 let R : I⊕J → ℂ → complexTwoSpace := Sum.elim (diskMap ∘ d) r
 have e : GenericDiskFamily y A V := b.of_reindex_range rfl
 have w':∀i,∀ᶠf in compactOpenNhds closedUnitDisk (uncurry R ∘ fun z=>(i,z)),
    Sum.elim (α := I) (fun _ _ => True) goal i f := by
   rintro (i|j)
   · exact Eventually.of_forall fun _ => trivial
   exact s j
 obtain ⟨g, z, a, k⟩ := e.exists_generic_diskFamily (R := uncurry R) (by
   unfold A; rw [diskParameters_cast]
   rintro _ ⟨_, _, rfl⟩; rfl)
   (Sum.rec (fun _ => b.continuousOn_diskMap (mem_univ _)) t) w'
 exact ⟨_, funext fun _ => z (mem_range_self _), a, fun j => k (.inr j)⟩

lemma diskImages_range (r : J → I) (d : I → ambientSelfMap) :
  diskImages d (range r) = diskImages (d ∘ r) univ := by
 unfold diskImages; rw[diskParameters_cast, image_image]; rfl

lemma boundaryOutside_range_iff (r : J → I) (d : I → ambientSelfMap) :
  BoundaryOutside d (range r) V ↔ BoundaryOutside (d ∘ r) univ V := by
 unfold BoundaryOutside
 rw [diskParameters_cast, forall_mem_image]
 rfl
lemma relativeDiskPerturbation_range_iff (r : J → I) (d h : I → ambientSelfMap) :
    RelativeDiskPerturbation d h (range r) V ↔ RelativeDiskPerturbation (d ∘ r) (h ∘ r) univ V := by
 have k {a t : I → ambientSelfMap} (w : RelativeDiskPerturbation a t (range r) V) :
    ∀ p ∈ diskParameters univ, evaluateDiskFamily (a ∘ r) p ∉ V → SameDiskGerm (a ∘ r) (t ∘ r) p := fun u m =>
         w.fixedOutside (reindexSamples r u) ⟨mem_range_self _, m.2⟩
 have j {a t : I → ambientSelfMap} (w : RelativeDiskPerturbation (a ∘ r) (t ∘ r) univ V) :
    ∀ p ∈ diskParameters (range r), evaluateDiskFamily a p ∉ V → SameDiskGerm a t p := by
      rw[diskParameters_cast]; rintro _ ⟨_, m, rfl⟩; exact w.fixedOutside _ m
 exact ⟨fun t => ⟨k t, k t.symm⟩, fun t => ⟨j t, j t.symm⟩⟩

end DifferentialTopology.Handles

end

end

end OAI

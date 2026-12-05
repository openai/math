module

public import OAI.DifferentialTopology.Handles.DiskSystems
public import OAI.DifferentialTopology.Handles.TransportTests
public import OAI.DifferentialTopology.Handles.SheetOrientations

/-! Neighborhoods of the attaching circles accessible through the complement. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} {A : Set I} {d : I → ambientSelfMap} {U V : Set complexTwoSpace}

def doublePointLocus (d : I → ambientSelfMap) (A : Set I) : Set complexTwoSpace :=
 {x|∃ p ∈ diskParameters A,∃ q ∈ diskParameters A, p ≠ q ∧ evaluateDiskFamily d p = x ∧ evaluateDiskFamily d q = x}
lemma unique_preimage {p q : I× ℂ} {x : complexTwoSpace}
  (u : x ∉ doublePointLocus d A) (i : p ∈ diskParameters A) (j : q ∈ diskParameters A)
  (e : evaluateDiskFamily d p = x) (f : evaluateDiskFamily d q = x) : p = q :=
 not_not.mp fun h => u ⟨_, i, _, j, h, e, f⟩

lemma GenericDiskFamily.finite_coincidence_pairs {i j} (b : GenericDiskFamily d A V) (a : i ∈ A)
    (h : j ∈ A) {S : Set complexTwoSpace}
  (s : Disjoint (doublePointLocus d A ∩ Vᶜ) S)
  (u : IsClosed S) :
  {z ∈ closedUnitDisk ×ˢ closedUnitDisk |
    (i, z.1) ≠ (j, z.2) ∧ diskMap (d i) z.1 ∈ S ∧ diskMap (d i) z.1 = diskMap (d j) z.2}.Finite := by

 refine (isCompact_closedUnitDisk.prod isCompact_closedUnitDisk).finite_of_locally_unique ?_
 intro z m
 have t := b.immersionAt a m.1
 have r := b.immersionAt h m.2
 by_cases n : (i, z.1) = (j, z.2)
 · rcases z with ⟨x, y⟩; change (i, x) = (j, y) at n; obtain ⟨rfl, rfl⟩ := Prod.mk.inj n
   obtain ⟨_, w, k⟩ := t.inj
   exact Eventually.filter_mono nhdsWithin_le_nhds <| by
     filter_upwards[continuousAt_fst.preimage_mem_nhds w, continuousAt_snd.preimage_mem_nhds w]
         using fun _ u v l => (l.1 (congrArg _ (k u v l.2.2))).elim
 apply Eventually.filter_mono nhdsWithin_le_nhds
 by_cases v : diskMap (d i) z.1 ∈ S
 · by_cases e : diskMap (d i) z.1 = diskMap (d j) z.2
   · have ic : (i, z.1) ∈ diskParameters A := ⟨a, m.1⟩
     have jc : (j, z.2) ∈ diskParameters A := ⟨h, m.2⟩
     have l := (b.doublePoints ic jc n (not_not.mp fun ne =>
       disjoint_left.mp s ⟨⟨_, ic, _, jc, n, rfl, e.symm⟩, ne⟩ v) e).1
     exact (l.sep (by simp)).mono fun _ k g => k g.2.2
   exact ((t.smoothAt.continuousAt.comp continuousAt_fst).ne_iff_eventually_ne
      (r.smoothAt.continuousAt.comp continuousAt_snd) |>.mp e).mono fun _ k g => (k g.2.2).elim
 exact ((t.smoothAt.continuousAt.comp continuousAt_fst).eventually
    (u.isOpen_compl.mem_nhds v)).mono fun _ k g => (k g.2.1).elim

variable [Finite I]
lemma GenericDiskFamily.doublePointLocus_fin (b : GenericDiskFamily d A V) {S : Set complexTwoSpace}
  (s : Disjoint (doublePointLocus d A ∩ Vᶜ) S)
  (u : IsClosed S) :
  (doublePointLocus d A ∩ S).Finite := by
 let bad (i j : ↥A) := {z ∈ closedUnitDisk ×ˢ closedUnitDisk |
    (i.val, z.1) ≠ (j.val, z.2) ∧ diskMap (d i) z.1 ∈ S ∧ diskMap (d i) z.1 = diskMap (d j) z.2}
 refine (finite_iUnion
   (fun i : ↥A => finite_iUnion (fun j : ↥A =>
     Set.Finite.image (s := bad i j) (diskMap (d i) ∘ Prod.fst) (b.finite_coincidence_pairs i.property j.property s u)))).subset ?_
 rintro _ ⟨⟨p, i, q, j, n, rfl, e⟩, k⟩
 exact mem_iUnion.mpr ⟨⟨_, i.1⟩, mem_iUnion.mpr ⟨⟨_, j.1⟩,
    ⟨(p.2, q.2), ⟨⟨i.2, j.2⟩, n, k, e.symm⟩, rfl⟩⟩⟩

lemma GenericDiskFamily.locallyFinite_doublePoints (b : GenericDiskFamily d A V) {x}
    (q : V ∈ 𝓝 x) :∃ T ∈ 𝓝 x, (doublePointLocus d A ∩ T).Finite := by
 obtain ⟨T, i, u, s⟩ := exists_mem_nhds_isClosed_subset q
 exact ⟨T, i, b.doublePointLocus_fin (disjoint_left.mpr fun _ a c => a.2 (s c)) u⟩

lemma GenericDiskFamily.isOpen_compl_doublePoints (b : GenericDiskFamily d A V) (v : IsOpen V) :
 IsOpen (V \ doublePointLocus d A) := isOpen_iff_mem_nhds.mpr fun x i => by
 obtain ⟨T, j, u⟩ := b.locallyFinite_doublePoints (v.mem_nhds i.1)
 exact inter_mem (v.mem_nhds i.1)
   (mem_of_superset (inter_mem j
      (u.isClosed.isOpen_compl.mem_nhds (mt And.left i.2))) fun _ p m => p.2 ⟨m, p.1⟩)

lemma GenericDiskFamily.parametrized_doublePoints (b : GenericDiskFamily d A V) (v : IsOpen V) :
    CountablyParametrized 0 (V ∩ doublePointLocus d A) := by
 refine local_countablyParametrized ?_
 intro x i
 obtain ⟨T, j, l⟩ := b.locallyFinite_doublePoints (v.mem_nhds i.1)
 refine ⟨_, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, j, le_rfl⟩,?_⟩
 exact l.countable.countablyParametrized.subset (fun _ m => ⟨m.2.2, m.1⟩)

lemma GenericDiskFamily.locally_represented_by_sheet {p : I× ℂ} (b : GenericDiskFamily d A V)
    (i : p ∈ diskParameters A)
  (l : evaluateDiskFamily d p ∉ doublePointLocus d A)
  {T} (m : T ∈ 𝓝 p.2) :
 ∀ᶠx in 𝓝 (evaluateDiskFamily d p), x∈diskImages d A→∃z∈T,diskMap (d p.1) z=x:= by
 classical
 obtain ⟨B, v, w, j⟩ := _root_.mem_nhds_iff.mp m
 let f k : Set ℂ := closedUnitDisk \ if k = p.1 then B else ∅
 have a (k : I) : IsCompact (f k) :=
    isCompact_closedUnitDisk.inter_right (IsOpen.isClosed_compl (by split <;> simp [w]))
 let out :=⋃k ∈ A, diskMap (d k) '' f k
 have c : IsCompact out := (toFinite A).isCompact_biUnion fun k e =>
    (a k).image_of_continuousOn ((b.continuousOn_diskMap e).mono sdiff_subset)
 have r : evaluateDiskFamily d p ∈ outᶜ := by
    intro g
    obtain ⟨k, h, z, u, y⟩ := mem_iUnion₂.mp g
    have t := unique_preimage l i (q := (k, z)) ⟨h, u.1⟩ rfl y
    apply u.2
    subst p; simpa using j
 filter_upwards [c.isClosed.isOpen_compl.mem_nhds r] with x e
 rintro ⟨⟨k, z⟩, u, rfl⟩
 have r : z ∈ (if k = p.1 then B else ∅) :=
   not_not.mp fun t => e (mem_iUnion₂.mpr ⟨k, u.1, z, ⟨u.2, t⟩, rfl⟩)
 split at r
 · subst k; exact ⟨_, v r, rfl⟩
 exact r.elim

def normalPlaneEquiv : ℂ ≃L[ℝ] coordinatePlane :=
 Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp[coordinatePlane]))
def normalCoordinates : complexTwoSpace → coordinatePlane := normalPlaneEquiv ∘ Prod.snd

lemma normalCoordinates_surjectiveDifferential (w) : SurjectiveDifferential normalCoordinates w := by
 have h : SmoothAt normalPlaneEquiv w.2 := by fun_prop
 refine SurjectiveDifferential.join (SmoothAt.snd _) h ?_ ?_
 · intro u _; exact ⟨(0, u), by rw[differential_apply_snd, tangentProjection_eq_id]; rfl⟩
 intro u _
 exact ⟨_, Eq.trans (differential_apply_lin normalPlaneEquiv.toContinuousLinearMap _ _) (normalPlaneEquiv.apply_symm_apply u)⟩

lemma definingSubmersion_of_inverseGerms {c g : complexTwoSpace → complexTwoSpace} {z}
  (e : InverseGerms c g (z, 0))
  (p:∀ᶠw in 𝓝 (c (z,0)), w∉U ↔ (g w).2=0):
  DefiningSubmersion U (normalCoordinates ∘ g) (c (z, 0)) := by
 have h := e.flip.localDiffeoAt
 have a : SmoothAt normalCoordinates (g (c (z, 0))) := by unfold normalCoordinates; fun_prop
 refine ⟨h.smoothAt.thenComp a, SurjectiveDifferential.join h.smoothAt a h.surjectiveDifferential (normalCoordinates_surjectiveDifferential _),
    by simp[normalCoordinates, e.leftInverse_apply],?_⟩
 exact p.mono (by simp [normalCoordinates])

def diskExterior (d : I → ambientSelfMap) (A : Set I) (V : Set complexTwoSpace) := V\diskImages d A

lemma GenericDiskFamily.trivialMeridian (b : GenericDiskFamily d A V) (v : IsOpen V) : IsOpen
    (diskExterior d A V) := v.sdiff b.isCompact_diskImages.isClosed
omit [Finite I] in
lemma diskExterior_iff {x} (u : x ∈ V) : x ∉ diskExterior d A V ↔ x ∈ diskImages d A :=
  ⟨fun h => not_not.mp fun l => h ⟨u, l⟩, fun h a => a.2 h⟩

lemma GenericDiskFamily.exists_definingSubmersion (b : GenericDiskFamily d A V)
    (e : BoundaryOutside d A V) (v : IsOpen V)
 {x} (i : x ∈ V) (m : x ∈ diskImages d A) (n : x ∉ doublePointLocus d A) : ∃ μ, DefiningSubmersion (diskExterior d A V) μ x := by
 obtain ⟨p, t, rfl⟩ := m
 obtain ⟨g, h⟩ := (b.localDiffeoAt _ t).inverseGerms
 refine ⟨_, definingSubmersion_of_inverseGerms h ?_⟩
 have r : closedUnitDisk ∈ 𝓝 (g (evaluateDiskFamily d p)).1 := by
   change closedUnitDisk ∈ 𝓝 (g (d _ _)).1; rw[h.leftInverse_apply]
   exact closedUnitDisk_nhds (e _ t i)
 filter_upwards [v.mem_nhds i, h.rightInverseNear,
    h.inverseSmoothAt.continuousAt.fst.eventually r,
    b.locally_represented_by_sheet t n ((immersionAt_column _).smoothAt.continuousAt.eventually h.leftInverseNear)] with y u a k f
 rw[diskExterior_iff u]

 constructor
 · intro w
   obtain ⟨z, b, j⟩ := f w
   rw [← j]
   change g (d _ (z, 0)) = (z, 0) at b
   unfold diskMap; rw [b]
 intro l
 exact ⟨(p.1, (g y).1), ⟨t.1, k⟩, by change d p.1 ((g y).1, 0) = y; rw[←l]; exact a⟩

def regularExterior (d : I → ambientSelfMap) (A : Set I) (V P : Set complexTwoSpace) :=
    (V \ doublePointLocus d A)\P

lemma GenericDiskFamily.coveredByPatches (b : GenericDiskFamily d A V)
    (e : BoundaryOutside d A V) (v : IsOpen V)
  {P} (p : IsClosed P) (s : Disjoint P (diskImages d A)) :
 CoveredByPatches (diskExterior d A V) V (regularExterior d A V P) := by
 let clean := V \ diskExterior d A V
 have a (x) (i : x ∈ clean) (m : x ∈ regularExterior d A V P) := b.exists_definingSubmersion e v i.1 ((diskExterior_iff i.1).mp i.2) m.1.2
 refine CoveredByPatches.of_complement_chart ⟨b.trivialMeridian v, v, sdiff_subset, a, 0, (b.parametrized_doublePoints v).subset ?_, by simp⟩
    ((b.isOpen_compl_doublePoints v).sdiff p) ?_
 · intro x ⟨hx, n⟩
   exact ⟨hx.1, not_not.mp fun l => n ⟨⟨hx.1, l⟩, disjoint_right.mp s ((diskExterior_iff hx.1).mp hx.2)⟩⟩
 intro x t h
 obtain ⟨_, q⟩ := a x t h
 obtain ⟨_, _, _, _, l, w⟩ := q.exists_patchInverse (localDim_complexTwoSpace x)
 exact ⟨_, l, w.productPatch⟩

end DifferentialTopology.Handles

end

end

end OAI

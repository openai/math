import OAI.Geometry.DifferentialTopology.Surgery.FingerIsotopy

/-!
Relate trivial transport on a circle to a disk filling. Move immersed disks so that a family of
loops bounds disks in their complement.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

variable {V U K : Set X}

def paramLoop : Time → UnitCircle := fun t => circleParam t.val

def circleLoop (a : UnitCircle→X) : Time→X := a ∘ paramLoop

@[simp] lemma paramLoop_zero : paramLoop 0 = 1 := circleParam_zero

@[simp] lemma paramLoop_one : paramLoop 1 = 1 := circleParam_one

@[fun_prop] lemma paramLoop_cont : Continuous paramLoop :=
 (continuous_iff_continuousAt.mpr fun x => (smoothAt_circleParam x).cont).comp
   continuous_subtype_val

theorem paramLoop_surj : Surjective paramLoop := fun w =>
 let ⟨x, h, k⟩ := circleParam_Ico 0 w; ⟨⟨x, h.1, by simpa using h.2.le⟩, k⟩

structure BoundsIn (V : Set X) (a : UnitCircle→X) : Prop extends ContinuousInto a V where
 trivialTransport : TrivialTransport V (circleLoop a)

variable {a b : UnitCircle→X}

lemma ContinuousInto.circleParam (h : ContinuousInto a V) : ContinuousInto (circleLoop a) V :=
  h.comp_left paramLoop_cont

lemma BoundsIn.mono (d : BoundsIn V a) (u : V ⊆ U) : BoundsIn U a :=
   ⟨d.toContinuousInto.mono u, fun _ h => d.trivialTransport _ (h.mono u)⟩

def circleRestriction (d : ℂ→X) : UnitCircle→X := d ∘ Subtype.val

structure DiskFilling (V : Set X) (a : UnitCircle→X) (d : ℂ→X) : Prop where
 continuousOn : ContinuousOn d closedUnitDisk
 mapsTo : MapsTo d closedUnitDisk V
 boundary_eq : circleRestriction d = a

lemma circle_mem_disk (t : UnitCircle) : t.val ∈ closedUnitDisk :=
  mem_closedUnitDisk.mpr (UnitSphere.unit t).le

lemma unitCircleSet_continuousInto {f : ℂ→X}
  (c : ContinuousOn f closedUnitDisk)(m : MapsTo f closedUnitDisk V) : ContinuousInto
    (circleRestriction f) V :=
 ⟨c.comp_continuous continuous_subtype_val circle_mem_disk, fun t => m (circle_mem_disk t)⟩

lemma BoundsIn.from
  (q : DifferentialTopology.HomotopicOn a b univ V)(t : BoundsIn V b) : BoundsIn V a := by
 refine ⟨⟨continuousOn_univ.mp q.cont, fun z => q.maps trivial⟩, ?_⟩
 intro G _ H h
 obtain ⟨_, _, y⟩ :=
   HomotopicOn.conjugate h q (p := paramLoop) ⟨paramLoop_cont, fun _ => trivial⟩ (by simp)
 exact y.trans (by rw [show b∘paramLoop = circleLoop b from rfl, t.trivialTransport _ h]; simp)

lemma boundsIn_const {x : X} (m : x ∈ V) : BoundsIn V (fun _ => x) :=
 ⟨ContinuousInto.const m, fun _ h => h.const x m⟩

lemma BoundsIn.of_disk {d : ℂ→X}
  (m : MapsTo d closedUnitDisk V)(c : ContinuousOn d closedUnitDisk) :
    BoundsIn V (circleRestriction d) :=
 BoundsIn.from (((closedUnitDisk_homotopicOn.swap.compWith c m).precomp
       continuous_subtype_val.continuousOn
      (fun t _ => circle_mem_disk t)))
   (boundsIn_const (m (mem_closedUnitDisk.mpr <| by simp)))

lemma BoundsIn.exists_diskFilling (h : BoundsIn V a) : ∃d, DiskFilling V a d := by
 classical
 let f : X→V := fun x : X => if i : x ∈ V then ⟨x, i⟩ else ⟨a 1, h.mem _⟩
 have v : ContinuousOn f V := IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (continuousOn_id.congr fun x t => by simp[f, t])
 let t : Sphere 2→V := f ∘ a ∘ sphereIsometry realCircleIsometry.symm
 have k : t ∘ realCircleParam = f ∘circleLoop a :=
    funext fun u => congr_arg (f ∘ a) (sphereIsometry_symm realCircleIsometry _)
 have s : TrivialTransport univ (t ∘ realCircleParam) := by
   rw[k];exact fun _ b => h.trivialTransport _ (b.pullback v (mapsTo_univ ..))
 obtain ⟨g, c, w⟩ := s.diskFilling
    ((h.toContinuousInto.comp_right v (mapsTo_univ ..)).continuous.comp
        (continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).cont))

 let r : ℂ→Ball 2 := fun z => if p : z ∈ closedUnitDisk then
    ⟨realCircleIsometry z, mem_closedBall_zero_iff.mpr (le_of_eq_of_le (realCircleIsometry.norm_map z) (mem_closedUnitDisk.mp p))⟩ else 0
 have u : ContinuousOn r closedUnitDisk := IsEmbedding.subtypeVal.continuousOn_iff.mpr
    (realCircleIsometry.continuous.continuousOn.congr fun z i => by simp only [r, dite_eq_left i, comp_apply])
 refine ⟨_, (continuous_subtype_val.comp c).comp_continuousOn u,
    fun z _ => (g (r z)).prop, ?_⟩
 funext z; have e := congr_fun w (sphereIsometry realCircleIsometry z)
 simp only [comp_apply, t, sphereIsometry_symm] at e
 change (g (r z.val)).val = _
 rw[show r z.val = boundaryInclusion (sphereIsometry realCircleIsometry z) by unfold r;rw[dite_eq_left (circle_mem_disk z)];rfl, e]
 simp [f, h.mem z]

lemma BoundsIn.compact (d : BoundsIn V a) : ∃K : Set X, IsCompact K ∧ K ⊆ V ∧ BoundsIn K a := by
 obtain ⟨f, x⟩ := d.exists_diskFilling
 exact ⟨_, isCompact_closedUnitDisk.image_of_continuousOn x.continuousOn,
     image_subset_iff.mpr x.mapsTo,
     x.boundary_eq ▸ BoundsIn.of_disk (V := f '' closedUnitDisk) (fun _ i => mem_image_of_mem _ i) x.continuousOn⟩

lemma BoundsIn.comp {Y : Type}[TopologicalSpace Y] {f : X→Y} {L : Set Y} (d : BoundsIn V a)
  (c : ContinuousOn f V)(m : MapsTo f V L) : BoundsIn L (f∘a) :=
  ⟨d.toContinuousInto.comp_right c m, fun _ g => d.trivialTransport _ (g.pullback c m)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {I : Type} {A : Set I} {d : I→ChartMap} {U V : Set ComplexPlanePair}

def CommutesOnKernel (U V : Set ComplexPlanePair) {G : Type}[Group G]
    (H : (Time→ComplexPlanePair)→G) :=
 ∀ {p q : Time→ComplexPlanePair}, ContinuousInto p U→ ContinuousInto q U→p 0 = p 1→q 0 = q 1→p 0 =
   q 0→
   TrivialTransport V p→TrivialTransport V q→Commute (H p) (H q)

variable {T : Set (Time→ComplexPlanePair)} [Finite I] {P : Set ComplexPlanePair}

theorem exists_replacement_killing_paths
  (b : GenericDisks d A V)(m : InteriorIn d A V)
  (o : IsOpen V)(c : IsClosed P)(l : Disjoint P (diskUnion d A))(p : SmoothDimLE 2 P)
  (s : T.Finite)(i : ∀f ∈ T, ContinuousInto f (V∩P))
  (law : ∀{G : Type}[Group G](H : (Time→ComplexPlanePair)→G), PathCharacter
      (diskComplement d A V) H→CommutesOnKernel (diskComplement d A V) V H→
      ∀f ∈ T, H f = 1) :
 ∃g : I→ChartMap, GenericDisks g A V ∧ InteriorIn g A V ∧ RelativeReplacement d g A (V\P) ∧
   KillsPaths (diskComplement g A V) T := by
 have left := b.coveredComplement m o c l
 have u : regularComplement d A V P ⊆ V\P := fun _ t => ⟨t.1.1, t.2⟩

 have h :
     FingerData (diskComplement d A V) V (regularComplement d A V P) (regularComplement d A V P) P
       T :=
    ⟨complexPlanePair_hasDimension, b.isOpen_complement o, o, sdiff_subset, c, u, u,
      b.dim_le.subset (fun _ y => (mem_diskComplement y.1).mp y.2), p, fun H t v =>
         law H t (fun {_ _} => v.commute t left left), s,
      fun f x => (i f x).mono (fun _ k => ⟨⟨k.1, disjoint_left.mp l k.2⟩, k.2⟩)⟩
 obtain ⟨_, _, _, _, a⟩ := h.exists_fingerIsotopy
 obtain ⟨e, j⟩ := PanelMoves.exists_movedDisks a b m
 exact ⟨_, j.generic_near, j.moves_interior, j.topples.mono le_rfl a.windows_subset,
         j.moves.killsPaths _ (j.displacedSystem o)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

abbrev CircleMap := UnitCircle → ComplexPlanePair

variable {J : Type}

/-- Based commutators of the prescribed loop transports control transport in the exterior. -/
def CommutatorsKillLoop (U : Set ComplexPlanePair) (t : CircleMap) (a : Finset CircleMap) : Prop :=
 ∀{G : Type}[Group G](H : (Time→ComplexPlanePair)→G), PathCharacter U H→
     (∀x ∈ a, ∀y ∈ a, x 1 = y 1 → Commute (H (circleLoop x)) (H (circleLoop y)))→ H (circleLoop t) =
       1

def fillingRegion (O:Set ComplexPlanePair)(K:J→Set ComplexPlanePair)(j:J):= O \ ⋃k∈{m|j≠m},K k

structure LoopRequests (O : Set ComplexPlanePair) (R : J→Set ComplexPlanePair) (t : J→CircleMap)
    (a : J→Finset CircleMap) :
    Prop where
 isOpen : IsOpen O
 compact : ∀j, IsCompact (R j)
 dim_le : ∀j, SmoothDimLE 2 (R j)
 disjoint : Pairwise (Disjoint on R)
 supported : ∀j, ContinuousInto (t j) (O∩R j)
 loops_supported : ∀j, ∀x ∈ a j, ContinuousInto x (O∩R j)
 bounds : ∀j, ∀x ∈ a j, BoundsIn (fillingRegion O R j) x
 relation : ∀j, CommutatorsKillLoop (O∩R j) (t j) (a j)

variable {O : Set ComplexPlanePair} {R K : J→Set ComplexPlanePair}
 {t : J→CircleMap}{a : J→Finset CircleMap}{j k : J}

lemma isOpen_fillingRegion [Finite J] (w : IsOpen O) (m : ∀k, IsCompact (K k)) :
    IsOpen (fillingRegion O K j) :=
 w.sdiff ((toFinite _).isCompact_biUnion fun _ _ => m _).isClosed

lemma subset_fillingRegion (dis : Pairwise (Disjoint on K)) : O∩K j ⊆ fillingRegion O K j :=
  fun x a => ⟨a.1, fun h => by obtain ⟨_, n, t⟩ := mem_iUnion₂.mp h; exact disjoint_left.mp (dis n) a.2 t⟩

lemma disjoint_other (n : j ≠ k) : Disjoint (fillingRegion O K j) (K k) :=
 disjoint_left.mpr fun _ i r => i.2 (mem_iUnion₂.mpr ⟨k, n, r⟩)

theorem LoopRequests.solve_one
  {I : Type}[Finite I][Finite J]{d : I→ChartMap}{A : Set I}
  (h : LoopRequests O R t a)
  (m : ∀k, IsCompact (K k))
  (inc : R j ⊆ K j)
  (dis : Pairwise (Disjoint on K))
  (b : GenericDisks d A O)
  (p : Disjoint (K j) (diskUnion d A))
  (e : InteriorIn d A (fillingRegion O K j))
  (c : ∀x ∈ a j, BoundsIn (fillingRegion O K j) x) :
 ∃g W, GenericDisks g A O ∧ RelativeReplacement d g A (fillingRegion O K j) ∧
    IsCompact W ∧ R j ⊆ W ∧ W ⊆ R j∪O ∧
    (∀k : J, j ≠ k→Disjoint W (K k)) ∧ Disjoint W (diskUnion g A) ∧ BoundsIn (W∩O) (t j) := by
 let V := fillingRegion O K j
 let S := O∩R j

 have s : S ⊆ V∩R j := fun _ x => ⟨subset_fillingRegion dis ⟨x.1, inc x.2⟩, x.2⟩
 have dR : Disjoint (R j) (diskUnion d A) := p.mono_left inc
 have l : S ⊆ diskComplement d A V := fun _ x => ⟨(s x).1, disjoint_left.mp dR x.2⟩
 obtain ⟨g, b', -, v, x⟩ :=
   exists_replacement_killing_paths (T := {circleLoop (t j)}) (b.mono le_rfl sdiff_subset)
    e (isOpen_fillingRegion h.isOpen m) (h.compact _).isClosed dR (h.dim_le j) (finite_singleton _)
    (by rintro _ rfl;exact (h.supported j).circleParam.mono s)

    (fun H t b w q =>
      mem_singleton_iff.mp q ▸ h.relation j H (t.mono l) (fun _ px _ py z => b
        ((h.loops_supported _ _ px).mono l).circleParam
        ((h.loops_supported _ _ py).mono l).circleParam
        (by simp[circleLoop]) (by simp[circleLoop]) (by simp[circleLoop, z])
        (c _ px).trivialTransport (c _ py).trivialTransport))
 have dg : Disjoint (R j) (diskUnion g A) := v.avoid (disjoint_sdiff_self_right) dR
 have a : S ⊆ diskComplement g A V := fun _ y => ⟨(s y).1, disjoint_left.mp dg y.2⟩
 obtain ⟨P, r, u, f⟩ := BoundsIn.compact (V := diskComplement g A V)
   ⟨(h.supported j).mono a,
      fun _ t => x _ t _ (mem_singleton _)⟩
 refine ⟨g, R j∪P, ?_, ?_, (h.compact _).union r, subset_union_left,
     union_subset_union (subset_refl _) (fun _ n => (u n).1.1),
     fun k n => ?_, disjoint_union_left.mpr ⟨dg, disjoint_left.mpr (fun _ w => (u w).2)⟩,
     f.mono (fun _ w => ⟨Or.inr w, (u w).1.1⟩)⟩
 · exact (v.mono le_rfl sdiff_subset).replace b b'
 · exact v.mono le_rfl sdiff_subset
 exact disjoint_union_left.mpr
    ⟨(dis n).mono_left inc, disjoint_left.mpr fun _ w => disjoint_left.mp (disjoint_other n) (u w).1⟩

abbrev RequestIndex (a : J→Finset CircleMap) : Type := Σj : J,↥(a j)

abbrev ExtendedFamily (I : Type) (a : J→Finset CircleMap) : Type := I ⊕ RequestIndex a

variable {I : Type}

def activeIndices (I : Type) (a : J→Finset CircleMap) (L : Set J) : Set (ExtendedFamily I a) :=
    {i|Sum.rec (motive:=fun _=>Prop) (fun _=>True) (fun u=>u.1∈L) i}

structure PartialSolutions (O : Set ComplexPlanePair) (R K : J→Set ComplexPlanePair)
    (t : J→CircleMap)
   (a : J→Finset CircleMap)(d : ExtendedFamily I a→ChartMap)(L : Set J) : Prop where
 compact : ∀j, IsCompact (K j)
 disjoint : Pairwise (Disjoint on K)
 contains : ∀j, R j ⊆ K j
 solved : ∀j ∉ L, K j ⊆ R j∪O ∧ BoundsIn (K j∩O) (t j)
 avoids : ∀j, Disjoint (K j) (diskUnion d (activeIndices I a (L\{j})))
 generic : GenericDisks d (activeIndices I a L) O
 interior : InteriorIn d (range Sum.inl) O
 pending : ∀j ∈ L, ∀x:↥(a j), MapsTo (coreDisk (d (.inr ⟨j, x⟩))) closedUnitDisk O ∧
         DifferentialTopology.HomotopicOn x.val (circleRestriction (coreDisk (d (.inr ⟨j, x⟩)))) univ (O∩K j)

variable {L : Set J} {d : ExtendedFamily I a→ChartMap}

lemma activeIndices_mono{E : Set J} (h : E ⊆ L) : activeIndices I a E ⊆ activeIndices I a L := by
 rintro (_|_)
 · exact fun _ => trivial
 exact fun x => h x

lemma activeIndices_base : range (@Sum.inl I (RequestIndex a)) ⊆ activeIndices I a L := by
  rintro _ ⟨u, rfl⟩;exact trivial

lemma PartialSolutions.fillable (q : PartialSolutions O R K t a d L) (h : j ∈ L) :
 ∀x ∈ a j, BoundsIn (fillingRegion O K j) x := by
 intro x v
 let i : ExtendedFamily I a := .inr ⟨j, ⟨x, v⟩⟩
 have y : i ∈ activeIndices I a L := h
 obtain ⟨b, c'⟩ := q.pending j h ⟨x, v⟩
 have c :
     DifferentialTopology.HomotopicOn x (circleRestriction (coreDisk (d i))) univ
       (fillingRegion O K j) :=
   c'.weaken le_rfl (subset_fillingRegion q.disjoint) le_rfl
 refine BoundsIn.from c (BoundsIn.of_disk (fun z u => ⟨b u, ?_⟩) (q.generic.cont y))
 intro w
 obtain ⟨k, g, r⟩ := mem_iUnion₂.mp w
 exact disjoint_left.mp (q.avoids k) r ⟨(i, z), ⟨show i ∈ activeIndices I a _ from And.intro h g,
       u⟩, rfl⟩

lemma PartialSolutions.ready (q : PartialSolutions O R K t a d L) (j : J) :
 InteriorIn d (activeIndices I a (L\{j})) (fillingRegion O K j) := by
 rintro ⟨i, z⟩ ⟨v, r⟩ t
 cases i with
 | inl i=> exact q.interior _ ⟨mem_range_self _,r⟩ t.1
 | inr u=>
   change u.1 ∈ L\{j} at v
   refine lt_of_le_of_ne (mem_closedUnitDisk.mp r) ?_
   intro e
   let p : UnitCircle := ⟨z, mem_sphere_zero_iff_norm.mpr e⟩
   exact disjoint_left.mp (disjoint_other (k := u.1) (n := Ne.symm v.2)) t
     (((q.pending u.1 v.1 u.2).2.swap.maps (mem_univ p)).2)

lemma PartialSolutions.erase [Finite I][Finite J]
  (h : LoopRequests O R t a)
  (q : PartialSolutions O R K t a d L)(i : j ∈ L) :
 ∃K' g, PartialSolutions O R K' t a g (L\{j}) ∧ RelativeReplacement d g (range Sum.inl) O := by
 classical
 let A := activeIndices I a (L\{j})
 obtain ⟨g, W, b, y, c, v, w, m, n, s⟩ := h.solve_one q.compact (q.contains j) q.disjoint
    (q.generic.mono (activeIndices_mono sdiff_subset) le_rfl)
    (q.avoids j) (q.ready j) (q.fillable i)
 let r := y.mono activeIndices_base sdiff_subset
 refine ⟨fun k => if k = j then W else K k, g,
    ⟨?_, ?_, ?_, ?_, ?_, b, ?_, ?_⟩, r⟩
 · intro k;split
   · exact c
   exact q.compact k
 · intro k l a'
   change Disjoint (if k = j then _ else _) (if l = j then _ else _)
   split
   · subst k; rw [ite_eq_right a'.symm]; exact m l a'
   rename_i e
   split
   · exact (m k (Ne.symm e)).symm
   exact q.disjoint a'
 · intro k;split
   · subst k;exact v
   exact q.contains k
 · intro k t';split
   · subst k;exact ⟨w, s⟩
   rename_i e
   exact q.solved _ (fun t'' => t' ⟨t'', e⟩)

 · intro k;split
   · exact n.mono_right (diskUnion_mono _ (activeIndices_mono sdiff_subset))
   rename_i e
   exact (y.mono (activeIndices_mono sdiff_subset) le_rfl).avoid (disjoint_other (Ne.symm e)).symm
     ((q.avoids k).mono_right (diskUnion_mono _ (activeIndices_mono (E := (L\{j})\{k}) (L := L\{k}) fun _ t => ⟨t.1.1, t.2⟩)))
 · exact fun _ u d => q.interior _ u ((r.mem_iff u).mp d)
 intro k u x
 have e : k ≠ j := u.2
 rw[ite_eq_right e]
 obtain ⟨t, j'⟩ := q.pending _ u.1 x
 exact ⟨fun p z => ((y.mono le_rfl sdiff_subset).mem_iff
    (p := (Sum.inr ⟨k, x⟩, p)) ⟨u, z⟩).mpr (t z),
   j'.congr (fun _ _ => rfl)
   fun p _ => y.eq_off_support u (UnitSphere.unit p)
      (disjoint_right.mp (disjoint_other (Ne.symm e)) (j'.swap.maps (mem_univ p)).2)⟩

lemma PartialSolutions.finish [Finite I][Finite J]
  (h : LoopRequests O R t a)(q : PartialSolutions O R K t a d L) :
 ∃K' g, PartialSolutions O R K' t a g ∅∧RelativeReplacement d g (range Sum.inl) O := by
 have f := toFinite L
 induction L, f using Set.Finite.induction_on generalizing K d with
 | empty=> exact ⟨_,_,q,.self ..⟩
 | @insert i l m _ u=>
    obtain ⟨_, _, n, v⟩ := q.erase h (mem_insert ..)
    rw [show insert i l\{i} = l by grind] at n
    obtain ⟨_, _, b, x⟩ := u n
    exact ⟨_, _, b, v.trans x⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {J : Type} [Finite J]

lemma disjoint_compact_nhds
  {X : Type*} [TopologicalSpace X][T2Space X][LocallyCompactSpace X][NormalSpace X]
  (R : J→Set X)(c : ∀j, IsCompact (R j))(p : Pairwise (Disjoint on R))
  {M : J→Set X}(u : ∀j, M j∈𝓝ˢ (R j)) :
 ∃K : J→Set X, Pairwise (Disjoint on K) ∧ ∀j, K j∈𝓝ˢ (R j) ∧ IsCompact (K j) ∧ K j ⊆ M j := by
 have e : (univ : Set J).PairwiseDisjoint fun j => 𝓝ˢ (R j) :=
    fun i _ j _ n => disjoint_nhdsSet_nhdsSet
       (c i).isClosed (c j).isClosed (p n)
 obtain ⟨t, a, b⟩ := e.exists_mem_filter finite_univ
 choose K q r using fun i =>
   (c i).nhdsSet_basis_isCompact_isClosed.mem_iff.mp (inter_mem (u i) (a i))
 exact ⟨_, fun {i j} n => Disjoint.mono (Subset.trans (r i) inter_subset_right)
       (Subset.trans (r j) inter_subset_right) (b trivial trivial n),
     fun j => ⟨(q j).1, (q j).2.1,
        Subset.trans (r j) inter_subset_left⟩⟩

variable {O : Set ComplexPlanePair} {R K : J→Set ComplexPlanePair}
 {t : J→CircleMap}{a : J→Finset CircleMap}{j k : J}

omit [Finite J] in
lemma LoopRequests.exists_compact_fillings (h : LoopRequests O R t a) (j : J) :
 ∃W : Set ComplexPlanePair, IsCompact W ∧ W ⊆ fillingRegion O R j ∧ ∀x ∈ a j, BoundsIn W x := by
 choose w d p q using fun x:↥(a j) => (h.bounds j x x.prop).compact
 exact ⟨_, isCompact_iUnion d, iUnion_subset p, fun x m =>
     (q ⟨x, m⟩).mono (subset_iUnion ..)⟩

lemma LoopRequests.expand_regions {W} (h : LoopRequests O R t a)
  (c : IsClosed W)(u : ∀j, Disjoint (R j) W) :
 ∃K : J→Set ComplexPlanePair, Pairwise (Disjoint on K) ∧
   (∀j, K j∈𝓝ˢ (R j) ∧ IsCompact (K j) ∧ Disjoint (K j) W) ∧
    ∀j, ∀x ∈ a j, BoundsIn (fillingRegion O K j) x := by
 choose s p z d using h.exists_compact_fillings
 let m j := Wᶜ∩fillingRegion univ s j
 have r(j) : m j∈𝓝ˢ (R j) := by
    refine inter_mem (c.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp (u j)))
        ((isOpen_fillingRegion isOpen_univ p).mem_nhdsSet.mpr fun y i => ⟨trivial, ?_⟩)
    intro a
    obtain ⟨_, n, b⟩ := mem_iUnion₂.mp a
    exact disjoint_left.mp (disjoint_other (Ne.symm n)) (z _ b) i

 obtain ⟨K, g, w⟩ := disjoint_compact_nhds R h.compact h.disjoint r
 refine ⟨_, g, fun j => ⟨(w j).1, (w j).2.1,
     disjoint_left.mpr (fun _ x => ((w j).2.2 x).1)⟩, ?_⟩
 intro j x n
 refine (d _ _ n).mono fun _ i => ⟨(z _ i).1, ?_⟩
 intro y
 obtain ⟨k, e, v⟩ := mem_iUnion₂.mp y
 exact disjoint_left.mp (disjoint_other (Ne.symm e)) ((w k).2.2 v).2 i

omit [Finite J] in
lemma DiskFilling.boundary_homotopy {x : UnitCircle→ComplexPlanePair} {V U : Set ComplexPlanePair}
    {r : ℂ→ComplexPlanePair}
 (w : DiskFilling V x r)
 (v : IsOpen V)(m : IsOpen U)(b : range x ⊆ U) :
 ∀ᶠg in compactOpenNhds closedUnitDisk r, ContinuousOn g closedUnitDisk→ MapsTo g closedUnitDisk V ∧
   DifferentialTopology.HomotopicOn x (circleRestriction g) univ U := by
 have i : ∀ᶠg in compactOpenNhds closedUnitDisk r, MapsTo g closedUnitDisk V :=
      compactOpenNhds_open isCompact_closedUnitDisk le_rfl v w.mapsTo
 have a := (tendsto_precomp (K := closedUnitDisk) (L := (univ : Set UnitCircle)) Subtype.val
      continuous_subtype_val.continuousOn (fun t _ => circle_mem_disk t)).eventually
    (compactOpenNhds_rel isCompact_univ
      (f := r ∘ (Subtype.val : UnitCircle→ℂ))
      (unitCircleSet_continuousInto w.continuousOn w.mapsTo).continuous.continuousOn
      m (fun _ _ => b ⟨_, (congr_fun w.boundary_eq _).symm⟩))
 exact (i.and a).mono fun g h c =>
    ⟨h.1, (h.2
          (c.comp continuous_subtype_val.continuousOn fun _ _ => circle_mem_disk _) _ (fun _ t => t.2.elim)
        ).congr (fun _ _ => (congr_fun w.boundary_eq _).symm) (fun _ _ => rfl)⟩

variable {I : Type}[Finite I] {d : I→ChartMap}

lemma LoopRequests.start (h : LoopRequests O R t a)
  (b : GenericDisks d univ O)(e : InteriorIn d univ O)
  (dR : ∀j, Disjoint (R j) (diskUnion d univ)) :
 ∃K g, g ∘ Sum.inl = d ∧ PartialSolutions O R K t a g univ := by
 obtain ⟨K, z, m, v⟩ := h.expand_regions b.compact.isClosed dR
 have c := fun j => (m j).2.1
 choose u w using fun x : RequestIndex a => (v x.1 _ x.2.prop).exists_diskFilling
 have a1(x : RequestIndex a) :
    ∀ᶠf in compactOpenNhds closedUnitDisk (u x), ContinuousOn f closedUnitDisk→
     MapsTo f closedUnitDisk (fillingRegion O K x.1) ∧
     DifferentialTopology.HomotopicOn x.2.val (circleRestriction f) univ (O∩K x.1) := by
   refine ((w x).boundary_homotopy (isOpen_fillingRegion h.isOpen c)
      (h.isOpen.inter (isOpen_interior (s := K x.1))) ?_).mono
     fun _ y l => ⟨(y l).1, (y l).2.weaken le_rfl (inter_subset_inter_right _ interior_subset) le_rfl⟩
   rintro _ ⟨p, rfl⟩
   obtain ⟨i, j⟩ := (h.loops_supported _ _ x.2.prop).mem p
   exact ⟨i, mem_interior_iff_mem_nhds.mpr
      (mem_nhdsSet_iff_forall.mp (m _).1 _ j)⟩

 obtain ⟨g, t', b', a'⟩ := b.add_disks (fun _ => (w _).continuousOn) a1
 have j(x) := a' x (b'.cont (mem_univ _))
 refine ⟨_,_,t',c,z,fun k=>subset_of_mem_nhdsSet (m k).1,by simp,?_,
    b'.mono (subset_univ _) le_rfl, (edgeless_reindex ..).mpr (t' ▸ e),
    fun k _ x => ⟨fun p y => ((j ⟨k, x⟩).1 y).1, (j ⟨k, x⟩).2⟩⟩
 intro k
 refine disjoint_right.mpr ?_
 rintro _ ⟨⟨y, u⟩, l, rfl⟩
 cases y with
 | inl i=>
    have p : Disjoint (K k) (diskUnion (g∘Sum.inl) univ) := t' ▸ (m k).2.2
    exact disjoint_right.mp p ⟨(i, _), ⟨trivial, l.2⟩, rfl⟩
 | inr x=>
    have p : x.1 ∈ univ\{k} := l.1
    exact disjoint_left.mp (disjoint_other p.2) ((j x).1 l.2)

theorem LoopRequests.solve_all (h : LoopRequests O R t a)
  (b : GenericDisks d univ O)(e : InteriorIn d univ O)
  (dR : ∀j, Disjoint (R j) (diskUnion d univ)) :
 ∃g K, GenericDisks g univ O ∧ InteriorIn g univ O ∧ RelativeReplacement d g univ O ∧
   Pairwise (Disjoint on K) ∧
   ∀j, R j ⊆ K j ∧ K j ⊆ R j∪O ∧ Disjoint (K j) (diskUnion g univ) ∧
        IsCompact (K j) ∧ BoundsIn (K j ∩ O) (t j) := by
 obtain ⟨_, _, rfl, q⟩ := h.start b e dR
 obtain ⟨K, l, v, x⟩ := q.finish h
 refine ⟨l ∘ Sum.inl, _,
   v.generic.pullback Sum.inl_injective activeIndices_base rfl, (edgeless_reindex ..).mp v.interior,
    (relativeReplacement_reindex ..).mp x, v.disjoint, fun i => ?_⟩
 have w := v.solved _ (notMem_empty i)
 rw [←diskUnion_reindex]
 exact ⟨v.contains i, w.1, (v.avoids i).mono_right (diskUnion_mono _ activeIndices_base),
     v.compact i, w.2⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

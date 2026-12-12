import OAI.Geometry.DifferentialTopology.Surgery.Gropes

/-!
Transport a grope by a change of coordinates and replace its root stage locally while preserving the
prescribed sequence of stages.
-/

/-! Transport a grope through a change of coordinates. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {f : ChartMap} {m : StageKind}

lemma FramedLoop.untwisted_comp (g : FramedLoop) (h : IsDiffeomorphism f) :
    Untwisted (f ∘ g.chart) := by
 have p := homotopicOn_of_starConvex (convex_univ.starConvex (mem_univ (0 : ComplexPlanePair)))
 exact (untwisted_iff_join g.regular.regularAt (fun _ _ => h.regularAt _)
   ((NullhomotopicOn.of_homotopic_const p.swap trivial).precomp g.cont.continuousOn (mapsTo_univ ..))).mpr g.untwisted

def FramedLoop.map(g : FramedLoop) (h : IsDiffeomorphism f) : FramedLoop :=
  ⟨_, g.regular.compWith (h.injectiveRegularOn univ) (mapsTo_univ ..), g.untwisted_comp h⟩

namespace FramedSurface

def map(t : FramedSurface) (h : IsDiffeomorphism f) : FramedSurface where
  base := t.base
  chart := f ∘ t.chart
  regular := t.regular.compWith (h.injectiveRegularOn univ) (mapsTo_univ ..)
  untwisted_root := t.root.untwisted_comp h
  twists := t.twists
  smooth_twists := t.smooth_twists
  untwisted_exits p i r := (t.exit (⟨p, i⟩, r)).untwisted_comp h

lemma map_support(t : FramedSurface) (h : IsDiffeomorphism f) :
    (t.map h).support = f '' t.support :=
   image_comp f t.embedding t.base.surfaceRegion

lemma map_offRoot(t : FramedSurface) (h : IsDiffeomorphism f) :
    (t.map h).offRoot = f '' t.offRoot := by
 rw[offRoot, t.map_support h, offRoot, image_sdiff h.bij.1]
 rw [FramedLoop.image, FramedLoop.image]
 change _\((f ∘ t.root.chart) '' rootCircle) = _;rw[image_comp]

end FramedSurface

namespace GropeStage
variable (r : GropeStage m) (h : IsDiffeomorphism f)

def map : GropeStage m where
 surface := r.surface.map h
 untwisted_tip := r.untwisted_tip
 cap p := (r.cap p).map h
 empty_caps := r.empty_caps
 root_agrees e p := EventuallyEq.fun_comp (r.root_agrees e p) f
 disjoint_caps := by
   intros e i v j w d
   rw [Function.onFun, FramedSurface.map_offRoot, FramedSurface.map_offRoot]
   exact disjoint_image_of_injective h.bij.1 (r.disjoint_caps e v w d)
 disjoint_surface := by
   intros e p i
   rw [FramedSurface.map_support, FramedSurface.map_offRoot]
   exact disjoint_image_of_injective h.bij.1 (r.disjoint_surface e p i)

lemma map_W : (r.map h).support = f '' r.support := by
 by_cases u : m=.capped
 · rw [(r.map h).support_of_capped u, r.support_of_capped u, image_union]
   dsimp only [map]
   simp only [image_iUnion, FramedSurface.map_support]; rfl
 rw [r.support_of_plain u, (r.map h).support_of_plain u];exact r.surface.map_support h

end GropeStage

namespace Grope

def map (x : Grope) (h : IsDiffeomorphism f) : Grope :=
 match x with
 | .leaf g=>.leaf (g.map h)
 | .attach r a=>.attach (r.map h) fun i => (a i).map h

lemma map_root(x : Grope) (h : IsDiffeomorphism f) : (x.map h).root.chart = f ∘ x.root.chart := by
 cases x<;>rfl

lemma map_W(x : Grope) (h : IsDiffeomorphism f) : (x.map h).support = f '' x.support := by
 induction x with
 | leaf g=>exact image_comp f g.chart rootCircle
 | attach r a ih=>
   rw [map, support, support, image_union, image_iUnion, r.map_W]
   exact congrArg (fun s => _ ∪ s) (iUnion_congr ih)

lemma map_offRoot(x : Grope) (h : IsDiffeomorphism f) : (x.map h).offRoot = f '' x.offRoot := by
 rw [offRoot, x.map_W, offRoot, image_sdiff h.bij.1, FramedLoop.image, FramedLoop.image, x.map_root,
     image_comp]

variable {x : Grope}

lemma Embedded.map (o : x.Embedded) (h : IsDiffeomorphism f) : (x.map h).Embedded := by
 induction x with
 | leaf g=>exact embedded_leaf
 | attach r a ih=>
   rw[Grope.map]
   apply Embedded.attach (r := r.map h) (fun i => ih i (o.sub i))
   · intro i
     rw[map_root]
     exact EventuallyEq.fun_comp (o.root_agrees i) f
   · intro i
     rw[r.map_W]

     rw [map_offRoot]
     exact disjoint_image_of_injective h.bij.1 (o.avoids_stage i)
   intro i j k
   rw [map_offRoot, map_offRoot]; exact disjoint_image_of_injective h.bij.1 (o.disjoint_siblings k)

lemma hasStages_map {l} (t : x.HasStages l) (h : IsDiffeomorphism f) : (x.map h).HasStages l := by
 induction x generalizing l with
 | leaf=>rw[hasStages_leaf] at t;simp[map,t]
 | attach r a ih =>
    obtain ⟨v, rfl, o⟩ := t
    exact hasStages_attach.mpr ⟨rfl, fun i => ih _ (o i)⟩

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Replace the root stage. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace FramedSurface

structure Reparametrization (t k : FramedSurface) (φ : DiskPatch→DiskPatch) : Prop where
 bijOn : BijOn φ k.base.patches t.base.patches
 twists_eq : ∀p ∈ k.base.patches, k.twists p = t.twists (φ p)
 exits_eq : ∀p ∈ k.base.patches, ∀r,
    AgreesNearCircle (k.chart∘ k.base.exitChart p r (k.twists p r))
         (t.chart∘ t.base.exitChart (φ p) r (t.twists (φ p) r))

end FramedSurface

namespace GropeStage
variable {m : StageKind} (r : GropeStage m) {k : FramedSurface} {φ : DiskPatch→DiskPatch}

def withCaps (K : Set ComplexPlanePair) := K∪r.capSupport

private def ofSurface (j : r.surface.Reparametrization k φ)
  (p : Disjoint k.support r.capSupport) :
   GropeStage m where
   surface := k
   untwisted_tip := by
     rintro ⟨⟨x, i⟩, u⟩ b
     change k.twists x u = 1
     rw[j.twists_eq _ i]
     exact r.untwisted_tip (⟨_, j.bijOn.mapsTo i⟩, u) b
   cap y := r.cap (φ y)
   empty_caps := fun e _ i => r.empty_caps e _ (j.bijOn.mapsTo i)
   root_agrees := fun e y => (r.root_agrees e ⟨_, j.bijOn.mapsTo y.2⟩).chain
      (j.exits_eq _ y.2 .first).sym
   disjoint_caps := fun e _ i _ n d => r.disjoint_caps e (j.bijOn.mapsTo i) (j.bijOn.mapsTo n)
     (mt (j.bijOn.injOn i n) d)
   disjoint_surface := fun e _ i => Disjoint.mono_right (fun y w => show y ∈ r.capSupport from
      ⟨e, _, j.bijOn.mapsTo i, w⟩) p

lemma replace_framedSurface (j : r.surface.Reparametrization k φ)
    (p : Disjoint k.support r.capSupport) :
   ∃s : GropeStage m, s.surface = k ∧ s.support = r.withCaps k.support ∧
      ∃D : s.FreeTip→ r.FreeTip, Bijective D ∧ ∀i, AgreesNearCircle (s.boundaryAt i).chart
        (r.boundaryAt (D i)).chart := by
 let s := r.ofSurface j p
 refine ⟨s, rfl, ?_, (fun i => ⟨(⟨_, j.bijOn.mapsTo i.val.1.2⟩, i.val.2), i.prop⟩), ⟨?_, ?_⟩,
    (fun z => j.exits_eq _ z.1.1.2 z.1.2)⟩
 · change k.support∪s.capSupport = k.support∪r.capSupport
   congr 1
   ext q
   constructor
   · rintro ⟨e, x, y, w⟩;exact ⟨e, _, j.bijOn.mapsTo y, w⟩
   rintro ⟨e, x, y, w⟩
   obtain ⟨b, u, rfl⟩ := j.bijOn.surjOn y
   exact ⟨e, _, u, w⟩
 · intro x y e
   replace e := congrArg Subtype.val e
   exact Subtype.ext (Prod.ext
     (Subtype.ext (j.bijOn.injOn x.1.1.prop y.1.1.prop
       (congrArg Subtype.val (Prod.ext_iff.mp e).1)))
     (Prod.ext_iff.mp e).2)
 rintro ⟨⟨⟨x, h⟩, u⟩, v⟩
 obtain ⟨q, t, rfl⟩ := j.bijOn.surjOn h
 exact ⟨⟨(⟨q, t⟩, u), v⟩, rfl⟩

end GropeStage
namespace Grope
variable {m : StageKind} (r : GropeStage m)
   (h : r.FreeTip→Grope)
   {k : FramedSurface}{φ : DiskPatch→DiskPatch}

def replacedSupport (A : Set ComplexPlanePair)
    := r.withCaps A ∪ ⋃i, (h i).offRoot

lemma replace_support (o : (attach r h).Embedded) :
   replacedSupport r h r.surface.support = (attach r h).support := by
  unfold replacedSupport GropeStage.withCaps
  change r.support ∪ _ = _
  rw[support]
  apply Subset.antisymm <| union_subset_union (Subset.refl _)
    (iUnion_mono fun i => (h i).offRoot_subset)
  refine union_subset subset_union_left <| iUnion_subset fun i=>?_
  rw [(h i).support_eq_union]
  exact union_subset (fun _ v=>Or.inr <| mem_iUnion.mpr ⟨_,v⟩)
      ((o.entry_offRoot i).trans (r.offRoot_subset.trans subset_union_left))

def attachedSupport :=
   r.capSupport ∪ ⋃i, (h i).offRoot

lemma replacedSupport_eq(A) : replacedSupport r h A = A ∪ attachedSupport r h := union_assoc ..

lemma attachedSupport_offRoot (o : (attach r h).Embedded) :
   attachedSupport r h ⊆ (attach r h).offRoot :=
   union_subset (subset_union_right.trans (offRoot_stage_subset h))
    (iUnion_subset fun i => (h i).offRoot_subset.trans (o.inside i))

lemma dis_attachedSupport (o : (attach r h).Embedded) :
   Disjoint r.surface.support (attachedSupport r h) := by
 apply disjoint_union_right.mpr
 refine ⟨disjoint_right.mpr ?_, disjoint_iUnion_right.mpr fun i => (o.avoids_stage i).symm.mono_left
     r.surface_subset⟩
 rintro x ⟨e, y, i, z⟩ d
 exact disjoint_left.mp (r.disjoint_surface e _ i) d z

lemma adjust (o : (attach r h).Embedded) (t : r.surface.Reparametrization k φ)
    (safe : Disjoint k.support (attachedSupport r h)) :
    ∃x : Grope, x.Embedded ∧ x.root = k.root ∧
        x.support = replacedSupport r h k.support ∧ ∀l, (attach r h).HasStages l→x.HasStages l := by
 obtain ⟨s, rfl, a, d, i, p⟩ := r.replace_framedSurface t (safe.mono_right subset_union_left)
 have b : (attach s (h ∘ d)).Embedded := by
   refine Embedded.attach (fun j => o.sub (d j))
     (fun j => (o.root_agrees (d j)).chain (p j).sym) ?_
     (fun _ _ e => o.disjoint_siblings (mt (i.injective ·) e))
   intro j
   rw[a]
   exact disjoint_union_right.mpr
      ⟨(safe.mono_right (show (h (d j)).offRoot ⊆ attachedSupport r h from
          fun _ w=>Or.inr <| mem_iUnion.mpr ⟨_,w⟩)).symm,
        (o.avoids_stage (d j)).mono_right subset_union_right⟩
 refine ⟨_, b, rfl, ?_, ?_⟩
 · rw [←replace_support _ _ b]
   change s.support ∪ ⋃j, (h (d j)).offRoot = _
   rw [a, i.surjective.iUnion_comp (g := fun z => (h z).offRoot)];rfl
 intro l k
 obtain ⟨n, rfl, m⟩ := k
 exact hasStages_attach.mpr ⟨rfl, fun j => m (d j)⟩

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace PuncturedDisk

def thickRegion(C : PuncturedDisk) (A : Set ℂ) : Set (C.Surface × ℂ) := C.regionOver A ×ˢ {0}

end PuncturedDisk

namespace FramedSurface

structure LocalReplacement(t : FramedSurface) (z : DiskPatch) (f : ChartMap)
    (A : Set ComplexPlanePair)
    (w : t.base.Surface × ℂ→ComplexPlanePair) : Prop where
  admissible : t.base.ContainsPatches z
  regular : InjectiveRegularOn w (t.base.thickRegion z.closedDisk)
  untwisted : Untwisted f
  agrees : AgreesNearCircle (w ∘ t.base.entrance ∘ z.thickMap) f
  fixed : ∀x ∈ t.base.axes, w=ᶠ[𝓝 (x, 0)]t.chart
  image_eq : w '' t.base.thickRegion z.closedDisk = A

variable {z : DiskPatch} {A : Set ComplexPlanePair} {t : FramedSurface} {f : ChartMap}
  {w : t.base.Surface × ℂ→ComplexPlanePair}

lemma exists_reparametrization
    (y : LocalReplacement t z f A w) :
    ∃r : FramedSurface, t.Reparametrization r z.comp ∧ r.support = A ∧
      AgreesNearCircle r.root.chart f := by
 obtain ⟨C, h⟩ := t.base.rescale_patches _ y.admissible
 have d: BijOn z.comp C.patches t.base.patches:=by rw [←h];exact z.comp_inj.injOn.bijOn_image

 have g := PuncturedDisk.NestedPatches.of_bij h
 let link := Prod.map (C.inclusion t.base z) (id (α := ℂ))
 let v := w ∘ link
 have c : InjectiveRegularOn link C.zeroSection :=
   g.injectiveRegularOn_F.prodMap (InjectiveRegularOn.id _)
 have j : link '' C.zeroSection = t.base.thickRegion z.closedDisk := by
   rw[PuncturedDisk.zeroSection, PuncturedDisk.thickRegion, ←PuncturedDisk.inclusion_image h,
       show link = Prod.map (C.inclusion t.base z) id from rfl,
    prodMap_image_prod, image_id]

 have E : AgreesNearCircle (v ∘ C.entrance) f := by
   apply AgreesNearCircle.chain _ y.agrees
   apply eventually_nhdsSet_iff_forall.mpr
   rintro _ ⟨x, rfl⟩

   have m := g.near_planarChart (C.planarRegion_side x.prop)
   filter_upwards[(continuousAt_fst (p := rootParam x)).eventually m] with a u
   exact congrArg w (Prod.ext u rfl)
 let b(p) := t.twists (z.comp p)
 have O(p)(i : p ∈ C.patches)(u) :
   AgreesNearCircle (v∘ C.exitChart p u (b p u))
        (t.exit (⟨_, d.mapsTo i⟩, u)).chart := by
   have n := d.mapsTo i
   have s := t.smooth_twists _ n u
   have a := C.inclusion_exitChart g i u s
   have m := t.base.relative_exits (⟨_, n⟩, u) s (fun x => y.fixed _ (t.base.axisLoop_axes n u x))
   exact AgreesNearCircle.chain (a.fun_comp w) m
 let r : FramedSurface := ⟨C, v,
     c.compWith y.regular (Set.mapsTo_iff_image_subset.mpr j.subset),
     y.untwisted.congr E.sym,
     b, fun p i => t.smooth_twists _ (d.mapsTo i), fun p i u => (O p i u).left_untwisted⟩
 refine ⟨r, ⟨d, fun _ _ => rfl, O⟩, ?_, E⟩
 rw[r.support_eq]
 change v '' C.zeroSection = A
 rw[image_comp, j, y.image_eq]

end FramedSurface

namespace Grope
variable {m : StageKind} (r : GropeStage m)
   (h : r.FreeTip→Grope)
   {A B : Set ComplexPlanePair}{z : DiskPatch}{f : ChartMap}{w : r.surface.base.Surface ×
       ℂ→ComplexPlanePair}

lemma repattern (o : (attach r h).Embedded)
     (p : r.surface.LocalReplacement z f A w)
     (safe : Disjoint A (attachedSupport r h)) :
    ∃x : Grope, x.Embedded ∧ AgreesNearCircle x.root.chart f ∧
        x.support = replacedSupport r h A ∧ ∀l, (attach r h).HasStages l→x.HasStages l := by
 obtain ⟨k, t, rfl, e⟩ := FramedSurface.exists_reparametrization p
 obtain ⟨x, i, u, v⟩ := adjust r h o t safe
 exact ⟨_, i, u.symm ▸ e, v⟩

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

module

public import OAI.DifferentialTopology.CompactOpen
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Local homeomorphisms and extensions of embeddings on compact subsets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def LocalHomeoAt (f : X → Y) (x : X) :=
 ∃e:OpenPartialHomeomorph X Y,x∈e.source ∧ f=ᶠ[𝓝 x] e

variable {f u : X → Y} {g : Y → Z} {x : X}

namespace LocalHomeoAt
variable (a : LocalHomeoAt f x)
include a
lemma cont : ContinuousAt f x :=
 let ⟨e, s, t⟩ := a
 (e.continuousAt s).congr t.symm
lemma congrNear (t:u=ᶠ[𝓝 x]f):LocalHomeoAt u x:=
 let ⟨e, s, v⟩ := a; ⟨e, s, t.trans v⟩
lemma near:∀ᶠz in 𝓝 x,LocalHomeoAt f z:=by
 obtain ⟨e, s, t⟩ := a
 filter_upwards[e.open_source.mem_nhds s, eventually_eventually_nhds.mpr t] with z m h using ⟨e, m, h⟩

lemma image_mem_nhds {U : Set X} (h : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
 obtain ⟨e, s, t⟩ := a
 rw[t.eq_of_nhds]
 exact mem_of_superset (e.image_mem_nhds s (inter_mem h t)) (by
   rintro _ ⟨x, ⟨h, w⟩, rfl⟩
   exact ⟨_, h, w⟩)
lemma inj :∃ U ∈ 𝓝 x, InjOn f U :=
 let ⟨e, s, t⟩ := a
 ⟨_, inter_mem (e.open_source.mem_nhds s) t, fun _ h _ v q => e.injOn h.1 v.1
   ((Eq.symm h.2).trans (q.trans v.2))⟩

lemma join (b : LocalHomeoAt g (f x)) : LocalHomeoAt (g ∘ f) x := by
 have h := a.cont
 obtain ⟨e, s, t⟩ := a
 obtain ⟨l, v, d⟩ := b
 exact ⟨e.trans l, ⟨s, by change e x ∈ l.source; rwa [←t.eq_of_nhds]⟩,
   Eventually.mono ((h.eventually d).and t)
      (fun _ q => Eq.trans q.1 (congr_arg l q.2))⟩
end LocalHomeoAt

lemma LocalDiffeoAt.localHomeoAt [SmoothRetract X][SmoothRetract Y] (a : LocalDiffeoAt f x) :
    LocalHomeoAt f x := by
 have : Nonempty X := ⟨x⟩
 obtain ⟨_, s, _, rfl⟩ := a.diffeoOn_singleton.extends_to_partialHomeomorph isCompact_singleton
 exact ⟨_, s rfl,.rfl⟩
lemma localHomeoAt_home (e:X≃ₜY)(x):LocalHomeoAt e x:=⟨e.toOpenPartialHomeomorph,trivial,.rfl⟩

variable {K U : Set X}

/-- Topological open embedding germs. -/
structure HomeoOn (f : X → Y) (K : Set X) : Prop where
 localHomeoAt :∀ x ∈ K, LocalHomeoAt f x
 injOn : InjOn f K

lemma DiffeoOn.homeoOn [SmoothRetract X][SmoothRetract Y] (a : DiffeoOn f K) : HomeoOn f K :=
  ⟨fun _ h => (a.localDiffeoAt _ h).localHomeoAt, a.injOn⟩

namespace HomeoOn
variable (a : HomeoOn f K)
include a
lemma mono (h : U ⊆ K) : HomeoOn f U := ⟨fun _ t => a.localHomeoAt _ (h t), a.injOn.mono h⟩
lemma join {L : Set Y} (b : HomeoOn g L) (h : MapsTo f K L) : HomeoOn (g ∘ f) K :=
 ⟨fun _ v => (a.localHomeoAt _ v).join (b.localHomeoAt _ (h v)), b.injOn.comp a.injOn h⟩
lemma cont : ContinuousOn f K := fun x t => (a.localHomeoAt x t).cont.continuousWithinAt
lemma image (k : IsOpen K) : IsOpen (f '' K) := by
 apply isOpen_iff_mem_nhds.mpr
 rintro _ ⟨x, w, rfl⟩
 exact (a.localHomeoAt x w).image_mem_nhds (k.mem_nhds w)

lemma exists_open_extension [T2Space Y] (k : IsCompact K) :∃ V, IsOpen V ∧ K ⊆ V ∧ HomeoOn f V := by
 obtain ⟨V, o, m, t⟩ := a.injOn.exists_isOpen_superset k
    (fun x e => (a.localHomeoAt x e).cont) (fun x e => (a.localHomeoAt x e).inj)
 exact ⟨V ∩ {x|LocalHomeoAt f x}, o.inter
  (isOpen_iff_mem_nhds.mpr fun _ h => (show LocalHomeoAt _ _ from h).near), subset_inter m
  (fun _ v => a.localHomeoAt _ v), fun _ h => h.2, t.mono inter_subset_left⟩

lemma exists_partialHomeomorph [Nonempty X] (k : IsOpen K) :
     ∃ e : OpenPartialHomeomorph X Y, e.source = K ∧ ⇑e = f := by
 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (a.injOn.toPartialEquiv f K) a.cont ?_ k, rfl, rfl⟩
 intro S v
 change IsOpen ((f ∘ (Subtype.val : K → X)) '' S)
 erw [Set.image_comp]
 exact (a.mono (image_subset_iff.mpr (fun {x : K} _ => x.prop))).image (k.isOpenMap_subtype_val S v)

end HomeoOn

variable {ι : Type}[Finite ι][T2Space Y][CompactSpace Y][Nonempty X]
lemma homeoOn_push
  {K U : ι → Set X} {h : ι → X → X} {b : ι → X → Y}
  (v :∀ i, IsOpen (U i))
  (g :∀ i, HomeoOn (b i) (U i))
  (a : Pairwise (Disjoint on fun i => b i '' U i))
  (k :∀ i, IsCompact (K i))
  (l :∀ i, K i ⊆ U i)
  (c :∀ i, Continuous (h i))
  (d :∀ i, Bijective (h i))
  (n :∀ i x, x ∉ K i → h i x = x) :
  ∃ f:Y≃ₜY,
    (∀ y, y ∉⋃i, b i '' K i → f y = y) ∧
    ∀ i x, x ∈ U i → f (b i x) = b i (h i x) := by
 classical
 have r (i) (x) (m : x ∉ U i) : h i x = x := n i x fun q => m (l i q)
 have t (i) : MapsTo (h i) (U i) (U i) := fun x y => by
    by_contra w
    exact w (((d i).1 (r i _ w)).symm ▸ y)

 let W :=⋃i, b i '' U i
 have F (y : Y) :∃ z, (y ∉ W → z = y) ∧∀ i x, x ∈ U i → b i x = y → z = b i (h i x) := by
   by_cases m : y ∈ W
   · obtain ⟨i, x, p, e⟩ := mem_iUnion.mp m
     refine ⟨b i (h i x), fun j => (j m).elim, fun j z u m' =>?_⟩

     have : i = j := by_contra fun r => disjoint_left.mp (a r) ⟨_, p, e⟩ ⟨_, u, m'⟩
     subst j
     rw [(g i).injOn p u (e.trans m'.symm)]
   exact ⟨y, fun _ => rfl, fun i x p e => (m (mem_iUnion.mpr ⟨i, x, p, e⟩)).elim⟩
 choose f off q using F
 have L (i x) (m : x ∈ U i) : f (b i x) = b i (h i x) := q _ _ _ m rfl
 have keep (y : Y) (m : y ∉⋃i, b i '' K i) : f y = y := by
   by_cases e : y ∈ W
   · obtain ⟨i, x, h, rfl⟩ := mem_iUnion.mp e
     rw[L i x h, n i x fun z => m (mem_iUnion.mpr ⟨i, _, z, rfl⟩)]
   exact off y e
 have maps : MapsTo f W W := by
   intro y w
   obtain ⟨i, x, m, rfl⟩ := mem_iUnion.mp w
   rw[L i x m]; exact mem_iUnion.mpr ⟨i, _, t _ m, rfl⟩
 have ij : Injective f := by
   intro x y m

   by_cases u : x ∈ W <;> by_cases w : y ∈ W
   · obtain ⟨i, x, p, rfl⟩ := mem_iUnion.mp u
     obtain ⟨j, y, s, rfl⟩ := mem_iUnion.mp w
     rw[L _ _ p, L _ _ s] at m

     have : i = j := by_contra fun r => disjoint_left.mp (a r) ⟨_, t i p, m⟩ ⟨_, t j s, rfl⟩
     subst j
     rw[(d i).1 ((g i).injOn (t i p) (t i s) m)]
   · exact (w ((off y w) ▸ (m ▸ maps u))).elim
   · exact (u ((off x u) ▸ (m.symm ▸ maps w))).elim
   rwa[off x u, off y w] at m
 have sj : Surjective f := fun y => by
   by_cases u : y ∈ W
   · obtain ⟨i, x, m, rfl⟩ := mem_iUnion.mp u
     obtain ⟨z, rfl⟩ := (d i).2 x
     exact ⟨_, L i z (by_contra fun j => j ((r i _ j) ▸ m))⟩
   exact ⟨_, off y u⟩
 have co : Continuous f := by
   apply continuous_iff_continuousAt.mpr
   intro y
   by_cases u : y ∈ W
   · obtain ⟨i, x, m, rfl⟩ := mem_iUnion.mp u
     obtain ⟨e, V, P⟩ := (g i).exists_partialHomeomorph (v i)
     have j : x ∈ e.source := V.symm ▸ m
     have w : ContinuousAt (fun y => e (h i (e.symm y))) (e x) :=
       (e.continuousAt (x := h i (e.symm (e x))) (by rw[e.left_inv j, V]; exact t i m)).comp (f := h i ∘ ⇑e.symm)
       ((c i).continuousAt.comp (e.continuousAt_symm (e.map_source j)))
     rw [←P]

     apply w.congr
     filter_upwards[e.open_target.mem_nhds (e.map_source j)] with y a
     exact (by
        rw[P]; exact (q _ _ _ (V ▸ e.map_target a) ((congr_fun P _).symm.trans (e.right_inv a))).symm)
   have : IsClosed (⋃i, b i '' K i) := (isCompact_iUnion fun i =>
      (k i).image_of_continuousOn ((g i).cont.mono (l i))).isClosed
   apply continuousAt_id.congr
   exact (this.isOpen_compl.eventually_mem (x := y) (fun r => u
      (iUnion_mono (fun i => image_mono (l i)) r))).mono
       fun _ a => (keep _ a).symm
 exact ⟨(Equiv.ofBijective f ⟨ij, sj⟩).toHomeomorphOfContinuousClosed co co.isClosedMap, keep, L⟩

end DifferentialTopology

end

end

end OAI

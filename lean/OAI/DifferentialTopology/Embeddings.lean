module

public import OAI.DifferentialTopology.Families

/-! Smooth embeddings and local diffeomorphisms along subsets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f f': X → Y} {g : Y → Z} {K U : Set X} {P : Set Y}

/-- Embedding along a subset. Compactness gives an embedding on a neighborhood. -/
structure EmbeddingOn (f : X → Y) (K : Set X) : Prop where
 immersionAt : ∀ x ∈ K, ImmersionAt f x
 injOn : InjOn f K

/-- Local diffeomorphism and injectivity along a subset. -/
structure DiffeoOn (f : X → Y) (K : Set X) : Prop where
 localDiffeoAt : ∀ x ∈ K, LocalDiffeoAt f x
 injOn : InjOn f K

lemma DiffeoOn.embeddingOn (a : DiffeoOn f K) : EmbeddingOn f K :=
 ⟨fun x p => (a.localDiffeoAt x p).toImmersionAt, a.injOn⟩
lemma EmbeddingOn.diffeoOn_of_dim_eq (a : EmbeddingOn f K)
    (h :∀ x ∈ K, localDim x = localDim (f x)) : DiffeoOn f K :=
 ⟨fun x p => (a.immersionAt x p).localDiffeoAt_of_dim_eq (h _ p), a.injOn⟩

lemma ImmersionAt.embeddingOn_singleton (a : ImmersionAt f x) : EmbeddingOn f {x} :=
 ⟨by rintro _ rfl; exact a, injOn_singleton ..⟩
lemma LocalDiffeoAt.diffeoOn_singleton (a : LocalDiffeoAt f x) : DiffeoOn f {x} :=
 ⟨by rintro _ rfl; exact a, injOn_singleton ..⟩

lemma ImmersionAt.inj (a : ImmersionAt f x) :∃ U ∈ 𝓝 x, InjOn f U :=
 let ⟨g, e⟩ := a.exists_leftInverseGerm; ⟨_, e.leftInverseNear, fun _ p _ q z => p.symm.trans ((congrArg g z).trans q)⟩

namespace EmbeddingOn
variable (a : EmbeddingOn f K)
include a
lemma smoothAt (x) (m : x ∈ K) : SmoothAt f x := (a.immersionAt x m).smoothAt
lemma cont : ContinuousOn f K := fun x m => (a.smoothAt x m).continuousAt.continuousWithinAt
lemma mono (h : U ⊆ K) : EmbeddingOn f U := ⟨fun x p => a.immersionAt x (h p), a.injOn.mono h⟩
lemma congrNear (e:∀x∈K, f'=ᶠ[𝓝 x] f) : EmbeddingOn f' K:=
 ⟨fun x p => (a.immersionAt x p).congrNear (e x p), a.injOn.congr (fun x p => (e x p).eq_of_nhds.symm)⟩
lemma join (b : EmbeddingOn g P) (m : MapsTo f K P) : EmbeddingOn (g ∘ f) K :=
 ⟨fun x p => (a.immersionAt x p).join (b.immersionAt _ (m p)), b.injOn.comp a.injOn m⟩
omit a in lemma id (K : Set X) : EmbeddingOn id K :=
 ⟨fun x _ => (LocalDiffeoAt.id x).toImmersionAt, injective_id.injOn⟩
lemma prodMap {g : Z → W} {P : Set Z} (b : EmbeddingOn g P) : EmbeddingOn (Prod.map f g) (K ×ˢ P) :=
 ⟨fun _ p => (a.immersionAt _ p.1).prodMap (b.immersionAt _ p.2), a.injOn.prodMap b.injOn⟩

lemma extends_to_open (k : IsCompact K) : ∃ U, IsOpen U ∧ K ⊆ U ∧ EmbeddingOn f U := by
 obtain ⟨V, o, m, h⟩ := a.injOn.exists_isOpen_superset k (fun x p => (a.smoothAt x p).continuousAt) (fun x p => (a.immersionAt x p).inj)
 refine ⟨V ∩ {x| ImmersionAt f x}, o.inter (isOpen_iff_mem_nhds.mpr ?_), subset_inter m (fun x => a.immersionAt x),
     fun _ t => t.2, h.mono inter_subset_left⟩
 exact fun _ d => (show ImmersionAt f _ from d).near
end EmbeddingOn

namespace DiffeoOn
variable (a : DiffeoOn f K)
include a
lemma smoothAt (x) (m : x ∈ K) : SmoothAt f x := (a.localDiffeoAt x m).smoothAt
lemma cont : ContinuousOn f K := fun x m => (a.smoothAt x m).continuousAt.continuousWithinAt
lemma mono (h : U ⊆ K) : DiffeoOn f U := ⟨fun x p => a.localDiffeoAt x (h p), a.injOn.mono h⟩
lemma congrNear (e:∀x∈K, f'=ᶠ[𝓝 x] f) : DiffeoOn f' K:=
 ⟨fun x p => (a.localDiffeoAt x p).congrNear (e x p), a.injOn.congr (fun x p => (e x p).eq_of_nhds.symm)⟩
lemma join (b : DiffeoOn g P) (m : MapsTo f K P) : DiffeoOn (g ∘ f) K :=
 ⟨fun x p => (a.localDiffeoAt x p).join (b.localDiffeoAt _ (m p)), b.injOn.comp a.injOn m⟩
omit a in lemma id (K : Set X) : DiffeoOn id K :=
 ⟨fun x _ => LocalDiffeoAt.id x, injective_id.injOn⟩
lemma prodMap {g : Z → W} {P : Set Z} (b : DiffeoOn g P) : DiffeoOn (Prod.map f g) (K ×ˢ P) :=
 ⟨fun _ p => (a.localDiffeoAt _ p.1).prodMap (b.localDiffeoAt _ p.2), a.injOn.prodMap b.injOn⟩

lemma extends_to_open (k : IsCompact K) : ∃ U, IsOpen U ∧ K ⊆ U ∧ DiffeoOn f U := by
 obtain ⟨V, o, m, h⟩ := a.injOn.exists_isOpen_superset k (fun x p => (a.smoothAt x p).continuousAt) (fun x p => (a.localDiffeoAt x p).toImmersionAt.inj)
 refine ⟨V ∩ {x| LocalDiffeoAt f x}, o.inter (isOpen_iff_mem_nhds.mpr ?_), subset_inter m (fun x => a.localDiffeoAt x),
     fun _ t => t.2, h.mono inter_subset_left⟩
 exact fun _ d => (show LocalDiffeoAt f _ from d).near
end DiffeoOn

lemma LocalDiffeoAt.inverseGerms_symm {e : OpenPartialHomeomorph X Y} {x : X}
    (h : LocalDiffeoAt (⇑e) x) (m : x ∈ e.source) :
    InverseGerms (⇑e) (⇑e.symm) x := by
 obtain ⟨g, d⟩ := h.inverseGerms
 refine d.congrNear EventuallyEq.rfl ?_
 filter_upwards [(e.continuousAt_symm (e.map_source m)).tendsto.eventually
            (show (g ∘ ⇑e)=ᶠ[𝓝 (e.symm (e x))] _root_.id from by rw[e.left_inv m];exact d.leftInverseNear),
       e.symm.eventually_left_inverse (e.map_source m)] with y l r
 exact l.symm.trans (congrArg g r)

lemma DiffeoOn.symm {e : OpenPartialHomeomorph X Y}
    (h : DiffeoOn (⇑e) e.source) : DiffeoOn (⇑e.symm) e.target := by
 refine ⟨fun y b =>?_, e.symm.injOn⟩
 have q := e.map_target b
 have a := ((h.localDiffeoAt _ q).inverseGerms_symm q).flip.localDiffeoAt
 rwa[e.right_inv b] at a

lemma DiffeoOn.image (a : DiffeoOn f K) (o : IsOpen K) : IsOpen (f '' K) := by
 apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨x, p, rfl⟩; exact (a.localDiffeoAt x p).image_mem_nhds (o.mem_nhds p)

lemma DiffeoOn.exists_partialHomeomorph [Nonempty X] (a : DiffeoOn f K) (k : IsOpen K) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = K ∧ ⇑e = f := by
 let e := a.injOn.toPartialEquiv f K
 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e a.cont ?_ k, rfl, rfl⟩
 intro S b
 change IsOpen ((f ∘ (Subtype.val : K → X)) '' S)
 erw[Set.image_comp]
 exact (a.mono (fun _ v => by obtain ⟨i, _, rfl⟩ := v; exact i.prop)).image (k.isOpenMap_subtype_val _ b)

lemma DiffeoOn.extends_to_partialHomeomorph [Nonempty X] (h : DiffeoOn f K) (k : IsCompact K) :
    ∃ e : OpenPartialHomeomorph X Y, K ⊆ e.source ∧ DiffeoOn (⇑e) e.source ∧ ⇑e = f := by
 obtain ⟨u, o, m, a⟩ := h.extends_to_open k
 obtain ⟨e, r, rfl⟩ := a.exists_partialHomeomorph o
 exact ⟨e, r.symm ▸ m, r.symm ▸ a, rfl⟩

lemma DiffeoOn.flat {f : E → F} {K : Set E} : DiffeoOn f K ↔ RegularEmbedding f K :=
 ⟨fun a => ⟨fun x p => (a.localDiffeoAt x p).flat, a.injOn⟩,
  fun a => ⟨fun x p => LocalDiffeoAt.of_local_inverse (a.regularAt x p), a.inj⟩⟩

lemma DiffeoOn.lin (M:E ≃L[ℝ] F)(K:Set E) : DiffeoOn (⇑M) K:=
 ⟨fun _ _ => LocalDiffeoAt.lin M _, M.injective.injOn⟩

-- family's track
omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract
    Z] in
lemma inj_track {I : Set Z} {g : Z×X → Y} (h :∀ z ∈ I, InjOn (fun x => g (z, x)) K) :
    InjOn (DifferentialTopology.track g) (I ×ˢ K) := by
 rintro ⟨_, u⟩ a ⟨_, v⟩ b e
 obtain ⟨rfl, c⟩ := Prod.mk.inj e
 exact Prod.ext rfl (h _ a.1 a.2 b.2 c)

lemma EmbeddingOn.track {I : Set Z} {g : Z×X → Y}
    (h :∀ z ∈ I, EmbeddingOn (fun x => g (z, x)) K) (d :∀ u ∈ I ×ˢ K, SmoothAt g u) :
    EmbeddingOn (DifferentialTopology.track g) (I ×ˢ K) :=
 ⟨fun u c => ((h u.1 c.1).immersionAt u.2 c.2).track (d u c), inj_track (fun _ i => (h _ i).injOn)⟩
lemma EmbeddingOn.of_track {I : Set Z} {g : Z×X → Y}
    (h : EmbeddingOn (DifferentialTopology.track g) (I ×ˢ K)) (z) (c : z ∈ I) : EmbeddingOn (fun x => g (z, x)) K :=
 ⟨fun _ i => (h.immersionAt _ ⟨c, i⟩).of_track,
    fun b i d j q => congrArg Prod.snd <| @h.injOn (z, b) ⟨c, i⟩ (z, d) ⟨c, j⟩ (Prod.ext rfl q)⟩

lemma DiffeoOn.track {I : Set Z} {g : Z×X → Y}
    (h :∀ z ∈ I, DiffeoOn (fun x => g (z, x)) K) (d :∀ u ∈ I ×ˢ K, SmoothAt g u) :
    DiffeoOn (DifferentialTopology.track g) (I ×ˢ K) :=
 ⟨fun u c => ((h u.1 c.1).localDiffeoAt u.2 c.2).track (d u c), inj_track (fun _ i => (h _ i).injOn)⟩
lemma DiffeoOn.of_track {I : Set Z} {g : Z×X → Y}
    (h : DiffeoOn (DifferentialTopology.track g) (I ×ˢ K)) (z) (c : z ∈ I) : DiffeoOn (fun x => g (z, x)) K :=
 ⟨fun _ i => (h.localDiffeoAt _ ⟨c, i⟩).of_track,
    fun b i d j q => congrArg Prod.snd <| @h.injOn (z, b) ⟨c, i⟩ (z, d) ⟨c, j⟩ (Prod.ext rfl q)⟩

end DifferentialTopology

end

end

end OAI

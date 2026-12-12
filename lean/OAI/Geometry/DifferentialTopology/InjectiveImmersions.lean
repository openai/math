import OAI.Geometry.DifferentialTopology.TangentSpace

/-!
Injectivity and regularity on a compact set persist on an open neighborhood. The corresponding local
inverse is smooth near the image.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f f' : X→Y} {g : Y→Z} {K U : Set X} {P : Set Y}

structure InjectiveImmersionOn (f : X→Y) (K : Set X) : Prop where
 immersionAt : ∀ x ∈ K, ImmersionAt f x
 inj : InjOn f K

/-- Open embedding germ. -/
structure InjectiveRegularOn (f : X→Y) (K : Set X) : Prop where
 regularAt : ∀ x ∈ K, DifferentialTopology.RegularAt f x
 inj : InjOn f K

lemma InjectiveRegularOn.toInjectiveImmersionOn (a : InjectiveRegularOn f K) :
    InjectiveImmersionOn f K :=
 ⟨fun x p => (a.regularAt x p).toImmersionAt, a.inj⟩

lemma InjectiveImmersionOn.regular_of_dim (a : InjectiveImmersionOn f K)
    (h : ∀x ∈ K, localDim x = localDim (f x)) :
    InjectiveRegularOn f K :=
 ⟨fun x p => (a.immersionAt x p).regular_of_dim (h _ p), a.inj⟩

lemma ImmersionAt.singleton (a : ImmersionAt f x) : InjectiveImmersionOn f {x} :=
 ⟨by rintro _ rfl;exact a, injOn_singleton ..⟩

lemma RegularAt.singleton (a : DifferentialTopology.RegularAt f x) : InjectiveRegularOn f {x} :=
 ⟨by rintro _ rfl;exact a, injOn_singleton ..⟩

lemma ImmersionAt.inj (a : ImmersionAt f x) : ∃ U∈𝓝 x, InjOn f U :=
 let ⟨g, e⟩ := a.smoothLeftInverseAt; ⟨_, e.left, fun _ p _ q z => p.symm.trans ((congrArg g z).trans q)⟩

namespace InjectiveImmersionOn
variable (a : InjectiveImmersionOn f K)
include a
lemma smoothAt (x) (m : x ∈ K) : SmoothAt f x := (a.immersionAt x m).smoothAt

lemma cont : ContinuousOn f K := fun x m => (a.smoothAt x m).cont.continuousWithinAt

lemma mono (h : U ⊆ K) : InjectiveImmersionOn f U :=
  ⟨fun x p => a.immersionAt x (h p), a.inj.mono h⟩

lemma congr (e : ∀x ∈ K, f'=ᶠ[𝓝 x] f) : InjectiveImmersionOn f' K :=
 ⟨fun x p => (a.immersionAt x p).congr (e x p), a.inj.congr (fun x p => (e x p).eq_of_nhds.symm)⟩

lemma compWith (b : InjectiveImmersionOn g P) (m : MapsTo f K P) : InjectiveImmersionOn (g∘f) K :=
 ⟨fun x p => (a.immersionAt x p).compWith (b.immersionAt _ (m p)), b.inj.comp a.inj m⟩

lemma exists_open_extension (k : IsCompact K) :
    ∃U, IsOpen U ∧ K ⊆ U ∧ InjectiveImmersionOn f U := by
 obtain ⟨V, o, m, h⟩ :=
   a.inj.exists_isOpen_superset k (fun x p => (a.smoothAt x p).cont)
     (fun x p => (a.immersionAt x p).inj)
 refine ⟨V∩{x| ImmersionAt f x},o.inter (isOpen_iff_mem_nhds.mpr ?_), subset_inter m (fun x=>a.immersionAt x),
     fun _ t => t.2, h.mono inter_subset_left⟩
 exact fun _ d => (show ImmersionAt f _ from d).eventually

end InjectiveImmersionOn

namespace InjectiveRegularOn
variable (a : InjectiveRegularOn f K)
include a
lemma smoothAt (x) (m : x ∈ K) : SmoothAt f x := (a.regularAt x m).smoothAt

lemma cont : ContinuousOn f K := fun x m => (a.smoothAt x m).cont.continuousWithinAt

lemma mono (h : U ⊆ K) : InjectiveRegularOn f U := ⟨fun x p => a.regularAt x (h p), a.inj.mono h⟩

lemma congr (e : ∀x ∈ K, f'=ᶠ[𝓝 x] f) : InjectiveRegularOn f' K :=
 ⟨fun x p => (a.regularAt x p).congr (e x p), a.inj.congr (fun x p => (e x p).eq_of_nhds.symm)⟩

lemma compWith (b : InjectiveRegularOn g P) (m : MapsTo f K P) : InjectiveRegularOn (g∘f) K :=
 ⟨fun x p => (a.regularAt x p).compWith (b.regularAt _ (m p)), b.inj.comp a.inj m⟩
omit a in lemma id (K:Set X): InjectiveRegularOn id K:=
 ⟨fun x _ => DifferentialTopology.RegularAt.id x, injective_id.injOn⟩
lemma prodMap {g : Z→W} {P : Set Z} (b : InjectiveRegularOn g P) :
    InjectiveRegularOn (Prod.map f g) (K×ˢP) :=
 ⟨fun _ p => (a.regularAt _ p.1).prodMap (b.regularAt _ p.2), a.inj.prodMap b.inj⟩

lemma exists_open_extension (k : IsCompact K) : ∃U, IsOpen U ∧ K ⊆ U ∧ InjectiveRegularOn f U := by
 obtain ⟨V, o, m, h⟩ :=
   a.inj.exists_isOpen_superset k (fun x p => (a.smoothAt x p).cont)
     (fun x p => (a.regularAt x p).toImmersionAt.inj)
 refine ⟨V∩{x| RegularAt f x},o.inter (isOpen_iff_mem_nhds.mpr ?_), subset_inter m (fun x=>a.regularAt x),
     fun _ t => t.2, h.mono inter_subset_left⟩
 exact fun _ d => (show DifferentialTopology.RegularAt f _ from d).eventually

end InjectiveRegularOn

lemma RegularAt.inverts {e : OpenPartialHomeomorph X Y} {x : X}
    (h : DifferentialTopology.RegularAt (⇑e) x) (m : x ∈ e.source) :
    SmoothInverseAt (⇑e) (⇑e.symm) x := by
 obtain ⟨g, d⟩ := h.smoothInverseAt
 refine d.congr EventuallyEq.rfl ?_
 filter_upwards [(e.continuousAt_symm (e.map_source m)).tendsto.eventually
            (show (g ∘ ⇑e)=ᶠ[𝓝 (e.symm (e x))] _root_.id from by rw[e.left_inv m];exact d.left),
       e.symm.eventually_left_inverse (e.map_source m)] with y l r
 exact l.symm.trans (congrArg g r)

lemma InjectiveRegularOn.inverts {e : OpenPartialHomeomorph X Y}
    (h : InjectiveRegularOn (⇑e) e.source) : InjectiveRegularOn (⇑e.symm) e.target := by
 refine ⟨fun y b => ?_, e.symm.injOn⟩
 have q := e.map_target b
 have a := ((h.regularAt _ q).inverts q).flip.regularAt
 rwa[e.right_inv b] at a

lemma InjectiveRegularOn.image (a : InjectiveRegularOn f K) (o : IsOpen K) : IsOpen (f '' K) := by
 apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨x, p, rfl⟩; exact (a.regularAt x p).image_mem_nhds (o.mem_nhds p)

lemma InjectiveRegularOn.exists_partialHomeomorph [Nonempty X] (a : InjectiveRegularOn f K)
    (k : IsOpen K) :
    ∃e : OpenPartialHomeomorph X Y, e.source = K ∧ ⇑e = f := by
 let e := a.inj.toPartialEquiv f K
 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e a.cont ?_ k, rfl, rfl⟩
 intro S b
 change IsOpen ((f ∘ (Subtype.val : K→X)) '' S)
 erw[image_comp]
 exact (a.mono (fun _ v => by obtain ⟨i, _, rfl⟩ := v; exact i.prop)).image (k.isOpenMap_subtype_val _ b)

lemma InjectiveRegularOn.exists_regularChart [Nonempty X] (h : InjectiveRegularOn f K)
    (k : IsCompact K) :
    ∃e : OpenPartialHomeomorph X Y, K ⊆ e.source ∧ InjectiveRegularOn (⇑e) e.source ∧ ⇑e = f := by
 obtain ⟨u, o, m, a⟩ := h.exists_open_extension k
 obtain ⟨e, r, rfl⟩ := a.exists_partialHomeomorph o
 exact ⟨e, r.symm ▸ m, r.symm ▸ a, rfl⟩

lemma InjectiveRegularOn.flat {f : E→F} {K : Set E} :
    InjectiveRegularOn f K ↔ RegularEmbeddingOn f K :=
 ⟨fun a => ⟨fun x p => (a.regularAt x p).flat, a.inj⟩,
  fun a => ⟨fun x p => RegularAt.ofSmoothEuclidean (a.regularAt x p), a.inj⟩⟩

omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
  [TopologicalSpace Z] [SmoothRetract Z] in
lemma inj_track {I : Set Z} {g : Z×X→Y} (h : ∀ z ∈ I, InjOn (fun x => g (z, x)) K) :
    InjOn (track g) (I×ˢK) := by
 rintro ⟨_, u⟩ a ⟨_, v⟩ b e
 obtain ⟨rfl, c⟩ := Prod.mk.inj e
 exact Prod.ext rfl (h _ a.1 a.2 b.2 c)

lemma InjectiveImmersionOn.track {I : Set Z} {g : Z×X→Y}
    (h : ∀z ∈ I, InjectiveImmersionOn (fun x => g (z, x)) K) (d : ∀u ∈ I×ˢK, SmoothAt g u) :
    InjectiveImmersionOn (track g) (I×ˢK) :=
 ⟨fun u c => ((h u.1 c.1).immersionAt u.2 c.2).track (d u c), inj_track (fun _ i => (h _ i).inj)⟩

lemma InjectiveImmersionOn.ofTrack {I : Set Z} {g : Z×X→Y}
    (h : InjectiveImmersionOn (DifferentialTopology.track g) (I×ˢK))(z)(c : z ∈ I) : InjectiveImmersionOn
      (fun x => g (z, x)) K :=
 ⟨fun _ i => (h.immersionAt _ ⟨c, i⟩).ofTrack,
    fun b i d j q=>congrArg Prod.snd <| @h.inj (z,b) ⟨c,i⟩ (z,d) ⟨c,j⟩ (Prod.ext rfl q)⟩

end

end OAI.Geometry.DifferentialTopology

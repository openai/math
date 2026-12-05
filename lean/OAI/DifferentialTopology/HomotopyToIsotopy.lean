module

public import OAI.DifferentialTopology.GeneralPosition
public import OAI.DifferentialTopology.IsotopyExtension
public import OAI.DifferentialTopology.Homotopies

/-!
Perturbing a homotopy to obtain a family of embeddings and extending the isotopy to the ambient
space.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {T X Y S : Type}
 [TopologicalSpace T] [SmoothRetract T] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

variable {K L : Set (T×X)} {f g : T×X → Y}

lemma FixedFirstJet.track (w:FixedFirstJet f g L)(a:∀z∈L,SmoothAt g z):FixedFirstJet (track f)
    (track g) L where
 smoothAt _ m := (w.smoothAt _ m).track
 eqOn _ m := Prod.ext rfl (w.eqOn m)
 sameDifferential z m := by
    refine ContinuousLinearMap.ext fun v =>?_
    rw [differential_apply_track (w.smoothAt _ m), differential_apply_track (a _ m), w.sameDifferential _ m]

variable {p n m : ℕ}
variable {r:T×X→S→L[ℝ] Ambient Y}{b:T×X→ℝ}

lemma embeddingOn_perturbedTrack
    (hT : HasDimension T p) (hX : HasDimension X n) (hY : HasDimension Y m) (h : p+2*n<m)
    (d:PerturbationFamily r)(a:∀x,SmoothAt b x)(j:support b=Lᶜ)
    (w : EmbeddingOn (track f) L) :
    ∀ᶠs in genericParameters S,∀K,(∀x∈K,RegularPerturbation f r b s x)→EmbeddingOn (track (perturbedMap f r b s)) K:=by
 filter_upwards[genericParameters_track_immersionAt f d b, genericParameters_time f d b] with s i t K y
 have g:∀z∈L,SmoothAt f z:=fun z m=>(w.smoothAt _ m).thenComp (SmoothAt.snd _)
 have c : FixedFirstJet (track (perturbedMap f r b s)) (track f) L := (fixedFirstJet_perturbedMap s g d a j).track g
 have ne {z : T×X} (m : z ∉ L) : b z ≠ 0 := by rwa [←mem_support, j]
 constructor
 · intro z l
   by_cases u:z∈L
   · exact c.immersionAt u (w.immersionAt _ u)
   exact i _ (y _ l) (by rw [localDim_split, hX, hT, hY]; omega) (ne u)
 rintro ⟨q, x⟩ m ⟨q', x'⟩ l e
 obtain ⟨rfl, z⟩ := Prod.mk.inj e
 by_cases u:(q,x)∈L∧(q,x')∈L
 · exact w.injOn u.1 u.2 (by rw[←c.eqOn u.1,←c.eqOn u.2, e])
 suffices x = x' by congr
 refine by_contra fun d => t q x x' d ((not_and_or.mp u).imp ne ne)
      (y _ m) (y _ l) (by rw[localDim_split, hX, hX, hT, hY]; omega) z

lemma FixedFirstJet.embeddingOn {f g : X → Y} {K : Set X} (a : FixedFirstJet f g K)
    (p : EmbeddingOn g K) : EmbeddingOn f K :=
 ⟨fun _ m => a.immersionAt m (p.immersionAt _ m),
    fun _ m _ l e => p.injOn m l (by rwa [←a.eqOn m,←a.eqOn l])⟩

lemma exists_generalPosition_track (k : IsCompact K) (l : IsCompact L)
    {A : Set (ParametrizedMap Y)} (a : A.Countable)
    (c : ContinuousOn f K) (w : EmbeddingOn (track g) L) (q : EqOn g f (L ∩ K))
    (hT : HasDimension T p) (hX : HasDimension X n) (hY : HasDimension Y m) (h : p+2*n<m) :
    ∃ᶠs in compactOpenNhds K f, FixedFirstJet s g L ∧ GeneralPosition s K L A ∧ EmbeddingOn (track s) K:=by
 obtain ⟨S, _, _, _, u, d⟩ := exists_perturbationFamily (T×X) (Ambient Y)
 obtain ⟨b, j, _, r⟩ := trivialMeridian l.isClosed.isOpen_compl
 have z:∀x∈L,SmoothAt g x:=fun _ m=>(w.smoothAt _ m).thenComp (SmoothAt.snd _)
 refine compactOpenNhds_frequent (frequently_smooth_with_prescribed_germ k l c z q) ?_
 rintro v ⟨t, e⟩
 have y := fixedFirstJet_from z e
 have q : Tendsto (perturbedMap v u b) (genericNearZero S) (compactOpenNhds K v) :=
   (perturbedMap_closeness t d (fun x _ => j x)).mono_left inf_le_left
 apply q.frequently
 apply Filter.Eventually.frequently
 have m := k.eventually_uniform_on_compact (q := RegularPerturbation v u b)
    (fun x m => (regularPerturbation_zero (t _ m) (d.smoothAt _) (j _)).near)
 filter_upwards[
   (embeddingOn_perturbedTrack hT hX hY h d j r ((y.track z).embeddingOn w)).filter_mono inf_le_right,
   near_generalPosition k a t d j r, m.filter_mono inf_le_left]
    using fun _ w c t => ⟨(fixedFirstJet_perturbedMap _ y.smoothAt d j r).trans y, c, w _ t⟩

end DifferentialTopology

end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

variable {f g : X → Y} {K : Set X} {U : Set Y} {n m : ℕ}

lemma exists_common_embedding_neighborhood (a : EmbeddingOn f K) (b : EmbeddingOn g K)
    (k : IsCompact K) :
    ∃L,IsCompact L∧L∈𝓝ˢ K∧EmbeddingOn f L∧EmbeddingOn g L:=by
 obtain ⟨X, u, x, v⟩ := a.extends_to_open k
 obtain ⟨Y, o, y, i⟩ := b.extends_to_open k
 obtain ⟨L, l, n, d⟩ := k.exists_compact_nhdsSet_forall (p := fun w => w ∈ X ∧ w ∈ Y)
    (fun w m => (u.eventually_mem (x m)).and (o.eventually_mem (y m)))
 exact ⟨L, l, n, v.mono (fun _ m => (d _ m).1), i.mono (fun _ m => (d _ m).2)⟩

lemma height_real : HasDimension ℝ 1 := fun _ => (localDim_eq_finrank _).trans (finrank_self _)

lemma smooth_family_with_endpoints (a : EmbeddingOn f K) (b : EmbeddingOn g K) (k : IsCompact K) :
   ∃ p : ℝ×X → Y, EmbeddingOn (track p) ({0, 1} ×ˢ K) ∧
      EqOn (fun x => p (0, x)) f K ∧ EqOn (fun x => p (1, x)) g K := by
 obtain ⟨p, c, d⟩ := glue_germs (f := fun z : ℝ×X => f z.2) (g := fun z => g z.2)
      ((isCompact_singleton (x := (0 : ℝ))).prod k)
      ((isCompact_singleton (x := 1)).prod k)
      (by rintro ⟨x, y⟩ ⟨⟨rfl, _⟩, m⟩; simp at m)
 have u (x : X) (m : x ∈ K) := c.filter_mono (nhds_le_nhdsSet (show (0, x) ∈ _ from ⟨rfl, m⟩))
 have v (x : X) (m : x ∈ K) := d.filter_mono (nhds_le_nhdsSet (show (1, x) ∈ _ from ⟨rfl, m⟩))
 refine ⟨_, EmbeddingOn.track ?_ ?_, fun _ m => (u _ m).eq_of_nhds, fun _ m => (v _ m).eq_of_nhds⟩
 · rintro _ (rfl|ht)
   · exact a.congrNear fun _ m => (u _ m).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
   obtain rfl := mem_singleton_iff.mp ht
   exact b.congrNear fun _ m => (v _ m).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
 · rintro ⟨_, x⟩ ⟨e, m⟩; rcases mem_insert_iff.mp e with rfl|e
   · exact ((SmoothAt.snd _).thenComp (a.smoothAt _ m)).congrOfEqOnNhd (u x m)
   obtain rfl := mem_singleton_iff.mp e
   exact ((SmoothAt.snd _).thenComp (b.smoothAt _ m)).congrOfEqOnNhd (v x m)

lemma HomotopicOn.ambient_isotopy (a : EmbeddingOn f K) (b : EmbeddingOn g K) (k : IsCompact K)
    (hy : HasDimension Y m) (hx : HasDimension X n) (h : 1+2*n<m)
    (o : IsOpen U) (v : HomotopicOn f g K U) :
    AmbientIsotopicOn f g K U ∅ := by
 obtain ⟨q, t⟩ := v
 obtain ⟨L, l, r, c, d⟩ := exists_common_embedding_neighborhood a b k
 obtain ⟨p, w, u, j⟩ := smooth_family_with_endpoints c d l
 have e : EqOn p q (({0, 1} ×ˢ L) ∩ (timeInterval ×ˢ K)) := by
    rintro ⟨s, x⟩ ⟨⟨m, n⟩, _, z⟩
    change s = 0 ∨ s = 1 at m
    rcases m with rfl| rfl
    · exact (u n).trans (t.initial z).symm
    · exact (j n).trans (t.final z).symm
 have k0 : IsCompact (timeInterval ×ˢ K) := isCompact_Icc.prod k
 obtain ⟨g', ⟨y, _, m⟩, z⟩ :=
    ((exists_generalPosition_track k0 ((isCompact_singleton.insert _).prod l) countable_empty t.continuousOn w e
         height_real hx hy h).and_eventually
         (compactOpenNhds_open k0 Subset.rfl o t.mapsTo)).exists
 have q := m.ambient_isotopy isPreconnected_Icc k (o.mem_nhdsSet.2 (mapsTo_iff_image_subset.1 z)) zero_mem_timeInterval one_mem_timeInterval
 have i:(fun x=>g' (0,x))=ᶠ[𝓝ˢ K] f:=
   (show ∀ᶠx in 𝓝ˢ K,x∈L from r).mono fun _ n=>
      (y.eqOn ⟨Or.inl rfl, n⟩).trans (u n)
 have j':(fun x=>g' (1,x))=ᶠ[𝓝ˢ K] g:=
   (show ∀ᶠx in 𝓝ˢ K,x∈L from r).mono fun x n=>
      (y.eqOn (show (1, x) ∈ _ from ⟨Or.inr rfl, n⟩)).trans (j n)
 exact (AmbientIsotopicOn.congrNear i.symm).trans (q.trans (AmbientIsotopicOn.congrNear j'))

lemma IsAmbientIsotopyEnd.homotopicOn_here {d:Y≃ₜY} (a:IsAmbientIsotopyEnd d U):
   HomotopicOn id (⇑d) U U := by
 obtain ⟨p, v, l, r, J, k, i, j⟩ := a
 refine ⟨p, (continuous_snd.comp v.cont).continuousOn,?_, fun x _ => l x, fun x _ => r x, by simp⟩
 intro z m
 by_contra h
 have w := j z.1 (p z) (fun d => h (i d))
 exact h ((v.of_track z.1).bijective.1 (show p (z.1, z.2) = p (z.1, p z) from w.symm) ▸ m.2)

lemma IsAmbientIsotopyEnd.homotopicOn {d:Y≃ₜY}(a:IsAmbientIsotopyEnd d U):
   HomotopicOn id (⇑d) univ univ Uᶜ := by
 obtain ⟨p, v, l, r, J, k, i, j⟩ := a
 exact ⟨p, (continuous_snd.comp v.cont).continuousOn, fun _ _ => trivial,
    fun x _ => l x, fun x _ => r x, fun _ _ _ _ y => j _ _ (fun m => y (i m))⟩

omit [SmoothRetract X] in
lemma AmbientIsotopicOn.homotopicOn (c : ContinuousOn f K) (m : MapsTo f K U)
    {P : Set Y} (a : AmbientIsotopicOn f g K U P) :
   HomotopicOn f g K U := by
 obtain ⟨e, b, _, j⟩ := a
 exact (b.homotopicOn_here.front c m).congrNear (fun _ _ => rfl) (fun _ m => (j.self_of_nhdsSet m).symm)

end DifferentialTopology

end

end

end OAI

module

public import OAI.DifferentialTopology.LocalIsotopies

/-! Extension of a smooth family of embedding germs to an ambient isotopy. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {S X Y : Type}
 [TopologicalSpace S] [SmoothRetract S] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

structure EmbeddingFamily (f : S×X → Y) (s : S) (K : Set X) : Prop where
 embeddingOn : EmbeddingOn (fun x => f (s, x)) K
 smoothAt :∀ x ∈ K, SmoothAt f (s, x)

/-- Every local inverse germ along K gives a deformation fixing P. -/
def FixedGermCondition (f : S×X → Y) (s : S) (K : Set X) (P : Set Y) : Prop :=
 ∀ x ∈ K,∀ g : Y → X, LeftInverseGerm (fun x => f (s, x)) g x →
    ∀ᶠz in 𝓝 (s,f (s,x)), z.2∈P→f (z.1,g z.2)= f (s,g z.2)

variable {f : S×X → Y} {s : S} {K : Set X} {P U : Set Y}

lemma embeddingFamily_track (a : EmbeddingOn (DifferentialTopology.track f) ({s} ×ˢ K)) :
    EmbeddingFamily f s K :=
 ⟨a.of_track s rfl, fun x m => (a.smoothAt (s, x) ⟨rfl, m⟩).thenComp (SmoothAt.snd _)⟩

lemma EmbeddingFamily.extend (a : EmbeddingFamily f s K) (b : FixedGermCondition f s K P)
    (k : IsCompact K)
    (u : U ∈ 𝓝ˢ ((fun x => f (s, x)) '' K)) :
    ∀ᶠt in 𝓝 s,AmbientIsotopicOn (fun x=>f (s,x)) (fun x=>f (t,x)) K U P:=by
 cases isEmpty_or_nonempty X
 · exact Filter.Eventually.of_forall fun _ =>.congrNear (Filter.Eventually.of_forall fun x => isEmptyElim x)
 have n : Nonempty Y := Nonempty.map (fun x => f (s, x)) inferInstance
 let h (x) := f (s, x)
 obtain ⟨g, d⟩ := a.embeddingOn.exists_leftInverseGerms k
 let p (z : S×Y) := retract (X := Y) (embed z.2+ (embed (f (z.1, g z.2))-embed (h (g z.2))))
 have w (t : S) (y : Y) (e : f (t, g y) = h (g y)) : p (t, y) = y := by simp [p, e]
 have i : LocalDeformation p s (h '' K) P := by
    refine ⟨?_, Filter.Eventually.of_forall fun _ => w _ _ rfl,?_⟩
    · rintro _ ⟨x, m, rfl⟩
      have v : SmoothAt g (h x) := (d x m).inverseSmoothAt
      have y : SmoothAt f (s, g (h x)) := by rw [show g (h x) = x from (d x m).leftInverse_apply]; exact a.smoothAt _ m
      have j : SmoothAt h (g (h x)) := y.right
      unfold p
      have r : SmoothAt (retract (X := Y))
          (embed (h x)+(embed (f (s, g (h x))) -embed (h (g (h x))))) := by
         simpa[h] using SmoothAt.smooth_retract (h x)
      fun_prop
    rintro _ ⟨x, m, rfl⟩
    exact (b x m _ (d x m)).mono fun _ c z => w _ _ (c z)
 filter_upwards[i.ambientIsotopy (k.image_of_continuousOn a.embeddingOn.cont) u] with t j
 obtain ⟨e, l, y, o⟩ := j
 refine ⟨e, l, y, eventually_nhdsSet_iff_forall.mpr ?_⟩
 intro x m
 filter_upwards[(d x m).smoothAt.continuousAt.eventually (o.filter_mono (nhds_le_nhdsSet (mem_image_of_mem h m))),
    (d x m).leftInverseNear] with r q v
 refine q.trans ?_
 change g (h r) = r at v
 change p (_, h r) = _
 simp [p, v]

lemma extend_isotopy (a : EmbeddingOn (fun x => f (s, x)) K) (b :∀ x ∈ K, SmoothAt f (s, x))
    (k : IsCompact K)
    (u : U ∈ 𝓝ˢ ((fun x => f (s, x)) '' K)) :
    ∀ᶠt in 𝓝 s,AmbientIsotopicOn (fun x=>f (s,x)) (fun x=>f (t,x)) K U ∅:=
 (EmbeddingFamily.extend ⟨a, b⟩ (fun _ _ _ _ => Filter.Eventually.of_forall fun _ h => h.elim) k u)

variable {I : Set S}

lemma orbit_embeddingFamily_rel (r : IsPreconnected I) (a :∀ s ∈ I, EmbeddingFamily f s K)
    (b :∀ s ∈ I, FixedGermCondition f s K P) (k : IsCompact K)
    (u :∀ s ∈ I, U ∈ 𝓝ˢ ((fun x => f (s, x)) '' K))
    {s t : S} (c : s ∈ I) (d : t ∈ I) :
    AmbientIsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U P := by
 refine r.induction₂' (fun s t => AmbientIsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U P)
                ?_ (fun _ _ _ _ _ _ h w => h.trans w) c d
 intro z m
 exact (((a _ m).extend (b _ m) k (u _ m)).mono fun _ h => ⟨h, h.swap⟩)
             |>.filter_mono nhdsWithin_le_nhds

lemma orbit_embeddingFamily (r : IsPreconnected I) (a :∀ s ∈ I, EmbeddingFamily f s K)
    (k : IsCompact K)
    (u :∀ s ∈ I, U ∈ 𝓝ˢ ((fun x => f (s, x)) '' K))
    {s t : S} (c : s ∈ I) (d : t ∈ I) :
    AmbientIsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U ∅ :=
 orbit_embeddingFamily_rel r a (fun _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ h => h.elim) k u c d

omit [SmoothRetract S] in
lemma fixedGermCondition_open (m :∀ x ∈ K, localDim x = localDim (f (s, x)))
    (v:∀x∈K,∀ᶠz in 𝓝 (s,x), f (s,z.2)∈P→ f z=f (s,z.2)):
    FixedGermCondition f s K P := by
 intro x n g h
 have c : ContinuousAt (fun r : S×Y => (r.1, g r.2)) (s, f (s, x)) :=
    continuousAt_fst.prodMk (h.inverseSmoothAt.continuousAt.comp (f := Prod.snd) continuousAt_snd)
 rw [ContinuousAt, show ((s, f (s, x)).1, g (s, f (s, x)).2) = (s, x) from Prod.ext rfl h.leftInverse_apply] at c
 filter_upwards[c.eventually (v x n), continuousAt_snd.eventually (h.inverseGerms_of_dim_eq (m x n)).rightInverseNear] with z t q
 intro d; exact t (by rwa[show f (s, g z.2) = z.2 from q])

lemma EmbeddingOn.embeddingFamily {s : S}
    (a : EmbeddingOn (DifferentialTopology.track f) (I ×ˢ K)) (m : s ∈ I) : EmbeddingFamily f s K :=
 embeddingFamily_track (a.mono (prod_mono (singleton_subset_iff.2 m) Subset.rfl))

lemma EmbeddingOn.ambient_isotopy (a : EmbeddingOn (DifferentialTopology.track f) (I ×ˢ K))
    (r : IsPreconnected I) (k : IsCompact K)
    (u : U ∈ 𝓝ˢ (f '' (I ×ˢ K))) {s t : S} (c : s ∈ I) (d : t ∈ I) :
    AmbientIsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U ∅ := by
 refine orbit_embeddingFamily r (fun _ m => a.embeddingFamily m) k ?_ c d
 intro z m; apply nhdsSet_mono _ u; rintro _ ⟨x, n, rfl⟩; exact ⟨(z, x), ⟨m, n⟩, rfl⟩

end DifferentialTopology

end

end

end OAI

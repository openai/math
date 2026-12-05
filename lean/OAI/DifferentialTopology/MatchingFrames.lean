module

public import OAI.DifferentialTopology.ThickeningOperations
public import OAI.DifferentialTopology.IsotopyExtension

/-! Matching embedding germs along a compact subset with a prescribed normal framing. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {K : Set X} {f g : X → Y} {U : Set Y}
lemma HomotopicOn.exists_smooth_homotopy (q : HomotopicOn f g K U) (o : IsOpen U) (k : IsCompact K)
    (a :∀ x ∈ K, SmoothAt f x) (b :∀ x ∈ K, SmoothAt g x) :
    ∃ h : ℝ×X → Y, (∀ x ∈ timeInterval ×ˢ K, SmoothAt h x) ∧ MapsTo h (timeInterval ×ˢ K) U ∧
      (∀x∈K,h =ᶠ[𝓝 (0,x)] f∘Prod.snd) ∧
      (∀x∈K,h =ᶠ[𝓝 (1,x)] g∘Prod.snd):=by
 obtain ⟨p, d, e⟩ := glue_germs (f := f ∘ Prod.snd) (g := g ∘ Prod.snd)
     ((isCompact_singleton (x := (0 : ℝ))).prod k)
     ((isCompact_singleton (x := 1)).prod k)
     (by rintro ⟨x, y⟩ ⟨⟨rfl, _⟩, m⟩; simp at m)
 have R (x : X) (m : x ∈ K) := d.filter_mono (nhds_le_nhdsSet (show (0, x) ∈ _ from ⟨rfl, m⟩))
 have S (x : X) (m : x ∈ K) := e.filter_mono (nhds_le_nhdsSet (show (1, x) ∈ _ from ⟨rfl, m⟩))

 obtain ⟨c, t⟩ := q
 let L := ({0} ×ˢ K ∪ {(1 : ℝ)} ×ˢ K)
 have E : ∀x∈L, SmoothAt p x ∧ p x=c x:=by
    rintro ⟨_, y⟩ (⟨rfl, m⟩ | ⟨rfl, m⟩)
    · exact ⟨((SmoothAt.snd _).thenComp (a _ m)).congrOfEqOnNhd (R _ m),
          (R _ m).eq_of_nhds.trans (t.initial m).symm⟩
    exact ⟨((SmoothAt.snd _).thenComp (b _ m)).congrOfEqOnNhd (S _ m),
         (S _ m).eq_of_nhds.trans (t.final m).symm⟩
 have w := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod k
 obtain ⟨h,⟨A,B⟩,C⟩:=((frequently_smooth_with_prescribed_germ w (L:=L)
       ((isCompact_singleton.prod k).union (isCompact_singleton.prod k))
       t.continuousOn (fun x m => (E _ m).1) (fun x m => (E _ m.1).2)).and_eventually
        (compactOpenNhds_open w Subset.rfl o t.mapsTo)).exists
 exact ⟨h, A, C,
    fun x m=>(B.filter_mono (nhds_le_nhdsSet (show (0,x)∈L from Or.inl ⟨rfl,m⟩))).trans (R _ m),
    fun x m=>(B.filter_mono (nhds_le_nhdsSet (show (1,x)∈L from Or.inr ⟨rfl,m⟩))).trans (S _ m)⟩

variable {P : Set Y} {x : X}

/-- Near the image-point, P lies on this sheet. -/
def RelativeChartCondition (f : X → Y) (x : X) (P : Set Y) : Prop :=
 ∀W∈𝓝 x,∀ᶠy in 𝓝 (f x), y∈P → y∈f '' W

omit [SmoothRetract X][SmoothRetract Y] in
lemma relativeChartCondition_empty (f : X → Y) (x : X) : RelativeChartCondition f x ∅ :=
 fun _ _ => Filter.Eventually.of_forall (fun _ m => m.elim)

lemma EmbeddingOn.relativeChartCondition_image (a : EmbeddingOn f K) (k : IsCompact K) (m : x ∈ K) :
   RelativeChartCondition f x (f '' K) := by
 intro W n
 filter_upwards[k.eventually_forall_fiber (y := f x) (p := fun u => u ∈ W) a.cont
     (fun u r e => a.injOn r m e ▸ nhdsWithin_le_nhds n)] with y d
 rintro ⟨u, r, e⟩; exact ⟨u, d u r e, e⟩

variable {j h : X×E → Y}

lemma ThickeningAt.relative_germ (a : ThickeningAt j f x) (p : RelativeChartCondition f x P) :
    ∀ᶠv in 𝓝 (x,(0:E)), j v∈P → v.2=0:=by
 obtain ⟨g, d⟩ := a.localDiffeoAt.inverseGerms
 have e : ∀ᶠy in 𝓝 (j (x,0)), y∈P→(g y).2=0:=by
    rw[a.apply_zero]
    filter_upwards[p _ (a.agreesOnZero.and
        ((continuousAt_id.prodMk continuousAt_const).eventually d.leftInverseNear))] with _ u i
    obtain ⟨t, ⟨r, s⟩, rfl⟩ := u i
    exact congrArg Prod.snd ((congrArg g r.symm).trans s)

 filter_upwards[d.leftInverseNear, a.smoothAt.continuousAt.eventually e] with _ u r m using congrArg Prod.snd u.symm |>.trans (r m)

section
variable {J : ℝ×(X×E) → Y}

/-- Germs at all times over the center. -/
structure ThickeningFamily (J : ℝ×(X×E) → Y) (f : X → Y) (t : ℝ) (x : X) : Prop where
 thickening : ThickeningAt (fun v => J (t, v)) f x
 smoothAt : SmoothAt J (t, x, 0)
 restrictsOnZero: ∀ᶠz:ℝ×X in 𝓝 (t,x), J (z.1,z.2,0)=f z.2

lemma ThickeningFamily.relative_germ {t : ℝ} (a : ThickeningFamily J f t x)
    (p : RelativeChartCondition f x P) :
    ∀ᶠv in 𝓝 (t,x,(0:E)), J (t,v.2)∈P→J v=J (t,v.2):=by
 have c : ContinuousAt (fun v : ℝ×(X×E) => (v.1, v.2.1)) (t, x, 0) := by fun_prop
 filter_upwards[c.eventually a.restrictsOnZero, (continuousAt_snd.fst).eventually a.thickening.agreesOnZero
    , continuousAt_snd.eventually (a.thickening.relative_germ p)] with v b d e m
 obtain ⟨s, y, r⟩ := v; obtain rfl := e m; exact b.trans d.symm

lemma cospan_orbit
    (k : IsCompact K) (m : InjOn f K) (u : U ∈ 𝓝ˢ (f '' K))
    (p :∀ x ∈ K, RelativeChartCondition f x P)
    (d :∀ t ∈ timeInterval, ∀ x ∈ K, ThickeningFamily J f t x)
    (e:∀x∈K,(fun v=>J (0,v)) =ᶠ[𝓝 (x,0)] j)
    (r:∀x∈K,(fun v=>J (1,v)) =ᶠ[𝓝 (x,0)] h):
    AmbientIsotopicOn j h (K ×ˢ {0}) U P := by
 have a (t : ℝ) (n : t ∈ timeInterval) := thickeningAt_diffeoOn (fun x s => (d t n x s).thickening) m
 have b : AmbientIsotopicOn (fun v => J (0, v)) (fun v => J (1, v)) (K ×ˢ {0}) U P := by
    refine orbit_embeddingFamily_rel isPreconnected_Icc (fun t n => ⟨(a t n).embeddingOn,?_⟩)
           (fun t n => fixedGermCondition_open (fun z s => ((a t n).localDiffeoAt z s).same) ?_)
           (k.prod isCompact_singleton) ?_ zero_mem_timeInterval one_mem_timeInterval
    · rintro ⟨_, _⟩ ⟨s, rfl⟩; exact (d t n _ s).smoothAt
    · rintro ⟨_, _⟩ ⟨s, rfl⟩; exact (d t n _ s).relative_germ (p _ s)
    intro t n
    refine nhdsSet_mono ?_ u
    rintro _ ⟨⟨_, _⟩, ⟨i, rfl⟩, rfl⟩; exact ⟨_, i, (d t n _ i).thickening.apply_zero.symm⟩

 refine AmbientIsotopicOn.trans (AmbientIsotopicOn.congrNear ?_) (b.trans (AmbientIsotopicOn.congrNear ?_))
 · apply eventually_nhdsSet_iff_forall.mpr
   rintro ⟨_, _⟩ ⟨s, rfl⟩; exact (e _ s).symm
 · apply eventually_nhdsSet_iff_forall.mpr
   rintro ⟨_, _⟩ ⟨s, rfl⟩; exact r _ s
end

/-- Ambient adjustment near arbitrary compact center. -/
lemma relative_isotopy_of_frames
    (k : IsCompact K) (a :∀ x ∈ K, ThickeningAt j f x) (b :∀ x ∈ K, ThickeningAt h f x)
    (m : InjOn f K) (u : U ∈ 𝓝ˢ (f '' K))
    (p :∀ x ∈ K, RelativeChartCondition f x P)
    (q : HomotopicOn 1 (frameTransition h j) K (isomorphismLocus E E)) :
    AmbientIsotopicOn j h (K ×ˢ {0}) U P := by
 obtain ⟨M, d, g, l, r⟩ := q.exists_smooth_homotopy same_isomorphismLocus k (fun _ _ =>.const _ _)
     (fun _ i => (b _ i).frameTransition_smoothAt (a _ i))
 let n := changeNormalFrame j (frameTransition h j)

 have T : AmbientIsotopicOn j n (K ×ˢ {0}) U P := by
   refine cospan_orbit (J := fun z => j (z.2.1, M (z.1, z.2.1) z.2.2)) k m u p ?_ ?_ ?_
   · intro t i x v
     have s := d (t, x) ⟨i, v⟩
     refine ⟨(a x v).tilt s.right (g ⟨i, v⟩),?_,
         ((continuousAt_snd (p := (t, x))).eventually (a x v).agreesOnZero).mono
             (fun _ e => by rw [map_zero]; exact e)⟩
     exact SmoothAt.comp (show SmoothAt j ((t, x, (0 : E)).2.1, M (t, x) 0) by
         rw [map_zero]; exact (a x v).smoothAt) (by fun_prop)
   · intro x v
     filter_upwards[(((continuousAt_const (x := (x, (0 : E))) (y := (0 : ℝ))).prodMk continuousAt_fst)).eventually (l x v)] with _ e
     rw[e]; rfl
   intro x v
   filter_upwards[(((continuousAt_const (x := (x, (0 : E))) (y := (1 : ℝ))).prodMk continuousAt_fst)).eventually (r x v)] with _ e
   rw[e]; rfl
 refine T.trans (cospan_orbit (J := interpolateMaps n h) k m u p ?_ ?_ ?_)
 · intro t _ x i
   have c : ThickeningAt n f x := (a _ i).tilt ((b _ i).frameTransition_smoothAt (a _ i)) ((b _ i).invert (a _ i))
   refine ⟨((a _ i).combine c (b _ i) ((a _ i).frameTransition_changeNormalFrame _) (SmoothAt.const _ t)).1,?_,?_⟩
   · exact mix_at ((SmoothAt.snd (t, x, 0)).thenComp c.smoothAt) ((SmoothAt.snd _).thenComp (b _ i).smoothAt)
        (c.apply_zero.trans (b _ i).apply_zero.symm) (SmoothAt.fst _)
   filter_upwards[(continuousAt_snd (p := (t, x))).eventually (c.agreesOnZero.and (b _ i).agreesOnZero)]
       with _ e
   rw[interpolateMaps, e.1, e.2, interpolatePoints_same]
 · exact fun _ _ => Filter.Eventually.of_forall (fun _ => interpolateMaps_zero ..)
 · exact fun _ _ => Filter.Eventually.of_forall (fun _ => interpolateMaps_one ..)

lemma isotopy_of_frames
    (k : IsCompact K) (a :∀ x ∈ K, ThickeningAt j f x) (b :∀ x ∈ K, ThickeningAt h f x)
    (m : InjOn f K) (u : U ∈ 𝓝ˢ (f '' K))
    (q : HomotopicOn 1 (frameTransition h j) K (isomorphismLocus E E)) :
    AmbientIsotopicOn j h (K ×ˢ {0}) U ∅ :=
 relative_isotopy_of_frames k a b m u (fun x _ => relativeChartCondition_empty f x) q

end DifferentialTopology

end

end

end OAI

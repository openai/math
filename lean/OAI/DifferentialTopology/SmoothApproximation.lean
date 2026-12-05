module

public import OAI.DifferentialTopology.SmoothOn

/-! Smooth approximation in a compact-open neighborhood, with a prescribed germ. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {K L : Set X} {f h : X → Y}

variable {S : Type*}
omit [SmoothRetract X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma compactOpenNhds_tight {f : X → E}
    {g : S → X → E} {m : Filter S} (c : ContinuousOn f K)
    (e:∀ε>0,∀ᶠz in m,∀x∈K, dist (g z x) (f x)<ε):
    Tendsto g m (compactOpenNhds K f) := by
 apply reach_compactOpenNhds
 intro x i
 apply Metric.tendsto_nhds.mpr
 intro ε p
 have a := half_pos p
 refine eventually_prod_iff.mpr
    ⟨_, e _ a, _, (c x i).eventually (Metric.eventually_nhds_iff_ball.mpr ⟨_, a, fun _ h => h⟩) |>.and self_mem_nhdsWithin,?_⟩
 intro v b y d
 exact lt_of_le_of_lt (dist_triangle (g v y) (f y) (f x))
    ((add_lt_add (b y d.2) (d.1)).trans_le (le_of_eq (add_halves ε)))

lemma frequently_smooth_vectorMaps (k : IsCompact K) (l : IsCompact L)
    {f h:X→E}(c:ContinuousOn f K)(d:∀x∈L,SmoothAt h x)(t:EqOn h f (L∩K)):
    ∃ᶠg in compactOpenNhds K f, (∀x,SmoothAt g x) ∧ g=ᶠ[𝓝ˢ L] h:=by
 have w (ε : ℝ) (p : 0<ε) := exists_relative_smooth_selection (g := h) k (P := fun x => ball (f x) ε)
    (fun _ _ => convex_ball _ _)
    (fun x i => ⟨fun _ => f x,.const _ _, (c x i).eventually
       (eventually_nhds_iff_ball.mpr ⟨ε, p, fun _ a => mem_ball.mpr ((dist_comm _ _).trans_lt a)⟩)⟩) l (by
       intro x j
       refine ⟨d _ j,?_⟩
       by_cases i : x ∈ K
       · have e := ((d x j).continuousAt.continuousWithinAt.dist (c x i)).eventually_lt
                     (continuousWithinAt_const (b := ε))
                     (by simpa only [t ⟨j, i⟩, dist_self] using p)
         exact e
       apply eventually_nhdsWithin_iff.mpr
       filter_upwards[k.isClosed.compl_mem_nhds i] with _ v r using (v r).elim)
 choose! g a b u using w
 have h : Tendsto g (𝓝[>] 0) (compactOpenNhds K f) := compactOpenNhds_tight c (by
    intro ε p
    filter_upwards[self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds p)] with δ y d
    exact fun x i => lt_trans (mem_ball.mp (b δ y x i)) d)
 apply h.frequently
 exact ((show ∀ᶠδ:ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).mono fun δ y=>⟨a δ y,u δ y⟩).frequently

omit [SmoothRetract Y] [SmoothRetract Z] in
lemma compactOpenNhds_comp
    (k : IsCompact K)
    (c : ContinuousOn f K)
    {p : Y → Z} (d :∀ x ∈ K, ContinuousAt p (f x)) :
    Tendsto (fun f => p ∘ f) (compactOpenNhds K f) (compactOpenNhds K (p ∘ f)) :=
 reach_compactOpenNhds (fun x i => (d x i).tendsto.comp (tendsto_evaluation k (c x i)))

lemma compactOpenNhds_down [Nonempty Y]
    (k : IsCompact K)
    (a : ContinuousOn f K) :
    Tendsto (fun g => retract ∘ g) (compactOpenNhds K (embed ∘ f)) (compactOpenNhds K f) := by
 have z := compactOpenNhds_comp k ((continuous_embed Y).comp_continuousOn a)
    (p := retract (X := Y)) fun x _ => (continuousAt_retract (f x)).self_of_nhds
 rwa[show retract ∘ embed ∘ f = f from funext fun _ => SmoothRetract.retract_embed _] at z

/-- Approximate relative to a closed prescription with given germs. -/
lemma frequently_smooth_with_prescribed_germ (k : IsCompact K) (l : IsCompact L)
    (c:ContinuousOn f K)(d:∀x∈L,SmoothAt h x)(t:EqOn h f (L∩K)):
    ∃ᶠg in compactOpenNhds K f, (∀x∈K,SmoothAt g x) ∧ g=ᶠ[𝓝ˢ L] h:=by
 classical
 cases isEmpty_or_nonempty X
 · exact .of_forall (fun _ => ⟨fun x => isEmptyElim x, Eventually.of_forall fun x => isEmptyElim x⟩)
 have :=‹Nonempty X›.map f
 apply (compactOpenNhds_down k c).frequently
 have n := frequently_smooth_vectorMaps k l ((continuous_embed Y).comp_continuousOn c)
    (h := embed ∘ h) (fun x m => (SmoothAt.smooth_embed _).comp (d x m)) (fun _ m => congrArg embed (t m))
 have e:∀ᶠg in compactOpenNhds K (embed ∘ f),∀x∈K,SmoothAt (retract (X:=Y)) (g x) := by
   refine k.eventually_forall_of_prod_nhdsWithin fun x p =>?_
   exact (tendsto_evaluation k (((continuous_embed Y).continuousAt).comp_continuousWithinAt (c x p))).eventually
      (SmoothAt.smooth_retract (f x)).eventually
 refine (n.and_eventually e).mono ?_
 rintro g ⟨⟨h, z⟩, i⟩
 exact ⟨fun x m => (h x).thenComp (i x m), z.mono fun _ v => (congrArg retract v).trans (SmoothRetract.retract_embed _)⟩

lemma frequently_smooth (k : IsCompact K) (a : ContinuousOn f K) :
    ∃ᶠg in compactOpenNhds K f, ∀x∈K,SmoothAt g x:=
 (frequently_smooth_with_prescribed_germ k isCompact_empty a (h := f) (by simp) (by simp [EqOn])).mono fun _ p => p.1

def interpolatePoints (e : ℝ) (u v : Y) : Y := retract (h := ⟨u⟩) (embed u+ e • (embed v-embed u))

@[simp] lemma interpolatePoints_zero (u v : Y) : interpolatePoints 0 u v = u := by simp[interpolatePoints]
@[simp] lemma interpolatePoints_one (u v : Y) : interpolatePoints 1 u v = v := by simp[interpolatePoints]
@[simp] lemma interpolatePoints_same (u : Y) (t : ℝ) : interpolatePoints t u u = u := by simp[interpolatePoints]

def interpolateTriple (z : (ℝ×Y)×Y) := interpolatePoints z.1.1 z.1.2 z.2
lemma mix_smoothAt (y : Y) (t : ℝ) : SmoothAt interpolateTriple ((t, y), y) := by
 have : Nonempty Y := ⟨y⟩
 show SmoothAt ((retract (X := Y)) ∘ fun z : (ℝ×Y)×Y => embed z.1.2 + z.1.1 • (embed z.2-embed z.1.2)) _
 refine SmoothAt.thenComp (by fun_prop) ?_
 simpa using SmoothAt.smooth_retract y

def interpolateMaps (f g : X → Y) (z : ℝ×X) := interpolatePoints z.1 (f z.2) (g z.2)

/-- Homotopy of nearby maps. In a neighborhood it even comes from a single smooth formula. -/
lemma compactOpenNhds_image {I : Set ℝ} {U : Set Y}
    (i : IsCompact I) (k : IsCompact K)
    (c : ContinuousOn f K) (o : IsOpen U) (d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ∀t∈I,∀x∈K,
        SmoothAt interpolateTriple ((t, f x), g x) ∧ interpolatePoints t (f x) (g x) ∈ U := by
 have r := (i.prod k).eventually_forall_of_prod_nhdsWithin (m := compactOpenNhds K f)
    (p := fun g z => SmoothAt interpolateTriple ((z.1, f z.2), g z.2) ∧ interpolatePoints z.1 (f z.2) (g z.2) ∈ U)
 refine (r ?_).mono fun g h t e x j => h (t, x) ⟨e, j⟩
 rintro ⟨t, x⟩ p
 rw[nhdsWithin_prod_eq]
 have T : Tendsto (fun z : (X → Y) × (ℝ×X) => ((z.2.1, f z.2.2), z.1 z.2.2))
    (compactOpenNhds K f ×ˢ 𝓝[I] t ×ˢ 𝓝[K] x) (𝓝 ((t, f x), f x)) :=
   ((tendsto_fst.comp tendsto_snd |>.mono_right nhdsWithin_le_nhds).prodMk_nhds
     ((c x p.2).tendsto.comp (tendsto_snd.comp tendsto_snd))).prodMk_nhds
      ((tendsto_evaluation k (c x p.2)).comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))
 exact T.eventually ((mix_smoothAt _ _).eventually.and
    ((mix_smoothAt _ _).continuousAt.eventually (o.eventually_mem (by rw[interpolateTriple, interpolatePoints_same]; exact d p.2))))

/-- The corresponding continuous homotopy statement. -/
lemma eventually_interpolateMaps {I : Set ℝ} {U : Set Y}
    (i : IsCompact I) (k : IsCompact K)
    (c : ContinuousOn f K) (o : IsOpen U) (d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ContinuousOn g K→
        ContinuousOn (interpolateMaps f g) (I ×ˢ K) ∧ MapsTo (interpolateMaps f g) (I ×ˢ K) U := by
 filter_upwards[compactOpenNhds_image i k c o d] with g a b
 refine ⟨?_, fun _ m => (a _ m.1 _ m.2).2⟩
 have h : ContinuousOn (fun z : ℝ×X => ((z.1, f z.2), g z.2)) (I ×ˢ K) := by
    fun_prop (disch := intro x p; exact p.2)
 exact fun x m =>
    ((a _ m.1 _ m.2).1.continuousAt.comp_continuousWithinAt (f := fun z : ℝ×X => ((z.1, f z.2), g z.2)) (h x m))

omit [TopologicalSpace X] [SmoothRetract X]
@[simp] lemma interpolateMaps_zero (g : X → Y) (x : X) : interpolateMaps f g (0, x) = f x := by simp[interpolateMaps]
@[simp] lemma interpolateMaps_one (g : X → Y) (x : X) : interpolateMaps f g (1, x) = g x := by simp[interpolateMaps]
lemma interpolateMaps_eq {g : X → Y} {x : X} (d : f x = g x) (t : ℝ) : interpolateMaps f g
    (t, x) = f x := by simp[interpolateMaps, d]

end DifferentialTopology

end

end

end OAI

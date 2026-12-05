module

public import OAI.DifferentialTopology.NormalProjections
public import OAI.DifferentialTopology.Orientations
public import OAI.DifferentialTopology.ThickeningOperations
public import OAI.DifferentialTopology.ContinuousExtensions

/-! Extending the framings at the ends of a handle. -/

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

variable {K L R : Set X}

omit [SmoothRetract Y] in
lemma HomotopicOn.disj
    (l : IsCompact L) (r : IsCompact R) (d : Disjoint L R)
    {f g : X → Y} {U : Set Y} (a : HomotopicOn f g L U) (b : HomotopicOn f g R U) :
    HomotopicOn f g (L ∪ R) U := by
 obtain ⟨_, w⟩ := a
 obtain ⟨_, v⟩ := b
 obtain ⟨t, c, A, B⟩ := glued (isClosed_Icc.prod l.isClosed) (isClosed_Icc.prod r.isClosed)
        w.continuousOn v.continuousOn (fun _ m => (Set.disjoint_left.1 d m.1.2 m.2.2).elim)
 refine ⟨t, by rw[Set.prod_union]; exact c, ?_,?_,?_, fun _ _ _ _ q => q.elim⟩
 · rintro x ⟨i, q|q⟩
   · rw[A ⟨i, q⟩]; exact w.mapsTo ⟨i, q⟩
   rw[B ⟨i, q⟩]; exact v.mapsTo ⟨i, q⟩
 · exact EqOn.union (fun _ m => (A ⟨zero_mem_timeInterval, m⟩).trans (w.initial m))
       (fun _ m => (B ⟨zero_mem_timeInterval, m⟩).trans (v.initial m))
 exact EqOn.union (fun _ m => (A ⟨one_mem_timeInterval, m⟩).trans (w.final m))
       (fun _ m => (B ⟨one_mem_timeInterval, m⟩).trans (v.final m))

variable {j h g : X×E → Y} {f : X → Y}

lemma thickeningAt_handle
    (k : IsCompact K) (a :∀ x ∈ K, ThickeningAt j f x)
    (l:IsCompact L)(p:∀x∈L, ThickeningAt h f x)
    {A:E→L[ℝ] E}(d:A.IsInvertible)
    (m : HomotopicOn (fun _ => A) (frameTransition h j) (L ∩ K) (isomorphismLocus E E)) :
    ∃ w, (∀ x ∈ K, ThickeningAt w f x) ∧
       (∀x∈L, w=ᶠ[𝓝 (x,0)] h)∧ HomotopicOn (fun _=>A) (frameTransition w j) K (isomorphismLocus E E):=by
 obtain ⟨r, u, v⟩ := HomotopicOn.extend k (l.inter k) (f := fun _ => A) continuousOn_const isomorphismLocus_open
       (fun _ _ => d) (fun _ _ => rfl) m
 obtain ⟨w, n, z, i⟩ := thickeningAt_extend k l a p u.swap.cont u.swap.maps (by rw[inter_comm]; exact v)
 exact ⟨w, n, z, u.trans i.forget⟩

variable {x y : X}
lemma homotopicOn_frameTransition
    (a:∀x∈L, ThickeningAt j f x)(p:∀x∈L, ThickeningAt h f x)
    (b:x∈L)
    (q : HomotopicOn (fun _ => x) id L L)
    {A:E→L[ℝ] E}(d:A.IsInvertible)
    (t : detSign (frameTransition h j x) = detSign A) :
    HomotopicOn (fun _ => A) (frameTransition h j) L (isomorphismLocus E E) :=
 (detSign_homotopicOn d ((p _ b).invert (a _ b)) t).trans
    (q.join (h := frameTransition h j) (fun _ m => ((p _ m).frameTransition_smoothAt (a _ m)).continuousAt.continuousWithinAt)
          (fun _ m => (p _ m).invert (a _ m)))

lemma extend_endpoint_frames (k : IsCompact K) (a :∀ x ∈ K, ThickeningAt j f x)
    (l : IsCompact L) (r : IsCompact R)
    (i:L⊆K)(s:R⊆K)(u:x∈L)(v:y∈R)(z:Disjoint L R)
    (p : HomotopicOn (fun _ => x) id L L) (m : HomotopicOn (fun _ => y) id R R)
    (c:∀x∈L, ThickeningAt h f x)(d:∀x∈R, ThickeningAt g f x)
    (e : detSign (frameTransition g j y) = detSign (frameTransition h j x)) :
    ∃ w, (∀ x ∈ K, ThickeningAt w f x) ∧
       (∀x∈L, w=ᶠ[𝓝 (x,0)] h)∧(∀x∈R, w=ᶠ[𝓝 (x,0)] g):=by
 obtain ⟨n, U, V⟩ := glue_germs (f := h) (g := g) (l.prod (isCompact_singleton (x := (0 : E))))
    (r.prod (isCompact_singleton (x := (0 : E))))
    (fun _ n => (Set.disjoint_left.1 z n.1.1 n.2.1).elim)
 have y1:=fun t (h:t∈L)=> U.filter_mono (nhds_le_nhdsSet (show (t,0)∈_ from ⟨h,rfl⟩))
 have y2 := fun t (h : t ∈ R) => V.filter_mono (nhds_le_nhdsSet (show (t, 0) ∈ _ from ⟨h, rfl⟩))
 have w:∀t∈L∪R, ThickeningAt n f t:=fun _ o=>o.elim (fun h=>(c _ h).congrNear (y1 _ h))
                   (fun h => (d _ h).congrNear (y2 _ h))
 have O := (c _ u).invert (a _ (i u))
 have Q := (homotopicOn_frameTransition (fun _ h => a _ (i h)) c u p O rfl).congrNear
        (fun _ _ => rfl) (g' := frameTransition n j) (fun _ h => frameTransition_congr_left (y1 _ h) _)
 have Z := (homotopicOn_frameTransition (fun _ h => a _ (s h)) d v m O e).congrNear
        (fun _ _ => rfl) (g' := frameTransition n j) (fun _ h => frameTransition_congr_left (y2 _ h) _)
 obtain ⟨tt, r1, r2, _⟩ := thickeningAt_handle k a (l.union r) w O
       ((HomotopicOn.disj l r z Q Z).weaken inter_subset_left Subset.rfl Subset.rfl)
 exact ⟨tt, r1,
    fun _ h => (r2 _ (Or.inl h)).trans (y1 _ h),
    fun _ h => (r2 _ (Or.inr h)).trans (y2 _ h)⟩

lemma extend_frames_of_orientationSign_eq (k : IsCompact K) (cK : IsPreconnected K)
    (a :∀ x ∈ K, ThickeningAt j f x)
    (l : IsCompact L) (r : IsCompact R)
    (i:L⊆K)(s:R⊆K)(u:x∈L)(v:y∈R)(z:Disjoint L R)
    (p : HomotopicOn (fun _ => x) id L L) (m : HomotopicOn (fun _ => y) id R R)
    (c:∀x∈L, ThickeningAt h f x)(d:∀x∈R, ThickeningAt g f x)
    (o : Orientation (X×E) (F×E)) (b : Orientation Y (F×E))
    (e : orientationSign o b g (y, 0) = orientationSign o b h (x, 0)) :
    ∃ w, (∀ x ∈ K, ThickeningAt w f x) ∧
       (∀x∈L, w=ᶠ[𝓝 (x,0)] h)∧(∀x∈R, w=ᶠ[𝓝 (x,0)] g):=by
 refine extend_endpoint_frames k a l r i s u v z p m c d ?_
 have H := orientationSign_constant_on o b (cK.prod (isPreconnected_singleton (x := (0 : E)))) (f := j)
      (by rintro ⟨_, _⟩ ⟨w, rfl⟩; exact (a _ w).localDiffeoAt)
      (show (y, 0) ∈ _ from ⟨s v, rfl⟩) (show (x, 0) ∈ _ from ⟨i u, rfl⟩)
 rw[orientationSign_frameTransition o b (d _ v) (a _ (s v)), orientationSign_frameTransition o b (c _ u) (a _ (i u)),
       H] at e
 exact mul_left_cancel e

lemma extend_frames_up_to_twist (k : IsCompact K) (a :∀ x ∈ K, ThickeningAt j f x)
    (l : IsCompact L) (r : IsCompact R)
    (i:L⊆K)(s:R⊆K)(u:x∈L)(v:y∈R)(z:Disjoint L R)
    (p : HomotopicOn (fun _ => x) id L L) (m : HomotopicOn (fun _ => y) id R R)
    (c:∀x∈L, ThickeningAt h f x)(d:∀x∈R, ThickeningAt g f x)
    {M:E→L[ℝ] E}(me:M.det<0):
    ∃N∈({1,M}:Set (E→L[ℝ] E)), ∃w,(∀x∈K,ThickeningAt w f x) ∧
       (∀x∈L, w=ᶠ[𝓝 (x,0)] h)∧(∀x∈R, w=ᶠ[𝓝 (x,0)] changeNormalFrame g (fun _=>N)):=by
 suffices e:∃N∈({1,M}:Set (E→L[ℝ] E)), N.IsInvertible ∧
     detSign (frameTransition g j y)*detSign N = detSign (frameTransition h j x) by
   obtain ⟨N, U, V, W⟩ := e
   refine ⟨N, U, extend_endpoint_frames k a l r i s u v z p m c
      (fun t h => (d t h).tilt (SmoothAt.const _ N) V) ?_⟩
   rw [←(d y v).frameTransition_comp (a y (s v)), (d y v).frameTransition_changeNormalFrame]
   exact (detSign_comp ((d _ v).invert (a _ (s v))) V).trans W

 have w := Int.units_eq_one_or ((detSign (frameTransition g j y))⁻¹*detSign (frameTransition h j x))
 rcases w with w|w
 · exact ⟨1,.inl rfl, iso_one _, (inv_mul_eq_iff_eq_mul.mp (w.trans (detSign_one E).symm)).symm⟩
 exact ⟨M,.inr rfl, iso_det.mpr me.ne,
     (inv_mul_eq_iff_eq_mul.mp (w.trans (detSign_minus me).symm)).symm⟩

end DifferentialTopology

end

end

end OAI

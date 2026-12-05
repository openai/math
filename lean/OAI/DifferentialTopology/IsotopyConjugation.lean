module

public import OAI.DifferentialTopology.IsotopyExtension
public import OAI.DifferentialTopology.IncreasingExtensions

/-! Conjugating isotopies by changes of smooth coordinates. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

lemma _root_.OAI.DifferentialTopology.mapsTo_of_eq_id_outside {X : Type} {f : X → X} {U : Set X}
    (a : Injective f) (h :∀ x ∉ U, f x = x) : MapsTo f U U :=
 fun _ m => by_contra fun v => v ((a (h _ v).symm) ▸ m)

lemma DiffeoOn.upper {f : X → Y} {U : Set X} (a : DiffeoOn f U) (o : IsOpen U) : IsOpen (f '' U) :=
 isOpen_iff_mem_nhds.2 <|by rintro _ ⟨x, m, rfl⟩; exact (a.localDiffeoAt _ m).image_mem_nhds (o.mem_nhds m)

lemma DiffeoOn.transfer {f : X → Y} {U : Set X}
    (a:DiffeoOn f U)(o:IsOpen U){e:X≃ₜX}(b:IsAmbientIsotopyEnd e U):
    ∃d:Y≃ₜY,IsAmbientIsotopyEnd d (f '' U) ∧ ∀x∈U,d (f x)=f (e x):=by
 obtain ⟨p, c, l, m, K, k, i, j⟩ := b
 let F (z : ℝ×X) := f (p z)
 have H (t : ℝ) : MapsTo (fun x => p (t, x)) K K := mapsTo_of_eq_id_outside (c.of_track t).bijective.1 (j t)
 have w (t : ℝ) : EmbeddingFamily F t K := ⟨
    ((c.of_track t).diffeoOn K).embeddingOn.join a.embeddingOn ((H t).mono_right i),
      fun x n => ((c.smoothAt _).thenComp (SmoothAt.snd _)).thenComp (a.smoothAt _ (i (H t n)))⟩
 let P := (f '' K)ᶜ
 have v (t : ℝ) : FixedGermCondition F t K P := by
    refine fixedGermCondition_open (fun x m => ((c.of_track t).localDiffeoAt _).same.trans (a.localDiffeoAt _ (i (H t m))).same) ?_
    exact fun _ _ => Filter.Eventually.of_forall fun z e => by
       have n : z.2 ∉ K := fun m => e (mem_image_of_mem f (H t m))
       simp[F, j _ z.2 n]
 have u (t : ℝ) : f '' U ∈ 𝓝ˢ ((fun x => F (t, x)) '' K) := (a.upper o).mem_nhdsSet.mpr
    (image_subset_iff.mpr fun _ z => mem_image_of_mem _ (i (H _ z)))
 obtain ⟨d, h, q, r⟩ := orbit_embeddingFamily_rel isPreconnected_univ (fun t _ => w t)
                       (fun t _ => v t) k (fun t _ => u t) (mem_univ 0) (mem_univ 1)
 refine ⟨_, h, fun x n =>?_⟩
 by_cases y : x ∈ K
 · simpa[F, l, m] using r.self_of_nhdsSet y
 have t : f x ∈ P := by rintro ⟨z, w, e⟩; exact y (a.injOn (i w) n e ▸ w)
 rw [←m, j _ _ y]; exact q t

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

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {p : ℝ × X → X} {U K : Set X}

structure SupportedIsotopy (p : ℝ × X → X) (K : Set X) : Prop where
 jointlySmooth : ∀ s ∈ timeInterval,∀ x, SmoothAt p (s, x)
 diffeo : ∀ s ∈ timeInterval, IsDiffeomorphism (fun x => p (s, x))
 initial : ∀ x, p (0, x) = x
 supported : ∀ s,∀ x, x ∉ K → p (s, x) = x

lemma SupportedIsotopy.maps (w : SupportedIsotopy p K) (s : ℝ) (y : s ∈ timeInterval) :
 MapsTo (fun x => p (s, x)) K K :=
    mapsTo_of_eq_id_outside (w.diffeo _ y).bijective.injective (w.supported _)

lemma SupportedIsotopy.ambientIsotopy
 (w : SupportedIsotopy p K) (o : IsOpen U) (k : IsCompact K) (i : K ⊆ U)
 {s : ℝ} (y : s ∈ timeInterval) :
 ∃ e : X ≃ₜ X, IsAmbientIsotopyEnd e U ∧ ∀x,e x=p (s,x) := by
 have d t (z : t ∈ timeInterval) : EmbeddingFamily p t K := ⟨((w.diffeo t z).diffeoOn _).embeddingOn, fun x _ => w.jointlySmooth t z x⟩
 have f t (z : t ∈ timeInterval) : FixedGermCondition p t K Kᶜ := by
   refine fixedGermCondition_open (fun x _ => ((w.diffeo t z).localDiffeoAt x).same) ?_

   exact fun _ _ => Eventually.of_forall fun u v =>
      let n : u.2 ∉ K := fun h => v (w.maps _ z h)
      (w.supported _ _ n).trans (w.supported _ _ n).symm
 obtain ⟨e, h, a, q⟩ := orbit_embeddingFamily_rel isPreconnected_Icc d f k
    (U := U) (fun t z => o.mem_nhdsSet.mpr (image_subset_iff.mpr ((w.maps t z).mono_right i))) zero_mem_timeInterval y
 refine ⟨e, h, fun x => ?_⟩
 by_cases m : x ∈ K
 · simpa only [comp_apply, w.initial] using q.self_of_nhdsSet m
 rw [w.supported _ _ m]; exact a m

lemma SupportedIsotopy.transfer
    {g : X → Y}
    (a : DiffeoOn g U)
    (o : IsOpen U) (k : IsCompact K) (i : K ⊆ U)
    (w : SupportedIsotopy p K) :
    ∃ u : ℝ × Y → Y,
      ContinuousOn u (timeInterval ×ˢ univ) ∧
      (∀ s∈timeInterval,∃ e : Y ≃ₜ Y, IsAmbientIsotopyEnd e (g '' U) ∧ ∀y,e y = u (s,y)) ∧
      (∀ s ∈ timeInterval,∀ x ∈ U, u (s, g x) = g (p (s, x))) ∧
      (∀ s ∈ timeInterval,∀ y, y ∉ g '' U → u (s, y) = y) := by
 classical
 have v (s : ℝ) :
   ∃ f : Y ≃ₜ Y,s∈timeInterval →
    IsAmbientIsotopyEnd f (g '' U) ∧ ∀ x ∈ U, f (g x) = g (p (s, x)) := by
   by_cases z : s ∈ timeInterval
   · obtain ⟨d, b, y⟩ := w.ambientIsotopy o k i z
     obtain ⟨l, j, t⟩ := a.transfer o b
     exact ⟨l, fun _ => ⟨j, fun _ h => (t _ h).trans (congr_arg _ (y _))⟩⟩
   exact ⟨.refl _, fun m => (z m).elim⟩
 choose f h using v
 let u (z : ℝ×Y) := f z.1 z.2
 have fixed (s : ℝ) (d : s ∈ timeInterval) {y : Y} (r : y ∉ g '' K) : u (s, y) = y := by

    by_cases z : y ∈ g '' U
    · obtain ⟨x, m, rfl⟩ := z
      exact ((h s d).2 x m).trans (congr_arg _ (w.supported _ _ fun t => r ⟨x, t, rfl⟩))
    exact (h s d).1.fixed_outside _ z
 refine ⟨u,?_, fun s d => ⟨_, (h s d).1, fun _ => rfl⟩, fun s d => (h s d).2,
      fun s d _ r => fixed s d fun v => r (image_mono i v)⟩
 rintro ⟨s, y⟩ ⟨d,-⟩
 by_cases z : y ∈ g '' K
 · obtain ⟨x, m, rfl⟩ := z
   obtain ⟨v, j⟩ := (a.localDiffeoAt _ (i m)).inverseGerms
   have e : ContinuousAt (fun z : ℝ×Y => g (p (z.1, v z.2))) (s, g x) :=
     (show ContinuousAt (fun z => g (p z)) ((fun z : ℝ × Y => (z.1, v z.2)) (s, g x))
       from by
         simp only [j.leftInverse_apply]
         exact (a.smoothAt _ (i (w.maps s d m))).continuousAt.comp (w.jointlySmooth s d x).continuousAt
       ).comp (f := fun z : ℝ×Y => (z.1, v z.2))
          (continuousAt_fst.prodMk (j.inverseSmoothAt.continuousAt.comp (f := Prod.snd) continuousAt_snd))

   refine e.continuousWithinAt.congr_of_eventuallyEq ?_
      (((h s d).2 _ (i m)).trans (by rw [j.leftInverse_apply]))
   have t : ∀ᶠ z in 𝓝 (g x), v z∈U := j.inverseSmoothAt.continuousAt.eventually (o.mem_nhds (by rw [j.leftInverse_apply];exact i m))
   filter_upwards [self_mem_nhdsWithin,
     continuousWithinAt_snd.eventually (show ∀ᶠ z in 𝓝 (s,g x).2, g (v z)=z ∧ v z∈U from j.rightInverseNear.and t)]
     with ⟨r, m⟩ e ⟨n, z⟩
   exact (congr_arg (fun y => f r y) n).symm.trans ((h r e.1).2 _ z)
 refine continuousWithinAt_snd.congr_of_eventuallyEq ?_ (fixed s d z)
 filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.eventually
    ((k.image_of_continuousOn (a.cont.mono i)).isClosed.isOpen_compl.eventually_mem z)] with _ h v
 exact fixed _ h.1 v

variable {A : Set ℝ} {W : Set X} {b : X → ℝ}

lemma IsAmbientIsotopyEnd.interpolate_diffeomorphisms {e : ℝ ≃ₜ ℝ} (m : IsAmbientIsotopyEnd e A)
    {t : ℝ} (d : t∈timeInterval) :
    IsDiffeomorphism (fun r => r+t*(e r-r)) := by
 have h (r) : IncreasingAt (fun z => z+t*(e z-z)) r := by
    have q := m.smoothAt r
    refine ⟨by fun_prop,?_⟩
    simp [differentialProc, tangentProjection_eq_id]
    have u := (m.increasingAt r).positiveDerivative
    rcases (show 0 ≤ t ∧ t ≤ 1 from d) with ⟨l, h⟩
    rcases eq_or_lt_of_le l with p|p
    · simp [←p]
    nlinarith
 refine ⟨fun r => (h r).localDiffeoAt, (IncreasingAt.increasing h).injective, fun r => ?_⟩

 let a := min r (e.symm r)
 let z := max r (e.symm r)
 have u := IncreasingAt.increasing m.increasingAt
 have l : e a ≤ r := (u.monotone (show a ≤ e.symm r from min_le_right ..)).trans_eq (e.apply_symm_apply _)
 have v : r ≤ e z := (e.apply_symm_apply r) ▸
      (u.monotone (show e.symm r ≤ z from le_max_right ..))
 exact intermediate_value_univ a z (continuous_iff_continuousAt.mpr fun _ => (h _).smoothAt.continuousAt)
    (show a+t*(e a-a) ≤ r ∧ r ≤ z+t*(e z-z) by
       have := (show 0 ≤ t ∧ t ≤ 1 from d)
       have := min_le_left r (e.symm r)
       have := le_max_left r (e.symm r)
       constructor <;> nlinarith)

lemma isDiffeomorphism_swap : IsDiffeomorphism (Prod.swap : X × Y → Y × X) :=
   ⟨fun z => InverseGerms.localDiffeoAt (g := Prod.swap) ⟨⟨by unfold Prod.swap; fun_prop,
      by unfold Prod.swap; fun_prop,.rfl⟩,.rfl⟩, (Homeomorph.prodComm _ _).bijective⟩

lemma exists_supported_vertical_isotopy
 {r t : ℝ} (o : IsOpen A) (c : IsPreconnected A)
 (v : r ∈ A) (w : t ∈ A) (y : SmoothCutoff b) (l : tsupport b ⊆ W) :
 ∃ (p : ℝ × (ℝ × X) → ℝ × X), ∃ K : Set (ℝ × X),
   IsCompact K ∧ K ⊆ A ×ˢ W ∧ SupportedIsotopy p K ∧
   (∀ s x, p (s, r, x) = (r+s*b x*(t-r), x)) ∧
   ∀ s z x, (p (s, z, x)).2 = x := by
 obtain ⟨e, m, u⟩ := isAmbientIsotopyEnd_point c (o.mem_nhdsSet.mpr Subset.rfl) v w
 obtain ⟨K, k, i, f⟩ := m.trim
 let p (a : ℝ × (ℝ × X)) := (a.2.1 + a.1 * b a.2.2 * (e a.2.1 - a.2.1), a.2.2)
 refine ⟨p, _, k.prod y.compactSupport, prod_mono i l,?_, fun _ _ => by simp [p, u], fun _ _ _ => rfl⟩

 have q := y.smoothAt
 have a := m.smoothAt
 refine ⟨by unfold p; fun_prop, fun s d => ?_, by simp [p],?_⟩
 · let h (z : X × ℝ) := z.2+s*b z.1*(e z.2-z.2)
   have n := IsDiffeomorphism.track (h := h) (fun x =>
      m.interpolate_diffeomorphisms (show s*b x ∈ timeInterval from by
        have v := y.values x
        exact ⟨mul_nonneg d.1 v.1, by nlinarith [d.1, d.2, v.1, v.2]⟩))
       (by unfold h; fun_prop)
   exact (isDiffeomorphism_swap.join n).join isDiffeomorphism_swap
 · rintro s ⟨z, x⟩ j
   by_cases h : x ∉ tsupport b
   · simp [p, (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds]
   push Not at h
   simp [p, f (x := z) (by exact fun r => j ⟨r, h⟩)]

end DifferentialTopology

end

end

end OAI

namespace Function.Injective

export OAI.DifferentialTopology (mapsTo_of_eq_id_outside)

end Function.Injective

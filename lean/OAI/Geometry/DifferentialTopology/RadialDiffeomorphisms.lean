import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.Geometry.DifferentialTopology.IsotopyByOrientation
import OAI.Topology.LocalProperties

/-!
Use polar coordinates to extend an increasing radial profile to a diffeomorphism. Linearity near
zero ensures smoothness at the center.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {f g : ℝ→ℝ} {x : ℝ}

lemma det_real (p : ℝ→L[ℝ]ℝ) : p.det = p 1 := by
 have : p 1 • (1 : ℝ→L[ℝ]ℝ) = p := ContinuousLinearMap.ext fun t => by
    change (p 1)*t = p t
    rw[mul_comm]
    exact (p.map_smul t 1).symm.trans (by simp)
 conv => lhs; rw [←this]
 simp [ContinuousLinearMap.det]

structure IncreasingAt (f : ℝ→ℝ) (x : ℝ) : Prop where
 smoothAt : SmoothAt f x
 ambientDeriv_pos : 0 < ambientDeriv f x 1

namespace IncreasingAt

lemma regularAt (a:IncreasingAt f x) : DifferentialTopology.RegularAt f x:= RegularAt.of_invertible a.smoothAt <| invertible_det.mpr (det_real (ambientDeriv f x) |>.trans_ne a.ambientDeriv_pos.ne')

lemma localSign (a : IncreasingAt f x) :
    DifferentialTopology.localSign (.std ℝ) (.std ℝ) f x = 1 := by
 rw[localSign_euclideanRetract a.regularAt]
 exact detSign_of_pos <| by rw [det_real];exact a.ambientDeriv_pos

lemma of_localSign (a : DifferentialTopology.RegularAt f x)
    (e : DifferentialTopology.localSign (.std ℝ) (.std ℝ) f x = 1) :
    IncreasingAt f x := by
 rw[localSign_euclideanRetract a] at e
 exact ⟨a.smoothAt, (det_real _).symm.trans_gt ((detSign_eq_one_iff a.invertible).mp e)⟩

lemma compWith (a : IncreasingAt f x) (b : IncreasingAt g (f x)) : IncreasingAt (g∘f) x :=
 of_localSign (a.regularAt.compWith b.regularAt)
   (by rw[localSign_compWith _ (.std ℝ) _ a.regularAt b.regularAt, a.localSign, b.localSign, one_mul])

lemma congr (a : IncreasingAt f x) (e : g =ᶠ[𝓝 x] f) : IncreasingAt g x :=
  ⟨a.smoothAt.congr e, by rw[ambientDeriv_congr e];exact a.ambientDeriv_pos⟩

lemma deriv_pos (a : IncreasingAt f x) : 0 < deriv f x := by
  rw[←fderiv_apply_one_eq_deriv];exact ambientDeriv_low f x ▸ a.ambientDeriv_pos

lemma scale {s : ℝ} (u : 0 < s) (x : ℝ) : IncreasingAt (fun y => s * y) x :=
  ⟨by fun_prop, by simp [ambientDerivProc, tangentProj_euclidean, u]⟩

lemma aff {s : ℝ} (u : 0 < s) (b x : ℝ) :
    IncreasingAt (fun y => b + s*y) x :=
      ⟨by fun_prop, by simp [ambientDerivProc, tangentProj_euclidean, u]⟩

lemma along {D : Set ℝ} (m : Convex ℝ D) (a : ∀x ∈ D, IncreasingAt f x) : StrictMonoOn f D :=
 strictMonoOn_of_deriv_pos m (fun _ n => (a _ n).smoothAt.cont.continuousWithinAt)
    (fun _ p => (a _ (interior_subset p)).deriv_pos)

lemma increasing (a : ∀x, IncreasingAt f x) : StrictMono f :=
 strictMono_of_deriv_pos fun x => (a x).deriv_pos

lemma injectiveRegularOn {D : Set ℝ} (m : Convex ℝ D) (a : ∀x ∈ D, IncreasingAt f x) :
    InjectiveRegularOn f D := ⟨fun _ d => (a _ d).regularAt, (along m a).injOn⟩

end IncreasingAt

variable {D U : Set ℝ}

/-- Extend to the line, supported in U. -/
lemma increasingAt_extend (k : IsCompact D) (c : Convex ℝ D) (o : IsOpen U) (u : Convex ℝ U)
    (d : D ⊆ U)
    (a : ∀x ∈ D, IncreasingAt f x) (v : MapsTo f D U) :
    ∃e : ℝ≃ₜℝ, AmbientIsotopic e U ∧ (⇑e) =ᶠ[𝓝ˢ D] f := by
 rcases D.eq_empty_or_nonempty with q | ⟨x,h⟩
 · exact ⟨.refl _, AmbientIsotopic.refl _, by simp [q, EventuallyEq]⟩
 have s := (a x h).regularAt
 obtain ⟨e, t, _, m⟩ :=
   isotopicOn_star_of_sign k (c.starConvex h) h (.id D) (IncreasingAt.injectiveRegularOn c a)
      u.isPreconnected (o.mem_nhdsSet.mpr (Subset.rfl)) d v (.std ℝ) (by
        rw [←localSign_read (.std ℝ) (DifferentialTopology.RegularAt.id x), ←localSign_read _ s,
            localSign_id, (a x h).localSign])
 exact ⟨_, t, m⟩

lemma AmbientIsotopic.increasingAt {e : ℝ≃ₜℝ} (m : AmbientIsotopic e U) (x : ℝ) :
    IncreasingAt e x :=
 IncreasingAt.of_localSign (m.isDiffeomorphism.regularAt _) (m.localSign_eq_one _ x)

lemma AmbientIsotopic.increasing {e : ℝ≃ₜℝ} (m : AmbientIsotopic e U) : StrictMono e :=
  IncreasingAt.increasing (m.increasingAt ·)

lemma increasingAt_point (o : IsOpen U) (u : Convex ℝ U) (a : IncreasingAt f x) (d : x ∈ U)
    (v : f x ∈ U) :
    ∃e : ℝ≃ₜℝ, AmbientIsotopic e U ∧ (⇑e) =ᶠ[𝓝 x] f := by
 simpa using increasingAt_extend (D := {x}) isCompact_singleton (convex_singleton x) o u
     (singleton_subset_iff.mpr d) (fun _ p => (mem_singleton_iff.mp p).symm ▸ a)
     (fun _ p => (mem_singleton_iff.mp p).symm ▸ v)

lemma increasingAt_pair {y : ℝ} (a : IncreasingAt f x) (b : IncreasingAt g y) (r : x < y)
    (p : f x < g y) :
    ∃e : ℝ≃ₜℝ, AmbientIsotopic e univ ∧ (⇑e)=ᶠ[𝓝 x]f ∧ (⇑e)=ᶠ[𝓝 y]g := by
 obtain ⟨e, s, v⟩ := increasingAt_point isOpen_univ convex_univ a (mem_univ _) (mem_univ _)
 have q := s.increasing r
 obtain ⟨h, t, w⟩ := increasingAt_point isOpen_Ioi (convex_Ioi (e x))
      ((s.symm.increasingAt (e y)).compWith (by simpa using b)) q (by rw [mem_Ioi, v.eq_of_nhds, comp_apply, e.symm_apply_apply];exact p)
 refine ⟨_, s.trans (t.weaken (subset_univ _)), ?_, ?_⟩
 · exact (((t.germ.filter_mono <| nhds_le_nhdsSet (show e x ∈ (Ioi (e x))ᶜ by simp)).comp_tendsto
      e.continuous.continuousAt.tendsto).trans v)
 · exact (w.comp_tendsto e.continuous.continuousAt.tendsto).trans (Eventually.of_forall <|
       by simp)

end

end OAI.Geometry.DifferentialTopology

/-! Conjugating local changes. -/

namespace OAI

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open OAI.Geometry.Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [Geometry.DifferentialTopology.SmoothRetract X] [TopologicalSpace Y]
   [Geometry.DifferentialTopology.SmoothRetract Y]

lemma Geometry.DifferentialTopology.InjectiveRegularOn.isOpen_image {f : X→Y} {U : Set X}
    (a : Geometry.DifferentialTopology.InjectiveRegularOn f U) (o : IsOpen U) :
    IsOpen (f '' U) :=
 isOpen_iff_mem_nhds.2 <|by rintro _ ⟨x,m,rfl⟩; exact (a.regularAt _ m).image_mem_nhds (o.mem_nhds m)

lemma Geometry.DifferentialTopology.InjectiveRegularOn.transfer {f : X→Y} {U : Set X}
    (a : Geometry.DifferentialTopology.InjectiveRegularOn f U)(o : IsOpen U){e : X≃ₜX}(b :
        Geometry.DifferentialTopology.AmbientIsotopic e U) :
    ∃d : Y≃ₜY, Geometry.DifferentialTopology.AmbientIsotopic d (f '' U) ∧ ∀x ∈ U, d (f x) =
      f (e x) := by
 obtain ⟨p, c, l, m, K, k, i, j⟩ := b
 let F(z : ℝ×X) := f (p z)
 have H(t : ℝ) : MapsTo (fun x => p (t, x)) K K :=
   (OAI.Topology.mapsTo_of_injective_eqOn_compl (c.ofTrack t).bij.1) (j t)
 have w(t : ℝ) : Geometry.DifferentialTopology.EmbeddingFamilyAt F t K := ⟨
    ((c.ofTrack t).injectiveRegularOn K).toInjectiveImmersionOn.compWith a.toInjectiveImmersionOn ((H t).mono_right i),
      fun x n => ((c.smoothAt _).compWith (Geometry.DifferentialTopology.SmoothAt.snd _)).compWith (a.smoothAt _ (i (H t n)))⟩
 let P := (f '' K)ᶜ
 have v(t : ℝ) : Geometry.DifferentialTopology.RelStationary F t K P := by
    refine Geometry.DifferentialTopology.relStationary_open
      (fun x m => ((c.ofTrack t).regularAt _).dim_eq.trans (a.regularAt _ (i (H t m))).dim_eq) ?_
    exact fun _ _ => Filter.Eventually.of_forall fun z e => by
       have n : z.2 ∉ K := fun m => e (mem_image_of_mem f (H t m))
       simp[F, j _ z.2 n]
 have u(t : ℝ) : f '' U∈𝓝ˢ ((fun x => F (t, x)) '' K) := (a.isOpen_image o).mem_nhdsSet.mpr
    (image_subset_iff.mpr fun _ z => mem_image_of_mem _ (i (H _ z)))
 obtain ⟨d, h, q, r⟩ :=
   Geometry.DifferentialTopology.isotopicOn_embeddingFamilyAt_rel isPreconnected_univ
     (fun t _ => w t)
                       (fun t _ => v t) k (fun t _ => u t) (mem_univ 0) (mem_univ 1)
 refine ⟨_, h, fun x n => ?_⟩
 by_cases y : x ∈ K
 · simpa[F, l, m] using r.self_of_nhdsSet y
 have t:f x∈P:=by rintro ⟨z,w,e⟩;exact y (a.inj (i w) n e ▸ w)
 rw [←m, j _ _ y];exact q t

end

end OAI

/-! Parameter interval version of smooth conjugation. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {p : ℝ × X → X} {U K : Set X}

structure IsotopyOn (p : ℝ × X → X) (K : Set X) : Prop where
 joint : ∀ s ∈ timeInterval, ∀x, SmoothAt p (s, x)
 isDiffeomorphism : ∀ s ∈ timeInterval, IsDiffeomorphism (fun x => p (s, x))
 eq_id_zero : ∀x, p (0, x) = x
 fixes : ∀s, ∀x, x ∉ K → p (s, x) = x

lemma IsotopyOn.maps (w : IsotopyOn p K) (s : ℝ) (y : s ∈ timeInterval) :
 MapsTo (fun x => p (s, x)) K K :=
    (OAI.Topology.mapsTo_of_injective_eqOn_compl (w.isDiffeomorphism _ y).bij.injective) (w.fixes _)

lemma IsotopyOn.ambientIsotopic
 (w : IsotopyOn p K) (o : IsOpen U) (k : IsCompact K) (i : K ⊆ U)
 {s : ℝ} (y : s ∈ timeInterval) :
 ∃ e : X ≃ₜ X, AmbientIsotopic e U ∧ ∀x, e x = p (s, x) := by
 have d t (z : t ∈ timeInterval) : EmbeddingFamilyAt p t K :=
   ⟨((w.isDiffeomorphism t z).injectiveRegularOn _).toInjectiveImmersionOn,
       fun x _ => w.joint t z x⟩
 have f t (z : t ∈ timeInterval) : RelStationary p t K Kᶜ := by
   refine relStationary_open (fun x _ => ((w.isDiffeomorphism t z).regularAt x).dim_eq) ?_

   exact fun _ _ => Eventually.of_forall fun u v =>
      let n : u.2 ∉ K := fun h => v (w.maps _ z h)
      (w.fixes _ _ n).trans (w.fixes _ _ n).symm
 obtain ⟨e, h, a, q⟩ := isotopicOn_embeddingFamilyAt_rel isPreconnected_Icc d f k
    (U := U) (fun t z => o.mem_nhdsSet.mpr (image_subset_iff.mpr ((w.maps t z).mono_right i))) zero_mem_timeInterval y
 refine ⟨e, h, fun x => ?_⟩
 by_cases m : x ∈ K
 · simpa only [comp_apply, w.eq_id_zero] using q.self_of_nhdsSet m
 rw [w.fixes _ _ m];exact a m

lemma IsotopyOn.transfer
    {g : X → Y}
    (a : InjectiveRegularOn g U)
    (o : IsOpen U) (k : IsCompact K) (i : K ⊆ U)
    (w : IsotopyOn p K) :
    ∃ u : ℝ × Y → Y,
      ContinuousOn u (timeInterval×ˢuniv) ∧
      (∀ s ∈ timeInterval, ∃ e : Y ≃ₜ Y, AmbientIsotopic e (g '' U) ∧ ∀y, e y = u (s, y)) ∧
      (∀ s ∈ timeInterval, ∀ x ∈ U, u (s, g x) = g (p (s, x))) ∧
      (∀ s ∈ timeInterval, ∀ y, y ∉ g '' U → u (s, y) = y) := by
 classical
 have v (s : ℝ) :
   ∃ f : Y ≃ₜ Y, s ∈ timeInterval →
    AmbientIsotopic f (g '' U) ∧ ∀ x ∈ U, f (g x) = g (p (s, x)) := by
   by_cases z : s ∈ timeInterval
   · obtain ⟨d, b, y⟩ := w.ambientIsotopic o k i z
     obtain ⟨l, j, t⟩ := a.transfer o b
     exact ⟨l, fun _ => ⟨j, fun _ h => (t _ h).trans (congr_arg _ (y _))⟩⟩
   exact ⟨.refl _, fun m => (z m).elim⟩
 choose f h using v
 let u (z : ℝ×Y) := f z.1 z.2
 have fixed (s : ℝ) (d : s ∈ timeInterval) {y : Y} (r : y ∉ g '' K) : u (s, y) = y := by

    by_cases z : y ∈ g '' U
    · obtain ⟨x, m, rfl⟩ := z
      exact ((h s d).2 x m).trans (congr_arg _ (w.fixes _ _ fun t => r ⟨x, t, rfl⟩))
    exact (h s d).1.fixed_off _ z
 refine ⟨u, ?_, fun s d => ⟨_, (h s d).1, fun _ => rfl⟩, fun s d => (h s d).2,
      fun s d _ r => fixed s d fun v => r (image_mono i v)⟩
 rintro ⟨s, y⟩ ⟨d, -⟩
 by_cases z : y ∈ g '' K
 · obtain ⟨x, m, rfl⟩ := z
   obtain ⟨v, j⟩ := (a.regularAt _ (i m)).smoothInverseAt
   have e : ContinuousAt (fun z : ℝ×Y => g (p (z.1, v z.2))) (s, g x) :=
     (show ContinuousAt (fun z => g (p z)) ((fun z : ℝ × Y => (z.1, v z.2)) (s, g x))
       from by
         simp only [j.left_apply]
         exact (a.smoothAt _ (i (w.maps s d m))).cont.comp (w.joint s d x).cont
       ).comp (f := fun z : ℝ×Y => (z.1, v z.2))
          (continuousAt_fst.prodMk (j.smooth_inverse.cont.comp (f := Prod.snd) continuousAt_snd))

   refine e.continuousWithinAt.congr_of_eventuallyEq ?_
      (((h s d).2 _ (i m)).trans (by rw [j.left_apply]))
   have t : ∀ᶠ z in 𝓝 (g x), v z ∈ U := j.smooth_inverse.cont.eventually (o.mem_nhds (by rw [j.left_apply];exact i m))
   filter_upwards [self_mem_nhdsWithin,
     continuousWithinAt_snd.eventually (show ∀ᶠ z in 𝓝 (s, g x).2, g (v z) = z ∧ v z ∈ U from j.right.and t)]
     with ⟨r, m⟩ e ⟨n, z⟩
   exact (congr_arg (fun y => f r y) n).symm.trans ((h r e.1).2 _ z)
 refine continuousWithinAt_snd.congr_of_eventuallyEq ?_ (fixed s d z)
 filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.eventually
    ((k.image_of_continuousOn (a.cont.mono i)).isClosed.isOpen_compl.eventually_mem z)] with _ h v
 exact fixed _ h.1 v

variable {A : Set ℝ} {W : Set X} {b : X → ℝ}

lemma AmbientIsotopic.interpolate_real {e : ℝ ≃ₜ ℝ} (m : AmbientIsotopic e A) {t : ℝ}
    (d : t ∈ timeInterval) :
    IsDiffeomorphism (fun r => r+t*(e r-r)) := by
 have h (r) : IncreasingAt (fun z => z+t*(e z-z)) r := by
    have q := m.smoothAt r
    refine ⟨by fun_prop, ?_⟩
    simp [ambientDerivProc, tangentProj_euclidean]
    have u := (m.increasingAt r).ambientDeriv_pos
    rcases (show 0 ≤ t ∧ t ≤ 1 from d) with ⟨l, h⟩
    rcases eq_or_lt_of_le l with p|p
    · simp [←p]
    nlinarith
 refine ⟨fun r => (h r).regularAt, (IncreasingAt.increasing h).injective, fun r => ?_⟩

 let a := min r (e.symm r)
 let z := max r (e.symm r)
 have u := IncreasingAt.increasing m.increasingAt
 have l : e a ≤ r :=
   (u.monotone (show a ≤ e.symm r from min_le_right ..)).trans_eq (e.apply_symm_apply _)
 have v : r ≤ e z := (e.apply_symm_apply r) ▸
      (u.monotone (show e.symm r ≤ z from le_max_right ..))
 exact intermediate_value_univ a z (continuous_iff_continuousAt.mpr fun _ => (h _).smoothAt.cont)
    (show a+t*(e a-a) ≤ r ∧ r ≤ z+t*(e z-z) by
       have := (show 0 ≤ t ∧ t ≤ 1 from d)
       have := min_le_left r (e.symm r)
       have := le_max_left r (e.symm r)
       constructor <;> nlinarith)

lemma isDiffeomorphism_swap : IsDiffeomorphism (Prod.swap : X × Y → Y × X) :=
   ⟨fun z => SmoothInverseAt.regularAt (g:=Prod.swap) ⟨⟨by unfold Prod.swap;fun_prop,
      by unfold Prod.swap;fun_prop,.rfl⟩,.rfl⟩,(Homeomorph.prodComm _ _).bijective⟩

lemma lift_isotopy_prod
 {r t : ℝ} (o : IsOpen A) (c : IsPreconnected A)
 (v : r ∈ A) (w : t ∈ A) (y : SmoothCutoff b) (l : tsupport b ⊆ W) :
 ∃ (p : ℝ × (ℝ × X) → ℝ × X), ∃ K : Set (ℝ × X),
   IsCompact K ∧ K ⊆ A×ˢW ∧ IsotopyOn p K ∧
   (∀ s x, p (s, r, x) = (r+s*b x*(t-r), x)) ∧
   ∀ s z x, (p (s, z, x)).2 = x := by
 obtain ⟨e, m, u⟩ := ambientIsotopic_point c (o.mem_nhdsSet.mpr Subset.rfl) v w
 obtain ⟨K, k, i, f⟩ := m.exists_compact_support
 let p (a : ℝ × (ℝ × X)) := (a.2.1 + a.1 * b a.2.2 * (e a.2.1 - a.2.1), a.2.2)
 refine ⟨p, _, k.prod y.compactSupport, prod_mono i l, ?_,
     fun _ _ => by simp [p, u], fun _ _ _ => rfl⟩

 have q := y.smoothAt
 have a := m.smoothAt
 refine ⟨by unfold p; fun_prop, fun s d => ?_, by simp [p], ?_⟩
 · let h (z : X × ℝ) := z.2+s*b z.1*(e z.2-z.2)
   have n := IsDiffeomorphism.track (h := h) (fun x =>
      m.interpolate_real (show s*b x ∈ timeInterval from by
        have v := y.range_subset x
        exact ⟨mul_nonneg d.1 v.1,by nlinarith [d.1,d.2,v.1,v.2]⟩))
       (by unfold h;fun_prop)
   exact (isDiffeomorphism_swap.compWith n).compWith isDiffeomorphism_swap
 · rintro s ⟨z, x⟩ j
   by_cases h : x ∉ tsupport b
   · simp [p, (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds]
   push Not at h
   simp [p, f (x := z) (by exact fun r => j ⟨r, h⟩)]

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E]

/-- Unit sphere. -/
abbrev UnitSphere (E : Type) [NormedAddCommGroup E] : Type := sphere (0 : E) 1

lemma UnitSphere.unit (x : UnitSphere E) : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

lemma UnitSphere.coe_ne_zero (x : UnitSphere E) : x.1 ≠ 0 := by
 intro e; have h := x.unit; simp [e] at h

variable [InnerProductSpace ℝ E] {z : E}

def unitDir (p:z≠0) : UnitSphere E := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr <| by
 simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), p]⟩

instance (priority := low) [Nontrivial E] : Nonempty (UnitSphere E) := by
 obtain ⟨z, a⟩ := exists_ne (0 : E)
 exact ⟨unitDir a⟩

open Classical in
/-- Radial projection to the unit sphere with an arbitrary value at the origin. -/
def direction [h : Nonempty (UnitSphere E)] (z : E) : UnitSphere E :=
 if p : z ≠ 0 then unitDir p else h.some

lemma direction_val [Nonempty (UnitSphere E)] (p : z ≠ 0) :
    (direction z).val=‖z‖⁻¹ • z := by rw [direction,dite_eq_left p];rfl

@[simp] lemma direction_at [Nonempty (UnitSphere E)] (x : UnitSphere E) : direction x.val = x := by
 exact Subtype.ext ((direction_val x.coe_ne_zero).trans (by simp [x.unit]))

variable [FiniteDimensional ℝ E]

private lemma direction_val_smoothAt [Nonempty (UnitSphere E)] (p : z ≠ 0) :
    SmoothAt (fun t : E => (direction t).val) z := by
 apply (show SmoothAt (fun t : E => ‖t‖⁻¹ • t) z from by fun_prop (disch := positivity)).congr
 filter_upwards [eventually_ne_nhds p] with t q
 exact direction_val q

@[reducible] instance sphereRetract : SmoothRetract (UnitSphere E) where
 Ambient := E
 embed := Subtype.val
 retract := direction
 retract_embed x:=by have : Nonempty (UnitSphere E):=⟨x⟩; exact direction_at x
 isEmbedding := IsEmbedding.subtypeVal
 smooth_retraction x:=by have : Nonempty (UnitSphere E):=⟨x⟩; exact smoothAt_euclidean_iff.mp (direction_val_smoothAt x.coe_ne_zero)

@[fun_prop] lemma SmoothAt.sphere_val (x : UnitSphere E) : SmoothAt Subtype.val x := .embed x

lemma SmoothAt.sphere_val.ambientDerivRule (x : UnitSphere E) (w : E) :
    DifferentialTopology.ambientDeriv Subtype.val x w = tangentProj x w := d_embed x w

@[fun_prop] lemma SmoothAt.direction_smoothAt [Nonempty (UnitSphere E)] (p : z ≠ 0) :
    SmoothAt direction z := SmoothAt.of_embed_comp (direction_val_smoothAt p)

/-- Radial coordinates with radius at right. -/
def ofPolar (q : UnitSphere E × ℝ) := q.2 • q.1.val

def polarCoords [Nonempty (UnitSphere E)] (x : E) := (direction x, ‖x‖)

variable {q : UnitSphere E × ℝ}

section Rad
omit [FiniteDimensional ℝ E]

lemma norm_ofPolar (p : 0 ≤ q.2) : ‖ofPolar q‖ = q.2 := by
 rw [ofPolar, norm_smul, q.1.unit, Real.norm_of_nonneg p, mul_one]

lemma ofPolar_ne (p : 0 < q.2) : ofPolar q ≠ 0 := by rw [←norm_pos_iff, norm_ofPolar p.le]; exact p

lemma direction_ofPolar [Nonempty (UnitSphere E)] (p : 0 < q.2) : direction (ofPolar q) = q.1 := by
 apply Subtype.ext
 rw [direction_val (ofPolar_ne p), norm_ofPolar p.le, ofPolar, inv_smul_smul₀ p.ne']

lemma lift_ofPolar [Nonempty (UnitSphere E)] (p : 0 < q.2) : polarCoords (ofPolar q) = q :=
 Prod.ext (direction_ofPolar p) (norm_ofPolar p.le)

@[simp] lemma scale_direction [Nonempty (UnitSphere E)] (u : E) : ‖u‖ • (direction u).val = u := by
 by_cases p : u = 0
 · simp [p]
 · rw [direction_val p, smul_inv_smul₀ (by positivity)]

@[simp] lemma ofPolar_lift [Nonempty (UnitSphere E)] (x : E) : ofPolar (polarCoords x) = x :=
  scale_direction x

lemma direction_smul [Nonempty (UnitSphere E)] {t : ℝ} (h : 0 < t) (x : E) :
    direction (t • x) = direction x := by
 by_cases p : x = 0
 · simp[p]
 · apply Subtype.ext
   rw [direction_val (show t•x ≠ 0 by simp [p, h.ne']), direction_val p, norm_smul,
       Real.norm_of_nonneg h.le, mul_inv_rev,
     mul_smul, inv_smul_smul₀ h.ne']

end Rad

@[fun_prop] lemma SmoothAt.ofPolar_smoothAt (q : UnitSphere E×ℝ) : SmoothAt ofPolar q := by
  unfold ofPolar;fun_prop

lemma SmoothAt.ofPolar_smoothAt.ambientDerivRule (q : UnitSphere E×ℝ) (v : E×ℝ) :
    DifferentialTopology.ambientDeriv ofPolar q v = q.2 • tangentProj q.1 v.1 + v.2 • q.1.val := by
 unfold ofPolar; simp [ambientDerivProc, tangentProj_euclidean]; rw [tangentProj_tangentProj]

@[fun_prop] lemma SmoothAt.polarCoords_smoothAt [Nonempty (UnitSphere E)] (p : z ≠ 0) :
    SmoothAt polarCoords z := .mk (.direction_smoothAt p) (.norm' p)

lemma smoothInverseAt_ofPolar [Nonempty (UnitSphere E)] (p : 0 < q.2) :
    SmoothInverseAt ofPolar polarCoords q := ⟨⟨.ofPolar_smoothAt q, .polarCoords_smoothAt
          (ofPolar_ne p),
     (((continuous_snd.continuousAt.eventually (lt_mem_nhds p))).mono fun _ h => lift_ofPolar h)⟩,
     Eventually.of_forall (ofPolar_lift ·)⟩

lemma regularAt_ofPolar (p : 0 < q.2) :
    DifferentialTopology.RegularAt ofPolar q := by
 have : Nonempty (UnitSphere E) := ⟨q.1⟩
 exact (smoothInverseAt_ofPolar p).regularAt

omit [FiniteDimensional ℝ E] in
lemma ofPolar_inj {c : UnitSphere E × ℝ} (p : 0 < q.2) (t : 0 < c.2) (e : ofPolar q = ofPolar c) :
    q = c := by
 have : Nonempty (UnitSphere E) := ⟨q.1⟩
 rw [←lift_ofPolar p, e, lift_ofPolar t]

lemma injectiveRegularOn_ofPolar (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    InjectiveRegularOn ofPolar {x:UnitSphere E × ℝ|0<x.2}:= ⟨fun _ h=>regularAt_ofPolar h, fun _ a _ b=>ofPolar_inj a b⟩

lemma localDim_unitSphere (x : UnitSphere E) : localDim x + 1 = finrank ℝ E := by
 have h := (regularAt_ofPolar (q := (x, 1)) zero_lt_one).dim_eq
 simpa [localDim_split, localDim_low] using h

lemma hasDimension_unitSphere (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    HasDimension (UnitSphere E) (finrank ℝ E-1):= fun x=>by rw [←localDim_unitSphere x, Nat.add_sub_cancel]

lemma regularAt_polarCoords [Nonempty (UnitSphere E)] (p : z ≠ 0) :
    DifferentialTopology.RegularAt polarCoords z :=
 let h := (smoothInverseAt_ofPolar (q := polarCoords z) (norm_pos_iff.mpr p)).flip
 ofPolar_lift z ▸ h.regularAt

lemma smoothLeftInverseAt_sphere [Nonempty (UnitSphere E)] (x : UnitSphere E) :
    SmoothLeftInverseAt Subtype.val direction x :=
 ⟨.sphere_val x, .direction_smoothAt x.coe_ne_zero, Eventually.of_forall direction_at⟩

end

end OAI.Geometry.DifferentialTopology

/-! Radial diffeomorphisms that are linear near zero. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Blow
omit [FiniteDimensional ℝ E]

/-- Extend the radial profile to a map fixing the origin. -/
def radialExtension (f : ℝ→ℝ) (x : E) := (f ‖x‖/‖x‖) • x

variable {f : ℝ→ℝ} {x : E}

lemma radialExtension_eq_smul {s : ℝ}
    (e : f ‖x‖ = s*‖x‖) : radialExtension f x = s • x := by
 by_cases h : x = 0
 · simp[h, radialExtension]
 rw [radialExtension, e]; field_simp

lemma norm_radialExtension (e : f 0 = 0)
    (u : 0 ≤ f ‖x‖) : ‖radialExtension f x‖ = f ‖x‖ := by
 by_cases n : x = 0
 · simp [n, radialExtension, e]
 rw [radialExtension, norm_smul, Real.norm_of_nonneg (by positivity)]
 field_simp

lemma radialExtension_ofPolar {x : UnitSphere E} {t : ℝ} (e : f 0 = 0) (p : 0 ≤ t) :
    radialExtension f (ofPolar (x, t)) = ofPolar (x, f t) := by
 rw [radialExtension, norm_ofPolar p]
 change (f t/t) • (t • x.val) = f t • x.val
 rw[smul_smul]
 rcases p.eq_or_lt with r|r
 · simp [←r, e]
 rw[div_mul_cancel₀ _ r.ne']

@[simp] lemma radialExtension_zero (f : ℝ→ℝ) : radialExtension f (0 : E) = 0 := by
  simp[radialExtension]

lemma radialExtension_inj (a : StrictMonoOn f (Ici 0)) (e : f 0 = 0) :
    Injective (radialExtension f : E→E) := by
 intro x y s
 have m(v : E) : 0 ≤ f ‖v‖ :=
   e.ge.trans (a.monotoneOn ((mem_Ici.mpr le_rfl)) (norm_nonneg v) (norm_nonneg v))
 have h : ‖x‖ = ‖y‖ := a.injOn (norm_nonneg x) (norm_nonneg y)
   (by rw [←norm_radialExtension e (m x), s, norm_radialExtension e (m y)])
 by_cases n : y = 0
 · simpa [n] using h
 have p := norm_pos_iff.mpr n
 have : 0 < f ‖y‖ := by
    rw [←e]
    exact a (mem_Ici.mpr le_rfl) p.le p
 rw [radialExtension, h, radialExtension] at s
 exact smul_right_injective _ (by positivity) s

end Blow

structure RadialProfile (f : ℝ→ℝ) (s : ℝ) : Prop where
 pos : 0 < s
 linear_near_zero : f=ᶠ[𝓝 0](fun t => s*t)
 increasingAt : ∀r ≥ 0, IncreasingAt f r

namespace RadialProfile
variable {f : ℝ→ℝ} {s : ℝ} (a : RadialProfile f s)

include a
lemma zero : f 0 = 0 := by rw[a.linear_near_zero.eq_of_nhds, mul_zero]

lemma mono : StrictMonoOn f (Ici 0) := IncreasingAt.along (convex_Ici _) a.increasingAt

lemma regularAt (x : E) :
    DifferentialTopology.RegularAt (radialExtension f) x := by
 by_cases n : x = 0
 · have i := invertible_smul (invertible_one E) a.pos.ne'
   apply (RegularAt.of_invertible (SmoothAt.lin (s • (1 : E→L[ℝ] E)) x) (by rw[ambientDeriv_lin];exact i)).congr
   rw[n]; have q:Tendsto (norm:E→ℝ) (𝓝 (0:E)) (𝓝 0):=by simpa [ContinuousAt] using continuous_norm.continuousAt (x:= (0:E))
   filter_upwards [q.eventually a.linear_near_zero] with v p
   exact radialExtension_eq_smul p
 have : Nonempty (UnitSphere E) := ⟨unitDir n⟩
 have w: 0<‖x‖:= by positivity
 have r : 0 < f ‖x‖ := a.zero.ge.trans_lt (a.mono (mem_Ici.mpr le_rfl) w.le w)
 have c :=
   (((regularAt_polarCoords n).compWith ((DifferentialTopology.RegularAt.id (direction x)).prodMap
           (a.increasingAt _ w.le).regularAt)).compWith
    (regularAt_ofPolar (q := (direction x, f ‖x‖)) r))
 apply c.congr
 filter_upwards with u
 exact ((congrArg (radialExtension f) (ofPolar_lift u).symm).trans (radialExtension_ofPolar a.zero
       (norm_nonneg _)))

lemma isDiffeomorphism (h : ∀r ≥ 0, ∃t ≥ 0, f t ≥ r) :
    IsDiffeomorphism (radialExtension f : E→E) := by
 refine ⟨a.regularAt, radialExtension_inj a.mono a.zero, ?_⟩
 intro x
 by_cases n : x = 0
 · exact ⟨0, (radialExtension_zero _).trans n.symm⟩
 obtain ⟨t, w, e⟩ := h ‖x‖ (norm_nonneg x)
 obtain ⟨r, l, m⟩ := intermediate_value_Icc w (f := f)
      (fun _ j => (a.increasingAt _ j.1).smoothAt.cont.continuousWithinAt)
      ⟨by rw [a.zero];exact norm_nonneg _, e⟩
 have : Nonempty (UnitSphere E) := ⟨unitDir n⟩
 exact ⟨ofPolar (direction x, r), (radialExtension_ofPolar a.zero l.1).trans (by rw[m];exact scale_direction x)⟩

end RadialProfile

end

end OAI.Geometry.DifferentialTopology

module

public import OAI.DifferentialTopology.Handles.QuadraticForm
public import OAI.DifferentialTopology.MatchGerms

/-! A Morse presentation records local quadratic charts at critical points and separates their critical values. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Morse at a point. -/
def HasMorseChart (f : X → ℝ) (x : X) : Prop :=
    ∃ (p q : ℕ) (g : euclidean p × euclidean q → X), LocalDiffeoAt g 0 ∧ g 0 = x ∧
      f ∘ g =ᶠ[𝓝 0] fun z => f x + (‖z.2‖^2 - ‖z.1‖^2)

variable {x : X} {f h : X → ℝ}

lemma HasMorseChart.of_localDiffeoAt (k : HasMorseChart f x) {u : X → Y} (i : LocalDiffeoAt u x)
    {g : Y → ℝ}
   (w : g ∘ u =ᶠ[𝓝 x] f) : HasMorseChart g (u x) := by
 obtain ⟨p, q, v, a, e, t⟩ := k
 subst x
 refine ⟨p, q, u ∘ v, a.join i, rfl,?_⟩
 exact ((w.comp_tendsto a.smoothAt.continuousAt).trans t).trans
    (EventuallyEq.of_eq (by simp [← show g (u (v 0)) = f (v 0) from w.eq_of_nhds]))

lemma HasMorseChart.congrNear (k : HasMorseChart f x) (w : f =ᶠ[𝓝 x] h) : HasMorseChart h x :=
 k.of_localDiffeoAt (InverseGerms.identity x).localDiffeoAt w.symm

lemma HasMorseChart.of_nondegenerate_at_zero {r : E → ℝ} (s : SmoothAt r 0)
    (c : differential r 0 = 0) (a : LocalDiffeoAt (differential r) 0) :
    HasMorseChart r 0 := by
 obtain ⟨H, u, i, d, m, j, k⟩ := s.morse_lemma c a
 obtain ⟨p, q, w, b⟩ := normalize_quadratic_form i d
 obtain ⟨v, h⟩ := (m.join (LocalDiffeoAt.lin w _)).inverseGerms
 have e : (w ∘ u) 0 = 0 := by simp [j]
 refine ⟨_, _, v, e ▸ h.flip.localDiffeoAt, (congrArg v e.symm).trans h.leftInverse_apply,?_⟩
 rw [←e]
 filter_upwards [h.rightInverseNear, (k.comp_tendsto (by have t := h.inverseSmoothAt.continuousAt.tendsto; rw [h.leftInverse_apply] at t; exact t : Tendsto v _ _))] with y t n
 simpa [b, show w (u (v y)) = y from t] using n

lemma HasMorseChart.in_chart {u : E → X} {z : E} (b : LocalDiffeoAt u z) (a : SmoothAt f (u z))
    (d : differential (f ∘ u) z = 0) (r : LocalDiffeoAt (differential (f ∘ u)) z) : HasMorseChart f (u z) := by
 let v : E → E := fun x => x + z
 have i : v 0 = z := zero_add _
 have h : LocalDiffeoAt v 0 := (InverseGerms.translate _ _).localDiffeoAt
 have s : SmoothAt (f ∘ u) (v 0) := i.symm ▸ b.smoothAt.thenComp a

 have m : differential (f ∘ u ∘ v) =ᶠ[𝓝 0] differential (f ∘ u) ∘ v := by
    filter_upwards [h.smoothAt.continuousAt.eventually s.eventually] with x y
    ext w
    exact (differential_apply_comp (f := v) (.add (.id _) (.const ..)) y _).trans (by simp [v, differentialProc, tangentProjection_eq_id])
 have q : HasMorseChart ((f ∘ u) ∘ v) 0 := HasMorseChart.of_nondegenerate_at_zero (h.smoothAt.thenComp s)
    (m.eq_of_nhds.trans ((congrArg _ i).trans d))
    ((h.join (by rw [i]; exact r)).congrNear m)
 simpa [i] using q.of_localDiffeoAt (h.join (by rw [i]; exact b)) (g := f) .rfl

def CriticalPoint (f : X → ℝ) (x : X) : Prop := differential f x = 0

lemma regular (n : ¬CriticalPoint f x) : SurjectiveDifferential f x := by
 have e : ∃ v, differential f x v ≠ 0 := by
   by_contra! e
   exact n (ContinuousLinearMap.ext e)
 obtain ⟨v, d⟩ := e
 exact fun w _ => ⟨(w / differential f x v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ d]⟩

lemma _root_.OAI.DifferentialTopology.SurjectiveDifferential.not_critical_of_submersion
    {f : X → ℝ} (a : SurjectiveDifferential f x) : ¬CriticalPoint f x := by
 obtain ⟨v, h⟩ := SurjectiveDifferential.iff_surjective_of_vectorTarget.mp a 1
 intro t
 simp [show differential f x = 0 from t] at h

lemma CriticalPoint.precompose {u : Y → X} {y} (m : SmoothAt u y) (a : SmoothAt f (u y))
    (c : CriticalPoint f (u y)) :
   CriticalPoint (f ∘ u) y := by
 unfold CriticalPoint at *
 simp only [differential_comp m a, c]
 exact ContinuousLinearMap.ext fun _ => rfl

lemma HasMorseChart.isolated_critical_point (k : HasMorseChart f x) (s : ∀ y, SmoothAt f y) :
    ∀ᶠ y in 𝓝 x, CriticalPoint f y → y = x := by
 obtain ⟨p, q, g, a, r, t⟩ := k
 subst x
 let A := {z | LocalDiffeoAt g z ∧
    f ∘ g =ᶠ[𝓝 z] (fun u : euclidean p × euclidean q => f (g 0) + (‖u.2‖^2 - ‖u.1‖^2))}
 have e : A ∈ 𝓝 0 := a.near.and (eventually_eventuallyEq_nhds.mpr t)
 filter_upwards [a.image_mem_nhds e]
 rintro _ ⟨z, ⟨b, w⟩, rfl⟩ l
 have o : differential _ z = 0 := l.precompose b.smoothAt (s _)
 rw [differential_congrNear w] at o
 have n := DFunLike.congr_fun o (-z.1, z.2)
 simp [differentialProc, tangentProjection_eq_id] at n
 have u : z = 0 := Prod.ext
    (norm_eq_zero.mp (by nlinarith : ‖z.1‖ = 0)) (norm_eq_zero.mp (by nlinarith : ‖z.2‖ = 0))
 rw [u]

lemma HasMorseChart.finite (s : ∀ y, SmoothAt f y) (k : ∀ y, CriticalPoint f y → HasMorseChart f y)
    {C : Set X} (c : IsCompact C) : {x | x ∈ C ∧ CriticalPoint f x}.Finite := by
 apply c.finite_of_locally_unique
 intro x _
 apply Eventually.filter_mono nhdsWithin_le_nhds
 by_cases d : CriticalPoint f x
 · exact (k x d).isolated_critical_point s
 · exact ((regular d).near (s x)).mono fun y b n => (b.not_critical_of_submersion n).elim

structure MorsePresentation (f : X → ℝ) : Prop where
 smoothAt (x : X) : SmoothAt f x
 hasMorseChart ⦃x : X⦄ : CriticalPoint f x → HasMorseChart f x
 distinctCriticalValues : InjOn f {x | CriticalPoint f x}
 finiteCriticalSet : {x | CriticalPoint f x}.Finite

lemma MorsePresentation.cont (a : MorsePresentation f) : Continuous f :=
 continuous_iff_continuousAt.mpr fun x => (a.smoothAt x).continuousAt

end DifferentialTopology.Handles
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
namespace DifferentialTopology.Handles

variable {X E F : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma finrank_dual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
  ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm).trans
    (by simp)

abbrev ambientCovectors (X : Type) [TopologicalSpace X] [SmoothRetract X] := Ambient X →L[ℝ] ℝ

def heightFunction (s : ambientCovectors X) (x : X) := s (embed x)
lemma heightFunction_smoothAt (s : ambientCovectors X) (x : X) : SmoothAt
    (heightFunction s) x := by unfold heightFunction; fun_prop

def heightDifferential (u : E → X) (t : ambientCovectors X × E) :=
    differential (heightFunction t.1 ∘ u) t.2

lemma heightDifferential_smoothAt {u : E → X} {x} (a : SmoothAt u x) (s : ambientCovectors X) :
    SmoothAt (heightDifferential u) (s, x) :=
    (show SmoothAt (fun v : ambientCovectors X × E => v.1 (embed (u v.2))) (s, x) by fun_prop).d_right_smoothAt

lemma heightDifferential_surjectiveDifferential {u : E → X} {x} (a : LocalDiffeoAt u x)
    (s : ambientCovectors X) :
    SurjectiveDifferential (heightDifferential u) (s, x) := by
 obtain ⟨m,k⟩ := split_left ((differential u x).toLinearMap : E →ₗ[ℝ] Ambient X) (InjectiveDifferential.iff_injective_of_vectorSource.mp a.injectiveDifferential)
 intro w _
 let p := w ∘L m
 refine ⟨(p, 0),?_⟩
 rw [← differential_apply_left (heightDifferential_smoothAt a.smoothAt s)]
 have h (l : ambientCovectors X) : heightDifferential u (l,x) = l ∘L differential u x := by
   ext v
   have := a.smoothAt
   unfold heightDifferential heightFunction; simp [comp_def, differentialProc, a.smoothAt.project_differential]
 change differential (fun j => heightDifferential u (j, x)) s p = w
 simp_rw [h]
 simp [differentialProc, tangentProjection_eq_id]
 exact DFunLike.ext _ _ (fun v => congrArg w (k v))

lemma localDiffeoAt_gradient (u : E → X) :
    ∀ᶠ s : ambientCovectors X in genericParameters _, ∀ x, LocalDiffeoAt u x →
       CriticalPoint (heightFunction s) (u x) → LocalDiffeoAt (differential (heightFunction s ∘ u)) x := by
 filter_upwards [generic_regular_slices (heightDifferential u)] with s k x h d
 have a := (heightDifferential_smoothAt h.smoothAt s).right
 have n : finrank ℝ (Ambient E →L[ℝ] Ambient ℝ) = finrank ℝ E := finrank_dual E
 have b := k x (by simp only [n, localDim_eq_finrank]; exact le_rfl)
    (show heightDifferential u (s, x) = 0 from d.precompose h.smoothAt (heightFunction_smoothAt ..))
    (heightDifferential_smoothAt h.smoothAt s) (heightDifferential_surjectiveDifferential h s)
 exact ⟨⟨a, (injective_iff_surjective_of_dim_eq a (by rw [localDim_eq_finrank, localDim_eq_finrank, n])).mpr b⟩, b⟩

variable (u : E → X) (v : F → X)

def pairedDifferentials : ambientCovectors X × (E × F) → (E →L[ℝ] ℝ) × (F →L[ℝ] ℝ) × ℝ :=
 fun t => (heightDifferential u (t.1, t.2.1), heightDifferential v (t.1, t.2.2), t.1 (embed (u t.2.1) - embed (v t.2.2)))

lemma smooth_pairedDifferentials {x y} (a : LocalDiffeoAt u x) (b : LocalDiffeoAt v y)
    (s : ambientCovectors X) :
    SmoothAt (pairedDifferentials u v) (s, x, y) := by
 have i := heightDifferential_smoothAt a.smoothAt s
 have j := heightDifferential_smoothAt b.smoothAt s
 have := a.smoothAt; have := b.smoothAt
 unfold pairedDifferentials
 fun_prop

lemma surjective_pairedDifferentials {x y} (a : LocalDiffeoAt u x) (b : LocalDiffeoAt v y)
    (s : ambientCovectors X) (e : u x ≠ v y)
   (c : CriticalPoint (heightFunction s) (u x)) (d : CriticalPoint (heightFunction s) (v y))
   (f : LocalDiffeoAt (differential (heightFunction s ∘ u)) x) (g : LocalDiffeoAt (differential (heightFunction s ∘ v)) y) :
    SurjectiveDifferential (pairedDifferentials u v) (s, x, y) := by
 rintro ⟨w, l, r⟩ _
 let D := differential (pairedDifferentials u v) (s, x, y)
 obtain ⟨p, hp⟩ := dual_pick (sub_ne_zero.mpr (SmoothRetract.isEmbedding.injective.ne e))
 have sky := smooth_pairedDifferentials u v a b s
 have m : (D (r • p, 0)).2.2 = r := by
    have t := differential_apply_comp sky.left (g := fun z => z.2.2) (by fun_prop) (r • p)
    rw [show (fun z => z.2.2) ∘ (fun t => pairedDifferentials u v (t, x, y)) =
          fun t => t (embed (u x) - embed (v y)) from rfl, differential_apply_left sky] at t
    have w : tangentProjection (pairedDifferentials u v (s, x, y)).2 = ContinuousLinearMap.id ℝ _ :=
       tangentProjection_eq_id _
    simpa [differentialProc, tangentProjection_split, tangentProjection_eq_id, w, hp,-map_sub, D] using t.symm
 obtain ⟨i, hi⟩ := SurjectiveDifferential.iff_surjective_of_vectorTarget.mp f.surjectiveDifferential (w - (D (r • p, 0)).1)
 obtain ⟨j, hj⟩ := SurjectiveDifferential.iff_surjective_of_vectorTarget.mp g.surjectiveDifferential (l - (D (r • p, 0)).2.1)
 refine ⟨(r • p, 0) + (0, (i, j)),?_⟩
 rw [map_add,← differential_apply_right sky]
 have q : (fun z => pairedDifferentials u v (s, z)) =
    fun z => ((differential (heightFunction s ∘ u)) z.1, (differential (heightFunction s ∘ v)) z.2,
              (heightFunction s ∘ u) z.1 - (heightFunction s ∘ v) z.2) :=
    funext fun z => Prod.ext rfl (Prod.ext rfl (map_sub ..))
 let U := heightFunction s ∘ u
 let V := heightFunction s ∘ v
 have ca : SmoothAt U x := a.smoothAt.thenComp (heightFunction_smoothAt ..)
 have cb : SmoothAt V y := b.smoothAt.thenComp (heightFunction_smoothAt ..)
 have cz : differential U x = 0 := c.precompose a.smoothAt (heightFunction_smoothAt ..)
 have dz : differential V y = 0 := d.precompose b.smoothAt (heightFunction_smoothAt ..)
 have ax := ca.differential_smooth; have bx := cb.differential_smooth
 rw [q]
 change D (r • p, 0) + differential (fun z => (differential U z.1, differential V z.2, U z.1 - V z.2)) (x, y) (i, j) = _
 simp only [differentialProc, tangentProjection_eq_id]
 change D (r • p, 0) + (differential (differential U) x i, differential (differential V) y j, differential U x i - differential V y j) = _

 rw [show differential (differential U) x i = _ from hi, show differential (differential V) y j = _ from hj, cz, dz]
 exact Prod.ext (by simp) (Prod.ext (by simp) (by simpa))

lemma generic_distinct_critical_values :
 ∀ᶠ s : ambientCovectors X in genericParameters _, ∀ x y, LocalDiffeoAt u x → LocalDiffeoAt v y → CriticalPoint (heightFunction s) (u x) →
    CriticalPoint (heightFunction s) (v y) → heightFunction s (u x) = heightFunction s (v y) → u x = v y := by
 filter_upwards [localDiffeoAt_gradient u, localDiffeoAt_gradient v, generic_slices_avoid_zero (pairedDifferentials u v)] with s i j d x y a b h k e
 by_contra t
 apply d (x, y) _ (smooth_pairedDifferentials u v a b s)
    (surjective_pairedDifferentials u v a b s t h k (i x a h) (j y b k))
 · exact Prod.ext (show differential (heightFunction s ∘ u) x = 0 from h.precompose a.smoothAt (heightFunction_smoothAt ..))
      (Prod.ext (show differential (heightFunction s ∘ v) y = 0 from k.precompose b.smoothAt (heightFunction_smoothAt ..))
         ((map_sub _ _ _).trans (sub_eq_zero.mpr e)))
 · rw [localDim_split, localDim_eq_finrank, localDim_eq_finrank, finrank_prod, finrank_prod, finrank_dual, finrank_dual, finrank_self]
   omega

lemma exists_chart_cover {X : Type} [TopologicalSpace X] [SmoothRetract X] (x : X) :
 ∃ U ∈ 𝓝 x, ∃ p : euclidean (localDim x) → X, ∀ y ∈ U, ∃ z, p z = y ∧ LocalDiffeoAt p z := by
 obtain ⟨p, _, a, e⟩ := centered_chart (E := euclidean (localDim x)) x (euclidean_rank _).symm
 exact ⟨_, e ▸ a.localDiffeoAt.image_mem_nhds a.localDiffeoAt.near, p, by rintro _ ⟨z, d, rfl⟩; exact ⟨z, rfl, d⟩⟩

theorem generic_heightFunction_morse [CompactSpace X] : ∀ᶠ s :
    ambientCovectors X in genericParameters _, MorsePresentation (heightFunction s) := by
 have i : ∀ᶠ s : ambientCovectors X in genericParameters _, ∀ x, CriticalPoint (heightFunction s) x → HasMorseChart (heightFunction s) x :=
   genericParameters_local <| by
     rintro ⟨t, y⟩
     obtain ⟨U, o, p, h⟩ := exists_chart_cover y
     refine ⟨_, prod_mem_nhds univ_mem o,?_⟩
     filter_upwards [localDiffeoAt_gradient p] with s a x w
     obtain ⟨z, rfl, b⟩ := h x w.2
     intro k
     exact HasMorseChart.in_chart b (heightFunction_smoothAt ..)
       (k.precompose b.smoothAt (heightFunction_smoothAt ..)) (a z b k)
 have j : ∀ᶠ s : ambientCovectors X in genericParameters _, ∀ z : X × X, CriticalPoint (heightFunction s) z.1 → CriticalPoint (heightFunction s) z.2 →
                      heightFunction s z.1 = heightFunction s z.2 → z.1 = z.2 :=
   genericParameters_local <| by
     rintro ⟨t, y, w⟩
     obtain ⟨U, o, p, h⟩ := exists_chart_cover y
     obtain ⟨V, q, r, k⟩ := exists_chart_cover w
     refine ⟨_, prod_mem_nhds univ_mem (prod_mem_nhds o q),?_⟩
     filter_upwards [generic_distinct_critical_values p r] with s a
     rintro ⟨x, g⟩ d
     obtain ⟨z, rfl, b⟩ := h x d.2.1
     obtain ⟨u, rfl, c⟩ := k g d.2.2
     exact a z u b c
 filter_upwards [i, j] with s a b
 exact ⟨heightFunction_smoothAt s, fun _ => a _, fun x l y t => b (x, y) l t,
    by simpa using HasMorseChart.finite (heightFunction_smoothAt s) a isCompact_univ⟩

lemma morsePresentation (X : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] :
 ∃ f : X → ℝ, MorsePresentation f :=
 have ⟨_, a⟩ := (generic_heightFunction_morse (X := X)).exists
 ⟨_, a⟩

end DifferentialTopology.Handles

end

end

end OAI

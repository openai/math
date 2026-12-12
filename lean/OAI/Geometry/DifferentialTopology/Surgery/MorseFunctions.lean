import Mathlib.LinearAlgebra.QuadraticForm.Real
import OAI.Geometry.DifferentialTopology.SphereCharts
import OAI.Geometry.DifferentialTopology.Surgery.FramedSurgery

/-!
Construct Morse functions from generic height functions, identify small sublevels at a minimum and
stabilize by adding a square.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open QuadraticMap WithLp

theorem diagonal_normal_form {n : ℕ} {w : Fin n → ℝ} (a : ∀ i, w i = -1 ∨ w i = 1) :
 ∃ (p q : ℕ) (u : (Fin n → ℝ) ≃ₗ[ℝ] Euclidean p × Euclidean q),
    ∀ x, weightedSumSquares ℝ w x = ‖(u x).2‖ ^ 2 - ‖(u x).1‖ ^ 2 := by
 classical
 let P i := w i = -1
 let Q i := ¬ P i
 let A := EuclideanSpace ℝ (Subtype P)
 let B := EuclideanSpace ℝ (Subtype Q)
 let r : (Fin n → ℝ) →ₗ[ℝ] A × B :=
    { toFun x := (toLp 2 fun i : Subtype P => x i, toLp 2 fun i : Subtype Q => x i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
 have d : Injective r := by
   intro x y e
   funext i
   by_cases l : P i
   · exact congrArg (fun z : A × B => z.1 ⟨i, l⟩) e
   · exact congrArg (fun z : A × B => z.2 ⟨i, l⟩) e
 have h : finrank ℝ (Fin n → ℝ) = finrank ℝ (A × B) := by
   rw [finrank_pi, finrank_prod]
   simp [A, B, Q]
   rw [Nat.add_sub_of_le (by simpa using Fintype.card_subtype_le P)]
 let e := LinearEquiv.ofInjectiveOfFinrankEq r d h
 let iA : A ≃ₗᵢ[ℝ] Euclidean (finrank ℝ A) := linearIsometry (by rw [euclidean_rank])
 let iB : B ≃ₗᵢ[ℝ] Euclidean (finrank ℝ B) := linearIsometry (by rw [euclidean_rank])
 refine ⟨_, _, e.trans (iA.toLinearEquiv.prodCongr iB.toLinearEquiv), fun x => ?_⟩
 change _ = ‖iB (r x).2‖ ^ 2 - ‖iA (r x).1‖ ^ 2
 rw [iA.norm_map, iB.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
     weightedSumSquares_apply, ← Fintype.sum_subtype_add_sum_subtype P, sub_eq_neg_add, ← Finset.sum_neg_distrib]
 congr 1
 · apply Finset.sum_congr rfl
   rintro ⟨j, d⟩ _
   simp [show w j = -1 from d, r, pow_two]; rfl
 · apply Finset.sum_congr rfl
   rintro ⟨j, d⟩ _
   simp [(a j).resolve_left d, r, pow_two]; rfl

lemma quadratic_normal_form {H : BilinearForm E} (i : H.IsInvertible) (s : ∀ u v, H u v = H v u) :
 ∃ (p q : ℕ) (u : E ≃L[ℝ] Euclidean p × Euclidean q),
     ∀ x, H x x = ‖(u x).2‖^2 - ‖(u x).1‖^2 := by
 let B : LinearMap.BilinMap ℝ E ℝ :=
   { toFun x := (H x).toLinearMap
     map_add' _ _ := by ext; simp
     map_smul' _ _ := by ext; simp }
 let Q := B.toQuadraticMap
 have d : (associated Q).SeparatingLeft := by
   intro x t
   apply i.injective
   ext y
   have := (associated_toQuadraticMap ℝ B x y).symm.trans (t y)
   change ⅟(2 : ℝ) • (H x y + H y x) = 0 at this
   norm_num [←s x y, smul_eq_mul] at this
   simp
   linarith
 obtain ⟨w, t, ⟨l⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Q d
 obtain ⟨p, q, u, b⟩ := diagonal_normal_form t
 exact ⟨_, _, (l.toLinearEquiv.trans u).toContinuousLinearEquiv, fun x =>
     (l.map_app x).symm.trans (b _)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Morse at a point. -/
def Surgery.HasMorseChart (f : X → ℝ) (x : X) : Prop :=
    ∃ (p q : ℕ) (g : Euclidean p × Euclidean q → X), DifferentialTopology.RegularAt g 0 ∧ g 0 = x ∧
      f ∘ g =ᶠ[𝓝 0] fun z => f x + (‖z.2‖^2 - ‖z.1‖^2)

variable {x : X} {f h : X → ℝ}

lemma Surgery.HasMorseChart.comp (k : HasMorseChart f x) {u : X → Y}
    (i : DifferentialTopology.RegularAt u x) {g : Y → ℝ}
   (w : g ∘ u =ᶠ[𝓝 x] f) : HasMorseChart g (u x) := by
 obtain ⟨p, q, v, a, e, t⟩ := k
 subst x
 refine ⟨p, q, u ∘ v, a.compWith i, rfl, ?_⟩
 exact ((w.comp_tendsto a.smoothAt.cont).trans t).trans
    (EventuallyEq.of_eq (by simp [← show g (u (v 0)) = f (v 0) from w.eq_of_nhds]))

lemma Surgery.HasMorseChart.of_regular_gradient_at_zero {r : E → ℝ} (s : SmoothAt r 0)
    (c : ambientDeriv r 0 = 0) (a : DifferentialTopology.RegularAt (ambientDeriv r) 0) :
    HasMorseChart r 0 := by
 obtain ⟨H, u, i, d, m, j, k⟩ := s.morse_lemma c a
 obtain ⟨p, q, w, b⟩ := quadratic_normal_form i d
 obtain ⟨v, h⟩ := (m.compWith (RegularAt.lin w _)).smoothInverseAt
 have e : (w ∘ u) 0 = 0 := by simp [j]
 refine ⟨_, _, v, e ▸ h.flip.regularAt, (congrArg v e.symm).trans h.left_apply, ?_⟩
 rw [←e]
 filter_upwards [h.right, (k.comp_tendsto (by have t := h.smooth_inverse.cont.tendsto; rw [h.left_apply] at t; exact t : Tendsto v _ _))] with y t n
 simpa [b, show w (u (v y)) = y from t] using n

lemma Surgery.HasMorseChart.in_chart {u : E → X} {z : E} (b : DifferentialTopology.RegularAt u z)
    (a : SmoothAt f (u z))
    (d : ambientDeriv (f ∘ u) z = 0) (r : DifferentialTopology.RegularAt (ambientDeriv (f ∘ u)) z) :
      HasMorseChart f (u z) := by
 let v : E → E := fun x => x + z
 have i : v 0 = z := zero_add _
 have h : DifferentialTopology.RegularAt v 0 := (SmoothInverseAt.add_const _ _).regularAt
 have s : SmoothAt (f ∘ u) (v 0) := i.symm ▸ b.smoothAt.compWith a

 have m : ambientDeriv (f ∘ u ∘ v) =ᶠ[𝓝 0] ambientDeriv (f ∘ u) ∘ v := by
    filter_upwards [h.smoothAt.cont.eventually s.eventually] with x y
    ext w
    exact (d_comp (f := v) (.add (.id _) (.away ..)) y _).trans
      (by simp [v, ambientDerivProc, tangentProj_euclidean])
 have q : HasMorseChart ((f ∘ u) ∘ v) 0 :=
   Surgery.HasMorseChart.of_regular_gradient_at_zero (h.smoothAt.compWith s)
    (m.eq_of_nhds.trans ((congrArg _ i).trans d))
    ((h.compWith (by rw [i];exact r)).congr m)
 simpa [i] using q.comp (h.compWith (by rw [i]; exact b)) (g := f) .rfl

def Surgery.CriticalAt (f : X → ℝ) (x : X) : Prop := ambientDeriv f x = 0

lemma Surgery.surjectiveDeriv_of_not_critical (n : ¬CriticalAt f x) : SurjectiveDeriv f x := by
 have e : ∃ v, ambientDeriv f x v ≠ 0 := by
   by_contra! e
   exact n (ContinuousLinearMap.ext e)
 obtain ⟨v, d⟩ := e
 exact fun w _ => ⟨(w / ambientDeriv f x v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ d]⟩

lemma SurjectiveDeriv.not_critical {f : X → ℝ} (a : SurjectiveDeriv f x) : ¬Surgery.CriticalAt f x := by
 obtain ⟨v, h⟩ := SurjectiveDeriv.iff_surjective.mp a 1
 intro t
 simp [show ambientDeriv f x = 0 from t] at h

lemma Surgery.CriticalAt.comp {u : Y → X} {y} (m : SmoothAt u y) (a : SmoothAt f (u y))
    (c : CriticalAt f (u y)) :
   CriticalAt (f ∘ u) y := by
 unfold CriticalAt at *
 simp only [ambientDeriv_comp m a, c]
 exact ContinuousLinearMap.ext fun _ => rfl

lemma Surgery.HasMorseChart.isolated (k : HasMorseChart f x) (s : ∀ y, SmoothAt f y) :
    ∀ᶠ y in 𝓝 x, CriticalAt f y → y = x := by
 obtain ⟨p, q, g, a, r, t⟩ := k
 subst x
 let A := {z | RegularAt g z ∧
    f ∘ g =ᶠ[𝓝 z] (fun u : Euclidean p × Euclidean q => f (g 0) + (‖u.2‖^2 - ‖u.1‖^2))}
 have e : A ∈ 𝓝 0 := a.eventually.and (eventually_eventuallyEq_nhds.mpr t)
 filter_upwards [a.image_mem_nhds e]
 rintro _ ⟨z, ⟨b, w⟩, rfl⟩ l
 have o : ambientDeriv _ z = 0 := l.comp b.smoothAt (s _)
 rw [ambientDeriv_congr w] at o
 have n := DFunLike.congr_fun o (-z.1, z.2)
 simp [ambientDerivProc, tangentProj_euclidean] at n
 have u : z = 0 := Prod.ext
    (norm_eq_zero.mp (by nlinarith : ‖z.1‖ = 0)) (norm_eq_zero.mp (by nlinarith : ‖z.2‖ = 0))
 rw [u]

lemma Surgery.HasMorseChart.finite (s : ∀ y, SmoothAt f y) (k : ∀ y, CriticalAt f y →
      HasMorseChart f y)
    {C : Set X} (c : IsCompact C) : {x | x ∈ C ∧ CriticalAt f x}.Finite := by
 apply (OAI.Topology.Compactness.finite_of_locally_isolated c)
 intro x _
 apply Eventually.filter_mono nhdsWithin_le_nhds
 by_cases d : CriticalAt f x
 · exact (k x d).isolated s
 · exact ((surjectiveDeriv_of_not_critical d).eventually (s x)).mono fun y b
     n => (b.not_critical n).elim

structure Surgery.MorseFunction (f : X → ℝ) : Prop where
 smoothAt (x : X) : SmoothAt f x
 chart ⦃x : X⦄ : CriticalAt f x → HasMorseChart f x
 distinct_values : InjOn f {x | CriticalAt f x}
 finite : {x | CriticalAt f x}.Finite

lemma Surgery.MorseFunction.cont (a : MorseFunction f) : Continuous f :=
 continuous_iff_continuousAt.mpr fun x => (a.smoothAt x).cont

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X E F : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma finrank_continuousDual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
  ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm).trans
    (by simp)

abbrev AmbientCovector (X : Type) [TopologicalSpace X] [SmoothRetract X] := Ambient X →L[ℝ] ℝ

def heightFunction (s : AmbientCovector X) (x : X) := s (embed x)

lemma heightFunction_smoothAt (s : AmbientCovector X) (x : X) : SmoothAt (heightFunction s) x := by
  unfold heightFunction;fun_prop

def heightDeriv (u : E → X) (t : AmbientCovector X × E) := ambientDeriv (heightFunction t.1 ∘ u) t.2

lemma heightDeriv_smoothAt {u : E → X} {x} (a : SmoothAt u x) (s : AmbientCovector X) :
    SmoothAt (heightDeriv u) (s, x) :=
    (show SmoothAt (fun v : AmbientCovector X × E => v.1 (embed (u v.2)))
        (s, x) by fun_prop).d_right_smoothAt

lemma heightDeriv_surjectiveDeriv {u : E → X} {x} (a : DifferentialTopology.RegularAt u x)
    (s : AmbientCovector X) :
    SurjectiveDeriv (heightDeriv u) (s, x) := by
 obtain ⟨m, k⟩ :=
   split_left ((ambientDeriv u x).toLinearMap : E →ₗ[ℝ] Ambient X)
     (InjectiveDeriv.iff_injective.mp a.injectiveDeriv)
 intro w _
 let p := w ∘L m
 refine ⟨(p, 0), ?_⟩
 rw [← d_left (heightDeriv_smoothAt a.smoothAt s)]
 have h (l : AmbientCovector X) : heightDeriv u (l, x) = l ∘L ambientDeriv u x := by
   ext v
   have := a.smoothAt
   unfold heightDeriv heightFunction; simp [comp_def, ambientDerivProc, a.smoothAt.tangentProj_deriv]
 change ambientDeriv (fun j => heightDeriv u (j, x)) s p = w
 simp_rw [h]
 simp [ambientDerivProc, tangentProj_euclidean]
 exact DFunLike.ext _ _ (fun v => congrArg w (k v))

lemma heightDeriv_regularAt (u : E → X) :
    ∀ᶠ s : AmbientCovector X in haarAE _, ∀ x, DifferentialTopology.RegularAt u x →
       CriticalAt (heightFunction s) (u x) → DifferentialTopology.RegularAt
         (ambientDeriv (heightFunction s ∘ u)) x := by
 filter_upwards [parametric_sard (heightDeriv u)] with s k x h d
 have a := (heightDeriv_smoothAt h.smoothAt s).right
 have n : finrank ℝ (Ambient E →L[ℝ] Ambient ℝ) = finrank ℝ E := finrank_continuousDual E
 have b := k x (by simp only [n, localDim_low]; exact le_rfl)
    (show heightDeriv u (s, x) = 0 from d.comp h.smoothAt (heightFunction_smoothAt ..))
    (heightDeriv_smoothAt h.smoothAt s) (heightDeriv_surjectiveDeriv h s)
 exact ⟨⟨a, (injectiveDeriv_iff_surjectiveDeriv a (by rw [localDim_low, localDim_low, n])).mpr b⟩,
     b⟩

variable (u : E → X) (v : F → X)

def heightJets : AmbientCovector X × (E × F) → (E →L[ℝ] ℝ) × (F →L[ℝ] ℝ) × ℝ :=
 fun t => (heightDeriv u (t.1, t.2.1), heightDeriv v (t.1, t.2.2),
     t.1 (embed (u t.2.1) - embed (v t.2.2)))

lemma smoothAt_pairedJets {x y} (a : DifferentialTopology.RegularAt u x)
    (b : DifferentialTopology.RegularAt v y) (s : AmbientCovector X) :
    SmoothAt (heightJets u v) (s, x, y) := by
 have i := heightDeriv_smoothAt a.smoothAt s
 have j := heightDeriv_smoothAt b.smoothAt s
 have := a.smoothAt; have := b.smoothAt
 unfold heightJets
 fun_prop

lemma surjectiveDeriv_pairedJets {x y} (a : DifferentialTopology.RegularAt u x)
    (b : DifferentialTopology.RegularAt v y) (s : AmbientCovector X) (e : u x ≠ v y)
   (c : CriticalAt (heightFunction s) (u x)) (d : CriticalAt (heightFunction s) (v y))
   (f : DifferentialTopology.RegularAt (ambientDeriv (heightFunction s ∘ u)) x)
     (g : DifferentialTopology.RegularAt (ambientDeriv (heightFunction s ∘ v)) y) :
    SurjectiveDeriv (heightJets u v) (s, x, y) := by
 rintro ⟨w, l, r⟩ _
 let D := ambientDeriv (heightJets u v) (s, x, y)
 obtain ⟨p, hp⟩ :=
   exists_dual_apply_one (sub_ne_zero.mpr (SmoothRetract.isEmbedding.injective.ne e))
 have sky := smoothAt_pairedJets u v a b s
 have m : (D (r • p, 0)).2.2 = r := by
    have t := d_comp sky.left (g := fun z => z.2.2) (by fun_prop) (r • p)
    rw [show (fun z => z.2.2) ∘ (fun t => heightJets u v (t, x, y)) =
          fun t => t (embed (u x) - embed (v y)) from rfl, d_left sky] at t
    have w : tangentProj (heightJets u v (s, x, y)).2 = ContinuousLinearMap.id ℝ _ :=
       tangentProj_euclidean _
    simpa [ambientDerivProc, tangentProj_split, tangentProj_euclidean, w, hp, -map_sub,
        D] using t.symm
 obtain ⟨i, hi⟩ := SurjectiveDeriv.iff_surjective.mp f.surjectiveDeriv (w - (D (r • p, 0)).1)
 obtain ⟨j, hj⟩ := SurjectiveDeriv.iff_surjective.mp g.surjectiveDeriv (l - (D (r • p, 0)).2.1)
 refine ⟨(r • p, 0) + (0, (i, j)), ?_⟩
 rw [map_add, ← d_right sky]
 have q : (fun z => heightJets u v (s, z)) =
    fun z => ((ambientDeriv (heightFunction s ∘ u)) z.1, (ambientDeriv (heightFunction s ∘ v)) z.2,
              (heightFunction s ∘ u) z.1 - (heightFunction s ∘ v) z.2) :=
    funext fun z => Prod.ext rfl (Prod.ext rfl (map_sub ..))
 let U := heightFunction s ∘ u
 let V := heightFunction s ∘ v
 have ca : SmoothAt U x := a.smoothAt.compWith (heightFunction_smoothAt ..)
 have cb : SmoothAt V y := b.smoothAt.compWith (heightFunction_smoothAt ..)
 have cz : ambientDeriv U x = 0 := c.comp a.smoothAt (heightFunction_smoothAt ..)
 have dz : ambientDeriv V y = 0 := d.comp b.smoothAt (heightFunction_smoothAt ..)
 have ax := ca.ambientDeriv;have bx := cb.ambientDeriv
 rw [q]
 change D (r • p, 0) + ambientDeriv (fun z => (ambientDeriv U z.1, ambientDeriv V z.2,
       U z.1 - V z.2)) (x, y) (i, j) = _
 simp only [ambientDerivProc, tangentProj_euclidean]
 change D (r • p, 0) + (ambientDeriv (ambientDeriv U) x i, ambientDeriv (ambientDeriv V) y j,
     ambientDeriv U x i - ambientDeriv V y j) = _

 rw [show ambientDeriv (ambientDeriv U) x i = _ from hi, show ambientDeriv (ambientDeriv V) y j =
     _ from hj, cz, dz]
 exact Prod.ext (by simp) (Prod.ext (by simp) (by simpa))

lemma heightDeriv_diff :
 ∀ᶠ s : AmbientCovector X in haarAE _, ∀ x y, DifferentialTopology.RegularAt u x →
   DifferentialTopology.RegularAt v y → CriticalAt (heightFunction s) (u x) →
    CriticalAt (heightFunction s) (v y) → heightFunction s (u x) = heightFunction s (v y) → u x =
      v y := by
 filter_upwards [heightDeriv_regularAt u, heightDeriv_regularAt v, parametric_sard_avoid
     (heightJets u v)] with s i j d x y a b h k e
 by_contra t
 apply d (x, y) _ (smoothAt_pairedJets u v a b s)
    (surjectiveDeriv_pairedJets u v a b s t h k (i x a h) (j y b k))
 · exact Prod.ext (show ambientDeriv (heightFunction s ∘ u) x = 0 from h.comp a.smoothAt
       (heightFunction_smoothAt ..))
      (Prod.ext (show ambientDeriv (heightFunction s ∘ v) y = 0 from k.comp b.smoothAt (heightFunction_smoothAt ..))
         ((map_sub _ _ _).trans (sub_eq_zero.mpr e)))
 · rw [localDim_split, localDim_low, localDim_low, finrank_prod, finrank_prod,
       finrank_continuousDual, finrank_continuousDual, finrank_self]
   omega

lemma exists_local_euclidean_chart {X : Type} [TopologicalSpace X] [SmoothRetract X] (x : X) :
 ∃ U ∈ 𝓝 x, ∃ p : Euclidean (localDim x) → X, ∀ y ∈ U, ∃ z, p z = y ∧
   DifferentialTopology.RegularAt p z := by
 obtain ⟨p, _, a, e⟩ := centered_chart (E := Euclidean (localDim x)) x (euclidean_rank _).symm
 exact ⟨_, e ▸ a.regularAt.image_mem_nhds a.regularAt.eventually, p, by rintro _ ⟨z, d, rfl⟩;exact ⟨z, rfl, d⟩⟩

theorem ae_morse_height [CompactSpace X] :
    ∀ᶠ s : AmbientCovector X in haarAE _, MorseFunction (heightFunction s) := by
 have i :
     ∀ᶠ s : AmbientCovector X in haarAE _, ∀ x, CriticalAt (heightFunction s) x →
       HasMorseChart (heightFunction s) x :=
   haarAE_local <| by
     rintro ⟨t, y⟩
     obtain ⟨U, o, p, h⟩ := exists_local_euclidean_chart y
     refine ⟨_, prod_mem_nhds univ_mem o, ?_⟩
     filter_upwards [heightDeriv_regularAt p] with s a x w
     obtain ⟨z, rfl, b⟩ := h x w.2
     intro k
     exact HasMorseChart.in_chart b (heightFunction_smoothAt ..)
       (k.comp b.smoothAt (heightFunction_smoothAt ..)) (a z b k)
 have j :
     ∀ᶠ s : AmbientCovector X in haarAE _, ∀ z : X × X, CriticalAt (heightFunction s) z.1 →
       CriticalAt (heightFunction s) z.2 →
                      heightFunction s z.1 = heightFunction s z.2 → z.1 = z.2 :=
   haarAE_local <| by
     rintro ⟨t, y, w⟩
     obtain ⟨U, o, p, h⟩ := exists_local_euclidean_chart y
     obtain ⟨V, q, r, k⟩ := exists_local_euclidean_chart w
     refine ⟨_, prod_mem_nhds univ_mem (prod_mem_nhds o q), ?_⟩
     filter_upwards [heightDeriv_diff p r] with s a
     rintro ⟨x, g⟩ d
     obtain ⟨z, rfl, b⟩ := h x d.2.1
     obtain ⟨u, rfl, c⟩ := k g d.2.2
     exact a z u b c
 filter_upwards [i, j] with s a b
 exact ⟨heightFunction_smoothAt s, fun _ => a _, fun x l y t => b (x, y) l t,
    by simpa using HasMorseChart.finite (heightFunction_smoothAt s) a isCompact_univ⟩

lemma exists_morseFunction (X : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] :
 ∃ f : X → ℝ, MorseFunction f :=
 have ⟨_, a⟩ := (ae_morse_height (X := X)).exists
 ⟨_, a⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {x y : X} {f : X → ℝ} {s : ℝ}

lemma criticalAt_of_min (a : ∀ y, f x ≤ f y) : CriticalAt f x := by
 have : Nonempty X := ⟨x⟩
 apply IsLocalMin.fderiv_eq_zero (f := ambientMap f) (a := embed x)

 exact Eventually.of_forall fun u => by rw [ambientMap_embed,ambientMap_eq]; exact a (retract u)

lemma MorseFunction.unique_min (a : MorseFunction f) (m : ∀ y, f x ≤ f y) (l : f y ≤ f x) : y = x :=
 a.distinct_values (criticalAt_of_min fun z => l.trans (m z)) (criticalAt_of_min m)
   (l.antisymm (m y))

def IsRegularValue (f : X → ℝ) (s : ℝ) : Prop := ∀ x, f x = s → SurjectiveDeriv f x

lemma MorseFunction.regular_near (a : MorseFunction f) (s : ℝ) :
    ∀ᶠ r in 𝓝 s, r ≠ s → IsRegularValue f r := by
 let U := f '' {x | CriticalAt f x} \ {s}
 have k : Uᶜ ∈ 𝓝 s :=
   ((a.finite.image f).sdiff.isClosed).isOpen_compl.mem_nhds (by simp)
 exact (eventually_mem_nhds_iff.mpr k).mono fun t w n y e => surjectiveDeriv_of_not_critical
   (fun d =>
    (mem_of_mem_nhds w) ⟨⟨y, d, e⟩, n⟩)

lemma HasMorseChart.neg (h : HasMorseChart f x) : HasMorseChart (-f) x := by
 obtain ⟨p, q, g, b, e, j⟩ := h
 let u := ContinuousLinearEquiv.prodComm ℝ (Euclidean q) (Euclidean p)
 refine ⟨q, p, g ∘ u, (RegularAt.lin u _).compWith (by simpa), by simpa, ?_⟩
 filter_upwards [j.comp_tendsto (show Tendsto u (𝓝 0)
       (𝓝 0) by simpa using u.continuous.tendsto 0)] with z k
 change - f (g (u z)) = - f x + _
 simp [comp_apply, u] at k ⊢; linarith

lemma neg_criticalAt (b : SmoothAt f x) : CriticalAt (-f) x ↔ CriticalAt f x := by
 unfold CriticalAt
 rw [show ambientDeriv (-f) x = -ambientDeriv f x from ContinuousLinearMap.ext (d_neg b)]
 exact neg_eq_zero

lemma MorseFunction.neg (a : MorseFunction f) : MorseFunction (-f) where
 smoothAt x := (a.smoothAt x).neg
 chart _ k := (a.chart ((neg_criticalAt (a.smoothAt _)).mp k)).neg
 distinct_values _ u _ v e :=
    a.distinct_values ((neg_criticalAt (a.smoothAt _)).mp u) ((neg_criticalAt (a.smoothAt _)).mp v)
      (neg_injective e)
 finite := a.finite.subset fun x k => (neg_criticalAt (a.smoothAt x)).mp k

lemma neg_regular (a : MorseFunction f) (m : IsRegularValue (-f) (-s)) : IsRegularValue f s :=
    fun x e => surjectiveDeriv_of_not_critical fun k => (m x (congrArg Neg.neg e)).not_critical
      ((neg_criticalAt (a.smoothAt x)).mpr k)

lemma MorseFunction.comp_diffeo {Y : Type} [TopologicalSpace Y] [SmoothRetract Y] {i : Y ≃ₜ X}
   (a : MorseFunction f) (r : IsDiffeomorphism ⇑i) : MorseFunction (f ∘ i) := by
 have d (x : Y) (h : CriticalAt (f ∘ i) x) : CriticalAt f (i x) := by
    have z := CriticalAt.comp (r.symm.smoothAt (i x))
       ((r.smoothAt _).compWith (a.smoothAt _))
       (show CriticalAt (f ∘ i) (i.symm (i x)) by rwa [i.symm_apply_apply])
    rwa [show (f ∘ i) ∘ i.symm = f by ext; simp] at z
 refine ⟨fun x => (r.smoothAt x).compWith (a.smoothAt _),
    fun x h => ?_, fun x h y k e => i.injective (a.distinct_values (d _ h) (d _ k) e),
    (a.finite.preimage i.injective.injOn).subset fun y h => d y h⟩
 rw [← i.symm_apply_apply x]
 exact (a.chart (d _ h)).comp (r.symm.regularAt _) (.of_eq (by ext; simp))

theorem exists_morseFunction_with_max [CompactSpace X] (p : IsPreconnected (univ : Set X)) (x : X) :
    ∃ f, MorseFunction f ∧ ∀ y, f y ≤ f x := by
 obtain ⟨f, a⟩ := exists_morseFunction X
 obtain ⟨z, -, m⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩ a.cont.continuousOn
 obtain ⟨i, b, d⟩ := ambientIsotopic_point p (show univ ∈ _ from univ_mem) (mem_univ x) (mem_univ z)
 exact ⟨_, a.comp_diffeo b.isDiffeomorphism, fun y => (by simpa [d] using m (mem_univ (i y)))⟩

lemma exists_morse_chart_at_min {n : ℕ} (h : localDim x = n) (a : MorseFunction f)
    (m : ∀ y, f x ≤ f y) :
    ∃ g : Euclidean n → X, DifferentialTopology.RegularAt g 0 ∧ g 0 = x ∧
                       f ∘ g =ᶠ[𝓝 0] fun z => f x + ‖z‖^2 := by
 obtain ⟨p, q, g, b, d, e⟩ := a.chart (criticalAt_of_min m)
 have k (v : Euclidean p) : v = 0 := by
   have t : Tendsto (fun r : ℝ => (r • v, (0 : Euclidean q))) (𝓝 0) (𝓝 0) := by
     have c : Continuous (fun r : ℝ => (r • v,(0:Euclidean q))) := by fun_prop
     simpa only [zero_smul, Prod.mk_zero_zero] using c.tendsto 0
   obtain ⟨r, w, l⟩ := ((e.comp_tendsto t).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      (eventually_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)) |>.exists
   dsimp at w
   rw [norm_zero] at w
   have d : ‖r • v‖ = 0 := by nlinarith [m (g (r • v,0))]
   exact (smul_eq_zero.mp (norm_eq_zero.mp d)).resolve_left l
 have : Subsingleton (Euclidean p) := ⟨fun v w => (k v).trans (k w).symm⟩
 have u := b.dim_eq
 rw [localDim_split, localDim_low, localDim_low, finrank_zero_iff.mpr (inferInstance :
       Subsingleton (Euclidean p)), euclidean_rank, d, h, zero_add] at u

 rw [←u]
 let j : Euclidean q → Euclidean p × Euclidean q := fun z => (0, z)
 have c : SmoothInverseAt j Prod.snd 0 :=
    ⟨⟨by unfold j;fun_prop, .snd _, .rfl⟩,
     .of_eq (funext fun _ => Prod.ext (Subsingleton.elim ..) rfl)⟩
 refine ⟨g ∘ j, c.regularAt.compWith b, d, ?_⟩
 exact (e.comp_tendsto (c.smoothAt.cont.tendsto : Tendsto j _ (𝓝 0))).trans
      (.of_eq (by ext; simp [j]))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X E : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def CompactSublevels (f : X → ℝ) := ∀ s, IsCompact {x | f x ≤ s}

structure SublevelChart {n : ℕ} (f : X → ℝ) (s : ℝ) (c : Euclidean n → X) : Prop where
 embedding : IsOpenEmbedding c
 sublevel_eq : {x | f x < s} = c '' ball 0 1
 level_eq : {x | f x = s} = c '' sphere 0 1

omit [SmoothRetract X] in
lemma compactSublevels_of_compact [CompactSpace X] {f : X → ℝ} (c : Continuous f) :
    CompactSublevels f :=
    fun _ => (isClosed_le c continuous_const).isCompact

omit [FiniteDimensional ℝ E] in
open OpenPartialHomeomorph in
lemma norm_sq_univBall {r : ℝ} (p : 0 < r) (v : E) :
    ‖univBall (0 : E) r v‖^2 = r^2 * ‖v‖^2 / (1 + ‖v‖^2) := by
 rw [univBall, dite_eq_left p]
 change ‖r • ((Real.sqrt (1 + ‖v‖^2))⁻¹ • v) + (0 : E)‖^2 = _
 simp [norm_smul, mul_pow, sq_abs, Real.sq_sqrt (show 0 ≤ 1 + ‖v‖^2 by positivity), div_eq_mul_inv]
 ring

variable {x : X} {f : X → ℝ} {n : ℕ}

lemma CompactSublevels.exists_small_sublevel (a : MorseFunction f) (l : CompactSublevels f)
    (m : ∀ y, f x ≤ f y)
     {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ b, f x < b ∧ ∀ y, f y ≤ b → y ∈ K := by
 let U := {y | f y ≤ f x + 1}
 have i := OAI.Topology.Compactness.eventually_forall_fiber (l (f x + 1)) a.cont.continuousOn
    (y := f x) (p := fun z => z ∈ K) (by
       rintro y _ e
       rw [a.unique_min m e.le]
       exact Eventually.filter_mono nhdsWithin_le_nhds k)

 obtain ⟨p, d, w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem i (Iio_mem_nhds (show f x < f x + 1 by linarith)))
 refine ⟨f x + p, lt_add_of_pos_right _ d, fun y e => ?_⟩
 have j : f y ∈ closedBall (f x) p := mem_closedBall.mpr
     (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (m y))]; linarith)
 exact (w j).1 y (show f y ≤ f x + 1 from (w j).2.le) rfl

/-- Choose a small ball sublevel around the absolute minimum. -/
lemma exists_sublevelChart_in_nhds (h : localDim x = n) (a : MorseFunction f)
    (l : CompactSublevels f) (m : ∀ y, f x ≤ f y)
    {t : ℝ} (e : f x < t) {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ s, f x < s ∧ s < t ∧ IsRegularValue f s ∧
       ∃ c : Euclidean n → X, SublevelChart f s c ∧ c 0 = x ∧ range c ⊆ K ∧
      ∃ b, InjectiveRegularOn b (sphere 0 1) ∧ EqOn b c (sphere 0 1) := by
 obtain ⟨g, i, d, j⟩ := exists_morse_chart_at_min h a m
 have H : InjectiveRegularOn g {0} := ⟨by simpa, injOn_singleton ..⟩
 obtain ⟨C, y, y', hy⟩ := H.exists_regularChart isCompact_singleton

 let V := {z | f (g z) = f x + ‖z‖^2} ∩ (C.source ∩ g ⁻¹' K)
 have o : V ∈ 𝓝 0 := inter_mem j
   (inter_mem (C.open_source.mem_nhds (y rfl))
     (i.smoothAt.cont.preimage_mem_nhds (d.symm ▸ k)))
 obtain ⟨b, p, w⟩ := l.exists_small_sublevel a m (show g '' V ∈ 𝓝 x by rw [←d];exact i.image_mem_nhds o)
 let level (r : ℝ) := f x + r^2/2

 have cl : Tendsto level (𝓝[>] 0) (𝓝 (f x)) := by
    have c : Continuous level := by unfold level; fun_prop
    simpa [level] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
 obtain ⟨R, _, B⟩ := Metric.mem_nhds_iff.mp o
 rename_i Rg
 obtain ⟨r, ⟨⟨tr, br⟩, jr⟩, ur, pr⟩ := ((cl.eventually
   (inter_mem (inter_mem (Iio_mem_nhds e) (Iio_mem_nhds p)) (a.regular_near _))).and
       ((Eventually.filter_mono (show 𝓝[>] 0 ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
          (gt_mem_nhds Rg)).and eventually_mem_nhdsWithin)).exists
 have sr : f x < level r := lt_add_of_pos_right _ (div_pos (sq_pos_of_pos pr) (by norm_num))
 refine ⟨_, sr, tr, jr sr.ne', ?_⟩
 let L : OpenPartialHomeomorph (Euclidean n) (Euclidean n) := .univBall 0 r
 let c := g ∘ L
 have T : L.target = ball 0 r := OpenPartialHomeomorph.univBall_target (E := Euclidean n) 0 pr
 have I (v : Euclidean n) : L v ∈ V := B (ball_subset_ball ur.le
    (T ▸ L.map_source (by simp [L])))
 have J (v : Euclidean n) : f (c v) = f x + r^2 * ‖v‖^2 / (1 + ‖v‖^2) :=
     (I v).1.trans (congrArg _ (norm_sq_univBall pr v))

 have F (v : Euclidean n) :
      (f (c v) < level r ↔ ‖v‖ < 1) ∧ (f (c v) = level r ↔ ‖v‖ = 1) := by
   rw [J]
   dsimp [level]
   rw [add_lt_add_iff_left, add_right_inj, mul_div_assoc,
       show r^2/2 = r^2 * (1/2) by ring, mul_lt_mul_iff_of_pos_left (sq_pos_of_pos pr),
       mul_right_inj' (sq_pos_of_pos pr).ne',
       div_lt_iff₀ (by positivity), div_eq_iff (by positivity)]
   have := norm_nonneg v
   constructor <;> constructor <;> intro l <;> nlinarith
 have O (u) (m : f u ≤ level r) : u ∈ range c := by
   obtain ⟨v, h, rfl⟩ := w _ (m.trans br.le)
   have pos : 0 < r := pr
   have v₁ : v ∈ L.target := by
      have eq : f (g v) = f x + ‖v‖^2 := h.1
      rw [T, mem_ball_zero_iff]
      dsimp [level] at m
      nlinarith
   exact ⟨_, congrArg g (L.right_inv v₁)⟩

 refine ⟨c, ⟨?_, ?_, ?_⟩, by simp [c, L, d], by rintro _ ⟨v, rfl⟩;exact (I v).2.2, ?_⟩
 · convert! (L.trans C).isOpenEmbedding (eq_univ_of_forall fun v =>
          ⟨by simp [L],(I v).2.1⟩)
   unfold c; rw [←hy];rfl
 · ext u
   change f u < level r ↔ _
   constructor
   · intro j
     obtain ⟨v, rfl⟩ := O _ j.le
     exact mem_image_of_mem _ (mem_ball_zero_iff.mpr ((F v).1.mp j))
   · rintro ⟨v, h, rfl⟩
     exact (F v).1.mpr (mem_ball_zero_iff.mp h)
 · ext u
   change f u = level r ↔ _
   constructor
   · intro j
     obtain ⟨v, rfl⟩ := O _ j.le
     exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr ((F v).2.mp j))
   · rintro ⟨v, h, rfl⟩
     exact (F v).2.mpr (mem_sphere_zero_iff_norm.mp h)
 · let q := r * (Real.sqrt 2)⁻¹
   have j (z : Euclidean n) (m : z ∈ sphere (0 : Euclidean n) 1) : homothety 0 q z = L z := by
     unfold L
     rw [OpenPartialHomeomorph.univBall, dite_eq_left (show 0 < r from pr)]
     change _ = r • ((Real.sqrt (1 + ‖z‖^2))⁻¹ • z) + (0 : Euclidean n)
     simp [homothety, q, mem_sphere_zero_iff_norm.mp m, smul_smul]
     norm_num
   refine ⟨g ∘ homothety 0 q, ((isDiffeomorphism_homothety _ (by unfold q; have : 0 < r := pr;positivity)).injectiveRegularOn _).compWith
      (hy ▸ y') (fun z m => (j z m).symm ▸ (I z).2.1), ?_⟩
   exact fun z m => congrArg g (j z m)

lemma exists_sublevelChart (h : localDim x = n) (a : MorseFunction f) (l : CompactSublevels f)
    (m : ∀ y, f x ≤ f y)
    {t : ℝ} (e : f x < t) {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ s, f x < s ∧ s < t ∧ IsRegularValue f s ∧
       ∃ c : Euclidean n → X, SublevelChart f s c ∧ c 0 = x ∧ range c ⊆ K := by
 obtain ⟨s, d, j, m, c, w, x, e, -⟩ := exists_sublevelChart_in_nhds h a l m e k
 exact ⟨s, d, j, m, c, w, x, e⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def stabilize (f : X → ℝ) (w : X × ℝ) := f w.1 + w.2 ^ 2

variable {x : X} {f : X → ℝ} {s : ℝ}

lemma HasMorseChart.stabilize_h (c : HasMorseChart f x) : HasMorseChart (stabilize f) (x, 0) := by
 obtain ⟨p, q, v, h, e, t⟩ := c
 let a : OrthogonalSplit (Euclidean (q+1)) (Euclidean q) ℝ := orthogonalSplitOfFinrank (by simp)
 let L := ((ContinuousLinearEquiv.refl ℝ (Euclidean p)).prodCongr a.lin).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Euclidean p) (Euclidean q) ℝ).symm
 refine ⟨p, q+1, (Prod.map v id) ∘ L, (RegularAt.lin L _).compWith (by rw [map_zero]; exact h.prodMap (SmoothInverseAt.id _).regularAt), by simp; exact Prod.ext e rfl, ?_⟩
 have w :=
   t.comp_tendsto (show Tendsto (Prod.fst ∘ L) (𝓝 (0 : Euclidean p × Euclidean (q+1))) (𝓝 0) by
     simpa using (continuous_fst.comp L.continuous).tendsto 0)
 filter_upwards [w] with z i
 change f (v (L z).1) + (a.lin z.2).2 ^ 2 = f x + (0 : ℝ)^2 + _
 exact Eq.trans (congrArg (· + (a.lin z.2).2 ^ 2)
      (show f (v (L z).1) = f x + (‖(a.lin z.2).1‖^2 - ‖z.1‖^2) from i))
       (by rw [←a.norm_sq];simp;ring)

lemma MorseFunction.stabilize_smoothAt (a : MorseFunction f) (z : X × ℝ) :
    SmoothAt (stabilize f) z := by
 have := a.smoothAt z.1
 unfold stabilize
 fun_prop

lemma stabilize_s {z} (a : MorseFunction f) (d : CriticalAt (stabilize f) z) :
    CriticalAt f z.1 ∧ z.2 = 0 := by
 rcases z with ⟨x, t⟩
 have := a.smoothAt x
 have c := DFunLike.congr_fun (show ambientDeriv (stabilize f) (x, t) = 0 from d) (0, 1)
 unfold stabilize at c; simp [pow_two, ambientDerivProc, tangentProj_euclidean] at c
 refine ⟨ContinuousLinearMap.ext fun v => ?_, by linarith⟩
 have h := DFunLike.congr_fun (show ambientDeriv (stabilize f) (x, t) = 0 from d) (v, 0)
 unfold stabilize at h; simp [pow_two, ambientDerivProc, tangentProj_euclidean, this.deriv_tangentProj v] at h
 simpa [this.deriv_tangentProj v] using h

lemma MorseFunction.stabilize (a : MorseFunction f) : MorseFunction (stabilize f) := by
 have b (z : X × ℝ) (d : CriticalAt (Surgery.stabilize f) z) : CriticalAt f z.1 ∧ z.2 = 0 := stabilize_s a d
 refine ⟨a.stabilize_smoothAt, ?_, ?_, (a.finite.image fun x => (x, (0 : ℝ))).subset ?_⟩
 · intro z c
   rw [←Prod.eta z, (b z c).2]
   exact (a.chart (b z c).1).stabilize_h
 · intro x p y q d
   refine Prod.ext (a.distinct_values (b x p).1 (b y q).1 ?_) ((b x p).2.trans (b y q).2.symm)
   simpa [Surgery.stabilize, (b x p).2, (b y q).2] using d
 · intro z d
   exact ⟨z.1, (b z d).1, Prod.ext rfl (b z d).2.symm⟩

lemma stabilize_regular (a : MorseFunction f) (b : IsRegularValue f s) :
    IsRegularValue (stabilize f) s := by
    intro z e
    apply surjectiveDeriv_of_not_critical
    intro d
    exact (b z.1 (by simpa [stabilize, (stabilize_s a d).2] using e)).not_critical
      (stabilize_s a d).1

lemma CompactSublevels.stabilize [CompactSpace X] (a : MorseFunction f) :
    CompactSublevels (stabilize f) := by
 intro s
 obtain ⟨t, d⟩ := (isCompact_range a.cont).bddBelow
 let r := |s - t| + 1
 exact (isCompact_univ.prod (isCompact_Icc (a := -r) (b := r))).of_isClosed_subset
   (isClosed_le a.stabilize.cont continuous_const)
   (by
     intro z m
     have b : t ≤ f z.1 := d (mem_range_self _)
     have h : f z.1 + z.2^2 ≤ s := m
     have n := le_abs_self (s-t)
     exact ⟨mem_univ _,show -r ≤ z.2 ∧ z.2 ≤ r from by dsimp [r]; constructor <;> nlinarith⟩)

structure SphereLevelData (f : X → ℝ) (a b : ℝ) (c : Euclidean 4 → X) : Prop where
 dim : HasDimension X 4
 morse : MorseFunction f
 lt : a < b
 regular_lower : IsRegularValue (stabilize f) a
 regular_upper : IsRegularValue (stabilize f) b
 superlevel_chart : SublevelChart (-f) (-b) c
 sublevel_chart : ∃ d : Euclidean 5 → X × ℝ, SublevelChart (stabilize f) a d

theorem exists_sphereLevelData [CompactSpace X] [Nontrivial X] (h : HasDimension X 4)
   (p : IsPreconnected (univ : Set X)) {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ f a b c, SphereLevelData f a b c ∧ c 0 = x ∧ range c ⊆ K := by
 obtain ⟨f, g, s⟩ := exists_morseFunction_with_max p x
 obtain ⟨y, -, m⟩ := isCompact_univ.exists_isMinOn univ_nonempty g.cont.continuousOn
 have q : f y < f x := by
   obtain ⟨z, d⟩ := exists_ne y
   by_contra! e
   exact d (g.unique_min (fun _ => m (mem_univ _)) ((s _).trans e))
 obtain ⟨j, _, h', r, c, l, t, s⟩ :=
   exists_sublevelChart (h x) g.neg (compactSublevels_of_compact g.neg.cont)
    (fun u => show (-f) x ≤ (-f) u from neg_le_neg (s _)) (neg_lt_neg q) k

 have w (u : X × ℝ) : stabilize f (y, 0) ≤ stabilize f u := by
    have i : f y ≤ f u.1 := m (mem_univ _)
    unfold stabilize
    change f y + (0 : ℝ)^2 ≤ _
    linarith [sq_nonneg u.2]
 have u : stabilize f (y,0) < -j := by unfold stabilize;change f y + (0:ℝ)^2 < _;linarith
 obtain ⟨a, _, r', l', d, h'', _⟩ := exists_sublevelChart
    (show localDim (y, (0 : ℝ)) = 5 by rw [localDim_split, localDim_low, h, finrank_self]) g.stabilize
    (CompactSublevels.stabilize g) w u univ_mem
 exact ⟨_, a, -j, c, ⟨h, g, r', l', stabilize_regular g (neg_regular g
         (by simpa)), by simpa, ⟨d, h''⟩⟩, t, s⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

module

public import OAI.Analysis.Calculus.JetBounds.Holder
public import OAI.Analysis.Calculus.JetBounds.CompositionDifference
public import OAI.Analysis.Calculus.JetBounds.Interpolation
public import OAI.Analysis.NormEstimates.Absorption

/-!
# More Hölder jet estimates

* composition and integration
* interpolation
* sharp prices
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace JetBounds

open scoped FastNormed

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {α r A B : ℝ}
variable {f : E → F} {S : Set E}

/-! ### Composition -/

section Comp

variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {P : ℝ} {g : F → G} {T : Set F}

theorem HolderJetOn.comp_zero (hg : HolderJetOn 0 α r g T A)
    (hs : ∀ x ∈ S, ContDiffAt ℝ (0 : ℕ) f x)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ P * dist x y) (hm : MapsTo f S T)
    (hr : 0 < r) (hα : α ∈ Icc (0 : ℝ) 1) (hp : 1 ≤ P) :
    HolderJetOn 0 α r (g ∘ f) S (P * A) := by
  refine .orderZero (fun x hx => (hg.smooth (hm hx)).comp x (hs x hx)) ?_ ?_
  · intro x hx
    exact (hg.norm_le (hm hx)).trans <|
      le_mul_of_one_le_left (hg.nonneg ⟨_, hm hx⟩) hp
  intro x hx y hy
  apply (hg.dist_le hr (hm hx) (hm hy)).trans
  rw [mul_comm P A, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hg.nonneg ⟨_, hm hx⟩)
  apply le_trans _
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hp hα.2) (by positivity))
  rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_div_assoc]
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (hl x hx y hy) hr.le) hα.1

/-- Composition with a Lipschitz map with controlled first derivative. -/
theorem HolderJetOn.comp (hg : HolderJetOn k α r g T A)
    (hf : HolderJetOn (k - 1) α r (_root_.fderiv ℝ f) S P)
    (hs : ∀ x ∈ S, ContDiffAt ℝ k f x)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ P * dist x y) (hm : MapsTo f S T)
    (hr : 0 < r) (hα : α ∈ Icc (0 : ℝ) 1) (hp : 4 ≤ P) (hk : (k : ℝ) ≤ P) :
    HolderJetOn k α r (g ∘ f) S (P ^ (3 * k + 1) * A) := by
  have hp' : 1 ≤ P := hp.trans' (by norm_num)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact .empty
  have hT : T.Nonempty := ⟨_, hm hS.some_mem⟩
  induction k generalizing G A with
  | zero => simpa using hg.comp_zero hs hl hm hr hα hp'
  | succ k ih =>
    have ha := hg.nonneg hT
    push_cast at hk
    have h0 := (hg.order (Nat.zero_le _)).comp_zero
      (fun x hx => (hs x hx).of_le (Nat.cast_le.mpr (Nat.zero_le _))) hl hm hr hα hp'
    have hg' := ih (hg.fderiv hr) (hf.order (Nat.sub_le ..))
      (fun x hx => (hs x hx).of_le (Nat.cast_le.mpr k.le_succ))
      ((le_add_of_nonneg_right zero_le_one).trans hk)
    have hd := hg'.bilin_one (ContinuousLinearMap.compL ℝ E F G)
      (ContinuousLinearMap.norm_compL_le ..) hf
    refine (h0.of_fderiv (hd.congr ?_) (fun x hx => (hg.smooth (hm hx)).comp x (hs x hx))
      hr).weaken ?_
    · intro x hx
      have hz := hs x hx
      filter_upwards [hz.eventually (by simp),
        hz.continuousAt.eventually ((hg.smooth (hm hx)).eventually (by simp))] with y hy hy'
      exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
    · have hp'' : P ≤ P ^ (3 * k + 1) := le_self_pow₀ hp' (by omega)
      apply (add_le_add_left (mul_le_mul_of_nonneg_right hp'' ha) _).trans
      rw [show 3 * k.succ + 1 = 3 * k + 1 + 3 by omega, pow_add _ _ 3]
      calc
        _ = P ^ (3 * k + 1) * (1 + 2 * ((k : ℝ) + 1) * P) * A := by field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ ha
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have sq : 1 ≤ P ^ 2 := one_le_pow₀ hp'
          linarith only [sq, mul_le_mul_of_nonneg_right hp (sq_nonneg P),
            mul_le_mul_of_nonneg_right hk (show 0 ≤ P by positivity)]

theorem HolderJetOn.comp_convex {V : Set E} (hg : HolderJetOn k α r g T A)
    (hf : HolderJetOn (k - 1) α r (_root_.fderiv ℝ f) V P) (hs : ContDiff ℝ ∞ f)
    (hV : Convex ℝ V) (hsub : S ⊆ V) (hm : MapsTo f S T)
    (hr : 0 < r) (hα : α ∈ Icc (0 : ℝ) 1) (hp : 4 ≤ P) (hk : (k : ℝ) ≤ P) :
    HolderJetOn k α r (g ∘ f) S (P ^ (3 * k + 1) * A) := by
  apply hg.comp (hf.subset hsub) (fun x _ => (hs.of_le (nat_le_infty k)).contDiffAt)
    _ hm hr hα hp hk
  intro x hx y hy
  simp only [dist_eq_norm]
  exact hV.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hs.differentiable (by simp) z)
    (fun z hz => hf.norm_le hz) (hsub hy) (hsub hx)

end Comp

/-! ### Integration -/

open _root_.MeasureTheory

theorem HolderJetOn.integral {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {g : T → E → F} {C : T → ℝ}
    (hf : ∀ x ∈ S, IntegralJetAt k μ g f x) (hC : Integrable C μ)
    (hg : ∀ᵐ t ∂μ, HolderJetOn k α r (g t) S (C t)) :
    HolderJetOn k α r f S (∫ t, C t ∂μ) := by
  apply of_djet
  · exact fun x hx => (hf x hx).bound hC (hg.mono fun t ht => ht.jetOn x hx)
  intro hr x hx y hy
  refine ((hf x hx).djet_le (hf y hy)).trans ?_
  rw [← integral_mul_const]
  exact integral_mono_ae ((hf x hx).int_djet (hf y hy)) (hC.mul_const _)
    (hg.mono fun _ ht => ht.djet_le hr hx hy)

/-- Integrate derivative estimates along a path. -/
theorem HolderJetOn.path [CompleteSpace F] (f f' : ℝ → E → F)
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hc : ContDiff ℝ ∞ (Function.uncurry f'))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HolderJetOn k α r (f' t) S A) :
    HolderJetOn k α r (fun y => f 1 y - f 0 y) S A := by
  have eq y : ∫ t in Icc (0 : ℝ) 1, f' t y = f 1 y - f 0 y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t y)
      ((hc.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have ht : SpatialContDiffOn k f' (Icc (0 : ℝ) 1 ×ˢ univ) :=
    cxOn_of_contDiff (hc.of_le (nat_le_infty k))
  simpa [eq] using HolderJetOn.integral
    (fun _ _ => SpatialContDiffOn.integralJetAt (hf := ht) volume isCompact_Icc univ_mem)
    (integrable_const A) ((ae_restrict_mem measurableSet_Icc).mono ha)

/-! ### Order and exponent -/

/-- Interpolate between consecutive orders. -/
theorem JetBoundOn.holder_between (hf : JetBoundOn (k + 1) 1 r f S A) (h : JetBoundOn k 1 r f S B)
    (hS : Convex ℝ S) (hr : 0 < r) (ha : α ∈ Icc (0 : ℝ) 1) :
    HolderJetOn k α r f S ((((k : ℝ) + 1) * A) ^ α * (2 * B) ^ (1 - α)) := by
  rw [mul_comm]
  apply HolderJetOn.of_djet
  · intro x hx
    refine ⟨(h x hx).smooth, le_geom_mean ha.1 ha.2 (jetNorm_nonneg ..) ?_ ?_⟩
    · exact (h x hx).le.trans (le_mul_of_one_le_left (h x hx).nonneg one_le_two)
    · exact (hf.order (Nat.le_succ k) x hx).le.trans
        (le_mul_of_one_le_left (hf x hx).nonneg (by simp))
  · intro _ x hx y hy
    have := (hf x hx).nonneg
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    apply le_geom_mean ha.1 ha.2 (djet_nonneg ..)
    · rw [two_mul]
      exact djet_le_add.trans (add_le_add (h x hx).le (h y hy).le)
    · convert (hf.subset (hS.segment_subset hy hx)).djet_mean hr using 1
      rw [max_self, Real.rpow_one]
      ring

/-- Plain control with one more derivative implies Hölder. -/
theorem JetBoundOn.holder (hf : JetBoundOn (k + 1) 1 r f S A) (hS : Convex ℝ S)
    (hα : α ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    HolderJetOn k α r f S ((k + 2 : ℝ) * A) := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · exact .empty
  have ha := hf.nonneg h
  refine (hf.holder_between (hf.order k.le_succ) hS hr hα).weaken ?_
  apply le_trans _ (geom_mean_self hα.1 hα.2 (by positivity)).le
  rw [mul_comm]
  exact geom_mean_mono hα.1 hα.2 (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (by simp) ha) (mul_le_mul_of_nonneg_right (by simp) ha)

/-- Raise Hölder order with the derivative and just a value bound. -/
theorem HolderJetOn.of_fderiv_value (hf : HolderJetOn k α r (_root_.fderiv ℝ f) S B)
    (h : ∀ x ∈ S, ‖f x‖ ≤ A) (hs : ContDiff ℝ ∞ f)
    (hS : Convex ℝ S) (hα : α ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    HolderJetOn (k + 1) α r f S (2 * A + 3 * r * B) := by
  have h0 : JetBoundOn 1 1 r f S (A + r * B) := by
    intro x hx
    apply (((hf.order (Nat.zero_le k)).jetOn x hx).of_fderiv
      (hs.of_le (nat_le_infty _)).contDiffAt).weaken
    rw [max_eq_right hr.le]
    exact add_le_add_left (h x hx) _
  apply ((JetBoundOn.holder (k := 0) h0 hS hα hr).of_fderiv hf
    (fun _ _ => (hs.of_le (nat_le_infty _)).contDiffAt) hr).weaken
  push_cast
  exact le_of_eq (by ring)

/-! ### Local interpolation between value and fractional order

Apply the general jet interpolation from values + oscillation of the top
derivative, and optimize. Even at top integer order we get a gain.
-/

open Metric

variable {ε : ℝ} {i : ℕ} {x : E}

def holderInterpCost (k : ℕ) : ℝ := interpCost 1 ^ k

theorem one_le_holderInterpCost (k : ℕ) : 1 ≤ holderInterpCost k :=
  one_le_pow₀ (one_le_interpCost 1)

/-- Fixed-scale version of `Calculus.JetBounds.HolderJetOn.interp`. -/
theorem HolderJetOn.interp_scale (hf : HolderJetOn k α r f (closedBall x r) A)
    (hr : 0 < r) (ha : 0 ≤ α)
    (hlo : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hδε : δ ^ ((k : ℝ) + α) * A ≤ ε) :
    JetBoundAt k 1 (δ * r) f x (holderInterpCost k * ε) := by
  have sub : closedBall x (δ * r) ⊆ closedBall x r :=
    closedBall_subset_closedBall (mul_le_of_le_one_left hr.le hδ')
  refine JetBoundAt.of_osc (mul_pos hδ hr) sub (fun _ => hf.smooth) hlo fun y hy z hz hyz => ?_
  have hA := hf.nonneg ⟨_, hy⟩
  rw [jetWeight_mul hδ.le, mul_assoc]
  refine le_trans ?_ (hδε.trans (le_mul_of_one_le_left
    ((norm_nonneg _).trans (hlo _ hy)) one_le_two))
  rw [Real.rpow_add hδ, Real.rpow_natCast, mul_assoc, mul_comm (δ ^ α)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ((term_le_djet le_rfl).trans (hf.djet_le hr hy hz)).trans
  gcongr
  exact (div_le_iff₀ hr).mpr hyz

/-- Interpolate C^(k+α) on a ball with a sup bound to get C^i at center, for i ≤ k.
Can choose θ = i/(k+α) (in particular k/(k+α) < 1). -/
theorem HolderJetOn.interp (hf : HolderJetOn k α r f (closedBall x r) A)
    (hr : 0 < r) (ha : 0 < α) (hlo : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hik : i ≤ k) (hi : (i : ℝ) ≤ θ * (k + α)) :
    JetBoundAt i 1 r f x (holderInterpCost k * (ε ^ (1 - θ) * A ^ θ)) :=
  hf.jetOn.interp_of_scale hr hlo hθ hθ' hik hi (hf.interp_scale hr ha.le hlo)

/-! ### Sharp prices -/

variable {σ : ℝ}

theorem JetBoundAt.priceTest : AbsorptionTest (JetBoundAt k σ r f x) where
  mono := JetBoundAt.weaken
  of_gt h := ⟨(h _ (lt_add_one _)).smooth,
    le_of_forall_gt_imp_ge_of_dense fun _ hb => (h _ hb).le⟩

theorem JetBoundOn.priceTest : AbsorptionTest (JetBoundOn k σ r f S) :=
  .all fun _ => .all fun _ => JetBoundAt.priceTest

theorem HolderJetOn.priceTest : AbsorptionTest (HolderJetOn k α r f S) where
  mono := HolderJetOn.weaken
  of_gt h := ⟨JetBoundOn.priceTest.of_gt fun _ hb => (h _ hb).jetOn, fun hr _ hx _ hy =>
    (JetBoundAt.priceTest.scaleRight (by positivity)).of_gt fun _ hb => (h _ hb).sub_le hr _ hx _ hy⟩

end JetBounds

end

end OAI.Analysis.Calculus

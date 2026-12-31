module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Carrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linear identities for ribbon operators

Deterministic linearity, locality, angular periodicity and means.
See also `Ribbon.Carrier` for interpretation with phase-covariant derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

public noncomputable section

namespace Ribbon
open Extensions

open _root_.Filter MeasureTheory
open scoped Topology

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Axes V ι]

/-- Linear combinations of partials of order ≤ 2 at a point. -/
inductive Local2 (x : V) : ((V → E) → F) → Prop
  | term (w : List ι) (hw : w.length ≤ 2) (L : E →L[ℝ] F) :
      Local2 x (fun f ↦ L (pds w f x))
  | add {A B} (h : Local2 x A) (g : Local2 x B) :
      Local2 x (fun f ↦ A f + B f)

namespace Local2
variable {x : V} {A : (V → E) → F} {f g : V → E}

lemma zero : Local2 x (fun _ : V → E ↦ (0 : F)) := term [] (by simp) 0

lemma val : Local2 x (fun f : V → E ↦ f x) :=
  term [] (by simp) (.id ℝ E)

lemma first (i : ι) : Local2 x (fun f : V → E ↦ pd i f x) :=
  term [i] (by simp) (.id ℝ E)

lemma second (i j : ι) : Local2 x (fun f : V → E ↦ pd i (pd j f) x) :=
  term [i, j] (by simp) (.id ℝ E)

lemma map (h : Local2 x A) (L : F →L[ℝ] G) : Local2 x (fun f ↦ L (A f)) := by
  induction h with
  | term w hw M => exact term w hw (L.comp M)
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh

lemma smul (h : Local2 x A) (c : ℝ) : Local2 x (fun f ↦ c • A f) :=
  h.map (c • .id ℝ F)

lemma sum {κ : Type} {A : κ → (V → E) → F} (s : Finset κ)
    (h : ∀ i, Local2 x (A i)) : Local2 x (fun f ↦ ∑ i ∈ s, A i f) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (Local2 x) (fun _ _ ↦ add) zero fun i _ ↦ h i

lemma congr (h : Local2 x A) (he : f =ᶠ[𝓝 x] g) : A f = A g := by
  induction h with
  | term w _ L => exact congrArg L (pds_congr w he)
  | add _ _ ih jh => exact congrArg₂ _ ih jh

lemma on_add (h : Local2 x A) (hf : CAt 2 f x) (hg : CAt 2 g x) :
    A (fun y ↦ f y + g y) = A f + A g := by
  induction h with
  | term w hw L =>
    have : (w.length : ℕ∞) ≤ 2 := by exact_mod_cast hw
    dsimp only
    rw [pds_add w (hf.lower this) (hg.lower this), map_add]
  | add _ _ ih jh => dsimp only; rw [ih, jh, add_add_add_comm]

lemma on_sub (h : Local2 x A) (hf : CAt 2 f x) (hg : CAt 2 g x) :
    A (fun y ↦ f y - g y) = A f - A g := by
  rw [eq_sub_iff_add_eq, ← h.on_add (hf.sub hg) hg]
  simp

lemma on_zero (h : Local2 x A) : A (fun _ ↦ 0) = 0 := by
  simpa only [sub_self] using h.on_sub (.const 0) (.const 0)

lemma on_smul (h : Local2 x A) (c : ℝ) :
    A (fun y ↦ c • f y) = c • A f := /-impl-/ by
  change A (c • f) = _
  induction h with
  | term => simp only [pds_const_real_smul, Pi.smul_apply, map_smul]
  | add _ _ ih jh => dsimp only; rw [ih, jh, smul_add]

lemma on_sum {κ : Type} (h : Local2 x A) {f : κ → V → E} (s : Finset κ)
    (hf : ∀ i ∈ s, CAt 2 (f i) x) :
    A (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, A (f i) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact map_sum_on (fun g ↦ CAt 2 g x) A (fun h ↦ h.add) (CAt.const _) h.on_add hf

lemma through {α : Type} [MeasurableSpace α] [CompleteSpace E] [CompleteSpace F]
    (h : Local2 x A) {f : V → α → E} {μ : Measure α} (hf : IntJet 2 μ f x) :
    HasIntegral μ (fun y ↦ A (fun v ↦ f v y)) (A (fun v ↦ ∫ y, f v y ∂μ)) := by
  induction h with
  | term w hw L =>
    have : (w.length : ℕ∞) ≤ 2 := by exact_mod_cast hw
    exact HasIntegral.clm L ⟨hf.int w this, (hf.pds w this).symm⟩
  | add _ _ i j => exact i.add j

lemma through_interval [Finite ι] [CompleteSpace E] [CompleteSpace F]
    (h : Local2 x A) {f : V → ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, CAt 2 (Function.uncurry f) (x, t)) :
    A (fun v ↦ ∫ t in a..b, f v t) = ∫ t in a..b, A (fun v ↦ f v t) := /-impl-/ by
  have hi := intJet_compact (μ := volume) isCompact_uIcc hf
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, Set.uIoc,
    ← integral_Icc_eq_integral_Ioc, h.on_smul]
  exact congrArg (_ • ·) (h.through hi).eq.symm

end Local2
end

open scoped Real in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.Per.pd {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Axes V ι]
    {f : V × ℝ → E} (hp : Cyc.Per f) (i : ι ⊕ Unit) : Cyc.Per (pd i f) := /-impl-/ by
  have h : Function.Periodic f (0, 2*π) := by
    rintro ⟨y, θ⟩
    simpa only [Prod.mk_add_mk, add_zero] using hp y θ
  intro x ψ
  simpa only [Prod.mk_add_mk, add_zero] using h.pd i (x, ψ)

namespace Lin
variable (L : Lin E) {f g : X 4 → E} {x : X 4}

lemma local2 (x : X 4) : Local2 x (fun f ↦ L.apply f x) := by
  unfold apply
  refine .add (.add ?_ ?_) (.map .val _)
  · exact .sum _ fun i ↦ .sum _ fun j ↦ .smul (.second i j) _
  · exact .sum _ fun i ↦ .map (.first i) _

lemma apply_congr (h : f =ᶠ[𝓝 x] g) :
    L.apply f x = L.apply g x := (L.local2 x).congr h

lemma apply_zero (x : X 4) : L.apply (fun _ ↦ 0) x = 0 :=
  (L.local2 x).on_zero

lemma apply_add (hf : CAt 2 f x) (hg : CAt 2 g x) :
    L.apply (fun y ↦ f y + g y) x = L.apply f x + L.apply g x :=
  (L.local2 x).on_add hf hg

lemma apply_sub (hf : CAt 2 f x) (hg : CAt 2 g x) :
    L.apply (fun y ↦ f y - g y) x = L.apply f x - L.apply g x :=
  (L.local2 x).on_sub hf hg

lemma apply_smul (c : ℝ) :
    L.apply (fun y ↦ c • f y) x = c • L.apply f x :=
  (L.local2 x).on_smul c

end Lin

namespace Lead
variable (H : Lead E) (s : Span) {f g : X 4 × ℝ → E} {x : X 4 × ℝ}

lemma local2 (x : X 4 × ℝ) : Local2 x (fun f ↦ H.apply s f x) := by
  unfold apply
  dsimp only
  refine .add (.add (.smul ?_ _) (.smul ?_ _)) (.smul (.second _ _) _)
  · exact .add (.add (.second _ _) (.sum _ fun i ↦ .smul (.second _ _) _)) (.map (.first _) _)
  · exact .sum _ fun i ↦ .sum _ fun j ↦ .smul (.second _ _) _

lemma apply_congr (h : f =ᶠ[𝓝 x] g) :
    H.apply s f x = H.apply s g x := (H.local2 s x).congr h

lemma apply_zero (x : X 4 × ℝ) : H.apply s (fun _ ↦ 0) x = 0 :=
  (H.local2 s x).on_zero

lemma apply_add (hf : CAt 2 f x) (hg : CAt 2 g x) :
    H.apply s (fun y ↦ f y + g y) x = H.apply s f x + H.apply s g x :=
  (H.local2 s x).on_add hf hg

lemma apply_sub (hf : CAt 2 f x) (hg : CAt 2 g x) :
    H.apply s (fun y ↦ f y - g y) x = H.apply s f x - H.apply s g x :=
  (H.local2 s x).on_sub hf hg

lemma apply_smul (c : ℝ) :
    H.apply s (fun y ↦ c • f y) x = c • H.apply s f x :=
  (H.local2 s x).on_smul c

end Lead

namespace Lin

variable (L : Lin E) (s : Span) {f g : X 4 × ℝ → E} {z : X 4 × ℝ}

open Ribbon.Inner -- internal

lemma circle_congr (h : f =ᶠ[𝓝 z] g) : L.circle s f z = L.circle s g z := /-impl-/ by
  simp only [circle_apply_eval]
  exact L.apply_congr (h.comp_tendsto (phase_tendsto s z))

lemma circle_zero (z : X 4 × ℝ) : L.circle s (fun _ ↦ 0) z = 0 := L.apply_zero _

lemma circle_add (hf : CAt 2 f z) (hg : CAt 2 g z) :
    L.circle s (fun y ↦ f y + g y) z = L.circle s f z + L.circle s g z := /-impl-/ by
  simp only [circle_apply_eval]
  exact L.apply_add (cat_eval s hf) (cat_eval s hg)

lemma circle_sub (hf : CAt 2 f z) (hg : CAt 2 g z) :
    L.circle s (fun y ↦ f y - g y) z = L.circle s f z - L.circle s g z := /-impl-/ by
  simp only [circle_apply_eval]
  exact L.apply_sub (cat_eval s hf) (cat_eval s hg)

lemma circle_smul (c : ℝ) :
    L.circle s (fun y ↦ c • f y) z = c • L.circle s f z :=
  L.apply_smul c

lemma per_circle (hp : Cyc.Per f) : Cyc.Per (L.circle s f) := by
  intro x ψ
  unfold circle
  dsimp only
  simp only [add_right_comm ψ (2 * Real.pi), hp _ _]

open scoped Real

/-- Averaging removes all phase derivatives. Easy directly by slicing. -/
lemma mean_circle [CompleteSpace E] (hp : Cyc.Per f) (x : X 4)
    (hf : ∀ ψ, CAt 2 f (x, ψ)) :
    Cyc.mean (L.circle s f) x = L.apply (Cyc.mean f) x := /-impl-/ by
  let g (y : X 4) (ψ : ℝ) := f (y, ψ + (y 0 - x 0) / s.lam)
  have he : Cyc.mean f = fun y ↦ (2*π)⁻¹ • ∫ ψ in 0..2*π, g y ψ := by
    funext y
    rw [← Cyc.mean_shift (hp.at_x y) ((y 0 - x 0) / s.lam), Cyc.mean]
    simp only [g, add_comm ((y 0 - x 0) / s.lam)]
  rw [he, L.apply_smul, (L.local2 x).through_interval]
  · rfl
  · exact fun _ _ ↦ CAt.chain (g := f)
      (f := fun z : X 4 × ℝ ↦ (z.1, z.2+(z.1 0 - x 0)/s.lam))
      (hf _) (by simp only [CAt, div_eq_mul_inv]; fun_prop)

/-- Collect the phase derivatives. -/
lemma circle_eq (hf : CAt 2 f z) (ha : (L.a z.1).Symm) :
    L.circle s f z =
      (∑ i, ∑ j, L.a z.1 i j • pd (.inl i) (pd (.inl j) f) z) +
      ((∑ i, L.b z.1 i (pd (.inl i) f z)) + L.c z.1 (f z)) +
      s.lam⁻¹ • ((2 : ℝ) • (∑ i, L.a z.1 i 0 • pd (.inl i) (pd (.inr ()) f) z)
        + L.b z.1 0 (pd (.inr ()) f z)) +
      (L.a z.1 0 0 / s.lam^2) • pd (.inr ()) (pd (.inr ()) f) z := /-impl-/ by
  rw [lin_circle s L hf]
  have hd := fun i ↦ (hf.pd i (by decide)).diff1
  have step (i j) : pd i (cov s j f) z =
      pd i (pd (.inl j) f) z + ξ s j • pd i (pd (.inr ()) f) z := by
    unfold cov
    rw [pd_add _ (hd _), pd_smul _ (differentiableAt_const _) (hd _),
      pd_const, zero_smul, zero_add]
    exact (differentiableAt_const _).smul (hd _)
  simp only [cov.eq_def (E := E) _ _ _ z, step, pd_comm (.inr ()) (.inl _) hf]
  simp only [smul_add, map_add, map_smul, Finset.sum_add_distrib]
  -- Collect ξ contributions (supported only at index 0).
  have hsum (g : Fin 4 → E) : (∑ i, ξ s i • g i) = s.lam⁻¹ • g 0 := by
    simp [ξ, Pi.single_apply]
  have swap (i j k) (y : E) : L.a z.1 i j • ξ s k • y =
      ξ s k • L.a z.1 i j • y := smul_comm _ _ _
  simp only [swap, ← Finset.smul_sum, hsum]
  -- Use symmetry to combine the mixed terms.
  have he (v w : ℝ) : v / w^2 = w⁻¹ * (w⁻¹ * v) := by
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  simp only [ha 0, he, mul_smul, two_smul, smul_add]
  abel

end Lin

namespace Lead

/-- Project system, keeping the off-block coupling explicit. -/
lemma apply_block (H : Lead E) (s : Span) (pr : E →L[ℝ] F) (inj : F →L[ℝ] E)
    {f : X 4 × ℝ → E} {z : X 4 × ℝ} (hf : CAt 2 f z) :
    pr (H.apply s f z) =
      (H.block pr inj).apply s (fun y ↦ pr (f y)) z +
      (2 * H.a (axisKey z.1) / s.lam) •
        pr (H.D (axisKey z.1) (pd (.inr ()) f z - inj (pr (pd (.inr ()) f z)))) := /-impl-/ by
  have h2 (i j) : pd i (pd j (fun y ↦ pr (f y))) z = pr (pd i (pd j f) z) :=
    pds_clm pr [i, j] hf
  simp only [apply, block, ContinuousLinearMap.comp_apply, h2, pd_clm _ _ (hf.diff (by decide)),
    map_add, map_smul, map_sum, map_sub]
  simp only [smul_add, smul_sub]
  abel

lemma per_apply (H : Lead E) (s : Span) {f : X 4 × ℝ → E} (hp : Cyc.Per f) :
    Cyc.Per (H.apply s f) := /-impl-/ by
  intro x ψ
  have h1 i := hp.pd i x ψ
  have h2 i j := (hp.pd j).pd i x ψ
  simp only [apply, h1, h2]

end Lead
end Ribbon

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module

public import OAI.MathematicalPhysics.NewtonianGravity.Ultra
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.MathematicalPhysics.NewtonianGravity.UltraJets
import OAI.MathematicalPhysics.NewtonianGravity.UMonad
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coarse inverse and implicit function theorems

In an ultrapower, with a coarsening of the natural valuation as in `Ultra`. We assume
this valuation is nontrivial (`SmallGauge`: there exist nonzero infinitesimals). We work
with good internal maps at unit weight and `2 ≤ k`: on the monad of the basepoint
(points at infinitesimal distance), through each finite order ≤ k we have smoothness
and bounded jets (in the valuation). Spaces in both theorems are Banach.

* `Good.inverse`, `Good.inverse_id`: internal inverse on monads at a bounded basepoint.
* `Good.implicit`, `Good.implicit_self`, `Good.implicit_id`: solve uniquely for the second
  variable on monads, assuming it starts at a bounded value and residual is infinitesimal.
* In both cases the unknown-to-output derivative must be injective modulo infinitesimals,
  in equal finite dimensions (parameter needn't be finite dimensional). Instead, in
  `_id` variants we assume it is the identity
  modulo infinitesimals (no finite dimensionality needed). Solution maps are good to
  the same order.

Proof of inverse theorem: after normalizing we have derivative near the identity on
the whole monad (use bounded second derivatives). By overspill, on some genuine ball
of radius a unit in the valuation, we can bound its deviation from identity by 1/2.
Hence a quantitative inverse; bound higher derivatives inductively using the inversion
formula for the first derivative and the jet calculus (`UltraJets`). For implicit
functions include the parameter itself in the map to be inverted.

Analogues in other settings, also with implicit differentiation bootstraps:
`ImplicitConv`, `ImplicitEst`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-! ### Quantitative local inversion near identity -/

section

open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem equiv_near [Nontrivial E] (A : E →L[ℝ] E)
    (h : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A := by
  refine ⟨ContinuousLinearEquiv.ofUnit (Units.ofNearby 1 A ?_), by rfl⟩
  rw [inv_one, Units.val_one, norm_one, inv_one]
  exact lt_of_le_of_lt h (by norm_num)

/-- Local inverse with controlled error, as smooth as the original pointwise. -/
theorem inverse_near_identity {f : E → E} {x : E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖z - x‖ < r → DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ i : E → E, (∀ z, ‖z - x‖ < r → i (f z) = z) ∧
      ∀ y, ‖y - f x‖ < r / 4 → f (i y) = y ∧ ‖i y - x‖ ≤ 2 * ‖y - f x‖ ∧
        fderiv ℝ i y = (fderiv ℝ f (i y)).inverse ∧
        ∀ k, ContDiffAt ℝ k f (i y) → ContDiffAt ℝ k i y := by
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨id, fun _ _ => h.elim .., fun y _ => ⟨h.elim .., ?_, ?_, fun _ _ => contDiffAt_id⟩⟩
    · rw [h.elim (id y - x) 0, norm_zero]
      positivity
    · ext; apply h.elim
  simp only [← dist_eq_norm _ x, ← mem_ball] at hf
  let I := ContinuousLinearEquiv.refl ℝ E
  let c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hu : ApproximatesLinearOn f (I : E →L[ℝ] E) (ball x r) c := fun _ hs _ ht =>
    (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le'
      (fun z h => (hf z h).1) (fun z h => (hf z h).2) ht hs
  have hN : ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ = 1 :=
    inv_eq_one.mpr (Subtype.ext ContinuousLinearMap.norm_id)
  have hc : c < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rw [hN]
    exact show (1 : ℝ) / 2 < 1 from by norm_num
  let g := hu.toOpenPartialHomeomorph _ _ (.inr hc) isOpen_ball
  refine ⟨g.symm, fun z hz => g.left_inv (show z ∈ ball x r from ?_), fun y hy => ?_⟩
  · rwa [mem_ball, dist_eq_norm]
  have hyt : y ∈ g.target := by
    apply hu.closedBall_subset_target (.inr hc) isOpen_ball (half_pos hr).le
      (closedBall_subset_ball (half_lt_self hr))
    rw [mem_closedBall, dist_eq_norm, hN, NNReal.coe_one]
    change _ ≤ (1 - (1 : ℝ) / 2) * (r / 2)
    linarith only [hy]
  have hys : g.symm y ∈ ball x r := g.map_target hyt
  have he : f (g.symm y) = y := g.right_inv hyt
  obtain ⟨e, hD⟩ := equiv_near _ (hf _ hys).2
  have he' : HasFDerivAt g (e : E →L[ℝ] E) (g.symm y) := by
    rw [hD]
    exact (hf _ hys).1.hasFDerivAt
  refine ⟨he, ?_, ?_, fun _ => g.contDiffAt_symm hyt he'⟩
  · have h1 := hu _ hys _ (mem_ball_self hr)
    rw [he] at h1
    change ‖y - f x - (g.symm y - x)‖ ≤ 1 / 2 * _ at h1
    rw [norm_sub_rev] at h1
    linarith only [h1, norm_sub_norm_le (g.symm y - x) (y - f x)]
  · rw [← hD, ContinuousLinearMap.inverse_equiv]
    exact (g.hasFDerivAt_symm hyt he').fderiv

end

open Ul
open scoped Gauge

variable [World] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {g : Gauge (Ul ℝ)} {k : ℕ∞}

/-! ### Hyper linear maps -/

private theorem test_vector {A : Ul (E →L[ℝ] F)} :
    ∃ v, un v ≤ 1 ∧ un A / 2 ≤ un (uclm A v) := by
  revert A
  transfer
  intro A
  rcases (norm_nonneg A).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  obtain ⟨v, hv, hv'⟩ := A.exists_lt_apply_of_lt_opNorm (half_lt_self h)
  exact ⟨v, hv.le, hv'.le⟩

/-- If every direction satisfies a linear estimate, so does the operator norm. -/
theorem uop_bound {A : Ul (E →L[ℝ] F)} {w : Ul ℝ}
    (h : ∀ v, un (uclm A v) ≼⟦g⟧ w * un v) : un A ≼⟦g⟧ w := by
  obtain ⟨v, hv⟩ := test_vector (A := A)
  trop [hv, h v]

/-- Directional test for infinitesimal operator norm (relative to a weight). -/
theorem uop_small {A : Ul (E →L[ℝ] F)} {w : Ul ℝ}
    (h : ∀ v, un v ≼⟦g⟧ 1 → un (uclm A v) ≺⟦g⟧ w) : un A ≺⟦g⟧ w := by
  obtain ⟨v, hv⟩ := test_vector (A := A)
  trop [hv, h v]

namespace ULower
variable {A : Ul (E →L[ℝ] F)} {a : Ul ℝ}

theorem estimate
    (h : ∀ v, un v ≼⟦g⟧ 1 → un (uclm A v) ≺⟦g⟧ a → un v ≺⟦g⟧ 1) (v) :
    a * un v ≼⟦g⟧ un (uclm A v) := by
  specialize h ((un v)⁻¹ • v)
  rw [uclm_smul_input] at h
  trop [h]

variable [FiniteDimensional ℝ F]

omit [World] in
private theorem inverse_real {A : E →L[ℝ] F}
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ v, A v = 0 → v = 0) :
    ∃ B : F →L[ℝ] E, (∀ v, B (A v) = v) ∧ ∀ w, A (B w) = w := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap
    ((injective_iff_map_eq_zero A).mpr h) hd
  exact ⟨e.symm.toLinearMap.toContinuousLinearMap, e.left_inv, e.right_inv⟩

/-- Coarse lower bound implies invertibility with a bound on the inverse
(in finite dimensions). -/
theorem inverse
    (h : ∀ v, un v ≼⟦g⟧ 1 → un (uclm A v) ≺⟦g⟧ a → un v ≺⟦g⟧ 1)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) (ha : a ≠ 0) :
    ∃ B : Ul (F →L[ℝ] E),
      (∀ v, uclm B (uclm A v) = v) ∧ (∀ w, uclm A (uclm B w) = w) ∧
      un B ≼⟦g⟧ a⁻¹ := by
  have inj (v) (hv : uclm A v = 0) : v = 0 := by
    have hm := estimate h v
    rw [hv] at hm
    apply un_eq_zero.mp
    trop [hm, ha]
  obtain ⟨B, hl, hr⟩ : ∃ B : Ul (F →L[ℝ] E),
      (∀ v, uclm B (uclm A v) = v) ∧ (∀ w, uclm A (uclm B w) = w) := by
    transfer [inj]
    exact inverse_real hd
  refine ⟨B, hl, hr, uop_bound fun w => ?_⟩
  have hm := estimate h (uclm B w)
  rw [hr] at hm
  trop [hm, ha]

end ULower

/-! ### Inverse function theorem -/

/-- Internal inverse on monads, itself good. -/
structure UInverse (g : Gauge (Ul ℝ)) (k : ℕ∞) (f : Ul E → Ul F) (x : Ul E)
    (i : Ul F → Ul E) : Prop where
  good : Good g k i (f x) 1
  right {y} : un (y - f x) ≺⟦g⟧ 1 → f (i y) = y
  left {z} : un (z - x) ≺⟦g⟧ 1 → i (f z) = z
  near {y} : un (y - f x) ≺⟦g⟧ 1 → un (i y - x) ≺⟦g⟧ 1

/-- To bootstrap jet bounds on a regular map from a zeroth-order bound, it suffices
for bounds through each lower order to imply bounds of that order on the derivative. -/
theorem Jets.bootstrap {f : Ul E → Ul F} {x : Ul E} {w}
    (hf : UCont k f x) (hv : un (f x) ≼⟦g⟧ w)
    (hd : ∀ j : ℕ, j + 1 ≤ k → Jets g j f x w → Jets g j (ufderiv f) x w) :
    Jets g k f x w := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine ⟨hf, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero =>
      have : un (uiterated 0 f x) = un (f x) := by transfer; exact norm_iteratedFDeriv_zero
      rwa [this]
    | succ n =>
      have hnk : n + 1 ≤ k := by simpa using hn
      have hnk' : (n : ℕ∞) ≤ k := le_trans le_self_add hnk
      have : un (uiterated n.succ f x) = un (uiterated n (ufderiv f) x) := by
        transfer
        exact norm_iteratedFDeriv_fderiv.symm
      rw [this]
      refine (hd n hnk ⟨hf.of_le hnk', fun m hm => ih _ ?_ (hm.trans hnk')⟩).bound _ le_rfl
      exact Nat.lt_succ_of_le (by exact_mod_cast hm)

section
variable [CompleteSpace E] {f : Ul E → Ul E} {x : Ul E}
local notation "uId" => std (ContinuousLinearMap.id ℝ E)
local notation "invL" => std (ContinuousLinearMap.inverse : (E →L[ℝ] E) → _)

private theorem inverse_good (hf : Good g k f x 1) (hg : SmallGauge g)
    (hx : un x ≼⟦g⟧ 1)
    (hid : ∀ z, un (z - x) ≺⟦g⟧ 1 → un (ufderiv f z - uId) ≺⟦g⟧ 1)
    {i : Ul E → Ul E} (hi : ∀ y, un (y - f x) ≺⟦g⟧ 1 →
      un (i y - x) ≺⟦g⟧ 1 ∧ UCont k i y ∧ ufderiv i y = invL (ufderiv f (i y))) :
    Good g k i (f x) 1 := by
  intro y hy
  obtain ⟨hn, hc, -⟩ := hi y hy
  have he : i y = i y - x + x := (sub_add_cancel ..).symm
  refine Jets.bootstrap hc (by rw [he]; trop [hn, hx]) fun j hj hji => ?_
  have hiL : Good g j invL uId 1 :=
    Good.std (contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ E))
  refine ((hji.post (hf.fderiv hj hn)).post (hiL (hid _ hn))).congr hg
    (internal_ufderiv i) fun y' hy' => (hi y' ?_).2.2
  rw [← sub_add_sub_cancel _ y]
  trop [hy', hy]

private def smoothPass (f i : E → E) (y : E) :=
  ∀ j, ContDiffAt ℝ j f (i y) → ContDiffAt ℝ j i y

omit [CompleteSpace E] in
private theorem pass_ucont {p i : Ul (E → E)} {y} (h : std smoothPass p i y)
    (hp : UCont k p (i y)) : UCont k i y := by
  refine ⟨⟨i, rfl⟩, fun j hj => ?_⟩
  transfer [h, hp.cont j hj]
  exact fun h => h _

private theorem inverse_on_monad (hf : Good g k f x 1) (hg : SmallGauge g)
    (hx : un x ≼⟦g⟧ 1) (hk : 1 ≤ k)
    (hid : ∀ z, un (z - x) ≺⟦g⟧ 1 → un (ufderiv f z - uId) ≺⟦g⟧ 1) :
    ∃ i, UInverse g k f x i := by
  obtain ⟨p, rfl⟩ := hf.internal
  let P := pred fun z => udifferentiable p z ∧ un (ufderiv p z - uId) ≤ 1 / 2
  have hP (z) : (P z : Prop) ↔ udifferentiable p z ∧ un (ufderiv p z - uId) ≤ 1 / 2 := by
    unfold P; transfer; rfl
  obtain ⟨r, hr, hr', hball⟩ := hg.overspill_ball P fun z hz =>
    (hP z).mpr ⟨(hf hz).ucont.differentiable hk, by trop [hid z hz]⟩
  simp only [hP] at hball
  obtain ⟨i, hl, ht⟩ : ∃ i : Ul (E → E), (∀ z, un (z - x) < r → i (p z) = z) ∧
      ∀ y, un (y - p x) < r / 4 → p (i y) = y ∧ un (i y - x) ≤ 2 * un (y - p x) ∧
        ufderiv i y = invL (ufderiv p (i y)) ∧ std smoothPass p i y := by
    transfer [hr, hball]
    exact inverse_near_identity
  have hin (y) (hy : un (y - p x) ≺⟦g⟧ 1) : un (y - p x) < r / 4 := by trop [hy, hr, hr']
  have hn (y) (hy : un (y - p x) ≺⟦g⟧ 1) : un (i y - x) ≺⟦g⟧ 1 := by
    trop [(ht _ (hin y hy)).2.1, hy]
  refine ⟨i, inverse_good hf hg hx hid ?_, fun hy => (ht _ (hin _ hy)).1,
    fun hz => hl _ (by trop [hz, hr, hr']), fun hy => hn _ hy⟩
  intro y hy
  obtain ⟨-, -, hd, hc⟩ := ht _ (hin y hy)
  exact ⟨hn y hy, pass_ucont hc (hf (hn y hy)).ucont, hd⟩

/-- Inverse on monads assuming the derivative is near the identity. -/
theorem Good.inverse_id
    (hf : Good g k f x 1) (hg : SmallGauge g) (hk : 2 ≤ k)
    (hx : un x ≼⟦g⟧ 1)
    (hl : ∀ v, un v ≼⟦g⟧ 1 → un (ud f x v - v) ≺⟦g⟧ 1) :
    ∃ i, UInverse g k f x i := by
  have he : un (ufderiv f x - uId) ≺⟦g⟧ 1 := by
    refine uop_small fun v hv => ?_
    have hm (L : Ul (E →L[ℝ] E)) : uclm (L - uId) v = uclm L v - v := by transfer; rfl
    rw [hm]
    exact hl v hv
  refine inverse_on_monad hf hg hx (le_trans (by decide) hk) fun z hz => ?_
  have hd : Good g 1 (ufderiv f) x 1 := hf.fderiv hk
  rw [← sub_add_sub_cancel _ (ufderiv f x)]
  trop [he, hd.close le_rfl one_ne_zero hz]

end

theorem Good.post_uclm_unit {f : Ul E → Ul F} {x} {L : Ul (F →L[ℝ] G)}
    (hf : Good g k f x 1) (hL : un L ≼⟦g⟧ 1) :
    Good g k (fun z => uclm L (f z)) x 1 :=
  ((Good.const L).uclm hf).mono (by simpa only [mul_one] using hL)

theorem ud_comp_uclm {f : Ul E → Ul F} {x}
    (hf : UCont 1 f x) (L : Ul (F →L[ℝ] G)) (v) :
    ud (fun z => uclm L (f z)) x v = uclm L (ud f x v) := by
  have : uclm (0 : Ul (F →L[ℝ] G)) (f x) = 0 := by transfer; rfl
  rw [ud_uclm (UCont.const _) hf, ud_const, this, zero_add]

/-- Inverse on monads assuming the derivative has trivial kernel in the residue. -/
theorem Good.inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : Ul E → Ul F} {x}
    (hf : Good g k f x 1) (hg : SmallGauge g) (hk : 2 ≤ k)
    (hx : un x ≼⟦g⟧ 1) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hl : ∀ v, un v ≼⟦g⟧ 1 → un (ud f x v) ≺⟦g⟧ 1 → un v ≺⟦g⟧ 1) :
    ∃ i, UInverse g k f x i := by
  have hk' : 1 ≤ k := le_trans (by decide) hk
  obtain ⟨B, hL, hR, hB⟩ := ULower.inverse (A := ufderiv f x) hl hd one_ne_zero
  rw [inv_one] at hB
  let := FiniteDimensional.complete ℝ E
  obtain ⟨i, hi⟩ := (hf.post_uclm_unit hB).inverse_id hg hk hx (fun v _ => by
    rw [ud_comp_uclm (hf.ucont.of_le hk'), ud, hL, sub_self]
    trop)
  have hB' : Good g k (uclm B) (f x) 1 := (Good.id hf.val).post_uclm_unit hB
  refine ⟨_, hB'.post hi.good hk', fun hy => ?_, fun hz => hi.left hz,
    fun hy => hi.near (hB'.close hk' one_ne_zero hy)⟩
  exact (Function.LeftInverse.injective hR)
    (hi.right (hB'.close hk' one_ne_zero hy))

/-! ### Implicit function theorem -/

/-- Internal implicit graph on monads. -/
structure UImplicit (g : Gauge (Ul ℝ)) (k : ℕ∞) (f : Ul (E × F) → Ul G)
    (x : Ul E) (y : Ul F) (i : Ul E → Ul F) : Prop where
  good : Good g k i x 1
  eqn {z} : un (z - x) ≺⟦g⟧ 1 → f (pair z (i z)) = 0
  near {z} : un (z - x) ≺⟦g⟧ 1 → un (i z - y) ≺⟦g⟧ 1
  unique {z w} : un (z - x) ≺⟦g⟧ 1 → un (w - y) ≺⟦g⟧ 1 →
    f (pair z w) = 0 → w = i z

variable [CompleteSpace E]

/-- Solve implicitly in the second variable if its partial derivative is near identity. -/
theorem Good.implicit_id [CompleteSpace F] {f : Ul (E × F) → Ul F} {x y}
    (hf : Good g k f (pair x y) 1) (hg : SmallGauge g) (hk : 2 ≤ k)
    (hy : un y ≼⟦g⟧ 1) (hz : un (f (pair x y)) ≺⟦g⟧ 1)
    (hl : ∀ v, un v ≼⟦g⟧ 1 → un (ud f (pair x y) (pair 0 v) - v) ≺⟦g⟧ 1) :
    ∃ i, UImplicit g k f x y i := by
  -- Include the parameter in the IFT and precondition by subtracting the
  -- linear change with respect to that parameter.
  let c := pair x (0 : Ul F)
  let p := pair (0 : Ul E) y
  let A := ufderiv f (pair x y)
  let T (v : Ul (E × F)) := pair v.fst (f (c + v) - uclm A (pair v.fst 0))
  have hcp : c + p = pair x y := by unfold c p; transfer; simp
  have hp : un p ≼⟦g⟧ 1 := by unfold p; trop [hy]
  have hk' : 1 ≤ k := le_trans (by decide) hk
  have hA : un A ≼⟦g⟧ 1 := hf.fderiv_le hk'
  have hf' : Good g k f (c + p) 1 := hcp.symm ▸ hf
  have hpr := (Good.id (k := k) hp).fst
  have hpr' := hpr.pair ((Good.zero (F := F)).mono (by trop))
  have hm := hf'.translate.sub (hpr'.post_uclm_unit hA)
  have hT : Good g k T p 1 := hpr.pair hm
  have hD (v) : ud T p v - v = pair 0 (ud f (pair x y) (pair 0 v.snd) - v.snd) := by
    have hpr1 := hpr.ucont.of_le hk'
    have hpv : ud (fun v => v.fst) p v = v.fst := by rw [ud_fst UCont.id, ud_id]
    unfold T
    rw [ud_pair hpr1 (hm.ucont.of_le hk'), ud_sub (hf'.translate.ucont.of_le hk')
      ((hpr'.post_uclm_unit hA).ucont.of_le hk'),
      ud_post ((UCont.const c).add UCont.id) (hf'.ucont.of_le hk'),
      ud_add (UCont.const c) UCont.id, ud_id, ud_const, zero_add,
      ud_comp_uclm (hpr'.ucont.of_le hk'), ud_pair hpr1 (UCont.const _), ud_const, hpv, hcp]
    have : uclm A (pair v.fst 0) = ud f (pair x y) (pair v.fst 0) := rfl
    have he : v - pair v.fst 0 = pair 0 v.snd := by transfer; ext <;> simp
    rw [this, ← ud_sub_input, he]
    generalize ud f (pair x y) (pair 0 v.snd) = a
    transfer
    ext <;> simp
  obtain ⟨i, hi⟩ := hT.inverse_id hg hk hp fun v hv => by
    rw [hD]
    rw [un_prod] at hv
    trop [hl v.snd, hv]
  -- Solve T(v) = b(z); then v.fst = z - x, and the second equation
  -- reads f(z, v.snd) = 0. Targets stay in the needed monad.
  let b (z : Ul E) := pair (z - x) (-uclm A (pair (z - x) 0))
  have hb : Good g k b x 1 := Good.sub_center.pair
    ((Good.sub_center.pair (Good.zero.mono (by trop))).post_uclm_unit hA).neg
  have hsub (a a' : Ul E) (b b' : Ul F) : pair a b - pair a' b' = pair (a - a') (b - b') := by
    transfer; rfl
  have hb0 : un (b x - T p) ≺⟦g⟧ 1 := by
    unfold b T
    rw [hcp, sub_self, show p.fst = 0 by simp [p], hsub, sub_self,
      show ∀ a d : Ul F, -a - (d - a) = -d by intros; abel]
    trop [hz]
  have hn {z} (h : un (z - x) ≺⟦g⟧ 1) : un (b z - T p) ≺⟦g⟧ 1 := by
    rw [← sub_add_sub_cancel _ (b x)]
    trop [hb.close hk' one_ne_zero h, hb0]
  have hc (z : Ul E) (w : Ul F) : c + pair (z - x) w = pair z w := by
    unfold c; transfer; simp
  -- Thus z ↦ snd (i (b z)) is the implicit graph.
  refine ⟨_, (hb.post (hi.good.shift hb0) hk').snd, ?_, ?_, ?_⟩
  · intro z h
    have e := hi.right (hn h)
    have e1 : (i (b z)).fst = z - x := by simpa [T, b] using congrArg Ul.fst e
    have ec : c + i (b z) = pair z (i (b z)).snd := by
      calc
        _ = c + pair (z - x) (i (b z)).snd := by rw [← e1, pair_fst_snd]
        _ = _ := hc ..
    have e2 := congrArg Ul.snd e
    unfold T at e2
    rw [snd_pair, ec, e1, show (b z).snd = -uclm A (pair (z - x) 0) by simp [b]] at e2
    rw [sub_eq_iff_eq_add, neg_add_cancel] at e2
    exact e2
  · intro z h
    have h' := hi.near (hn h)
    unfold p at h'
    rw [← pair_fst_snd (i (b z)), hsub] at h'
    trop [h']
  · intro z w h hw e
    have ht : T (pair (z - x) w) = b z := by
      unfold T b
      rw [hc, e, zero_sub, fst_pair]
    rw [← ht, hi.left, snd_pair]
    unfold p
    rw [hsub, sub_zero]
    trop [h, hw]

omit [CompleteSpace E] in
private theorem vertical_map (L : Ul ((E × F) →L[ℝ] G)) :
    ∃ A : Ul (F →L[ℝ] G), ∀ v, uclm L (pair 0 v) = uclm A v := by
  transfer
  exact ⟨ContinuousLinearMap.comp _ (ContinuousLinearMap.inr ℝ E F), fun _ => rfl⟩

/-- Solve implicitly if the vertical derivative has trivial kernel in the residue. -/
theorem Good.implicit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {f : Ul (E × F) → Ul G} {x y}
    (hf : Good g k f (pair x y) 1) (hg : SmallGauge g) (hk : 2 ≤ k)
    (hy : un y ≼⟦g⟧ 1) (hz : un (f (pair x y)) ≺⟦g⟧ 1)
    (hd : Module.finrank ℝ F = Module.finrank ℝ G)
    (hl : ∀ v, un v ≼⟦g⟧ 1 → un (ud f (pair x y) (pair 0 v)) ≺⟦g⟧ 1 → un v ≺⟦g⟧ 1) :
    ∃ i, UImplicit g k f x y i := by
  have hk' : 1 ≤ k := le_trans (by decide) hk
  obtain ⟨A, hA⟩ := vertical_map (ufderiv f (pair x y))
  simp only [ud, hA] at hl
  obtain ⟨B, hL, hR, hB⟩ := ULower.inverse hl hd one_ne_zero
  rw [inv_one] at hB
  have hz' : un (uclm B (f (pair x y))) ≺⟦g⟧ 1 := by
    have hu (v) : un (uclm B v) ≤ un B * un v := by transfer; exact ContinuousLinearMap.le_opNorm ..
    trop [hu (f (pair x y)), hz, hB]
  let := FiniteDimensional.complete ℝ F
  obtain ⟨i, hi⟩ := (hf.post_uclm_unit hB).implicit_id hg hk hy hz' fun v _ => by
    rw [ud_comp_uclm (hf.ucont.of_le hk'), ud, hA, hL, sub_self]
    trop
  refine ⟨i, hi.good, ?_, fun h => hi.near h, fun h hw e => hi.unique h hw ?_⟩
  · exact fun h => (Function.LeftInverse.injective hR) ((hi.eqn h).trans (uclm_zero_input B).symm)
  · rw [e, uclm_zero_input]

/-- Convenience specialization when vertical and target spaces are the same. -/
theorem Good.implicit_self [FiniteDimensional ℝ F] {f : Ul (E × F) → Ul F} {x y}
    (hf : Good g k f (pair x y) 1) (hg : SmallGauge g) (hk : 2 ≤ k)
    (hy : un y ≼⟦g⟧ 1) (hz : un (f (pair x y)) ≺⟦g⟧ 1)
    (hl : ∀ v, un v ≼⟦g⟧ 1 → un (ud f (pair x y) (pair 0 v)) ≺⟦g⟧ 1 → un v ≺⟦g⟧ 1) :
    ∃ i, UImplicit g k f x y i :=
  hf.implicit hg hk hy hz rfl hl

end OAI.MathematicalPhysics.NewtonianGravity

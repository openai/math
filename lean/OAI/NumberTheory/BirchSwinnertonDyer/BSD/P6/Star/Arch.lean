module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic

/-!
# Coordinates on the exponential

The proof for x is similar to `Comparator.Elliptic.Integral` (there over ℝ),
using collinearity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

open Filter Topology
open scoped Analytic

variable {R K : Type} [CommRing R] [RCLike K] [Algebra R K]
variable (V : WeierstrassCurve R) [V.IsElliptic]

variable (v : (grp V).LieOver K) (P : (grp V).pts K)

private abbrev ray (z : K) : (grp V).pts K := (grp V).expOver K (z • v)

private theorem ana : (grp V).AnalyticPtAt (ray V v) 0 :=
  ((grp V).analyticPtAt_expOver _).comp (analyticAt_id.smul analyticAt_const)

@[simp] private theorem ray_zero : ray V v 0 = 0 := by simp [ray]

private theorem near : Tendsto (ray V v) (𝓝 0) (𝓝 0) := by
  simpa only [ContinuousAt, ray_zero] using (ana V v).continuousAt

private theorem regular (s : (atInf V).S) (f : (grp V).pts K → K) (a : K)
    (h : ∀ Q, (atInf V).contains Q → (atInf V).coord s Q = f Q)
    (d : (atInf V).dlieAt (inf_zero V) s v = a) :
    AnalyticAt K (fun z => f (ray V v z)) 0 ∧ HasDerivAt (fun z => f (ray V v z)) a 0 := by
  have eq : (fun z => (atInf V).coord s (ray V v z)) =ᶠ[𝓝 0] (fun z => f (ray V v z)) :=
    ((near V v).eventually ((atInf V).eventually_contains (inf_zero V))).mono fun _ => h _
  constructor
  · exact ((ana V v).coord _ (by rw [ray_zero]; exact inf_zero V) s).congr eq
  rw [← d]
  have dr : HasDerivAt (fun z : K => z • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : K)).smul_const v
  exact (((atInf V).hasFDeriv_coord_exp (inf_zero V) s).comp_hasDerivAt_of_eq 0 dr
    (zero_smul ..).symm).congr_of_eventuallyEq eq.symm

theorem regular_t :
    AnalyticAt K (fun z : K => t ((grp V).expOver K (z • v))) 0 ∧
    HasDerivAt (fun z : K => t ((grp V).expOver K (z • v))) (dtOver V K v) 0 :=
  regular V v _ (fun Q => t Q) _ (fun _ h => (inf_coord V h).1) (dlie_inf V v).1

theorem regular_inv_y :
    AnalyticAt K (fun z : K => (y ((grp V).expOver K (z • v)))⁻¹) 0 ∧
    HasDerivAt (fun z : K => (y ((grp V).expOver K (z • v)))⁻¹) 0 0 :=
  regular V v _ (fun Q => (y Q)⁻¹) _ (fun _ h => (inf_coord V h).2.1) (dlie_inf V v).2

open Plane in
theorem regular_xy (hP : P ≠ 0) :
    AnalyticAt K (fun z : K => x (P + (grp V).expOver K (z • v))) 0 ∧
    AnalyticAt K (fun z : K => y (P + (grp V).expOver K (z • v))) 0 := by
  have h : (grp V).AnalyticPtAt (fun z => P + ray V v z) 0 :=
    GS.analyticPtAt_const.add (ana V v)
  have mem : (atAff V).contains (P + ray V v 0) := mem_aff V (by simpa)
  have near' := h.continuousAt.eventually ((atAff V).eventually_contains mem)
  exact ⟨(h.coord _ mem (xy.x V)).congr (near'.mono fun _ hp => (aff_coord V hp).1),
    (h.coord _ mem (xy.y V)).congr (near'.mono fun _ hp => (aff_coord V hp).2)⟩

section collinear
variable {L : Type} [Field L] {U : WeierstrassCurve L}

private def g (P S : Point U) := y P + y S + U.a₁*x S + U.a₃
private def j (P S : Point U) :=
  x P^2 + x P*x S + x S^2 + U.a₂*(x P + x S) + U.a₄ - U.a₁*y P

/-- Negative reciprocal slope. -/
private def n (P Q : Point U) :=
  (t Q + x P * (y Q)⁻¹) / (1 - y P * (y Q)⁻¹)

variable [U.IsElliptic] (A Q : Point U)

@[simp] private theorem n_zero : n A 0 = 0 := by simp [n]

private theorem chord_diff (hA : A ≠ 0) (hy : y Q ≠ 0) (hd : 1 - y A*(y Q)⁻¹ ≠ 0)
    (hx : x A ≠ x Q) (hr : A+Q ≠ -A) :
    x (A+Q) - x A = n A Q * g A (A+Q) ∧ y (A+Q) - y A = n A Q * j A (A+Q) := by
  let m := (y A - y Q)/(x A - x Q)
  have np : m * n A Q = -1 := by
    rw [n, ← mul_div_assoc, div_eq_iff hd, t]
    dsimp [m]
    field_simp [sub_ne_zero.mpr hx]
    ring
  have hQ : Q ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨hne,-,Y⟩ := chord m hA hQ hx (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))
  have X : x (A+Q) - x A = n A Q * g A (A+Q) := by
    unfold g
    linear_combination -n A Q * Y + (x (A+Q) - x A) * np
  refine ⟨X, ?_⟩
  have dg : g A (A+Q) ≠ 0 := by
    intro h
    rw [h,mul_zero,sub_eq_zero] at X
    rcases (x_eq_iff hne hA).mp X with e|e
    · exact hQ (by simpa using e)
    · exact hr e
  apply mul_right_cancel₀ dg
  rw [mul_assoc, mul_comm (j _ _), ← mul_assoc, ← X]
  have a := (WeierstrassCurve.Affine.equation_iff ..).mp (equation hA)
  have b := (WeierstrassCurve.Affine.equation_iff ..).mp (equation hne)
  unfold g j
  linear_combination b - a

end collinear

private theorem eventually_diff (hP : P ≠ 0) :
    ∀ᶠ Q : (grp V).pts K in 𝓝 0,
      x (P+Q) - x P = n P Q * g P (P+Q) ∧ y (P+Q) - y P = n P Q * j P (P+Q) := by
  have den : ContinuousAt (fun Q : (grp V).pts K => 1 - y P*(y Q)⁻¹) 0 :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_inv_y)
  have ne (A : (grp V).pts K) : ∀ᶠ Q in 𝓝 0, Q ≠ 0 → A ≠ Q := by
    rcases eq_or_ne A 0 with rfl|hne
    · exact Eventually.of_forall fun _ h => h.symm
    · exact (eventually_ne_nhds hne.symm).mono fun _ h _ => h.symm
  filter_upwards [ne P, ne (-P), ne (-P-P), eventually_y_ne, den.eventually_ne (show _ ≠ 0 by simp)]
    with Q a b c yh hd
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  apply chord_diff _ _ hP (yh.resolve_left hq) hd
  · exact fun e => ((x_eq_iff hP hq).mp e).elim (a hq)
      (fun f => b hq (neg_eq_iff_eq_neg.mpr f))
  · exact fun e => c hq (sub_eq_iff_eq_add.mpr ((add_comm ..).trans e).symm)

private theorem from_diff (f b : (grp V).pts K → K) (c : K)
    (hb : DifferentiableAt K (fun z => b (P + ray V v z)) 0)
    (hc : c = b P)
    (diff : ∀ᶠ Q in 𝓝 0, f (P+Q) - f P = n P Q * b (P+Q)) :
    HasDerivAt (fun z => f (P + ray V v z)) (c * dtOver V K v) 0 := by
  have dn : HasDerivAt (fun z => n P (ray V v z)) (dtOver V K v) 0 := by
    have tz : HasDerivAt (fun z => t (ray V v z)) _ _ := (regular_t V v).2
    have iz : HasDerivAt (fun z => (y (ray V v z))⁻¹) _ _ := (regular_inv_y V v).2
    simpa [n] using! (tz.fun_add (iz.const_mul (x P))).fun_div
      ((iz.const_mul (y P)).const_sub 1) (by simp)
  rw [hc,mul_comm]
  have h : HasDerivAt (fun z => n P (ray V v z) * b (P + ray V v z) + f P)
      (dtOver V K v * b P) 0 := by
    simpa using! (dn.fun_mul hb.hasDerivAt).add_const (f P)
  exact h.congr_of_eventuallyEq (((near V v).eventually diff).mono fun _ e => sub_eq_iff_eq_add.mp e)

theorem hasDerivAt_x (hP : P ≠ 0) :
    HasDerivAt (fun z : K => x (P + (grp V).expOver K (z • v)))
      ((2*y P + algebraMap R K V.a₁*x P + algebraMap R K V.a₃)*dtOver V K v) 0 := by
  obtain ⟨a,b⟩ := regular_xy V v P hP
  refine from_diff V v P (fun Q => x Q) (fun Q => g P Q) _ ?_ ?_
    ((eventually_diff V P hP).mono fun _ e => e.1)
  · exact (((analyticAt_const.add b).add
      (analyticAt_const.mul a)).add analyticAt_const).differentiableAt
  · simp [g]; ring

theorem hasDerivAt_y (hP : P ≠ 0) :
    HasDerivAt (fun z : K => y (P + (grp V).expOver K (z • v)))
      ((3*x P^2 + 2*algebraMap R K V.a₂*x P + algebraMap R K V.a₄ -
        algebraMap R K V.a₁*y P)*dtOver V K v) 0 := by
  obtain ⟨a,_⟩ := regular_xy V v P hP
  refine from_diff V v P (fun Q => y Q) (fun Q => j P Q) _ ?_ ?_
    ((eventually_diff V P hP).mono fun _ e => e.2)
  · exact (((((analyticAt_const.add (analyticAt_const.mul a)).add (a.pow 2)).add
      (analyticAt_const.mul (analyticAt_const.add a))).add analyticAt_const).sub
      analyticAt_const).differentiableAt
  · simp [j]; ring

theorem principal_exp (h : dtOver V K v ≠ 0) :
    Tendsto (fun z : K => z^2 * x ((grp V).expOver K (z • v))) (𝓝[≠] 0)
      (𝓝 (1 / dtOver V K v ^ 2)) ∧
    Tendsto (fun z : K => z^3 * y ((grp V).expOver K (z • v))) (𝓝[≠] 0)
      (𝓝 (-1 / dtOver V K v ^ 3)) := by
  have d : HasDerivAt (fun z => t (ray V v z)) _ _ := (regular_t V v).2
  have s : Tendsto (fun z => t (ray V v z) / z) (𝓝[≠] 0) (𝓝 (dtOver V K v)) := by
    exact (hasDerivAt_iff_tendsto_slope.mp d).congr fun _ => by simp [slope,div_eq_inv_mul]
  have n0 := (near V v).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have b : Tendsto (fun z => brim (ray V v z)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [brim_zero] using! continuousAt_brim.tendsto.comp n0
  constructor
  · refine (b.div (s.pow 2) (pow_ne_zero _ h)).congr' ?_
    filter_upwards [n0.eventually principal, s.eventually_ne h] with z eq ne
    have nt : t (ray V v z) ≠ 0 := fun e => ne (by rw [e, zero_div])
    have nv : ray V v z ≠ 0 := fun e => nt (by rw [e,t_zero])
    rw [Pi.div_apply, ← (eq nv).1, div_pow, div_div_eq_mul_div]
    field_simp
  · refine (b.neg.div (s.pow 3) (pow_ne_zero _ h)).congr' ?_
    filter_upwards [n0.eventually principal, s.eventually_ne h] with z eq ne
    have nt : t (ray V v z) ≠ 0 := fun e => ne (by rw [e, zero_div])
    have nv : ray V v z ≠ 0 := fun e => nt (by rw [e,t_zero])
    rw [Pi.div_apply, ← (eq nv).2, div_pow, div_div_eq_mul_div]
    field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

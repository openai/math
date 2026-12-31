module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Brace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Inverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan

/-!
# Radial prediction and rays on the polar cap

Leading formula in hybrid coordinates `(τ,q,T)`, see ADS: the
angular line, and radial position
`T + (T-c) * (cosh v - 1)` for length v along it.
Here we check the pitch c, and radial width and monotonicity for the
prediction in the region `Pairs.test`. Width gains v². In varying T,
the line angle varies quickly (~1/ep), but v, impact, and their derivatives
in line angle are O(p), giving a derivative error O(p²/ep).

For actual rays: tests for the ruling and for analytic beam estimates.
Also some of the regional estimates converting to scaled boxes on
the cap.

In this file the inputs don't require working in a particular
province or era.

## Predicted vs shot labels

This file works in one cap and with one fan. `Train` identifies
the polar chart decoding label (`Vega`) with the rescaled shot label
from `Chamber`. We show that at hybrid coordinates the decoded label
agrees, to spin precision, with the ideal winding prediction `predict`
(see ADS).

Use the predicted label itself as a trial address. Its leading orbit
is *exactly* at the desired point, by identities for the line length,
radial prediction and time, so the actual position there misses only
by spin errors (scaled chart). And the price of this error doesn't
change on decoding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Brace

section

open Ultra ZoomCalc Room
open scoped Matrix

variable [Zoom]

namespace Radius
open Room.Two

/-! ## The line coordinates -/

def pitch (b : K) : K := b / factor b

theorem pitch_sin : pitch = fun b => K.sin (K.arctan b) :=
  funext fun _ => (K.sin_arctan _).symm

theorem pitch_regular [ArcTheory] [ElemTheory] : Regular 0 0 pitch := by
  rw [pitch_sin]
  exact
   { hol := fun b _ ha h => ((hol_arctan b) ha h).sin
       (fun _ _ => (Price.arctan _).sub (Price.arctan _))
     lifts := LiftsOn.id.arctan.sin
     price := fun _ => Price.sin _ }

def run (z : KV 2) (θ : K) : K := z ⬝ᵥ Two.omega θ

theorem run_eq (z : KV 2) (θ : K) :
    run z θ = z 0 * K.cos θ + z 1 * K.sin θ := by
  rw [run, dotProduct, Fin.sum_univ_two]; rfl

theorem impact_eq (z : KV 2) (θ : K) :
    impact z θ = z 0 * -K.sin θ + z 1 * K.cos θ := by
  rw [impact, dotProduct, Fin.sum_univ_two]; rfl

theorem pythagoras (z : KV 2) (θ : K) :
    run z θ ^ 2 + impact z θ ^ 2 = z ⬝ᵥ z := by
  rw [run_eq, impact_eq, dotProduct, Fin.sum_univ_two]
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * K.sin_sq_add_cos_sq θ

theorem unfold_z (z : KV 2) (θ : K) :
    impact z θ • normal θ + run z θ • Two.omega θ = z := by
  rw [run_eq, impact_eq]
  funext i
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  fin_cases i
  · change _ * -K.sin θ + _ * K.cos θ = z 0
    linear_combination z 0 * K.sin_sq_add_cos_sq θ
  · change _ * K.cos θ + _ * K.sin θ = z 1
    linear_combination z 1 * K.sin_sq_add_cos_sq θ

theorem length_eq (z : KV 2) (θ : K) :
    length z θ = K.arctan (run z θ / factor (impact z θ)) := rfl

theorem travel (z : KV 2) (θ : K) :
    factor (impact z θ) * (K.sin (length z θ) / K.cos (length z θ)) =
    run z θ := by
  rw [length_eq, K.tan_arctan]
  exact mul_div_cancel₀ _ (K.sqrt_one_add_sq_pos _).ne'

theorem disk_estimate {z : KV 2} {r : K} (hr : 0 ≤ r)
    (hz : z ∈ disk r) (θ : K) :
    |run z θ| ≤ r ∧ |impact z θ| ≤ r ∧ |length z θ| ≤ r := by
  have h {x y : K} (he : x^2+y^2 = z ⬝ᵥ z) : |x| ≤ r :=
    abs_le.mpr <| abs_le_of_sq_le_sq' ((le_add_of_nonneg_right (sq_nonneg y)).trans
      (he.le.trans hz)) hr
  have h₁ := h (pythagoras z θ)
  refine ⟨h₁, h ((add_comm ..).trans (pythagoras z θ)), ?_⟩
  rw [length_eq]
  refine (K.abs_arctan_le_abs _).trans ?_
  rw [abs_div]
  refine (div_le_self (abs_nonneg _) ?_).trans h₁
  unfold factor; brace

/-! ## Small length estimates -/

private theorem alive {x : K} (hx : |x| < 1) : ExpOK x :=
  (ExpOK.real 1).of_le (by simpa using ((le_abs_self _).trans hx.le))

private theorem exp_step {x : K} (hx : |x| < 1) :
    |K.exp x - 1 - x| ≤ x^2 := by
  let h := Reads.rep x
  have h₁ := Reads.one (A:=K)
  exact ((((h.exp (alive hx)).sub h₁).sub h).abs).le (h.pow 2)
    ((h.abs.ev_lt h₁ hx).mono fun h => Real.abs_exp_sub_one_sub_id_le h.le)

def rise (x : K) := (K.exp x - K.exp (-x)) / 2

private theorem taylor {x e : K} (he : Brace.Initial 30 e) (hx : |x| ≤ e^2) :
    |cosh x - 1| ≤ e^4 ∧ |rise x| ≤ 3*e^2 := by
  let u := K.exp x - 1 - x
  let v := K.exp (-x) - 1 - -x
  have hu : |u| ≤ x^2 := exp_step (by brace [hx] he)
  have hv : |v| ≤ (-x)^2 := exp_step (by brace [hx] he)
  have e₁ : cosh x - 1 = (u+v)/2 := by unfold cosh u v; ring
  have e₂ : rise x = x+(u-v)/2 := by unfold rise u v; ring
  rw [e₁, e₂]
  brace [hx, hu, hv] he

/-! ## Variations

We give derivative formulas without some costlier cancellations that
aren't necessary for monotonicity. -/

section

variable {t θ' : K} {θ : K → K}

private abbrev D (t : K) (f : K → K) (f' : K) := HasDifZ f t 1 f'

private theorem d_const_mul (h : D t θ θ') (c : K) :
    D t (fun x => c * θ x) (c * θ') := by
  apply ((HasDifZ.const c).mul h).congr_value
  rw [zero_mul, zero_add]

variable [ElemTheory]

private theorem d_run (h : D t θ θ') (z : KV 2) :
    D t (fun x => run z (θ x)) (impact z (θ t) * θ') := by
  simp only [run_eq, impact_eq]
  apply ((d_const_mul h.cos (z 0)).add (d_const_mul h.sin (z 1))).congr_value
  rw [add_mul, mul_assoc, mul_assoc]

private theorem d_impact (h : D t θ θ') (z : KV 2) :
    D t (fun x => impact z (θ x)) (-run z (θ t) * θ') := by
  simp only [run_eq, impact_eq]
  apply ((d_const_mul h.sin.neg (z 0)).add (d_const_mul h.cos (z 1))).congr_value
  simp only [neg_mul, add_mul, neg_add_rev, mul_neg, mul_assoc]
  rw [add_comm]

private theorem d_cosh (h : D t θ θ') (h₁ : |θ t| < 1) :
    D t (fun x => cosh (θ x)) (rise (θ t) * θ') := by
  simp only [cosh, div_eq_inv_mul]
  have h₂ : |-θ t| < 1 := by rwa [abs_neg]
  apply (d_const_mul ((h.exp (alive h₁)).add (h.neg.exp (alive h₂))) 2⁻¹).congr_value
  simp only [rise, div_eq_inv_mul, mul_neg, mul_assoc, add_mul, neg_mul, sub_eq_add_neg]

private theorem d_factor (h : D t θ θ') :
    D t (fun x => factor (θ x)) (θ t * θ' / factor (θ t)) := by
  apply (((HasDifZ.const 1).add (h.pow 2)).sqrt (show 0 < 1 + θ t ^ 2 by brace)).congr_value
  simp only [zero_add, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc]
  exact mul_div_mul_left _ _ (by brace : (2:K) ≠ 0)

variable [ArcTheory]

private theorem d_pitch (h : D t θ θ') :
    D t (fun x => pitch (θ x)) (K.cos (K.arctan (θ t)) * (θ' / (1 + θ t ^ 2))) := by
  rw [pitch_sin]
  exact h.arctan.sin

private def swing (u b w : K) :=
  ((b*w * factor b - u * (b * (-u*w) / factor b)) / (factor b)^2) /
    (1 + (u / factor b)^2)

private theorem d_length (h : D t θ θ') (z : KV 2) :
    D t (fun x => length z (θ x)) (swing (run z (θ t)) (impact z (θ t)) θ') :=
  ((d_run h z).div (d_factor (d_impact h z))
    (K.sqrt_one_add_sq_pos _).ne').arctan

end

private theorem swing_bound {u b w e : K}
    (he : Brace.Initial 30 e)
    (hu : |u| ≤ e^2) (hb : |b| ≤ e^2)
    (hw : |w| ≤ 1e12 / e^3) :
    |swing u b w| ≤ 1e14 / e := by
  unfold swing factor
  brace [hu, hb, hw] he

/-! ## Winding radial variation -/

theorem variation [ArcTheory] [ElemTheory] {P : Polaris.Pier} (V : Pairs.Vega P)
    {e t : K} {z : KV 2}
    (he : Brace.Initial 30 e)
    (hQ : |V.Q| ≤ 1e12 / e^3) (hc : V.c = pitch)
    (ht : |t| ≤ 1) (hz : z ∈ disk (e^2)) :
    0 < difZ (V.rad z) t 1 ∧ |V.rad z t - t| ≤ 3*e^4 := by
  let θ := V.turn
  let b := impact z (θ t)
  let u := run z (θ t)
  let s := length z (θ t)
  have h : |u| ≤ e^2 ∧ |b| ≤ e^2 ∧ |s| ≤ e^2 := disk_estimate (sq_nonneg _) hz _
  have hs := taylor he h.2.2
  have hp : |pitch b| ≤ 1 := by rw [pitch_sin]; exact K.abs_sin_le_one _
  have R : V.rad z = fun x =>
      x + (x - pitch (impact z (θ x))) * (cosh (length z (θ x)) - 1) := by
    unfold θ
    funext x
    simp only [Pairs.Vega.rad, hc]
    rw [mul_sub, mul_one]
    abel
  have hr : V.rad z t - t = (t - pitch b) * (cosh s - 1) := by
    rw [R, add_sub_cancel_left]
  refine ⟨?_, by rw [hr]; brace [hs, hp, ht] he⟩
  let db := K.cos (K.arctan b) * (-u*V.Q / (1+b^2))
  let ds := swing u b V.Q
  have hθ : D t θ V.Q := by
    apply (d_const_mul (t:=t) (HasDifZ.id.sub (HasDifZ.const Polaris.rp)) V.Q).congr_value
    rw [sub_zero, mul_one]
  have hs₁ : |s| < 1 := by brace [h] he
  have hdb : |db| ≤ 1e14 / e := by
    unfold db
    brace [h, hQ, K.abs_cos_le_one (K.arctan b)] he
  have hds : |ds| ≤ 1e14 / e := swing_bound he h.1 h.2.1 hQ
  have dr : D t (V.rad z)
      (1 + ((1-db)*(cosh s-1)+(t-pitch b)*(rise s*ds-0))) := by
    rw [R]
    exact HasDifZ.id.add ((HasDifZ.id.sub (d_pitch (d_impact hθ z))).mul
      ((d_cosh (d_length hθ z) hs₁).sub (HasDifZ.const 1)))
  rw [dr.difZ]
  brace [ht, hp, hs, hdb, hds] he

theorem test_variation [ArcTheory] [ElemTheory] {P : Polaris.Pier} (V : Pairs.Vega P)
    {e : K} (he : Brace.Initial 30 e) (hp : P.p = e^2) (hh : P.ep = e^3)
    (hQ : |V.Q| ≤ 1e12 / e^3) (hc : V.c = pitch)
    {y} (hy : y ∈ Pairs.test P) :
    0 < difZ (V.rad (Polaris.q y)) (y 3) 1 ∧
    |V.rad (Polaris.q y) (y 3) - y 3| ≤ 0.01*P.ep := by
  have ht : |y 3| ≤ 1 := by
    brace [hy.2, hh, show Polaris.rp = 0.116 from rfl] he
  have hz : Polaris.q y ∈ disk (e^2) :=
    le_trans hy.1 (by brace [hp] he)
  have h := variation V he hQ hc ht hz
  exact ⟨h.1, h.2.trans (by brace [hh] he)⟩

end Radius

/-! ## The radial ruling test

For the actual congruence, correctness of the congruence ODE already
comes from shooting; there's no need for second derivatives of the
flow to identify Christoffel symbols in chart coordinates. Indeed the
pullback metric components 3,i are given by pairing with the conserved
launch covector (and 3,3 vanishes). -/

namespace Ruling

open Geod Cal Filter

def foot (x : KV 4) := (Pairs.unpack x).1

abbrev δ (i : Fin 4) : KV 4 := Pi.single i 1

theorem foot_last : foot (δ 3) = 0 := by
  funext i
  fin_cases i <;> rfl

theorem unpack_last : Pairs.unpack (δ 3) = (0, 1) :=
  Prod.ext foot_last rfl

theorem guide_col (d : Geod.Guide K) (u) (i) :
    (d.jac u).col i = difZ d.Z u (Pairs.unpack (Ruling.δ i)) := by
  induction i using Fin.lastCases with
  | last =>
    rw [show Fin.last 3 = 3 from rfl, Ruling.unpack_last]
    rfl
  | cast i =>
    have e : Pairs.unpack (Ruling.δ i.castSucc) = (Pi.single i 1, 0) := by
      fin_cases i <;> exact Prod.ext (ext3 rfl rfl rfl) rfl
    rw [e]
    fin_cases i <;> rfl

/-- If the metric has components 3,i of the specified form (independent
of slot 3), then Christoffel i,3,3 vanishes. -/
private theorem affine {g : Pairs.Layer} {u : KV 4} (j : KV 3 → KV 3)
    (h : ∀ᶠ x in nhdsZ u, ∀ i, g x 3 i = -(j (foot x) ⬝ᵥ foot (δ i))) (k) :
    EE.Spot.christ g u k 3 3 = 0 := by
  have h₁ (i) : EE.Spot.dm g u i 3 3 = 0 := by
    change difZ (fun x => g x 3 3) u (δ i) = 0
    apply HasDifZ.difZ
    refine (HasDifZ.const 0).congr ?_
    filter_upwards [h] with x hx
    rw [hx, foot_last, dotProduct_zero, neg_zero]
  have h₂ (i) : EE.Spot.dm g u 3 3 i = 0 := by
    change difZ (fun x => g x 3 i) u (δ 3) = 0
    apply HasDifZ.difZ
    let c := -(j (foot u) ⬝ᵥ foot (δ i))
    refine (HasDifZ.const (x:=u) (v:=δ 3) c).congr_line ?_
    filter_upwards [(limZ_line u (δ 3)).tendsto.eventually h] with t ht
    have he : foot (u+t • δ 3) = foot u := by
      change foot u + t • foot (δ 3) = foot u
      rw [foot_last, smul_zero, add_zero]
    rw [ht, he]
  simp only [EE.Spot.christ, EE.christ, h₁, h₂, add_zero, sub_zero, mul_zero, Finset.sum_const_zero]

/-- A position chart matches a ride, at a point. -/
structure Matches (f : KV 4 → KV 4) (g : Pairs.Layer) (d : Guide K) (x : KV 4) : Prop where
  ready : ∃ h w, d.Ready h w (Pairs.unpack x)
  pos : f =ᶠ[nhdsZ x] d.Z ∘ Pairs.unpack
  metric : g (f x) = d.g (f x)
  symm : (g (f x)).IsSymm
  det : (g (f x)).det ≠ 0

variable [ShootAPI] {d : Guide K}

theorem holAt_ride {h w a} (ha : d.Ready h w a) : HolAt d.ride a := by
  have hz := (ha.ride_fair)
  have hz' : HolAt (fun b => d.ride b - (d.Z a, 0)) a :=
    (show HolAt _ a from ⟨_, hz.hol⟩).fst
  simpa only [sub_add_cancel] using hz'.add (.const (d.Z a, 0))

variable [ArcTheory] {f : KV 4 → KV 4} {g : Pairs.Layer} {x : KV 4}

theorem column (hm : Matches f g d x) (i) :
    (Jac f x).col i = difZ d.Z (Pairs.unpack x) (Pairs.unpack (δ i)) := by
  obtain ⟨_, _, hr⟩ := hm.ready
  have h : HolAt d.Z (Pairs.unpack x) := (holAt_ride hr).fst
  let v := difZ d.Z (Pairs.unpack x) (Pairs.unpack (δ i))
  have hd : HasDifZ f x (δ i) v :=
    (h.hasDifZ _).congr_line <| (limZ_line x (δ i)).tendsto.eventually hm.pos.symm
  funext j
  exact (hd.apply j).difZ

/-- One row of the metric in ride coordinates. -/
theorem row {h w a} (ha : d.Ready h w a) (ne : (d.g (d.Z a)).det ≠ 0) (v) :
    (d.g (d.Z a) *ᵥ difZ d.Z a (0, 1)) ⬝ᵥ difZ d.Z a v = -(d.j a.1 ⬝ᵥ v.1) := by
  have p := ((holAt_ride ha).hasDifZ (0, 1)).fst
  rw [ha.ride_time] at p
  have q : difZ d.Z a (0, 1) = -((d.g (d.Z a))⁻¹ *ᵥ (d.ride a).2) := p.difZ
  rw [q, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr ne), Matrix.one_mulVec, neg_dotProduct, ha.ride_pull]

omit [ShootAPI] [ArcTheory] in
private theorem pull_dot (J G : KMat 4 4) (h : G.IsSymm) (i) :
    EE.pull J G 3 i = (G *ᵥ J.col 3) ⬝ᵥ J.col i := by
  nth_rw 2 [← h.eq]
  rw [Matrix.mulVec_transpose]
  rfl

theorem pull_row (hm : Matches f g d x) (i) :
    EE.Spot.pull f g x 3 i = -(d.j (foot x) ⬝ᵥ foot (δ i)) := by
  obtain ⟨_, _, hr⟩ := hm.ready
  change EE.pull (Jac f x) (g (f x)) 3 i = _
  have e := of_eventually_nhdsZ hm.pos
  change f x = d.Z (Pairs.unpack x) at e
  have k := hm.metric.trans (congrArg _ e)
  rw [pull_dot _ _ hm.symm, k, column hm 3, unpack_last, column hm i]
  exact row hr (k ▸ hm.det) _

theorem ruled (d : Guide K) (hm : ∀ᶠ u in nhdsZ x, Matches f g d u) (i) :
    EE.Spot.christ (EE.Spot.pull f g) x i 3 3 = 0 :=
  affine d.j (hm.mono fun _ h => pull_row h) i

end Ruling

/-! ## Beams from an inverse address chart

Fairness/analyticity of the label can be proved after scaling, on a
physical box (incorporating radial resolution). The beam is formed
with a **forward** chart Jacobian; we obtain regularity by expressing
that Jacobian, in physical coordinates, via derivatives of the label.
This avoids tracking boxes through chart coordinates.
-/

namespace Beam
open Cal Filter Ruling

variable {f g : KV 4 → KV 4} {x : KV 4}

/-! ### Jacobians -/

section
variable [ArcTheory]

theorem col (h : HolAt f x) (i) :
    (Jac f x).col i = difZ f x (δ i) :=
  funext fun j => ((h.hasDifZ (δ i)).apply j).difZ

theorem jac_mulVec (h : HolAt f x) (v) :
    Jac f x *ᵥ v = difZ f x v := by
  have e : ∑ i, v i • δ i = v := by
    funext i
    simp [δ, Finset.sum_apply, Pi.single_apply]
  have d : ∑ i, v i • (Jac f x).col i = difZ f x v := by
    simp only [col h, ← h.difZLinear_apply, ← map_smul, ← map_sum, e]
  rw [← d]
  funext i
  rw [Finset.sum_apply]
  change ∑ k, Jac f x i k * v k = ∑ k, v k * Jac f x i k
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem jac_mul (hf : HolAt f x) (hg : HolAt g (f x))
    (h : g ∘ f =ᶠ[nhdsZ x] id) :
    Jac g (f x) * Jac f x = 1 := by
  ext j i
  change (Jac g (f x) *ᵥ (Jac f x).col i) j = _
  have e : difZ g (f x) (difZ f x (δ i)) = δ i :=
    (((hg.hasDifZ_comp (hf.hasDifZ _)).congr h)).uniq .id
  rw [col hf, jac_mulVec hg, e, Matrix.one_apply, δ, Pi.single_apply]

/-- Translation covariance, including time-shifted rays. -/
theorem jac_shift {u v : KV 4} (hf : HolAt f x)
    (h : ∀ᶠ y in nhdsZ x, f (y+u) = f y + v) :
    Jac f (x+u) = Jac f x := by
  ext j i
  have hd : HasDifZ f (x+u) (δ i) (difZ f x (δ i)) := by
    rw [← add_zero (difZ ..)]
    apply ((hf.hasDifZ (δ i)).add (HasDifZ.const v)).congr_line
    filter_upwards [(limZ_line x (δ i)).tendsto.eventually h] with t ht
    rw [add_right_comm x u]
    exact ht.symm
  exact (hd.apply j).difZ.trans (((hf.hasDifZ _).apply j).difZ).symm

end

open Room.Pairs

/-- Conditions for Vega beam tests, in actual chart slots, at a fixed orientation. -/
structure Lit {P : Polaris.Pier} (V : Vega P) (b : Bool) (w : ℝ) : Prop where
  width : ∃ t : ℝ, ∀ x ∈ V.win b, disc t x ⊆ P.box w x
  stays {x : KV 4} : x ∈ V.win b → P.box w x ⊆ V.win b
  light : LiftsOn (V.label b) (cap P b)
  wide {x : KV 4} : x ∈ V.win b → Hol (V.label b) (P.box w x)
  shift {x : KV 4} : x ∈ V.win b → ∀ t,
    V.label b (AxK.shiftT t x) = AxK.shiftT (Polaris.sign b * t) (V.label b x)
  hol {x : KV 4} : x ∈ V.win b → HolAt (V.pos b) (V.addr b x)
  fwd {x : KV 4} : x ∈ V.win b → V.pos b (V.addr b x) = x
  det {x : KV 4} : x ∈ V.win b → ExactPrice 0 (Jac (V.pos b) (V.addr b x)).det
  last {x : KV 4} : x ∈ V.win b → Price 0 ((Jac (V.pos b) (V.addr b x)).col 3)

variable {P : Polaris.Pier} {V : Vega P} {b : Bool} {w : ℝ}

theorem box_self (P : Polaris.Pier) (w) (x) : x ∈ P.box w x :=
  ⟨by rw [sub_self]; exact High.zero, by rw [sub_self]; exact High.zero⟩

theorem box_trans {y z} (h : z ∈ P.box w y) (k : y ∈ P.box w x) :
    z ∈ P.box w x :=
  ⟨h.1.sub_trans k.1, h.2.sub_trans k.2⟩

def mobile (V : Vega P) (b : Bool) (x : KV 4) := Jac (V.pos b) (V.addr b x)

theorem shift_cap (h : x ∈ cap P b) (t) : AxK.shiftT t x ∈ cap P b := by
  cases b <;> exact h

theorem shift_add (t) (y : KV 4) :
    AxK.shiftT t y = y + AxK.shiftT t (0 : KV 4) := by
  funext i
  rw [Pi.add_apply]
  fin_cases i
  · change y 0 + t = y 0 + (0+t)
    rw [zero_add]
  all_goals exact (add_zero _).symm

namespace Lit
variable (h : Lit V b w)
include h

theorem box_wide (hx : x ∈ V.win b) : WideZ (P.box w x) :=
  let ⟨t, H⟩ := h.width
  ⟨t, fun y hy _ hz => box_trans (H y (h.stays hx hy) hz) hy⟩

theorem box_near (hx : x ∈ V.win b) : NearZ x (P.box w x) :=
  (h.box_wide hx).near (box_self ..)

theorem win_near (hx : x ∈ V.win b) : NearZ x (V.win b) :=
  (h.box_near hx).mono (h.stays hx)

theorem wide_addr (hx : x ∈ V.win b) : Hol (V.addr b) (P.box w x) := by
  intro a ha hm i
  have z := h.wide hx ha hm
  fin_cases i
  · exact z 0
  · exact (Arc.const P.s).mul (z 1)
  · exact z 2
  · exact z 3

theorem addr_at (hx : x ∈ V.win b) : HolAt (V.addr b) x :=
  (h.wide_addr hx).atZ (h.box_near hx)

theorem light_addr : LiftsOn (V.addr b) (V.win b) := by
  have z := h.light.mono (show V.win b ⊆ cap P b from fun _ hx => hx.1)
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact z.apply 0
  · exact (LiftsOn.const P.s).mul (z.apply 1)
  · exact z.apply 2
  · exact z.apply 3

theorem shift_win (hx : x ∈ V.win b) (t) : AxK.shiftT t x ∈ V.win b := by
  refine ⟨shift_cap hx.1 t, ?_⟩
  rw [h.shift hx]
  exact hx.2

theorem shift_addr (hx : x ∈ V.win b) (t) :
    V.addr b (AxK.shiftT t x) = AxK.shiftT (Polaris.sign b * t) (V.addr b x) := by
  simp only [Vega.addr, h.shift hx]
  funext i
  fin_cases i <;> rfl

theorem cost (hx : x ∈ V.win b) : Price 0 (V.ray b x) := by
  have he : Price 0 |(Jac (V.pos b) (V.addr b x)).det|⁻¹ := by
    simpa only [neg_zero] using (h.det hx).abs.inv.price
  intro i j
  have h' := he.mul ((h.last hx i).mul (h.last hx j))
  simp only [add_zero] at h'
  exact h'

variable [ArcTheory]

omit [ArcTheory] in
theorem chart (hx : x ∈ V.win b) :
    EE.Spot.IsChartAt (V.pos b) (V.addr b x) :=
  ⟨fun i => (h.hol hx).apply i, (h.det hx).ne_zero⟩

theorem move (hx : x ∈ V.win b) :
    mobile V b x = (Jac (V.addr b) x)⁻¹ := by
  have he : ∀ᶠ y in nhdsZ x, y ∈ V.win b := h.win_near hx
  exact (Matrix.inv_eq_left_inv
    (jac_mul (h.addr_at hx) (h.hol hx) (he.mono fun _ hy => h.fwd hy))).symm

theorem det_addr (hx : x ∈ V.win b) :
    ExactPrice 0 (Jac (V.addr b) x).det := by
  have he : ExactPrice 0 (mobile V b x).det := h.det hx
  rw [h.move hx, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at he
  simpa only [inv_inv, neg_zero] using he.inv

theorem shift_mobile (hx : x ∈ V.win b) (t : K) :
    mobile V b (AxK.shiftT t x) = mobile V b x := by
  rw [h.move hx, h.move (h.shift_win hx t), shift_add]
  rw [jac_shift (v := AxK.shiftT (Polaris.sign b * t) 0) (h.addr_at hx)]
  have he : ∀ᶠ y in nhdsZ x, y ∈ V.win b := h.win_near hx
  filter_upwards [he] with y hy
  rw [← shift_add, h.shift_addr hy, ← shift_add]

theorem time (hx : x ∈ V.win b) :
    AxK.StationaryAt (V.ray b) x :=
  fun t => congrArg (fun j : KMat 4 4 =>
    |j.det|⁻¹ • Matrix.vecMulVec (j.col 3) (j.col 3)) (h.shift_mobile hx t)

theorem arc_mobile (hx : x ∈ V.win b) :
    Hol (mobile V b) (P.box w x) := by
  have he : Hol (Jac (V.addr b)) (P.box w x) :=
    fun _ ha hm i j =>
      ((h.wide_addr hx).apply i).hol_difZ_const (h.box_wide hx) (δ j) ha hm
  exact (he.matrix_invZ (fun _ hy => h.det_addr (h.stays hx hy))).congr fun _ hy =>
    (h.move (h.stays hx hy)).symm

theorem arc [ElemTheory] (hx : x ∈ V.win b) :
    Hol (V.ray b) (P.box w x) := by
  intro a ha hm i j
  have hj := h.arc_mobile hx ha hm
  let d := fun t => (mobile V b (a t)).det
  have he (t) (ht : t ∈ delta) : ExactPrice 0 (d t) := h.det (h.stays hx (hm ht))
  have he' (t) (ht : t ∈ delta) : ExactPrice 0 ((d t)^2) := by
    rw [sq]; simpa only [add_zero] using (he t ht).mul (he t ht)
  have hd : Arc d := hj.detZ
  have hs := (hd.pow 2).sqrt (he' 0 zero_mem_delta).low
    (fun _ ht => (he' _ ht).price.sub (he' _ zero_mem_delta).price)
  simp only [K.sqrt_sq_eq_abs] at hs
  exact (hs.inv (fun _ ht => (he _ ht).abs.price) (he _ zero_mem_delta).abs.low).mul
    ((hj i 3).mul (hj j 3))

variable [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem lifts_jac : LiftsOn (Jac (V.addr b)) (V.win b) := by
  obtain ⟨_, ht⟩ := h.width
  have cell (i j) : LiftsOn (fun y => Jac (V.addr b) y i j) (V.win b) := by
    have l := (h.light_addr.apply i).difZ_local (fun y hy =>
      ⟨(ht y hy).trans (h.stays hy), ((h.wide_addr hy).apply i).mono (ht y hy)⟩)
    have p : LiftsOn (fun y => (y, δ j)) (V.win b) := .pair .id (.const _)
    have e := l.comp p fun _ hy => ⟨hy, trivial⟩
    exact e
  exact LiftsOn.pi fun i => LiftsOn.pi (cell i)

theorem lifts_mobile : LiftsOn (mobile V b) (V.win b) := by
  obtain ⟨g, hg⟩ := h.lifts_jac
  exact ⟨fun y => (g y)⁻¹, fun _ hx _ hy =>
    (h.move hx).symm ▸ (hg hx hy).inv_mat (h.det_addr hx).ne_zero⟩

theorem beam : LiftsOn (V.ray b) (V.win b) := by
  obtain ⟨g, hg⟩ := h.lifts_mobile
  exact ⟨fun y =>
    |(g y).det|⁻¹ • Matrix.vecMulVec ((g y).col 3) ((g y).col 3),
    fun _ hx _ hy i j =>
      let e := hg hx hy
      (e.det.abs.inv (h.det hx).abs.ne_zero).mul ((e i 3).mul (e j 3))⟩

end Lit
end Beam

/-! ## Absorbing physical boxes -/

open Room.Polaris Room.Pairs
local infix:50 " ≤ₛ " => Polaris.LEstd

/-- Convenience for improving infinitesimal inequalities with a fixed slack. -/
def Slack (e : K) := ∃ r : ℝ, 0 < r ∧ K.real r = e

section
variable {e x y z : K}

theorem Slack.real {r : ℝ} (hr : 0 < r) : Slack (K.real r) := ⟨r, hr, rfl⟩

theorem Slack.pow (h : Slack e) (n : ℕ) : Slack (e^n) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨_, pow_pos hr n, map_pow _ _ _⟩

theorem Slack.exact (h : Slack e) : ExactPrice 0 e := by
  obtain ⟨r, hr, rfl⟩ := h
  exact .real hr.ne'

theorem Slack.pos (h : Slack e) : 0 < e := by
  obtain ⟨r, hr, rfl⟩ := h
  exact (map_zero K.real).symm.trans_lt (K.real_strictMono hr)

theorem Slack.bound (h : Slack e) (k : x ≤ₛ y) : x - y ≤ e := by
  obtain ⟨r, hr, rfl⟩ := h
  exact le_of_not_ge (fun q => k ⟨_, hr, q⟩)

theorem Slack.upper (h : Slack e) (k : x ≤ₛ y) : x ≤ e+y :=
  sub_le_iff_le_add.mp (h.bound k)

theorem Slack.small (h : Slack e) (k : High 0 x) : |x| ≤ e :=
  (k.abs_lt h.exact.low).le.trans (abs_of_pos h.pos).le

theorem leStd (h : x ≤ y) : x ≤ₛ y :=
  fun ⟨_, hr, k⟩ => (k.trans (sub_nonpos.mpr h)).not_gt (Slack.real hr).pos

theorem chainStd (h : x ≤ₛ y) (k : y ≤ₛ z) : x ≤ₛ z := by
  rintro ⟨r, hr, t⟩
  have he : 0 < r/2 := half_pos hr
  have a : x-y < K.real (r/2) := lt_of_not_ge fun q => h ⟨_, he, q⟩
  have b : y-z < K.real (r/2) := lt_of_not_ge fun q => k ⟨_, he, q⟩
  have c := add_lt_add a b
  rw [sub_add_sub_cancel, ← map_add, add_halves] at c
  exact c.not_ge t

theorem highStd (h : High 0 (x-y)) : x ≤ₛ y := by
  rintro ⟨r, hr, t⟩
  have s := Slack.real hr
  exact ((le_abs_self _).trans_lt ((h.abs_lt s.exact.low).trans_eq
    (abs_of_pos s.pos))).not_ge t

theorem absStd (h : High 0 (x-y)) : |x| ≤ₛ |y| :=
  highStd (by zprice +sign [h, abs_abs_sub_abs_le_abs_sub x y])

end

namespace Boxes

variable {P : Pier} {w : ℝ} {x y : KV 4}

theorem uniform [AxK.Theory] (P : Pier) (w : ℝ) :
    ∃ t, ∀ x, disc t x ⊆ P.box w x := by
  obtain ⟨p, hp⟩ : ∃ p, Price p (P.s⁻¹) := exists_price _
  refine ⟨max w (w-p), fun x y hy => ?_⟩
  obtain ⟨q, hq, hxy⟩ := mem_disc.mp hy
  constructor
  · exact hxy.high ((le_max_left ..).trans_lt hq)
  · rw [Pier.R, Pier.R, ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
    exact ((AxK.price_srad_sub hxy).mul hp).high
      (sub_lt_iff_lt_add.mp ((le_max_right ..).trans_lt hq))

/-- Angular aperture is unchanged at the level of `LEstd`. -/
theorem high_u [AxK.Theory] (hx : ExactPrice 0 (AxK.srad x))
    (hy : High 0 (y-x)) : High 0 (u y - u x) := by
  have hc : Price 0 (AxK.cylrad x) := by
    have h := AxK.price_srad_iff.mp hx.price
    have h₁ : Price 0 (x 1) := h 0
    have h₂ : Price 0 (x 2) := h 1
    unfold AxK.cylrad
    zprice [h₁, h₂]
  obtain ⟨_, hp, h⟩ := hy
  have hs := (AxK.price_srad_sub h).high hp
  have hd := (AxK.price_cylrad_sub h).high hp
  unfold u
  have hy' : ExactPrice 0 (AxK.srad y) := by zprice [hx, hs]
  rw [div_sub_div _ _ hy'.ne_zero hx.ne_zero]
  rw [show AxK.cylrad y * AxK.srad x - AxK.srad y * AxK.cylrad x =
    (AxK.cylrad y - AxK.cylrad x)*AxK.srad x - (AxK.srad y - AxK.srad x)*AxK.cylrad x by ring]
  zprice [hx, hc, hs, hd, hy']

theorem isom_high (b) (hx : High 0 (y-x)) : High 0 (isom b y 3 - isom b x 3) := by
  cases b
  · exact hx.apply 3
  · change High 0 (-y 3 - -x 3)
    rw [neg_sub_neg]
    exact hx.sub_symm.apply 3

theorem stays_cap [AxK.Theory] {b}
    (hw : 0 ≤ w) (hx : x ∈ cap P b)
    (hr : ExactPrice 0 (AxK.srad x)) (hs : Low 0 (isom b x 3))
    (hy : y ∈ P.box w x) :
    y ∈ cap P b := by
  have h := hy.1.mono hw
  refine ⟨⟨chainStd (absStd ?_) hx.1.1,
    chainStd (highStd (high_u hr h)) hx.1.2⟩, ?_⟩
  · rw [sub_sub_sub_cancel_right]
    exact hy.2.mono hw
  · zprice +sign [hs, hx.2, isom_high b h]

theorem stays_win [AxK.Theory] {V : Vega P} {b}
    (hw : 0 ≤ w) (hx : x ∈ V.win b)
    (hr : ExactPrice 0 (AxK.srad x)) (hs : Low 0 (isom b x 3))
    (hy : y ∈ P.box w x) (stable : High w (V.label b y - V.label b x)) :
    y ∈ V.win b :=
  ⟨stays_cap hw hx.1 hr hs hy, chainStd (absStd ((stable.mono hw).apply 2)) hx.2⟩

end Boxes

end

open Ultra ZoomCalc Room Room.Pairs
open Room.Polaris (Pier q)
open scoped Matrix

variable [Zoom]

/-! ## Relabeling and prices -/

/-- Vega scale for all four coordinates of a shot label. -/
def tag (B : Bay K) (c : V4 K) : V4 K :=
  ![c 0, B.R (c 1), B.p * c 2, B.unit gloss * c 3]

def mark (F : Fan K) (X : V4 K) :=
  tag F.bay (F.decode (F.bay.cap gloss X))

section
open scoped ZoomCalc.ZMove ZoomCalc.ZRead
variable {B : Bay K} {x y : V4 K} {β p : ℝ}

theorem tag_sub (B : Bay K) (x y : V4 K) :
    tag B x - tag B y =
    ![(x-y) 0, B.h * (x-y) 1, B.p * (x-y) 2, B.unit gloss * (x-y) 3] :=
  ext4 rfl ((add_sub_add_left_eq_sub ..).trans (mul_sub ..).symm)
    (mul_sub ..).symm (mul_sub ..).symm

theorem price_tag_sub (h : Lode.Temper B β) (k : Price p (x-y)) :
    Price p (tag B x - tag B y) := by
  rw [tag_sub]
  zprice [h.coin_h, h.grain, h.coin_unit, k]

theorem high_tag_sub (h : Lode.Temper B β) (k : High p (x-y)) :
    High p (tag B x - tag B y) :=
  let ⟨_, ha, hb⟩ := k; ⟨_, ha, price_tag_sub h hb⟩

theorem hol_tag (B : Bay K) (S) : Hol (tag B) S := by
  unfold tag Bay.R
  zmove

theorem lifts_tag (B : Bay K) : Lifts (tag B) := by
  obtain ⟨r, l⟩ := B.exists_link
  refine ⟨fun c => ![c 0, r.R (c 1), r.p * c 2, r.unit plain * c 3], ?_⟩
  unfold tag
  zread [l.R, l.p, l.unit]

end

variable {P : Pier}

/-- Alignment of a Vega label (at one pole) with the
scaled cap construction. -/
structure Train (V : Vega P) (b : Bool) (F : Fan K) (β : ℝ) : Prop where
  temper : Lode.Temper F.bay β
  chamber : Chamber F
  fires {c} : c ∈ cabin → ∃ w, Lode.Fires F β w c (F.bay.param gloss c)
  spin : P.s = F.bay.s
  grain : P.p = F.bay.p
  width : P.ep = F.bay.h
  south : F.bay.south = b
  Q : V.Q = wind / P.ep
  pitch : V.c = Radius.pitch
  label : V.label b = mark F

theorem cube {B : Bay K} {β : ℝ} (h : Lode.Temper B β) :
    B.h = B.e ^ 3 := by rw [Bay.h, pow_succ', h.ee]

/-! ## Hybrid point -/

theorem radius_srad (X : V4 K) : gloss.radius X = AxK.srad X := by
  simp only [AxK.srad, dotProduct, Fin.sum_univ_three, ← sq]; rfl

theorem isom_orient (B : Bay K) (X : V4 K) :
    Polaris.isom B.south X = B.orient X := by
  unfold Polaris.isom Bay.orient
  split
  · exact ext4 rfl rfl rfl rfl
  · rfl

theorem embed_cartesian (B : Bay K) (t r : K) (z : V2 K) :
    Polaris.embed B.south (Polaris.pt t z r) =
      B.cartesian gloss (K.sqrt 27 * t) r z := by
  simp only [Polaris.embed, Polaris.q_pt, Polaris.pt_0, Polaris.pt_3, isom_orient,
    Bay.cartesian, div_eq_mul_inv]
  apply congrArg
  refine ext4 rfl (mul_assoc ..).symm (mul_assoc ..).symm ?_
  exact congrArg (r * ·) (mul_one _)

/-- The colatitude sine is bounded above by the gnomonic norm. -/
theorem u_cartesian (B : Bay K) (t r : K) (z : V2 K) (hr : 0 < r) :
    Polaris.u (B.cartesian gloss t r z) ≤ gloss.norm z := by
  let s := r / gloss.secant z
  have hc (X : V4 K) : AxK.cylrad (B.orient X) = AxK.cylrad X := by
    unfold AxK.cylrad Bay.orient
    split
    · change K.sqrt (_ + (-X 2) ^ 2) = _
      rw [neg_sq]; rfl
    · rfl
  have hs : 0 ≤ s := (div_pos hr (secant_pos z)).le

  rw [Polaris.u, ← radius_srad, B.radius_cartesian _ _ _ hr.le,
    div_le_iff₀ hr, mul_comm _ r, Bay.cartesian, hc]
  change K.sqrt ((s * z 0)^2 + (s * z 1)^2) ≤ _
  rw [mul_pow, mul_pow, ← mul_add, ← show gloss.norm z ^ 2 = z 0 ^ 2 + z 1 ^ 2 by
    rw [norm_sq, dot2, sq, sq]]
  rw [← mul_pow, K.sqrt_sq (mul_nonneg hs (norm_nn _))]
  exact mul_le_mul_of_nonneg_right (div_le_self hr.le (secant_ge z)) (norm_nn _)

/-- Ideal scaled coordinates at a hybrid point using
the predicted *output* radius. -/
def ideal (B : Bay K) (V : Vega P) (Y : V4 K) : V4 K :=
  put (K.sqrt 27 * Y 0) ((V.rad (q Y) (Y 3) - rp) / B.h) (B.p⁻¹ • q Y)

/-- Ideal shot address, in scaled variables. -/
def trial (B : Bay K) (V : Vega P) (Y : V4 K) : V4 K :=
  let θ := V.turn (Y 3)
  let z := q Y
  ![K.sqrt 27 * (Y 0 - Two.length z θ), (Y 3 - rp) / B.h,
    Two.impact z θ / B.p, Two.length z θ / B.p]

namespace Train
variable {V : Vega P} {b : Bool} {F : Fan K} {β : ℝ} (h : Train V b F β)
variable {Y : V4 K}
include h

theorem ep : P.ep = F.bay.e ^ 3 := h.width.trans (cube h.temper)

theorem e30 : Brace.Initial 30 F.bay.e := by
  unfold Brace.Initial
  brace h.temper.small_e

theorem point_eq (Y) :
    V.point b Y = F.bay.cartesian gloss (K.sqrt 27 * Y 0)
      (3 + F.bay.s * V.rad (q Y) (Y 3)) (q Y) := by
  rw [Vega.point, Pier.here, h.spin, ← h.south, embed_cartesian]

theorem q_price : Price 0 V.Q := by
  rw [h.Q, h.width]
  zprice [wind_price, h.temper.coin_h]

theorem q_min : 2000 ≤ V.Q * P.ep := by
  rw [h.Q, h.width, div_mul_cancel₀ _ h.temper.coin_h.ne_zero]
  unfold wind
  brace

section
variable [ArcTheory] [ElemTheory]

theorem variation (hy : Y ∈ test P) :
    0 < difZ (V.rad (q Y)) (Y 3) 1 ∧
    |V.rad (q Y) (Y 3) - Y 3| ≤ 0.01 * P.ep :=
  Radius.test_variation V h.e30 (h.grain.trans h.temper.ee.symm) h.ep
    (by rw [h.Q, h.ep, wind]; brace h.e30) h.pitch hy

theorem band (hy : Y ∈ test P) :
    |V.rad (q Y) (Y 3) - Polaris.rp| ≤ 0.15 * P.ep :=
  (abs_sub_le _ (Y 3) _).trans <| (add_le_add (h.variation hy).2 hy.2).trans
    (by ring_nf; exact le_rfl)

theorem pos (hy : Y ∈ test P) :
    0 < 3 + F.bay.s * V.rad (q Y) (Y 3) := by
  brace [h.band hy, h.ep, show Polaris.rp = 0.116 from rfl]
    h.e30 h.temper.small_s

theorem cap_ideal (hy : Y ∈ test P) :
    F.bay.cap gloss (V.point b Y) = ideal F.bay V Y := by
  have p := h.pos hy
  rw [h.point_eq, Bay.cap, Bay.xcoord, F.bay.radius_cartesian _ _ _ p.le,
    F.bay.gno_cartesian _ _ _ p.ne', Bay.cartesian, Bay.orient_orient,
    add_sub_cancel_left, mul_div_cancel_left₀ _ h.temper.s.ne']
  rfl

omit [ArcTheory] [ElemTheory] in
theorem norm_q (hy : Y ∈ test P) : gloss.norm (q Y) ≤ 0.28 * F.bay.p := by
  have p := h.temper.p
  rw [← sq_le_sq₀ (norm_nn _) (by positivity), norm_sq, ← h.grain]
  exact hy.1

theorem point_cap (hy : Y ∈ test P) : V.point b Y ∈ cap P b := by
  have p := h.pos hy
  rw [h.point_eq]
  refine ⟨⟨leStd ?_, leStd ?_⟩, ?_⟩
  · rw [Pier.R, ← radius_srad, F.bay.radius_cartesian _ _ _ p.le,
      add_sub_cancel_left, h.spin, mul_div_cancel_left₀ _ h.temper.s.ne']
    exact (h.band hy).trans (by brace [h.ep] h.e30)
  · rw [h.grain]
    exact (u_cartesian _ _ _ _ p).trans <| (h.norm_q hy).trans
      (by brace [h.temper.ee.symm] h.e30)
  · rw [← h.south, isom_orient, Bay.cartesian, Bay.orient_orient]
    exact (div_pos p (secant_pos _)).le

theorem hold_ideal (hy : Y ∈ test P) : ideal F.bay V Y ∈ hold := by
  unfold ideal
  constructor
  · rw [put_one]
    change |(V.rad _ _ - Polaris.rp) / _| ≤ _
    brace [h.band hy, h.ep, cube h.temper] h.e30
  · rw [Pole.a, y_put]
    have hq := h.norm_q hy
    rw [← sq_le_sq₀ (norm_nn _) (by brace), norm_sq, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_sq]
    brace [hq, norm_nn (q Y), h.temper.ee.symm] h.e30

end

/-! ## The trial shot -/

theorem tag_trial (Y) :
    tag F.bay (trial F.bay V Y) = V.predict Y := by
  let v := Two.length (q Y) (V.turn (Y 3))
  refine ext4 rfl ?_ (mul_div_cancel₀ _ h.temper.p.ne') ?_
  · change rp + F.bay.h * ((Y 3 - rp) / F.bay.h) = Y 3
    rw [mul_div_cancel₀ _ h.temper.coin_h.ne_zero, add_sub_cancel]
  · change F.bay.p * K.sqrt 3 * (v / F.bay.p) = K.sqrt 3 * v
    rw [mul_comm _ (K.sqrt _), mul_assoc, mul_div_cancel₀ _ h.temper.p.ne']

theorem heading_trial (Y) :
    omega gloss ((trial F.bay V Y) 1) = Two.omega (V.turn (Y 3)) := by
  change Two.omega (wind * ((Y 3 - Polaris.rp) / F.bay.h)) = _
  rw [Vega.turn, h.Q, h.width, ← mul_div_assoc, div_mul_eq_mul_div]

theorem orbit_trial (Y) :
    F.bay.orbit (trial F.bay V Y) = ideal F.bay V Y := by
  let c := trial F.bay V Y
  let z := q Y
  let θ := V.turn (Y 3)
  let i := Two.impact z θ
  let v := Two.length z θ
  have hi : F.bay.p * c 2 = i := congrFun (h.tag_trial Y) 2
  have hv : F.bay.p * c 3 = v := mul_div_cancel₀ _ h.temper.p.ne'
  have hr : F.bay.R (c 1) = Y 3 := congrFun (h.tag_trial Y) 1
  have hu : K.sqrt (1+i^2) * K.sin v / K.cos v = Radius.run z θ := by
    rw [mul_div_assoc]; exact Radius.travel z θ
  have hs : c 0 + K.sqrt 27 * v = K.sqrt 27 * Y 0 := by
    change K.sqrt 27 * (Y 0 - v) + _ = _
    rw [mul_sub, sub_add_cancel]
  have ht : c 2 • J (Two.omega θ) + (Radius.run z θ / F.bay.p) • Two.omega θ =
      F.bay.p⁻¹ • z := by
    change (i / F.bay.p) • Two.normal θ + _ = _
    simp only [div_eq_inv_mul, mul_smul, ← smul_add]
    exact congrArg (F.bay.p⁻¹ • ·) (Radius.unfold_z _ _)
  have hw : omega gloss (c 1) = Two.omega θ := h.heading_trial Y
  change F.bay.orbit c = _
  simp only [Bay.orbit, hi, hv, hr, hu, hs, hw, ht, ideal, Vega.rad, h.pitch]
  rfl

theorem disk (hy : Y ∈ test P) (θ) :
    |Two.impact (q Y) θ| ≤ 0.28 * P.p ∧ |Two.length (q Y) θ| ≤ 0.28 * P.p :=
  (Radius.disk_estimate (by rw [h.grain]; have := h.temper.p; positivity) hy.1 θ).2

theorem cabin_trial (hy : Y ∈ test P) : trial F.bay V Y ∈ cabin := by
  change (|(Y 3 - Polaris.rp) / F.bay.h| ≤ _ ∧
    |Two.impact (q Y) (V.turn (Y 3)) / F.bay.p| ≤ _) ∧
    |Two.length (q Y) (V.turn (Y 3)) / F.bay.p| ≤ _
  brace [hy.2, h.ep, cube h.temper, h.disk hy (V.turn (Y 3)),
    h.grain, h.temper.ee.symm] h.e30

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem target (hy : Y ∈ test P) : Price β (V.label b (V.point b Y) - V.predict Y) := by
  have hx := h.hold_ideal hy
  have hc := h.cabin_trial hy
  rw [h.label, mark, h.cap_ideal hy, ← h.tag_trial]
  apply price_tag_sub h.temper
  apply (h.chamber.price_iff (h.chamber.mem hx) hc).mp
  rw [h.chamber.right hx, ← h.orbit_trial]
  exact (h.fires hc).choose_spec.orbit.sub_symm

theorem fits (hβ : 0 < β) (hy : Y ∈ test P) : V.point b Y ∈ V.win b := by
  refine ⟨h.point_cap hy, chainStd (absStd (((h.target hy) 2).high hβ)) (leStd ?_)⟩
  exact (h.disk hy _).1.trans (by brace [h.grain, h.temper.ee.symm] h.e30)

end Train

/-! ## Actual chart

Now include the window, decoding and beam estimates. Work on one
cap. On the **whole** cap, not just the illuminated window,
the address stays well within the working cabin and the position
map gives genuine chart coordinates; for this larger region one
needn't ask for paint to be lit.
-/

open DSL ZoomCalc.Cart Filter Cal

def stop (F : Fan K) (X : V4 K) :=
  F.decode (F.bay.cap gloss X)

/-- Small box in normalized labels; still with margin in the region
of genuine position agreement. -/
def coach (c : V4 K) :=
  |c 1| ≤ 0.55 ∧ |c 2| ≤ 0.75 ∧ |c 3| ≤ 0.75

theorem to_cabin {c} (hc : coach c) : c ∈ cabin :=
  ⟨⟨hc.1.trans (by brace), hc.2.1.trans (by brace)⟩, hc.2.2.trans (by brace)⟩

def untag (B : Bay K) (u : V4 K) :=
  B.normCoord gloss (unpack u)

theorem unpack_inj {u v} (h : unpack u = unpack v) : u = v :=
  ext4 (congrFun (congrArg Prod.fst h) 0) (congrFun (congrArg Prod.fst h) 1)
    (congrFun (congrArg Prod.fst h) 2) (congrArg Prod.snd h)

theorem hol_unpack (u) : HolAt unpack u :=
  (holAt_pi_iff.mpr fun i : Fin 3 => HolAt.id.apply i.castSucc).pair (HolAt.id.apply 3)

theorem hol_untag [ArcTheory] (B : Bay K) (u) : HolAt (untag B) u :=
  (B.hol_normCoord _ |>.at_disc (r:=0) mem_disc_self).comp (hol_unpack u)

namespace Train
variable {V : Vega P} {b : Bool} {F : Fan K} {β : ℝ} (h : Train V b F β)
include h

theorem label_eq (X) : V.label b X = tag F.bay (stop F X) :=
  congrFun h.label X

theorem seat (X) : unpack (V.addr b X) = F.bay.param gloss (stop F X) := by
  simp only [Vega.addr, h.label_eq, h.spin]
  exact Prod.ext (ext3 rfl rfl rfl) rfl

theorem untag_addr (X) : untag F.bay (V.addr b X) = stop F X := by
  rw [untag, h.seat, h.temper.normCoord_param]

end Train

/-- A cap with a genuine chart, all decoding inputs. -/
structure Arrives (V : Vega P) (b : Bool) (F : Fan K) (β w : ℝ)
    (g : Layer) : Prop extends Train V b F β where
  layer : F.g = g
  symm (X) : (g X).IsSymm
  det (X) : (g X).det ≠ 0
  pos (u) : coach (untag F.bay u) → V.pos b u = F.guide.Z (unpack u)
  north {X} : X ∈ cap P b → 2 ≤ F.bay.orient X 3
  box {X} : X ∈ cap P b →
    |F.bay.cap gloss X 1| ≤ 0.185 ∧ a (F.bay.cap gloss X) ≤ 0.6605
  high {A X Y} : X ∈ cap P b → 0 ≤ A → Y ∈ P.box A X →
    High A (F.bay.cap gloss Y - F.bay.cap gloss X)
  wet {X} : X ∈ cap P b → Hol (stop F) (P.box w X)
  shift {X} : X ∈ cap P b → ∀ t,
    stop F (AxK.shiftT t X) = AxK.shiftT (Polaris.sign b * t) (stop F X)

namespace Arrives
open scoped VBrace
variable {V : Vega P} {b : Bool} {F : Fan K} {β w : ℝ} {g : Layer}
variable (h : Arrives V b F β w g)
variable {A : ℝ} {X Y : V4 K}
include h

theorem holds (hx : X ∈ cap P b) : F.bay.cap gloss X ∈ hold :=
  ⟨(h.box hx).1.trans (by brace), (h.box hx).2.trans (by brace)⟩

theorem or_pos (hx : X ∈ cap P b) : 0 < F.bay.orient X 3 :=
  (by brace : (0:K) < 2).trans_le (h.north hx)

theorem srad (hx : X ∈ cap P b) : ExactPrice 0 (AxK.srad X) := by
  rw [← radius_srad]
  refine ⟨?_, low_of_one ((show (1:K) ≤ 2 from by brace).trans
    ((h.north hx).trans (F.bay.radius_ge _)))⟩
  have p : Price 0 (F.bay.cap gloss X 1) := by zprice +sign [(h.box hx).1]
  rw [← h.temper.r_cap, Bay.r, Bay.R, rp]
  zprice [h.temper.cost, h.temper.beta, h.temper.coin_h, p]

theorem isom_low (hx : X ∈ cap P b) : Low 0 (Polaris.isom b X 3) := by
  rw [← h.south, isom_orient]
  exact low_of_one (by brace [h.north hx])

theorem wide (hx : X ∈ cap P b) : Hol (V.label b) (P.box w X) := by
  rw [h.label]
  intro _ ha hm
  exact hol_tag F.bay Set.univ (h.wet hx ha hm) (fun _ _ => trivial)

theorem time_shift (hx : X ∈ cap P b) (t) :
    V.label b (AxK.shiftT t X) = AxK.shiftT (Polaris.sign b * t) (V.label b X) := by
  rw [h.label_eq, h.label_eq, h.shift hx]
  exact ext4 rfl rfl rfl rfl

theorem light_cap : LiftsOn (F.bay.cap gloss) (cap P b) :=
  let ⟨_, l⟩ := F.bay.exists_link
  ⟨_, (l.cap h.temper.toPositive).mono fun _ hx => (h.or_pos hx).ne'⟩

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem light : LiftsOn (V.label b) (cap P b) := by
  rw [h.label]
  exact (lifts_tag F.bay).comp (h.chamber.lifts_decode.comp h.light_cap fun _ => h.holds)
    (fun _ _ => trivial)

theorem cabin_stop (hx : X ∈ cap P b) : stop F X ∈ cabin :=
  h.chamber.mem (h.holds hx)

theorem z_stop (hx : X ∈ cap P b) : F.Z (stop F X) = F.bay.cap gloss X :=
  h.chamber.right (h.holds hx)

theorem stable [AxK.Theory] (hx : X ∈ cap P b) (ha : 0 ≤ A) (hy : Y ∈ P.box A X) :
    High A (V.label b Y - V.label b X) := by
  have hy' := Boxes.stays_cap ha hx (h.srad hx) (h.isom_low hx) hy
  rw [h.label_eq, h.label_eq]
  apply high_tag_sub h.temper
  apply (h.chamber.high_iff (h.cabin_stop hy') (h.cabin_stop hx)).mp
  rw [h.z_stop hy', h.z_stop hx]
  exact h.high hx ha hy

theorem err (hx : X ∈ cap P b) :
    size (F.bay.cap gloss X - line (stop F X)) ≤ 1/10^18 :=
  h.z_stop hx ▸ h.chamber.err (h.cabin_stop hx)

theorem one_close (hx : X ∈ cap P b) :
    |F.bay.cap gloss X 1 - stop F X 1| ≤ 1/10^18 :=
  ((Sizes.size_vec_le ..).mp (h.err hx)).2 1

theorem near (hx : X ∈ cap P b) :
    |P.R X - V.label b X 1| ≤ 0.01 * P.ep := by
  rw [h.label_eq, Pier.R, h.spin, ← radius_srad, ← h.temper.r_cap, Bay.r,
    add_sub_cancel_left, mul_div_cancel_left₀ _ h.temper.s.ne']
  change |F.bay.R _ - F.bay.R (stop F X 1)| ≤ _
  rw [Bay.R, Bay.R, add_sub_add_left_eq_sub, ← mul_sub, h.width]
  brace [h.one_close hx, cube h.temper] h.e30

theorem tight (hx : X ∈ cap P b) :
    |stop F X 1| ≤ 0.19 ∧ (stop F X 2)^2 + (stop F X 3)^2 ≤ 0.661^2 := by
  have e := a_lip (F.bay.cap gloss X) (line (stop F X))
  have p : 0 ≤ a (line (stop F X)) := norm_nn _
  have q : 0 ≤ a (F.bay.cap gloss X) := norm_nn _
  rw [← a_line]
  brace [h.box hx, h.one_close hx, h.err hx, e, p, q]

omit [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] in
theorem narrow (hx : X ∈ V.win b) (hs : Slack F.bay.e) :
    |stop F X 2| ≤ 0.33 := by
  have k := (hs.pow 3).upper hx.2
  rw [h.label_eq] at k
  change |F.bay.p * stop F X 2| ≤ _ at k
  rw [abs_mul, abs_of_pos h.temper.p, h.grain, ← le_div_iff₀' h.temper.p] at k
  exact k.trans (by brace [h.temper.ee.symm] h.e30)

theorem interior (hx : X ∈ cap P b) :
    ∀ᶠ u in nhdsZ (V.addr b X), coach (untag F.bay u) := by
  have hc := (hol_untag F.bay (V.addr b X)).contAtZ.tendsto
  rw [h.untag_addr] at hc
  filter_upwards [hc.eventually (eventually_high_nhdsZ 0)] with u hu
  have s : size (untag F.bay u - stop F X) ≤ 0.01 :=
    small_by hu (by zprice []) (by brace)
  unfold coach
  vbrace [h.tight hx, s]

theorem fwd (hx : X ∈ cap P b) : V.pos b (V.addr b X) = X := by
  have hc := of_eventually_nhdsZ (h.interior hx)
  rw [h.pos _ hc, h.seat]
  let z := F.guide.Z (F.bay.param gloss (stop F X))
  have e : F.bay.cap gloss z = F.bay.cap gloss X := h.z_stop hx
  exact (h.temper.cart_cap z (h.fires (h.cabin_stop hx)).choose_spec.north).symm.trans
    (e.symm ▸ h.temper.cart_cap X (h.or_pos hx))

theorem back (hx : X ∈ cap P b) :
    ∀ᶠ u in nhdsZ (V.addr b X), V.addr b (V.pos b u) = u := by
  filter_upwards [h.interior hx] with u hu
  have k : F.bay.cap gloss (V.pos b u) = F.Z (untag F.bay u) := by
    rw [h.pos _ hu, Fan.Z, untag, h.temper.param_normCoord]
  apply unpack_inj
  rw [h.seat, stop, k, h.chamber.left (to_cabin hu), untag, h.temper.param_normCoord]

/-- Chart identification in a germ around each address. -/
theorem matches_ride (hx : X ∈ cap P b) :
    ∀ᶠ u in nhdsZ (V.addr b X), Ruling.Matches (V.pos b) g F.guide u := by
  filter_upwards [eventually_eventually_nhdsZ (h.interior hx)] with u hu
  have hc := of_eventually_nhdsZ hu
  obtain ⟨_, p⟩ := h.fires (to_cabin hc)
  have k := p.guide
  rw [untag, h.temper.param_normCoord] at k
  exact ⟨⟨_, _, k⟩, hu.mono (fun v => h.pos v),
    congrFun h.layer.symm _, h.symm _, h.det _⟩

variable [Geod.ShootAPI]

theorem ruled (hx : X ∈ cap P b) (i) :
    EE.Spot.christ (EE.Spot.pull (V.pos b) g) (V.addr b X) i 3 3 = 0 :=
  Ruling.ruled F.guide (h.matches_ride hx) i

theorem hol_pos (hx : X ∈ cap P b) : HolAt (V.pos b) (V.addr b X) :=
  let m := of_eventually_nhdsZ (h.matches_ride hx)
  let ⟨_, _, r⟩ := m.ready
  ((Ruling.holAt_ride r).fst.comp (hol_unpack _)).congr m.pos.symm

theorem jac (hx : X ∈ cap P b) :
    Jac (V.pos b) (V.addr b X) = F.guide.jac (F.bay.param gloss (stop F X)) := by
  rw [← h.seat]
  ext i j
  have m := of_eventually_nhdsZ (h.matches_ride hx)
  exact congrFun ((Ruling.column m j).trans
    (Ruling.guide_col _ _ j).symm) i

theorem exact (hx : X ∈ cap P b) :
    ExactPrice 0 (Jac (V.pos b) (V.addr b X)).det := by
  rw [h.jac hx]
  exact (h.fires (h.cabin_stop hx)).choose_spec.jac

theorem last (hx : X ∈ cap P b) :
    Price 0 ((Jac (V.pos b) (V.addr b X)).col 3) := by
  rw [h.jac hx, Ruling.guide_col, Ruling.unpack_last]
  have e := (h.fires (h.cabin_stop hx)).choose_spec.extras
  have t := price_size.mp ((by zprice [] : Price 0 (100:K)).of_le (size_nonneg _) e)
  exact t.2

theorem lit [AxK.Theory] (hw : 0 ≤ w) : Beam.Lit V b w where
  width :=
    let ⟨_, k⟩ := Boxes.uniform P w
    ⟨_, fun _ _ => k _⟩
  stays hx _ hy := Boxes.stays_win hw hx (h.srad hx.1) (h.isom_low hx.1)
    hy (h.stable hx.1 hw hy)
  light := h.light
  wide hx := h.wide hx.1
  shift hx := h.time_shift hx.1
  hol hx := h.hol_pos hx.1
  fwd hx := h.fwd hx.1
  det hx := h.exact hx.1
  last hx := h.last hx.1

end Arrives

theorem good [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [AxK.Theory] [FilterTheory] [TransferTheory] [Geod.ShootAPI]
    {V : Vega P} {F : Bool → Fan K} {β w d : ℝ} {g : Layer}
    (h : ∀ b, Arrives V b (F b) β w g)
    (hw : 0 ≤ w) (ht : 0 ≤ P.T) (hβ : 0 < β) (hd : d ≤ β) :
    V.Good g w d where
  Q_price := (h false).q_price
  Q_min := (h false).q_min
  pitch := (h false).pitch.symm ▸ Radius.pitch_regular
  light b := (h b).light
  wide hx := (h _).wide hx
  stable ha hx hy := (h _).stable hx (ha.elim (fun e => e.symm ▸ hw) (fun e => e.symm ▸ ht)) hy
  shift hx := (h _).time_shift hx
  near hx := (h _).near hx
  beam b := ((h b).lit hw).beam
  arc hx := ((h _).lit hw).arc hx
  cost hx := ((h _).lit hw).cost hx
  time hx := ((h _).lit hw).time hx
  chart hx := ((h _).lit hw).chart hx
  forward hx := (h _).fwd hx.1
  back hx := (h _).back hx.1
  ruled hx := (h _).ruled hx.1
  mono hy := ((h false).variation hy).1
  radius hy := ((h false).variation hy).2
  fits b _ hy := (h b).fits hβ hy
  target b _ hy := ((h b).target hy).mono hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle

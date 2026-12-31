module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.SeamPass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClimate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthSpinBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Action inequality on a ray

Given a Pass, establish the regularity and first-order transport properties
of its slab and both its lots. Then show:
* the shear constraint at symbol level is preserved by transport;
* the profile action satisfies the rate inequality and stays uniformly
  coercive in its starting value, through this short slab.

All real, not complex transport. This file is internal to the seam-wave construction.

Proof map:
* Pass provides two WKB pilots, Weather on their common core,
  and exact eikonal symbol geometry (`Front`).
* Expand the WKB transport `T`. Use `trConn` in converting
  its scalar focusing term into box-phase, just what mass transport
  sees; the conformal difference is canceled by the derivative of ρ.
* Thus on the ray, the weighted profile follows the Einstein drift,
  with constant scalar rate.
* `Seat` collects instantaneous properties, `Track` holds on
  a ray from any label of the broader lot.
* For X and C drifts, metric energy on a track has an exact
  derivative, bounded both ways; this proves two-sided energy comparison.
* The principal constraint intertwines the reduced and C drifts,
  also with forcing. In particular its kernel is preserved (`preserve`).
* For shear readings use the DeWitt pairing instead. This gives
  all block-wise comparisons. Apply to a real column combination
  from a normalized array (`Lead.action`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section

open ER ER.Raw
open Ep (K)
open scoped EstAuto Accelerate FastAdditive

/-! ## The ambient weather -/

@[expose] public section

variable [Epoch] {R : Region}

/-- Host inverse tensor. -/
def Run.upar [Cur] (R : Region) (x : X 4) := invTen (R.host x)

namespace Weather

open Run

variable {S : Scale} {x : ℋ (X 4)} (h : Weather R S x)
include h

theorem lift : S.Lift K := Climate.lift h

theorem adm : S.g.Adm (tensor R.host x) := Climate.adm h .refl

theorem tempo : Ev (Temporal (tensor R.host x)) := h.adm.temporal

theorem det : Ev ((tensor R.host x).det ≠ 0) := h.tempo.mono fun h => h.lorentz.det

theorem u_low : S.Bd 0 (upar R x) :=
  Scale.Bd.zero_iff.mpr (h.adm.inv.clm packCLM)

theorem u : K.Tame x R.soft 0 (upar R) := by
  constructor
  · evt [h.host.tame.smooth, h.det] with g d
    exact (invTen_cAt d).comp _ g
  · have sym := (Climate.tensor_host h).tame.sym
    simp only [Real.rpow_zero] at sym ⊢
    have inv := sym.mat_inv h.det (h.lift.dom h.adm.inv)
    exact inv.clm packCLM

theorem host_grad : K.Tame x R.soft 0 (grad4 R.host) :=
  .pi fun i => h.host.high [i] (by simp)

theorem rho_mag : S.Mag 0 (R.rho x) := ⟨Scale.Bd.zero_iff.mpr h.rho.val, h.rho_lo⟩

end Weather
end

namespace Run.Pass
open scoped Dominance ER.PolyEst Price
variable [Epoch] {R : Region}

@[expose] public section
open scoped Est

variable (A : Pass R)

theorem gap : 2*R.mesh < A.m := by price only [A.ratio, R.mesh_pos]

theorem mpm : R.mesh ≤ A.m := by price only [A.ratio, R.mesh_pos]

theorem mag : K.Mag A.m A.a.M := A.freq

theorem pos : Ev (0 < A.a.M) := A.mag.lo.ne_zero.mono fun h => (len_nonneg _).lt_of_ne (Ne.symm h)

theorem soft (R : Region) : R.soft ≤ R.mesh := by price only [R.mesh_pos]

theorem half : Ev (R.safeAt (0.5*A.c.δ) A.a.pt) := by
  evt [A.safe, A.good.scope.margin.pos] with s h
  exact s.mono (by price only [h])

theorem small : WKB.Good A.c.S K A.lot R.soft := A.good.lot A.half A.pos

theorem slim : WKB.Good A.c.S K A.lot R.mesh := A.small.mono (soft R)

theorem broad : WKB.Good A.c.S K A.wide R.soft := by
  refine ⟨A.small.toRich, A.small.nonneg, A.small.opened, A.small.seam, A.small.mag,
    .all (fun [_] => isCompact_closedBall _ _), ?_⟩
  change Ev (Metric.closedBall _ (K.val ^ (-R.soft)) ⊆ Metric.closedBall (X.tail A.a.pt) (√A.c.d / 4))
  simp only [Atom.pt, X.tail_cons]
  apply Ev.mono _ (fun h => Metric.closedBall_subset_closedBall h)
  dominance only [A.c.eventual, A.good.d_mag, R.soft_pos]

theorem contains : Ev (A.lot.D ⊆ A.wide.D) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  change Ev (dist y A.a.z.1 ≤ K.val ^ (-R.soft))
  simp only [dist_eq_norm]
  exact R.box_cost hy _ (by price only [R.mesh_pos])

theorem contains_tube : Ev (A.lot.tube ⊆ A.wide.tube) := by
  evt [A.contains] with h
  rintro x ⟨t, y, d, e⟩
  exact ⟨t, y, h d, e⟩

variable {x : ℋ (X 4)}

abbrev Core (x : ℋ (X 4)) := Seam.Core A.lot.b x

-- Slab and core stability at negative-power distances.

section
variable {y : ℋ (X 4)} {q r s : ℝ}

abbrev time (r : ℝ) (x : ℋ (X 4)) := Ev (|x 0 - A.s| ≤ r*A.c.d)

theorem span (hx : A.time r x) (hr : r < 10) : Ev (x ∈ A.lot.all) := by
  evt [hx]
  change A.s - 10*_ < x 0 ∧ x 0 < A.s + 10*_
  constructor <;> linarith only [abs_le.mp hx, mul_lt_mul_of_pos_right hr A.c.pos]

private theorem margin (hy : K.Bd q (y-x)) (hq : q < 0) {a : ℝ} (ha : 0 < a) :
    Ev (‖y-x‖ ≤ a*A.c.d) ∧ Ev (‖y-x‖ ≤ a*A.lot.b.r) := by
  change _ ∧ Ev (_ ≤ a*√A.c.d)
  constructor <;> dominance only [hy, A.good.d_mag, A.c.eventual, ha, hq]

theorem time_add (hx : A.time r x) (hrs : r < s)
    (hy : K.Bd q (y - x)) (hq : q < 0) : A.time s y := by
  evt [hx, (A.margin hy hq (sub_pos.mpr hrs)).1] with hx h
  have hb : |y 0 - x 0| ≤ ‖y-x‖ := norm_le_pi_norm (y-x) 0
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hb, h, abs_le.mp hx]

theorem core_add (hx : A.Core x) (hy : K.Bd q (y-x)) (hq : q < 0)
    (ht : Ev (y ∈ A.lot.all)) : A.Core y := by
  obtain ⟨a, ha, h⟩ := hx.2
  obtain ⟨b, hab, hb⟩ := exists_between ha
  refine ⟨ht, b, hb, ?_⟩
  evt [(A.margin hy hq (sub_pos.mpr hab)).2, h] with d h
  refine (dist_triangle _ (X.tail x) _).trans ?_
  rw [dist_eq_norm, ← X.tail_sub]
  linarith only [X.norm_tail_le (y-x), d, h]

end

theorem safe_zone (hx : Ev (x ∈ A.lot.b.zone)) :
    Ev (R.safeAt (0.25*A.c.δ) x) := by
  evt [A.good.zone_safe A.half (by norm_num : (0.25 : ℝ) < 0.5), hx] with s hx
  exact s _ hx

theorem sky (hx : Ev (x ∈ A.lot.b.zone)) : Weather R A.c.S x :=
  A.good.scope.weather (A.safe_zone hx)

theorem air (hx : A.Core x) : Weather R A.c.S x := A.sky (A.small.zone hx)

theorem broad_pilot (k : Shape) : WKB.Pilot A.c.S K A.wide R.soft (waveEq R k) := by
  refine ⟨A.broad, .all (fun x _ => ?_), fun _ h => ((A.sky h).wave k).tame,
    fun _ h => Scale.Bd.zero_iff.mpr ((A.sky h).wave k).low.val⟩
  exact congrFun (k.prin R.frozen R.host) x

theorem pilot (k : Shape) : WKB.Pilot A.c.S K A.lot R.mesh (waveEq R k) :=
  have h := (A.broad_pilot k).mono (soft R)
  ⟨A.slim, h.wp, h.tame, h.low⟩

theorem centered : Ev (A.a.z.1 ∈ A.wide.D) := .all
  (Metric.mem_closedBall_self (Real.rpow_nonneg K.pos.le _))

theorem center : A.Core A.a.pt := by
  refine ⟨A.small.seam, ?_⟩
  simp only [Atom.pt, X.tail_cons]
  exact A.broad.label_near A.centered

def l [Cur] (x : X 4) := mv (upar R x) (A.ξ x)

theorem vel [Cur] (x : X 4) :
    Seam.vel (tensor R.host) A.s A.a.p x = A.l x := by
  change Mat.mv (Mat.inv (unpack (R.host x))) (A.ξ x) = _
  rw [← invTen_unpack]
  rfl

def η [Cur] (x : X 4) := timePartner (upar R x) (A.ξ x)

structure Front [Cur] (x : X 4) : Prop where
  temporal : Temporal (tensor R.host x)
  null : quad (upar R x) (A.ξ x) = 0
  future : 0 < A.l x 0

theorem validity (hx : A.Core x) : Ev (Seam.Valid (tensor R.host) A.s A.a.p x) :=
  A.small.valid hx

theorem front (hx : A.Core x) : Ev (A.Front x) := by
  evt [A.validity hx, (A.air hx).tempo] with v h
  refine ⟨h, ?_, A.vel x ▸ v.future⟩
  change Mat.bil (unpack (invTen (R.host x))) _ _ = 0
  rw [invTen_unpack]
  exact v.null

theorem cov (hx : A.Core x) : K.Tame x R.soft 0 A.ξ := A.small.tame_cov hx

theorem tick (hx : A.Core x) : A.c.S.Mag 0 (A.l x 0) := by
  simp only [← vel]
  exact A.small.vel_mag A.small.seam (.all le_rfl) hx A.small.mag

theorem vel_tame (hx : A.Core x) : K.Tame x R.soft 0 A.l := by
  unfold l
  polyest [(A.air hx).u, A.cov hx]

theorem partner (hx : A.Core x) : K.Tame x R.soft 0 A.η := by
  have hm := A.good.sk.mag (A.tick hx)
  have hb : K.Tame x R.soft 0 (fun y => (A.l y 0)⁻¹ • (dtCov : X 4)) := by est [A.vel_tame hx]
  change K.Tame x R.soft 0 (fun y => Raw.partner (upar R y) (A.ξ y) ((A.l y 0)⁻¹ • dtCov))
  polyest [(A.air hx).u, A.cov hx, hb]

theorem weight_pos (hx : A.Core x) : Ev (0 < A.weight x) :=
  (A.validity hx).mono fun v => Real.sqrt_pos.2 v.mass_pos

theorem mass_mag (hx : A.Core x) : K.Mag 0 (Seam.mass (tensor R.host) A.s A.a.p x) :=
  A.small.mass_mag A.small.seam A.small.r_le_k hx A.small.p_mag

theorem weight_mag (hx : A.Core x) : K.Mag 0 (A.weight x) := by
  have hp := (A.validity hx).mono fun v => v.mass_pos
  unfold weight
  dominance only [hp, A.mass_mag hx]

namespace Front

variable {A} [Cur] {x : X 4} (h : A.Front x)
include h

theorem det : Mat.det (unpack (R.host x)) ≠ 0 := h.temporal.lorentz.det

theorem inv : IsInv (R.host x) (upar R x) := invTen_isInv h.det

theorem pair : PairNull (upar R x) (A.ξ x) (A.η x) := timePartner_pair h.null h.future.ne'

theorem ne : A.ξ x ≠ 0 := by
  intro e
  have he : A.l x = 0 := by
    change Mat.mv _ _ = _
    rw [e, Mat.mv_zero]
  exact h.future.ne' (congrFun he _)

private theorem ell (k : Shape) :
    WKB.ell 1 (waveEq R k x).p = normalizer (R.host x) • unpack (upar R x) := by
  have wp : (waveEq R k x).p = Wave.wpOf (tensor R.host x) :=
    congrFun (k.prin R.frozen R.host) x
  rw [wp, WKB.ell_one _ h.temporal.wpOf_good.1, h.temporal.ell_wpOf]
  simp only [upar, normalizer, invTen_unpack]
  rfl

end Front

end

/-! ## Transport on a ray

Real root profile u satisfies transport T u = f. On multiplying by
ρ and the square root mass, the scalar divergence cancels, and the only
scalar term is the rate allowed for shear. This is why damping in action
variables gives our bound.
-/

section Box
open scoped ER.Tensor

omit [Epoch]

private theorem trace_eq {g u : Ten ℝ} (hu : IsInv g u) (p : Four (Ten ℝ)) (a : Aux ℝ) (k) :
    tr u (gamma u p k) =
      trConn u a (Raw.C g u p a) k + 2*mv u (z a) k := by
  rw [trConn_C hu]
  ein_tensor [tr, mv, gamma_pair, physD] with [hu]

private theorem box_raw {g : TenF} {x : X 4} (hd : (tensor g x).det ≠ 0)
    (s : Frozen) (φ : X 4 → ℝ) :
    let u := invTen (g x)
    let ξ := WKB.cov φ x
    (∑ i, ∑ j, unpack u i j * pds [i, j] φ x) =
      box (tensor g) φ x + 2 * (mv u ξ ⬝ᵥ z (s.a x)) +
        trConn u (s.a x) (s.C g x) ⬝ᵥ ξ := by
  intro u ξ
  have eu : (tensor g x).inv = unpack u := (invTen_unpack _).symm
  have h (k) : tr u (gamma u (grad4 g x) k) =
      trConn u (s.a x) (s.C g x) k + 2*mv u (z (s.a x)) k :=
    trace_eq (invTen_isInv hd) ..
  simp only [box, Mat.trace, eu, hess, ← unpack_gamma]
  ein_tensor +defeq [tr, mv, pds, List.foldr, dotProduct, ξ, WKB.cov, u] with [h]

end Box

variable (A : Pass R)

section
open scoped ER.PolyRel.Tactic
variable [Cur]

private def drift (x : X 4) : (k : Shape) → (k.Idx → ℝ) → k.Idx → ℝ
  | .red => eDrift (R.host x) (upar R x) (grad4 R.host x) (R.aux x) (A.ξ x)
  | .x => xDrift (upar R x) (R.aux x) (R.frozen.C R.host x) (A.ξ x)
  | .c => cDrift (R.host x) (upar R x) (R.aux x) (R.frozen.C R.host x) (A.ξ x)

private theorem lin (x : X 4) (k : Shape) : IsLinearMap ℝ (A.drift x k) := by
  cases k <;> simp only [drift] <;> polylinear

open scoped Matrix in
private theorem coeff (x : X 4) (k : Shape) (v : k.Idx → ℝ) :
    (∑ i, A.ξ x i • (waveEq R k x).b i) *ᵥ v =
      normalizer (R.host x) •
        ((2 : ℝ) • A.drift x k v + (trConn (upar R x) (R.aux x) (R.frozen.C R.host x) ⬝ᵥ A.ξ x) • v) := by
  let j := R.frozen.input R.host x
  cases k with
  | red => exact j.eCoeff_b _ _
  | x => exact j.xCoeff_b _ _
  | c => exact j.cCoeff_b _ _

open scoped Matrix in
omit [Epoch] [Cur] in
private theorem lower_order {ι : Type} [Fintype ι] (q : Wave.Coeff ι) (ξ : X 4) (v : ι → ℝ) :
    (fun k => ∑ i, ∑ j, (ξ i * q.low (some i) k j) • v j) =
      (∑ i, ξ i • q.b i) *ᵥ v := by
  funext k
  simp only [smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

private def div (x : X 4) :=
  box (tensor R.host) A.lot.φ x / 2 + A.l x ⬝ᵥ z (R.aux x)

private theorem expand {x : X 4} (hx : A.Front x) (k : Shape)
    (u : X 4 → k.Idx → ℝ) :
    WKB.T (waveEq R k) A.lot.φ u x = (2 * normalizer (R.host x)) •
      (fderiv ℝ u x (A.l x) + A.div x • u x - A.drift x k (u x)) := by
  let r := normalizer (R.host x)
  let L := WKB.ell 1 (waveEq R k x).p
  let τ := trConn (upar R x) (R.aux x) (R.frozen.C R.host x) ⬝ᵥ A.ξ x
  have mv : L.mv (A.ξ x) = r • A.l x := by
    unfold L
    rw [hx.ell k, Mat.smul_mv]
    rfl
  have diff : (∑ i, (2 * L.mv (A.ξ x) i) • pd i u x) =
      (2*r) • fderiv ℝ u x (A.l x) := by
    rw [mv, fderiv_eq_sum, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_smul, mul_assoc]
    rfl
  have tr : (∑ i, ∑ j, L i j * pds [i, j] A.lot.φ x) =
      r * (2 * A.div x + τ) := by
    unfold L
    simp only [hx.ell k, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [upar, box_raw hx.det R.frozen]
    change r * (_ + 2 * (A.l x ⬝ᵥ z (R.aux x)) + τ) = _
    unfold div
    ring
  dsimp only [WKB.T, WKB.trans]
  rw [show WKB.cov A.lot.φ = A.ξ from rfl, diff, tr, lower_order, A.coeff]
  module

/-- Multiplying a real root profile by a window transported along rays. -/
public theorem t_window {x : X 4} (hx : A.Front x) (k : Shape)
    {u : X 4 → k.Idx → ℝ} {a : X 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (ha : DifferentiableAt ℝ a x)
    (hw : fderiv ℝ a x (A.l x) = 0) :
    WKB.T (waveEq R k) A.lot.φ (fun x => a x • u x) x =
      a x • WKB.T (waveEq R k) A.lot.φ u x := by
  simp only [A.expand hx, fderiv_fun_smul ha hu, (A.lin x k).map_smul,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hw]
  module

private def speed (x : X 4) := (A.l x 0)⁻¹

private def bulk (x : X 4) := A.weight x * R.rho x

end

/-! ## Coercivity and the slow side of damping

We also need a lower bound for the energy derivative on a short
slab to compare with initial values both ways, in particular to
deduce exact purity from initial purity. Prove it with low estimates.
-/

/-- Extract the two metrics from `Norms`; true = constraint. -/
@[expose] public def side : Bool → Norms →L[ℝ] Ten ℝ
  | true => .snd ..
  | false => .fst ..

section
variable [Cur]

private def push (x : X 4) : Bool → X 4 → X 4
  | true => A.drift x .c
  | false => A.drift x .x

private def strain (x : X 4) (b : Bool) (v : X 4) : ℝ :=
  quad (gDrift (upar R x) (fun i => side b (grad4 R.norms x i)) (A.ξ x)) v +
  2 * bil (side b (R.norms x)) v (A.push x b v)

end

private theorem damp_pos [Cur] {x : X 4} (h : R.frozen.Damped R.host R.norms x) (b : Bool) :
    Mat.PosDef (unpack (side b (R.norms x))) := by
  cases b
  · exact h.posX
  · exact h.posC

section
variable {S : Scale} {x : ℋ (X 4)}

private theorem side_inverse (h : Weather R S x) (b : Bool) :
    S.Bd 0 (Mat.inv (unpack (side b (R.norms x)))) := by
  simp only [← invTen_unpack]
  have hb : S.Bd 0 (invTen (side b (R.norms x))) := by
    cases b
    · exact h.norms_invX
    · exact h.norms_invC
  exact Scale.Bd.zero_iff.mpr ((Scale.Bd.zero_iff.mp hb).clm unpackCLM)

public theorem side_lb (h : Weather R S x) (b : Bool) (v : ℋ (X 4)) :
    S.g.Dom (‖v‖^2) (quad (side b (R.norms x)) v) := by
  have : Ev (‖v‖^2 ≤ ‖Mat.inv (unpack (side b (R.norms x)))‖ * quad (side b (R.norms x)) v) :=
    h.damped.mono fun h => (damp_pos h b).norm_sq_le _
  dominance only [this, side_inverse h b]

omit [Epoch] in
private theorem grad_low {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {n : ℕ∞} (h : S.g.Sym n f x (fun _ => 1) 1)
    (hn : 1 ≤ n) (i : Fin 4) :
    S.g.Dom (pd i f x) 1 := by
  simpa only [mul_one] using (h.pd (l := 0) i hn).val

private theorem tension_low (h : Weather R S x) : S.g.Dom (R.frozen.C R.host x) 1 := by
  have u := Scale.Bd.zero_iff.mp h.u_low
  have d : S.g.Dom (grad4 R.host x) 1 := .pi (grad_low h.host.low (by decide))
  change S.g.Dom (Raw.C (R.host x) (upar R x) (grad4 R.host x) (R.aux x)) 1
  polyest [u, d, h.host.low.val, h.aux.low.val]

private theorem slow (hx : A.Core x) (b : Bool) (v : ℋ (X 4)) :
    A.c.S.g.Dom (A.strain x b v) (‖v‖ ^ 2) := by
  have h := A.air hx
  have m : A.c.S.g.Dom (fun i => side b (grad4 R.norms x i)) 1 :=
    .pi fun i => (grad_low h.norms le_rfl i).clm (side b)
  have p : A.c.S.g.Dom v ‖v‖ := by dominance only
  have ξ : A.c.S.g.Dom (A.ξ x) 1 := Scale.Bd.zero_iff.mp (A.small.bd_cov hx)
  have u := Scale.Bd.zero_iff.mp h.u_low
  have t : A.c.S.g.Dom (A.push x b v) ‖v‖ := by
    cases b <;> simp only [push, drift]
    · polyest [u, p, ξ, tension_low h, h.aux.low.val]
    · polyest [u, p, ξ, tension_low h, h.aux.low.val, h.host.low.val]
  unfold strain
  polyest [m, u, p, ξ, t, h.norms.val.clm (side b)] at ‖v‖

private def wall [Cur] := A.c.D.val ^ (1/2 : ℝ)

private theorem lower (hx : A.Core x) (b : Bool) (v : ℋ (X 4)) :
    Ev (|A.speed x * A.strain x b v| ≤ A.wall * quad (side b (R.norms x)) v) := by
  have h := A.air hx
  have d : A.c.S.g.Dom (A.speed x * A.strain x b v) (quad (side b (R.norms x)) v) := by
    unfold speed
    have ti := Scale.Bd.zero_iff.mp (by simpa only [neg_zero] using (A.tick hx).lo.inv)
    simpa only [one_mul] using ti.mul ((A.slow hx b v).trans (side_lb h b v))
  evt [A.good.sd.dom d (1/2) (by norm_num), h.damped] with d h
  rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ quad _ _ from (damp_pos h b).nonneg v)] at d

end

/-! ## Seat and track

At a core point we have all the instantaneous estimates. We record
them internally so that we can later work along an entire ray.
-/

private structure Seat [Cur] (x : X 4) : Prop extends A.Front x where
  valid : Seam.Valid (tensor R.host) A.s A.a.p x
  rho : 0 < R.rho x
  smooth : CAt 1 R.rho x
  drho : ∀ i, pd i R.rho x =
    R.rho x * (z (R.aux x) i + if i = 0 then Shape.red.rate R else 0)
  norms : CAt 1 R.norms x
  damp : R.frozen.Damped R.host R.norms x
  lower : ∀ b v, |A.speed x * A.strain x b v| ≤ A.wall * quad (side b (R.norms x)) v

private theorem seat {x : ℋ (X 4)} (hx : A.Core x) : Ev (A.Seat x) := by
  have h := A.air hx
  have lo : Ev (∀ b v, |A.speed x * A.strain x b v| ≤ A.wall * quad (side b (R.norms x)) v) :=
    Filter.eventually_all.mpr fun b => Ev.forall_iff.mpr (A.lower hx b)
  evt [A.front hx, A.validity hx, h.rho_pos, h.smooth_rho, h.drho, h.norms.uc 1 le_rfl,
    h.damped, lo] with f v p s d n dm lo
  exact ⟨f, v, p, s.lower le_top, d, n, dm, lo⟩

namespace Seat
variable [Cur] {A} {x : X 4} (h : A.Seat x)
include h

private theorem nz : normalizer (R.host x) ≠ 0 := by
  unfold normalizer
  rw [invTen_unpack]
  exact inv_ne_zero h.temporal.inv_zero_neg.ne

private theorem mass_d :
    DifferentiableAt ℝ A.weight x ∧
    fderiv ℝ A.weight x (A.l x) = A.weight x * (box (tensor R.host) A.lot.φ x / 2) := by
  let m := Seam.mass (tensor R.host) A.s A.a.p
  have hd := h.valid.smooth_mass.diff le_top
  have hp : 0 < m x := h.valid.mass_pos
  refine ⟨hd.sqrt hp.ne', ?_⟩
  have de := hd.hasFDerivAt.sqrt hp.ne'
  change fderiv ℝ (fun x => √(m x)) x (A.l x) = √(m x) * _
  rw [de.fderiv]
  rw [smul_apply, smul_eq_mul, ← A.vel, h.valid.mass_transport]
  change 1 / (2 * √(m x)) * (m x * box _ A.lot.φ _) = _
  field_simp
  rw [Real.sq_sqrt hp.le]

private theorem wt_d :
    DifferentiableAt ℝ A.bulk x ∧
    fderiv ℝ A.bulk x (A.l x) =
      A.bulk x * (A.div x + A.l x 0 * Shape.red.rate R) := by
  have p : fderiv ℝ R.rho x (A.l x) =
      R.rho x * (A.l x ⬝ᵥ z (R.aux x) + A.l x 0 * Shape.red.rate R) := by
    rw [fderiv_eq_sum]
    change (∑ i, A.l x i * pd i R.rho x) = _
    simp only [h.drho]
    simp_rw [mul_left_comm _ (R.rho x), ← Finset.mul_sum]
    simp [mul_add, Finset.sum_add_distrib, dotProduct]
  unfold bulk
  refine ⟨h.mass_d.1.mul h.smooth.diff1, ?_⟩
  rw [fderiv_fun_mul h.mass_d.1 h.smooth.diff1]
  simp only [add_apply, smul_apply, h.mass_d.2, p]
  unfold div
  ring

private theorem bulk_pos : 0 < A.bulk x :=
  mul_pos (Real.sqrt_pos.2 h.valid.mass_pos) h.rho

end Seat

section
variable [Cur]

private def pref (x : X 4) :=
  A.bulk x * A.speed x / (2 * normalizer (R.host x))

private theorem carry {p : ℝ → X 4} {t : ℝ} (h : A.Seat (p t))
    (hp : HasDerivAt p (A.speed (p t) • A.l (p t)) t)
    (k : Shape) {u : X 4 → k.Idx → ℝ} (hu : DifferentiableAt ℝ u (p t)) :
    let v := fun t => A.bulk (p t) • u (p t)
    HasDerivAt v
      (A.speed (p t) • A.drift (p t) k (v t) + Shape.red.rate R • v t +
        A.pref (p t) • WKB.T (waveEq R k) A.lot.φ u (p t)) t := by
  dsimp only
  have du := hu.hasFDerivAt.comp_hasDerivAt t hp
  have ds := h.wt_d.1.hasFDerivAt.comp_hasDerivAt t hp
  rw [map_smul] at du
  rw [map_smul, h.wt_d.2, smul_eq_mul] at ds
  rw [A.expand h.toFront k, pref,
    ← mul_smul (_ / _), div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h.nz), (A.lin _ k).map_smul]
  convert! ds.smul du using 1
  have rate : Shape.red.rate R =
      A.speed (p t) * A.l (p t) 0 * Shape.red.rate R := by
    rw [speed, inv_mul_cancel₀ h.future.ne', one_mul]
  simp only [Function.comp_apply]
  conv_lhs => rw [rate]
  module

private def I := A.lot.b.I

private structure Track (p : ℝ → X 4) : Prop where
  seat : ∀ t ∈ A.I, A.Seat (p t)
  mem : ∀ t ∈ A.I, p t ∈ A.lot.all
  deriv : ∀ t ∈ A.I, HasDerivAt p (A.speed (p t) • A.l (p t)) t
  ham : ∀ t ∈ A.I, HamAt Set.univ t (R.host ∘ p) (A.ξ ∘ p) (grad4 R.host (p t)) (A.speed (p t))
  short : Real.exp ((A.wall + 100) * (10*A.c.d)) ≤ 2

private def ray (y : X 3) (t : ℝ) := A.lot.event (y, t)

private theorem ray_start (y : X 3) : A.ray y A.s = X.cons A.s y := by
  change Seam.endpt _ A.s _ A.s = _
  rw [Seam.endpt, Ray.flow_self]
  rfl

open Filter Topology in
private theorem ham {t : ℝ} {z : Ray.Phase 3}
    (hf : Ray.Flows (tensor R.host) 0 A.s t z) :
    let y u := Ray.flow (tensor R.host) 0 A.s u z
    let p u := Ray.event u (y u)
    A.Seat (p t) →
    (∀ᶠ u in 𝓝 t, A.ξ (p u) = Ray.momentum (tensor R.host) 0 u (y u)) →
    HamAt Set.univ t (R.host ∘ p) (A.ξ ∘ p) (grad4 R.host (p t)) (A.speed (p t)) := by
  intro y p hs he
  have tk : Ray.tick (tensor R.host) 0 t (y t) = A.speed (p t) := by
    change Ray.clock (tensor R.host (p t)) _ _ = (A.l (p t) 0)⁻¹
    rw [Ray.clock_eq hs.temporal]
    change ((tensor R.host (p t)).inv.mv (Ray.momentum (tensor R.host) 0 t (y t)) 0)⁻¹ = _
    rw [← he.self_of_nhds, ← A.vel]
    rfl
  have h := (hf.along (I := Set.univ)).er
  have hh : pack ∘ tensor R.host = R.host := funext fun _ => pack_unpack _
  change HamAt Set.univ t ((pack ∘ tensor R.host) ∘ p)
    (fun u => Ray.momentum (tensor R.host) 0 u (y u)) (grad4 (pack ∘ tensor R.host) (p t))
    (1 * Ray.tick (tensor R.host) 0 t (y t)) at h
  rw [hh, one_mul, tk] at h
  refine ⟨h.det, hs.toFront.ne, hs.null, ?_, ?_⟩
  · rw [Function.comp_apply (f := A.ξ), he.self_of_nhds]
    exact h.metric
  · rw [Function.comp_apply (f := A.ξ), he.self_of_nhds, hasDerivWithinAt_univ]
    exact (hasDerivWithinAt_univ.mp h.freq).congr_of_eventuallyEq he

end

private theorem short : Ev (Real.exp ((A.wall + 100) * (10*A.c.d)) ≤ 2) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : Ev ((A.wall + 100) * (10*A.c.d) ≤ Real.log 2) := by
    unfold wall
    dominance only [h, A.c.mag]
  exact hh.mono fun h => (Real.exp_le_exp.mpr h).trans (Real.exp_log (by norm_num)).le

private theorem track {y : ℋ (X 3)} (hy : Seam.Near A.lot.b y) :
    Ev (A.Track (A.ray y)) := by
  have s : Ev (∀ t ∈ A.I, A.Seat (A.ray y t)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht => A.seat (A.small.core_event hy ht)
  have f : Ev (∀ t ∈ A.I, Ray.Flows (tensor R.host) 0 A.s t (y, A.a.p)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht =>
      (A.small.segment A.small.seam ht (z := (y, A.a.p)) hy A.small.p_ne).mono fun h => h.1
  have m : Ev (∀ t ∈ A.I, A.ξ (A.ray y t) =
      Ray.momentum (tensor R.host) 0 t (Ray.flow (tensor R.host) 0 A.s t (y, A.a.p))) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht =>
      A.small.cov_endpt A.small.seam ht (z := (y, A.a.p)) hy A.small.p_ne
  have d : Ev (∀ t ∈ A.I, HasDerivAt (A.ray y) (A.speed (A.ray y t) • A.l (A.ray y t)) t) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    simp only [speed, ← vel]
    exact A.small.deriv_endpt A.small.seam ht (z := (y, A.a.p)) hy A.small.p_ne
  evt [s, f, m, d, A.small.opened, A.short] with s f m d o sh
  exact ⟨s, fun _ h => h, d, fun t ht => A.ham (f t ht) (s t ht)
    ((o.eventually_mem ht).mono fun _ hu => m _ hu), sh⟩

/-! ## Energy on a track -/

section
omit [Epoch]

private theorem grow {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} {b : ℝ}
    (hf : ∀ x ∈ I, ∃ d, HasDerivAt f d x ∧ d ≤ b * f x)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    f t ≤ Real.exp (b * (t - s)) * f s := by
  let g x := Real.exp (b*(t-x)) * f x
  have hg (x) (hx : x ∈ I) : DifferentiableAt ℝ g x ∧ deriv g x ≤ 0 := by
    obtain ⟨d, hd, le⟩ := hf x hx
    have h := (((hasDerivAt_id' x).const_sub t).const_mul b).exp.mul hd
    refine ⟨h.differentiableAt, ?_⟩
    apply le_trans h.deriv.le
    price only [le, Real.exp_pos (b*(t-x))]
  have h : AntitoneOn g I :=
    antitoneOn_of_deriv_nonpos hI (fun x hx => (hg x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).1.differentiableWithinAt)
      (fun x hx => (hg x (interior_subset hx)).2)
  simpa only [g, sub_self, mul_zero, Real.exp_zero, one_mul] using h hs ht hst

private theorem compare {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} {b g : ℝ}
    (hf : ∀ x ∈ I, ∃ d, HasDerivAt f d x ∧ b*f x ≤ d ∧ d ≤ 2*g*f x)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (h0 : 0 ≤ f s) (ht0 : 0 ≤ f t)
    {w : ℝ} (hg : 2*g ≤ w) (hb : -b ≤ w) (hw : Real.exp (w * |t-s|) ≤ 2) :
    Gain g s t (f s) (f t) := by
  have hi : ∀ x ∈ I, ∃ d, HasDerivAt f d x ∧ d ≤ 2*g*f x := fun x hx =>
    let ⟨_, d, _, h⟩ := hf x hx
    ⟨_, d, h⟩
  have lo : ∀ x ∈ I, ∃ d, HasDerivAt (-f) d x ∧ d ≤ b * (-f) x := by
    intro x hx
    obtain ⟨_, d, h, _⟩ := hf x hx
    exact ⟨_, d.neg, by rwa [Pi.neg_apply, mul_neg, neg_le_neg_iff]⟩
  have two {x y} (hx : x ∈ I) (hy : y ∈ I) (hp : 0 ≤ f x)
      (eq : |y-x| = |t-s|) : f y ≤ 2*f x := by
    rcases le_total x y with h | h
    · refine (grow hI hi hx hy h).trans (mul_le_mul_of_nonneg_right ?_ hp)
      apply le_trans _ hw
      rw [Real.exp_le_exp, ← eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr h)
    · have a := grow hI lo hy hx h
      rw [Pi.neg_apply, Pi.neg_apply, mul_neg, neg_le_neg_iff,
        ← le_inv_mul_iff₀ (Real.exp_pos _), ← Real.exp_neg, ← neg_mul] at a
      refine a.trans (mul_le_mul_of_nonneg_right ?_ hp)
      apply le_trans _ hw
      rw [Real.exp_le_exp, ← eq, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr h)]
      exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
  exact ⟨grow hI hi hs ht, grow hI hi ht hs, two hs ht h0 rfl, two ht hs ht0 (abs_sub_comm ..)⟩

end

section
variable [Cur]

private theorem convex : Convex ℝ A.I := convex_Ioo _ _

private theorem start_time : A.s ∈ A.I := by
  change A.s ∈ Set.Ioo (A.s - 10*A.c.d) (A.s + 10*A.c.d)
  constructor <;> price only [A.c.pos]

omit [Epoch] [Cur] in
private theorem rate (k : Shape) (R : Region) : -49 ≤ k.rate R ∧ k.rate R ≤ 1 := by
  cases k <;> cases R <;> norm_num [Shape.rate]

private theorem wall_pos : 0 < A.wall := Real.rpow_pos_of_pos A.c.D.pos _

namespace Track
variable {A} {p : ℝ → X 4} (h : A.Track p)
include h

private theorem compare' {f : ℝ → ℝ} {b : ℝ} (k : Shape)
    (hf : ∀ x ∈ A.I, ∃ d,
      HasDerivAt f d x ∧ b*f x ≤ d ∧ d ≤ 2*k.rate R*f x)
    (hb : -b ≤ A.wall + 100)
    {t : ℝ} (ht : t ∈ A.I) (h0 : 0 ≤ f A.s) (ht0 : 0 ≤ f t) :
    Gain (k.rate R) A.s t (f A.s) (f t) := by
  refine compare A.convex hf A.start_time ht h0 ht0 (by price only [rate k R, A.wall_pos]) hb
    ((Real.exp_le_exp.mpr ?_).trans h.short)
  obtain ⟨lo, hi⟩ : t ∈ Set.Ioo (A.s - 10*A.c.d) (A.s + 10*A.c.d) := ht
  price only [lo, hi, A.wall_pos]

private theorem dmetric (b : Bool) {t : ℝ} (ht : t ∈ A.I) :
    HasDerivAt (fun s => unpack (side b (R.norms (p s))))
      (A.speed (p t) • unpack (gDrift (upar R (p t)) (fun i => side b (grad4 R.norms (p t) i))
        (A.ξ (p t)))) t := by
  have d := (h.seat t ht).norms.diff1.hasFDerivAt.comp_hasDerivAt t (h.deriv t ht)
  rw [map_smul, fderiv_eq_sum] at d
  have ds := (side b).hasFDerivAt.comp_hasDerivAt t d
  rw [map_smul, map_sum] at ds
  simp only [map_smul] at ds
  have de := unpackCLM.hasFDerivAt.comp_hasDerivAt t ds
  rw [map_smul] at de
  exact de

private theorem energy_d (b : Bool) {v : ℝ → X 4} {t : ℝ} (ht : t ∈ A.I)
    (hv : HasDerivAt v (A.speed (p t) • A.push (p t) b (v t) + Shape.red.rate R • v t) t) :
    let f s := quad (side b (R.norms (p s))) (v s)
    HasDerivAt f (A.speed (p t) * A.strain (p t) b (v t) + 2 * Shape.red.rate R * f t) t := by
  intro f
  have hv := hasDerivWithinAt_univ.mpr hv
  have d := hasDerivWithinAt_univ.mp
    (PathEst.within_bil (h.dmetric b ht).hasDerivWithinAt hv hv)
  rw [(damp_pos (h.seat _ ht).damp b).symm.bil _ (v t) (A := _)] at d
  convert! d using 1
  simp only [Mat.bil_add_right, Mat.bil_smul_right, Mat.smul_bil, smul_eq_mul]
  have eb (n : Ten ℝ) : bil n = Mat.bil (unpack n) := rfl
  simp only [strain, f, quad, eb]
  ring

private theorem aux_gain (b : Bool) (k : Shape) (v : ℝ → X 4)
    (dv : ∀ t ∈ A.I, HasDerivAt v
      (A.speed (p t) • A.push (p t) b (v t) + Shape.red.rate R • v t) t)
    {t : ℝ} (ht : t ∈ A.I) :
    let f s := quad (side b (R.norms (p s))) (v s)
    Gain (k.rate R) A.s t (f A.s) (f t) := by
  intro f
  have nn s (hs : s ∈ A.I) : 0 ≤ f s := (damp_pos (h.seat _ hs).damp b).nonneg _
  refine h.compare' (b := -(A.wall + 100)) k ?_ (by simp) ht (nn _ A.start_time) (nn _ ht)
  intro s hs
  have u := h.seat _ hs
  have lo : |A.speed (p s)*A.strain (p s) b (v s)| ≤ A.wall * f s := u.lower ..
  have nn := nn _ hs
  refine ⟨A.speed (p s) * A.strain (p s) b (v s) + 2*Shape.red.rate R*f s,
    h.energy_d b hs (dv _ hs), by price only [lo, nn, rate .red R], ?_⟩
  by_cases hz : f s = 0
  · price only [lo, hz]
  have hv : v s ≠ 0 := by
    intro e
    apply hz
    change Mat.bil _ _ _ = 0
    rw [e, Mat.bil_zero_left]
  have hi : A.strain (p s) b (v s) < -200 * A.l (p s) 0 * f s := by
    -- Damping from the installation, as a strict inequality.
    cases b
    · exact Strict.dampX u.damp _ u.null u.future _ hv
    · exact Strict.dampC u.damp _ u.null u.future _ hv
  have hi' : A.speed (p s) * A.strain (p s) b (v s) ≤ -200*f s := by
    have h := mul_le_mul_of_nonneg_left hi.le (inv_nonneg.mpr u.future.le)
    rwa [mul_comm (-200 : ℝ), mul_assoc (A.l (p s) 0), inv_mul_cancel_left₀ u.future.ne'] at h
  price only [hi', nn, rate k R, rate .red R]

end Track

end

/-! ## Preservation in the kernel of the principal constraint -/

@[expose] public section

variable [Cur]

/-- Real constraint symbol along `ξ`. -/
def S₀ (x : X 4) := (symC_linear (upar R x) (A.ξ x)).mk'

end

section
variable [Cur]

private def moves (k : Shape) (p : ℝ → X 4) (v : ℝ → k.Idx → ℝ) :=
  ∀ t ∈ A.I, HasDerivAt v (A.speed (p t) • A.drift (p t) k (v t) + Shape.red.rate R • v t) t

namespace Track
variable {A} {p : ℝ → X 4} (h : A.Track p)
include h

private theorem move_S₀ (v : ℝ → Ten ℝ)
    (dv : ∀ t ∈ A.I, ∃ F,
      HasDerivAt v (A.speed (p t) • A.drift (p t) .red (v t) + Shape.red.rate R • v t + F) t ∧
      A.S₀ (p t) F = 0) :
    A.moves .c p (fun t => A.S₀ (p t) (v t)) := by
  intro t ht
  obtain ⟨F, d, c⟩ := dv t ht
  have dc := (h.ham t ht).symC_deriv_add (a := R.aux (p t)) d.hasDerivWithinAt
  change HasDerivWithinAt _ (_ + A.S₀ (p t) F) _ _ at dc
  rw [c, add_zero, add_zero] at dc
  exact hasDerivWithinAt_univ.mp dc

private theorem no_creation {w : ℝ → X 4} (dw : A.moves .c p w)
    (hs : w A.s = 0) {t : ℝ} (ht : t ∈ A.I) : w t = 0 := by
  have d := (h.aux_gain true .c w dw ht).fw2
  apply (damp_pos (h.seat _ ht).damp true).eq_zero
  apply d.trans
  change 2 * Mat.bil _ _ _ ≤ 0
  rw [hs, Mat.bil_zero_left, mul_zero]

private theorem purity {u : X 4 → Ten ℝ}
    (du : COn ⊤ u A.lot.all)
    (hf : ∀ x ∈ A.lot.all, A.S₀ x (WKB.T (waveEq R .red) A.lot.φ u x) = 0)
    (hs : A.S₀ (p A.s) (u (p A.s)) = 0) {t : ℝ} (ht : t ∈ A.I) :
    A.S₀ (p t) (u (p t)) = 0 := by
  have d : A.moves .c p (fun t => A.S₀ (p t) (A.bulk (p t) • u (p t))) := by
    apply h.move_S₀
    intro t ht
    refine ⟨_, A.carry (h.seat _ ht) (h.deriv _ ht) .red ((du _ (h.mem _ ht)).diff le_top), ?_⟩
    rw [map_smul, hf _ (h.mem _ ht), smul_zero]
  have e := h.no_creation d (by rw [map_smul, hs, smul_zero]) ht
  rw [map_smul] at e
  exact (smul_eq_zero.mp e).resolve_left (h.seat _ ht).bulk_pos.ne'

end Track
end

/-- Preservation for broad-tube amplitudes (in particular on the
narrower lot by `contains_tube`). -/
public theorem preserve {u : ℋ (X 4 → Ten ℝ)}
    (du : Ev (COn ⊤ u A.lot.all))
    (supp : Ev (∀ x ∈ A.lot.all, x ∉ A.wide.tube → u x = 0))
    (hf : Ev (∀ x ∈ A.lot.all, A.S₀ x (WKB.T (waveEq R .red) A.lot.φ u x) = 0))
    (hs : Ev (∀ y, A.S₀ (X.cons A.s y) (u (X.cons A.s y)) = 0)) :
    Ev (∀ x ∈ A.lot.all, A.S₀ x (u x) = 0) := by
  have h : Ev (∀ y ∈ A.wide.D, A.Track (A.ray y)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hy => A.track (A.broad.label_near hy)
  evt [du, supp, hf, hs, h]
  intro x hx
  by_cases ht : x ∈ A.wide.tube
  · obtain ⟨_, y, hy, e⟩ := ht
    rw [← e]
    exact (h y hy).purity du hf (by rw [A.ray_start]; exact hs y) hx
  · rw [supp _ hx ht, map_zero]

/-! ## Profile action -/

section
variable [Cur]

private def score (k : Shape) (b : k.Block) (x : X 4) (e : Basis2 ℝ) (v : RootV k b) :=
  let y := sampling k b (R.host x) (A.ξ x) e v
  (metric (R.norms x) k b).bil y y

namespace Track
variable {A} {p : ℝ → X 4} (h : A.Track p) {e₀ e : Basis2 ℝ} {t : ℝ}
include h

private theorem shear (ht : t ∈ A.I)
    (hs : Screen (R.host (p A.s)) (A.ξ (p A.s)) e₀)
    (hf : Screen (R.host (p t)) (A.ξ (p t)) e)
    {v : ℝ → Ten ℝ} (dv : A.moves .red p v)
    (val : ∀ t ∈ A.I, A.S₀ (p t) (v t) = 0) :
    Gain (Shape.red.rate R) A.s t (readTT e₀ (v A.s) ⬝ᵥ readTT e₀ (v A.s))
      (readTT e (v t) ⬝ᵥ readTT e (v t)) := by
  let f t := deWitt (upar R (p t)) (v t) (v t) / 2
  have d (t) (ht : t ∈ A.I) : HasDerivAt f (2 * Shape.red.rate R * f t) t := by
    have dv := (dv t ht).hasDerivWithinAt (s := Set.univ)
    have d := (h.ham t ht).deWitt_deriv (a := R.aux (p t)) dv dv (val t ht) (val t ht)
    dsimp only [f]
    rw [← mul_div_assoc]
    exact (hasDerivWithinAt_univ.mp d).div_const 2
  have eq (t) (ht : t ∈ A.I) {e} (he : Screen (R.host (p t)) (A.ξ (p t)) e) :
      f t = readTT e (v t) ⬝ᵥ readTT e (v t) := by
    have g := (h.seat t ht).toFront
    rw [show f t = deWitt _ _ _ / 2 from rfl,
      deWitt_screen g.inv g.pair he (val t ht) (val t ht)]
    ring
  rw [← eq _ A.start_time hs, ← eq _ ht hf]
  refine h.compare' (b := 2 * Shape.red.rate R) .red
    (fun x hx => ⟨_, d x hx, le_rfl, le_rfl⟩)
    (by price only [rate .red R, A.wall_pos]) ht ?_ ?_
  · rw [eq _ A.start_time hs]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · rw [eq _ ht hf]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem score_gain (ht : t ∈ A.I)
    (hs : Screen (R.host (p A.s)) (A.ξ (p A.s)) e₀)
    (hf : Screen (R.host (p t)) (A.ξ (p t)) e)
    (k : Shape) (b : k.Block) {v : ℝ → RootV k b}
    (dv : A.moves (driver k b) p v)
    (val : ∀ t ∈ A.I, v t ∈ accepts k b (R.host (p t)) (A.ξ (p t))) :
    Gain (k.rate R) A.s t (A.score k b (p A.s) e₀ (v A.s)) (A.score k b (p t) e (v t)) := by
  induction k, b using Shape.visit
  · exact h.aux_gain true .c v dv ht
  · exact h.aux_gain false .x v dv ht
  · refine h.aux_gain true .red _ (h.move_S₀ v ?_) ht
    intro t ht
    exact ⟨0, by rw [add_zero]; exact dv t ht, map_zero _⟩
  · have e (x r w) : A.score .red 1 x r w = readTT r w ⬝ᵥ readTT r w :=
      Mat.one_bil ..
    rw [e, e]
    exact h.shear ht hs hf dv val
  · exact h.aux_gain false .red v dv ht

end Track

private theorem bundle (k : Shape) (p : ℝ → X 4)
    {ι : Type} [Fintype ι] (z : ι → ℝ) (w : ι → ℝ → k.Idx → ℝ)
    (dw : ∀ i, A.moves k p (w i)) :
    A.moves k p (fun t => ∑ i, z i • w i t) := by
  intro t ht
  let L : (k.Idx → ℝ) →ₗ[ℝ] k.Idx → ℝ :=
    A.speed (p t) • (A.lin (p t) k).mk' + Shape.red.rate R • LinearMap.id
  change HasDerivAt _ (L (∑ i, z i • w i t)) t
  simp only [map_sum, map_smul]
  exact HasDerivAt.fun_sum (fun i _ => (dw i t ht).const_smul (z i))

/-- Bridge between profile energy (dye applied to the receiver)
and score (energy of the transported weighted combination). -/
private theorem energy_eq (k : Shape) (b : k.Block) (u : Lens k b → X 4 → RootV k b)
    (x : X 4) (e : Basis2 ℝ) (z : Lens k b → ℝ) :
    A.energy k b u x e z = A.score k b x e (∑ i, z i • A.bulk x • u i x) := by
  have rz : sampling k b (R.host x) (A.ξ x) e (∑ i, z i • A.bulk x • u i x)
      = R.rho x • (A.receiver k b u x e).mv z := by
    simp only [map_sum, map_smul]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mat.mv, receiver, bulk,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [energy, score, dye, dyeMetric, rz, Mat.smul_bil,
    Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, sq, mul_assoc]

end

variable {A} {k : Shape} {b : k.Block} {u : ℋ (Lens k b → X 4 → RootV k b)}

public theorem Lead.action (h : A.Lead k b u) : Ev (A.Action k b u) := by
  have htr := A.track (A.broad.label_near A.centered)
  have he : Ev (∀ t ∈ A.I,
      Seam.endpt (tensor R.host) A.s A.a.z t = A.ray A.a.z.1 t) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht => A.good.normalized A.half A.pos ht
  have hu : Ev (∀ i, ∀ x ∈ A.lot.all,
      CAt ⊤ (u i) x ∧ WKB.T (waveEq R (driver k b)) A.lot.φ (u i) x = 0 ∧
      u i x ∈ accepts k b (R.host x) (A.ξ x)) := by
    refine Filter.eventually_all.mpr fun i => ?_
    have a := h.profile i
    evt [a.broad.smooth, a.solution, a.valid] with d s v
    exact fun x hx => ⟨d x hx, s hx, v x hx⟩
  evt [htr, he, hu, h.normalized] with tr he hu hn
  intro t ht
  rw [he t ht]
  dsimp only
  let p := A.ray A.a.z.1
  have start : p A.s = A.a.pt := A.ray_start _
  rw [← start] at hn
  obtain ⟨e₀, hs, init⟩ := hn
  intro e hf z
  rw [← init z, A.energy_eq, A.energy_eq]
  let field := fun i t => A.bulk (p t) • u i (p t)
  refine tr.score_gain ht hs hf k b (v := fun t => ∑ i, z i • field i t)
    (A.bundle _ p z field ?_)
    (fun _ ht => Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hu i _ (tr.mem _ ht)).2.2)))
  intro i t ht
  obtain ⟨d, q, _⟩ := hu i _ (tr.mem _ ht)
  have dv := A.carry (tr.seat _ ht) (tr.deriv _ ht) _ (d.diff le_top)
  dsimp only at dv
  rwa [q, smul_zero, add_zero] at dv

end Run.Pass

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

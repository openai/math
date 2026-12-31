module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Damping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Differential
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Metric and auxiliary transport

See Ha2–3. This API covers the diagonal half-order transport calculations for the
Einstein reduction, including sharp growth. There are two contracts:

* `RateAPI`: infinitesimal identities on an arbitrary first jet;
* `TransportAPI`: sharp bound along abstract rays (with generalized first-jet data),
  assuming damping, mild frequency ratios and a compact range.

We deduce the segment results for actual wave coefficients with matching data
(`transport_sharp` and `transport_aux`), including polarization evolution.

Time parameter is coordinate time, as for `WJ.LC.transportHalf`. Thus the ray with
null covector ζ has velocity `rayVel g ζ`. The exact half-density weight in which
polarization is preserved is

    exp(σ / 2) * flux u

where the derivative of σ is part of the first-jet data, and `flux u` is positive
on the good region. It is this same weight for the auxiliary decay tests. The segment
statements here use dσ = −2 v dt for a constant v (giving sharp growth at rate v),
the case needed for the stabilizer bounds.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.EAlg

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Matrix _root_.Set _root_.Filter SmoothBranching.WJ SmoothBranching.Bichar
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

local notation "Z" => Param × Jet1 G
local notation "JE" => Jet1 Energies
local notation "ProdK" => (Param × Jet1 G) × JE

/-! ## Ray calculus at a first jet -/

/-- Good metric and nonzero null covector. -/
structure RayNull (u : G) (ζ : X) : Prop where
  good : Good u
  ne : ζ ≠ 0
  null : quadChar (body u) ζ = 0

def rayDA (z : Z) (i : Ix) : M := fderiv ℝ psym z.2.1 (z.2.2 i)

def rayDU (z : Z) (ζ : X) : G :=
  ∑ i, rayVel (body z.2.1) ζ i • z.2.2 i

def rayDK (z : Z) (ζ : X) : X :=
  fun i => -bil (rayDA z i) ζ ζ / (2 * (psym z.2.1 *ᵥ ζ) 0)

/-- Ray direction of change of (u,ζ). -/
def rayD (z : Z) (ζ : X) : G × X :=
  (rayDU z ζ, rayDK z ζ)

def rayDiv (z : Z) : X :=
  fun j => ∑ i, rayDA z i i j

def flux (u : G) : ℝ := Real.exp (size u) * √(den u * dvol (body u))

/-- Logarithmic derivative of the weight `exp(σ / 2) * flux u`. -/
def drift (z : Z) (ζ : X) : ℝ :=
  rayVel (body z.2.1) ζ ⬝ᵥ z.1.2.1.1 / 2 +
    fderiv ℝ flux z.2.1 (rayDU z ζ) / flux z.2.1

def rayGen (z : Z) (ζ : X) : N :=
  LC.rate (psym z.2.1) (rayDiv z) (form.linB z) ζ

def rayGenCW (z : Z) (ζ : X) : M :=
  LC.rate (psym z.2.1) (rayDiv z) (cw z).b ζ

def rayGenXW (z : Z) (ζ : X) : M :=
  LC.rate (psym z.2.1) (rayDiv z) (xw z).b ζ

section

variable {u : G} {ζ : X} {r : ℝ}

theorem RayNull.q (h : RayNull u ζ) : rayVec (body u) ζ 0 ≠ 0 :=
  rayVec_ne h.good.sliced h.ne h.null

theorem psym_mulVec (u ζ) :
    psym u *ᵥ ζ = (den u)⁻¹ • rayVec (body u) ζ :=
  smul_mulVec ..

theorem psym_time_ne {u ξ} (h : Good u) (hq : rayVec (body u) ξ 0 ≠ 0) :
    (psym u *ᵥ ξ) 0 ≠ 0 := by
  rw [psym_mulVec, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero h.den_pos.ne') hq

theorem RayNull.time (h : RayNull u ζ) : (psym u *ᵥ ζ) 0 ≠ 0 :=
  psym_time_ne h.good h.q

theorem RayNull.psym_null (h : RayNull u ζ) : bil (psym u) ζ ζ = 0 := by
  rw [bil, psym_mulVec, dotProduct_smul]
  exact (congrArg ((den u)⁻¹ • ·) h.null).trans (smul_zero _)

theorem RayNull.smul (h : RayNull u ζ) (hr : r ≠ 0) : RayNull u (r • ζ) :=
  ⟨h.good, smul_ne_zero hr h.ne, by rw [quadChar_smul, h.null, mul_zero]⟩

theorem flux_pos (h : Good u) : 0 < flux u :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos h.den_pos (dvol_pos h.det_ne)))

theorem rayDU_smul (z) (hr : r ≠ 0) (ζ) : rayDU z (r • ζ) = rayDU z ζ := by
  simp only [rayDU, rayVel_smul _ hr]

theorem rayDK_smul (z) (hr : r ≠ 0) (ζ) : rayDK z (r • ζ) = r • rayDK z ζ := by
  funext i
  rw [rayDK, bil_smul_left, bil_smul_right, mulVec_smul]
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (2 : ℝ),
    ← mul_neg, mul_div_mul_left _ _ hr, ← mul_neg, mul_div_assoc]
  rfl

theorem drift_smul (z) (hr : r ≠ 0) (ζ) : drift z (r • ζ) = drift z ζ := by
  rw [drift, drift, rayVel_smul _ hr, rayDU_smul _ hr]

theorem rayGen_smul (z) (hr : r ≠ 0) (ζ) : rayGen z (r • ζ) = rayGen z ζ :=
  LC.rate_smul _ _ _ _ hr

theorem rayGenCW_smul (z) (hr : r ≠ 0) (ζ) : rayGenCW z (r • ζ) = rayGenCW z ζ :=
  LC.rate_smul _ _ _ _ hr

theorem rayGenXW_smul (z) (hr : r ≠ 0) (ζ) : rayGenXW z (r • ζ) = rayGenXW z ζ :=
  LC.rate_smul _ _ _ _ hr

end

section Regular
open scoped SmoothBranching.SmoothAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}
variable {z : E → Z} {ζ : E → X}

theorem flux_cd {u : E → G} (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => flux (u y)) x := by
  unfold flux
  smooth_at [size_cd, den_cd, dvol_cd, body_cd]
  · exact h
  · exact h.det_ne
  · exact (mul_pos h.den_pos (dvol_pos h.det_ne)).ne'

theorem rayDA_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => rayDA (z y)) x := by
  have hA : ContDiffAt ℝ n (fderiv ℝ psym) (z x).2.1 :=
    (psym_cd (n := n + 1) contDiffAt_id h).fderiv_right le_rfl
  exact contDiffAt_pi.mpr fun i =>
    (hA.comp x hz.snd.fst).clm_apply (contDiffAt_pi.mp hz.snd.snd i)

theorem rayDU_cd (hz : ContDiffAt ℝ n z x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (z x).2.1) (hq : rayVec (body (z x).2.1) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rayDU (z y) (ζ y)) x := by
  unfold rayDU
  smooth_at [rayVel_cd, body_cd]
  · exact h.det_ne
  · exact hq

theorem rayDK_cd (hz : ContDiffAt ℝ n z x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (z x).2.1) (hq : rayVec (body (z x).2.1) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rayDK (z y) (ζ y)) x := by
  unfold rayDK bil
  smooth_at [rayDA_cd, psym_cd]
  · exact h
  · exact mul_ne_zero two_ne_zero (psym_time_ne h hq)

theorem rayDiv_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => rayDiv (z y)) x := by
  unfold rayDiv
  smooth_at [rayDA_cd]
  exact h

theorem drift_cd (hz : ContDiffAt ℝ n z x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (z x).2.1) (hq : rayVec (body (z x).2.1) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => drift (z y) (ζ y)) x :=
  (((rayVel_cd (body_cd hz.snd.fst) hζ h.det_ne hq).dotProduct
    hz.fst.snd.fst.fst).div_const _).add
    (((((flux_cd (n := n + 1) contDiffAt_id h).fderiv_right le_rfl).comp x
      hz.snd.fst).clm_apply (rayDU_cd hz hζ h hq)).div (flux_cd hz.snd.fst h) (flux_pos h).ne')

theorem linB_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => form.linB (z y)) x := by
  have hr : ContDiffAt ℝ n (fun y => fderiv ℝ form.rhs (z y)) x :=
    ((form_rhs_cd (n := n + 1) contDiffAt_id h).fderiv_right le_rfl).comp x hz
  unfold Form.linB
  smooth_at

private theorem gen_cd {I : Type} [Fintype I] [DecidableEq I] {b : E → Ix → Matrix I I ℝ}
    (hz : ContDiffAt ℝ n z x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (z x).2.1) (hq : rayVec (body (z x).2.1) (ζ x) 0 ≠ 0)
    (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => LC.rate (psym (z y).2.1) (rayDiv (z y)) (b y) (ζ y)) x := by
  have hr := LC.rate_cd (n := n) (d := rayDiv (z x)) (B := b x) (psym_time_ne h hq)
  exact hr.comp x
    ((psym_cd hz.snd.fst h).prodMk ((rayDiv_cd hz h).prodMk (hb.prodMk hζ)))

theorem rayGen_cd (hz : ContDiffAt ℝ n z x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (z x).2.1) (hq : rayVec (body (z x).2.1) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rayGen (z y) (ζ y)) x :=
  gen_cd hz hζ h hq (linB_cd hz h)

theorem rayGenCW_cd (hz : ContDiffAt ℝ n z x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (z x).2.1) (hq : rayVec (body (z x).2.1) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rayGenCW (z y) (ζ y)) x :=
  gen_cd hz hζ h hq (cw_cd hz h).snd.fst

theorem rayGenXW_cd (hz : ContDiffAt ℝ n z x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (z x).2.1) (hq : rayVec (body (z x).2.1) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rayGenXW (z y) (ζ y)) x :=
  gen_cd hz hζ h hq (xw_cd hz h).snd.fst

end Regular

/-- Infinitesimal equations, valid independently of damping (and even of whether the
first-jet data come from smooth vacuum metrics).

`sC` intertwines metric-wave and constraint-wave transport, and `sJ` intertwines
gauge-wave and metric-wave transport. On ker(`sC`), `tt` is invariant modulo the
scalar weight. In a moving screen, the weighted polarization rotates at twice the
screen turn rate.
-/
class RateAPI : Prop where
  rate_cw {z : Z} {ζ} (h : RayNull z.2.1 ζ) (c) :
    (rayGenCW z ζ *ᵥ c) + drift z ζ • c =
      rateC z.1.1.1 (body z.2.1) (H z) ζ c
  rate_xw {z : Z} {ζ} (h : RayNull z.2.1 ζ) (v) :
    (rayGenXW z ζ *ᵥ v) + drift z ζ • v =
      rateX z.1.1.1 (body z.2.1) (H z) ζ v
  rate_sC {z : Z} {ζ} (h : RayNull z.2.1 ζ) :
    fderiv ℝ (fun y : G × X => sC y.1 y.2) (z.2.1, ζ) (rayD z ζ) + sC z.2.1 ζ * rayGen z ζ =
      rayGenCW z ζ * sC z.2.1 ζ
  rate_sJ {z : Z} {ζ} (h : RayNull z.2.1 ζ) :
    fderiv ℝ (fun y : G × X => sJ y.1 y.2) (z.2.1, ζ) (rayD z ζ) + sJ z.2.1 ζ * rayGenXW z ζ =
      rayGen z ζ * sJ z.2.1 ζ
  rate_tt {z : Z} {ζ} (h : RayNull z.2.1 ζ) {k l}
      (hk : sC z.2.1 ζ *ᵥ k = 0) (hl : sC z.2.1 ζ *ᵥ l = 0) :
    let R := tt z.2.1
    let A := rayGen z ζ
    k ⬝ᵥ (fderiv ℝ tt z.2.1 (rayDU z ζ) + Aᵀ * R + R * A +
      (2 * drift z ζ) • R) *ᵥ l = 0
  rate_screen {u : X → G} {x : ℝ → X} {p : ℝ → V 3} {e : ℝ → Spin.Pair} {t a ζ k}
      (params : Param)
      (hu : DifferentiableAt ℝ u (x t)) (h : Good (u (x t)))
      (hw : ζ = wav (mat (body (u (x t)))) (p t))
      (hx : HasDerivAt x (rayVel (body (u (x t))) ζ) t)
      (he : Spin.Turns (fun y => mat (body (u y))) x p e t a)
      (hk : sC (u (x t)) ζ *ᵥ k = 0) :
    let b := fun r => screen (e r) * lift (u (x r))
    let z := (params, j1 u (x t))
    (deriv b t + b t * rayGen z ζ + drift z ζ • b t -
      ((2 * a) • (!![0, -1; 1, 0] : Mat 2 2)) * b t) *ᵥ k = 0

export RateAPI (rate_cw rate_xw rate_sC rate_sJ rate_tt rate_screen)

theorem sC_compl {u : G} {ζ : X} (hu : Good u) (hζ : ζ ≠ 0) :
    sC u ζ * (1 - proj2 u ζ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, sC_proj2 hu hζ, sub_self]

section

variable [RateAPI] {z : Z} {ζ : X}

theorem rate_proj2 (h : RayNull z.2.1 ζ) :
    (fderiv ℝ (fun y : G × X => proj2 y.1 y.2) (z.2.1, ζ) (rayD z ζ)
      + proj2 z.2.1 ζ * rayGen z ζ) * (1 - proj2 z.2.1 ζ) = 0 := by
  have v := Varies.line (z.2.1, ζ) (rayD z ζ)
  have f : ContDiffAt ℝ 1 Prod.fst (z.2.1, ζ) := contDiffAt_fst
  have g : ContDiffAt ℝ 1 Prod.snd (z.2.1, ζ) := contDiffAt_snd
  have d₁ := v.map ((proj2_cd f g h.good h.ne).differentiableAt one_ne_zero)
  have d₂ := v.map ((backC_cd f g h.good h.ne).differentiableAt one_ne_zero)
  have d₃ := v.map ((sC_cd f g h.good).differentiableAt one_ne_zero)
  have he := d₁.unique (d₂.bilin d₃ isBoundedBilinearMap_matrix_mul)
  rw [he]
  conv_lhs => lhs; rhs; lhs; rw [proj2]
  rw [add_assoc, Matrix.mul_assoc, ← Matrix.mul_add, rate_sC h,
    Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    sC_compl h.good h.ne]
  simp

theorem rate_tt_proj (h : RayNull z.2.1 ζ) :
    let R := tt z.2.1
    let A := rayGen z ζ
    let Q := 1 - proj2 z.2.1 ζ
    Qᵀ * (fderiv ℝ tt z.2.1 (rayDU z ζ) + Aᵀ * R + R * A +
      (2 * drift z ζ) • R) * Q = 0 := by
  intro R A Q
  have hc (v) : sC z.2.1 ζ *ᵥ Q *ᵥ v = 0 := by
    rw [mulVec_mulVec, sC_compl h.good h.ne, zero_mulVec]
  apply mulVec_injective
  funext v
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  funext i
  refine (single_one_dotProduct ..).symm.trans ?_
  rw [dot_mv, transpose_transpose]
  exact rate_tt h (hc _) (hc _)

end

/-! ## Arcs of rays -/

def rayDamped (z : Z) (e : JE) : Prop :=
  Damped z.1.1.1 (body z.2.1) (C z) e

structure RayCompact (K : Set ProdK) : Prop where
  compact : IsCompact K
  damped {z e} : (z,e) ∈ K → rayDamped z e

/-- Abstract conditions on a ray with damping energy data, at an instant.
The parameter `a` allows an extra exponential rescaling of the covector. -/
structure Arc (v a : ℝ) (z : ℝ → Z) (e : ℝ → JE) (ζ : ℝ → X) (t : ℝ) : Prop where
  cont : ContinuousAt z t
  cont_e : ContinuousAt e t
  null : RayNull (z t).2.1 (ζ t)
  slope : (z t).1.2.1.1 = tx (-2 * v) 0
  du : HasDerivAt (fun t => (z t).2.1) (rayDU (z t) (ζ t)) t
  de : HasDerivAt (fun t => (e t).1)
    (energyDrift (e t) (rayVel (body (z t).2.1) (ζ t))) t
  dk : HasDerivAt ζ (rayDK (z t) (ζ t) + a • ζ t) t

def MildFreq (B s t : ℝ) (p : ℝ → V 3) : Prop :=
  ∀ r ∈ uIcc s t, ∀ q ∈ uIcc s t,
    rad (p q) ≤ B * Real.exp |q - r| * rad (p r)

/-- Sharp segment bound for the metric-wave half-order amplitude matrix
multiplied by the compensating scalar `exp (−v * (t−s))`.
Triangularity uses the splitting (gauge, TT, constraint). The full and damped
bounds are forward in time; other assertions including the TT diagonal bound do
not require this. Thus both directions of the transport can be used. -/
structure Sharp (D δ : ℝ) (u : G) (ξ : X) (w : G) (η : X) (L : N) : Prop where
  left : RayNull u ξ
  right : RayNull w η
  flux_le : flux u / flux w ≤ D
  flux_ge : flux w / flux u ≤ D
  tri0 : (1 - proj0 w η) * L * proj0 u ξ = 0
  tri2 : proj2 w η * L * (1 - proj2 u ξ) = 0
  polar {k} : sC u ξ *ᵥ k = 0 →
    (L *ᵥ k) ⬝ᵥ tt w *ᵥ (L *ᵥ k) = (flux u / flux w)^2 * (k ⬝ᵥ tt u *ᵥ k)
  diag : ‖proj1 w η * L * proj1 u ξ‖ ≤ D
  bound : 0 ≤ δ → ‖L‖ ≤ D
  damp0 : 0 ≤ δ → ‖L * proj0 u ξ‖ ≤ D * Real.exp (-39 * δ)
  damp2 : 0 ≤ δ → ‖proj2 w η * L‖ ≤ D * Real.exp (-39 * δ)

def rayAmp {I : Type} [Fintype I] [DecidableEq I] (A : Z → X → Matrix I I ℝ)
    (z : ℝ → Z) (ζ : ℝ → X) : ℝ → ℝ → Matrix I I ℝ :=
  Micro.ampAlong (fun t => A (z t) (ζ t))

/-- The sharp bound plus bounds on both auxiliary transports. -/
structure ArcBounds (D v : ℝ) (z : ℝ → Z) (ζ : ℝ → X) (s t : ℝ) : Prop where
  sharp : Sharp D (t - s) (z s).2.1 (ζ s) (z t).2.1 (ζ t)
    (Real.exp (-v * (t - s)) • rayAmp rayGen z ζ s t)
  cw : s ≤ t → ‖Real.exp (-v * (t - s)) • rayAmp rayGenCW z ζ s t‖ ≤
    D * Real.exp (-40 * (t - s))
  xw : s ≤ t → ‖Real.exp (-v * (t - s)) • rayAmp rayGenXW z ζ s t‖ ≤
    D * Real.exp (-40 * (t - s))

class TransportAPI : Prop where
  arc_bounds {K} (hK : RayCompact K) (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {v z e ζ s t},
      (∀ r ∈ uIcc s t, Arc v 0 z e ζ r ∧ (z r, e r) ∈ K) →
      MildFreq B s t (sp ∘ ζ) →
      ArcBounds D v z ζ s t

export TransportAPI (arc_bounds)

section Arc

variable {v a : ℝ} {z : ℝ → Z} {e : ℝ → JE} {ζ : ℝ → X} {t : ℝ}

theorem Arc.flux_deriv (h : Arc v a z e ζ t) :
    HasDerivAt (fun t => flux (z t).2.1)
      ((v + drift (z t) (ζ t)) * flux (z t).2.1) t := by
  have ht := ((flux_cd (n := 1) contDiffAt_id h.null.good).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t h.du
  rw [drift, h.slope]
  refine ht.congr_deriv ?_
  rw [dot_tx, rayVel_zero h.null.q, dotProduct_zero, add_zero, one_mul,
    ← add_assoc, show v + -2 * v / 2 = 0 by ring, zero_add,
    div_mul_cancel₀ _ (flux_pos h.null.good).ne']
  rfl

theorem Arc.gen_cont (h : Arc v a z e ζ t) :
    ContinuousAt (fun t => rayGen (z t) (ζ t)) t := by
  have hc := (rayGen_cd (x := (z t, ζ t)) (n := 1)
    contDiffAt_fst contDiffAt_snd h.null.good h.null.q).continuousAt
  exact hc.comp (f := fun t => (z t, ζ t)) (h.cont.prodMk h.dk.continuousAt)

theorem Arc.genCW_cont (h : Arc v a z e ζ t) :
    ContinuousAt (fun t => rayGenCW (z t) (ζ t)) t := by
  have hc := (rayGenCW_cd (x := (z t, ζ t)) (n := 1)
    contDiffAt_fst contDiffAt_snd h.null.good h.null.q).continuousAt
  exact hc.comp (f := fun t => (z t, ζ t)) (h.cont.prodMk h.dk.continuousAt)

theorem Arc.genXW_cont (h : Arc v a z e ζ t) :
    ContinuousAt (fun t => rayGenXW (z t) (ζ t)) t := by
  have hc := (rayGenXW_cd (x := (z t, ζ t)) (n := 1)
    contDiffAt_fst contDiffAt_snd h.null.good h.null.q).continuousAt
  exact hc.comp (f := fun t => (z t, ζ t)) (h.cont.prodMk h.dk.continuousAt)

theorem Arc.exact (h : Arc v a z e ζ t) :
    Arc v 0 z e (fun t => Real.exp (-a * t) • ζ t) t := by
  have hp := (Real.exp_pos (-a*t)).ne'
  refine ⟨h.cont, h.cont_e, h.null.smul hp, h.slope, ?_, ?_, ?_⟩
  · rw [rayDU_smul _ hp]
    exact h.du
  · rw [rayVel_smul _ hp]
    exact h.de
  · refine (((hasDerivAt_id' t).const_mul (-a)).exp.smul h.dk).congr_deriv ?_
    rw [rayDK_smul _ hp, mul_one, zero_smul, add_zero, mul_smul, smul_add,
      neg_smul, smul_neg]
    abel

end Arc

section

variable {D δ : ℝ} {u w : G} {ξ η : X} {L : N}

theorem Sharp.lorenz (h : Sharp D δ u ξ w η L) {k} (hk : sC u ξ *ᵥ k = 0) :
    sC w η *ᵥ (L *ᵥ k) = 0 := by
  have hk' : (1 - proj2 u ξ) *ᵥ k = k := by
    rw [sub_mulVec, one_mulVec, (proj2_zero_iff h.left.good h.left.ne _).mpr hk, sub_zero]
  rw [← proj2_zero_iff h.right.good h.right.ne, ← hk', mulVec_mulVec, mulVec_mulVec,
    h.tri2, zero_mulVec]

theorem Sharp.rescale (h : Sharp D δ u ξ w η L) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Sharp D δ u (a • ξ) w (b • η) L := by
  refine ⟨h.left.smul ha, h.right.smul hb, h.flux_le, h.flux_ge, ?_, ?_, ?_, ?_,
    h.bound, ?_, ?_⟩
  · rw [proj0_smul _ ha, proj0_smul _ hb]
    exact h.tri0
  · rw [proj2_smul _ ha, proj2_smul _ hb]
    exact h.tri2
  · intro k hk
    rw [sC_smul, smul_mulVec] at hk
    exact h.polar ((smul_eq_zero.mp hk).resolve_left ha)
  · rw [proj1_smul _ ha, proj1_smul _ hb]
    exact h.diag
  · rw [proj0_smul _ ha]
    exact h.damp0
  · rw [proj2_smul _ hb]
    exact h.damp2

end

theorem RayNull.sp_ne {u ζ} (h : RayNull u ζ) : sp ζ ≠ 0 := by
  intro hs
  have hz : rayVec (body u) ζ ⬝ᵥ tx (ζ 0) (sp ζ) = 0 := by
    rw [tx_sp, dotProduct_comm]
    exact h.null
  rw [dot_tx, hs, dotProduct_zero, add_zero] at hz
  have ht := (mul_eq_zero.mp hz).resolve_left h.q
  exact h.ne (by rw [← tx_sp ζ, hs, ht]; exact tx_sp 0)

section Periodic

variable {P v a : ℝ} {z : ℝ → Z} {e : ℝ → JE} {ζ : ℝ → X}

private theorem compact_range {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hP : 0 < P) (hf : Function.Periodic f P) (hc : Continuous f) :
    IsCompact (range f) := by
  rw [← hf.image_Icc hP 0]
  exact isCompact_Icc.image hc

private theorem mild_periodic (ha : |a| ≤ 1) (hP : 0 < P)
    (hp : Function.Periodic ζ P)
    (hc : Continuous ζ) (hn : ∀ r, sp (ζ r) ≠ 0) :
    ∃ B, ∀ s t, MildFreq B s t (sp ∘ fun r => Real.exp (-a * r) • ζ r) := by
  let f (x : X) := rad (sp x)
  have hf : Continuous f := continuous_rad.comp continuous_id.sp
  have hpos (r) : 0 < f (ζ r) := rad_pos_iff.mpr (hn r)
  have K := compact_range hP hp hc
  obtain ⟨⟨x, y⟩, _, hm⟩ := (K.prod K).exists_isMaxOn
    ((range_nonempty _).prod (range_nonempty _)) <|
      (hf.comp continuous_fst).continuousOn.div
        (hf.comp continuous_snd).continuousOn
        (by rintro ⟨_, _⟩ ⟨_, r, rfl⟩; exact (hpos r).ne')
  refine ⟨f x / f y, fun s t r _ q _ => ?_⟩
  have hle : f (ζ q) ≤ f x / f y * f (ζ r) :=
    (div_le_iff₀ (hpos r)).mp (hm (a := (ζ q, ζ r)) ⟨mem_range_self _, mem_range_self _⟩)
  have he : Real.exp (-a * q) ≤ Real.exp |q-r| * Real.exp (-a*r) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  simp only [Function.comp_apply, sp_smul, rad_smul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul he hle (hpos q).le (by positivity)).trans_eq (by unfold f; ring)

theorem arc_bounds_periodic [TransportAPI]
    (hP : 0 < P) (ha : |a| ≤ 1) (hpz : Function.Periodic z P)
    (hpe : Function.Periodic e P) (hpζ : Function.Periodic ζ P)
    (h : ∀ t, Arc v a z e ζ t) (hd : ∀ t, rayDamped (z t) (e t)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s t, ArcBounds D v z ζ s t := by
  have hk : RayCompact (range fun t => (z t, e t)) := by
    constructor
    · exact compact_range hP (fun t => Prod.ext (hpz t) (hpe t))
        (continuous_iff_continuousAt.mpr fun t => (h t).cont.prodMk (h t).cont_e)
    · rintro _ _ ⟨t, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hd t
  obtain ⟨B, hm⟩ := mild_periodic ha hP hpζ
    (continuous_iff_continuousAt.mpr fun t => (h t).dk.continuousAt)
    (fun t => (h t).null.sp_ne)
  obtain ⟨D, hp, b⟩ := arc_bounds hk B
  refine ⟨D, hp, fun s t => ?_⟩
  obtain ⟨hs, hc, hx⟩ := b (fun r _ => ⟨(h r).exact, ⟨r, rfl⟩⟩) (hm s t)
  have hn (r : ℝ) : Real.exp (-a * r) ≠ 0 := (Real.exp_pos _).ne'
  replace hs := hs.rescale (inv_ne_zero (hn s)) (inv_ne_zero (hn t))
  simp only [inv_smul_smul₀ (hn _), rayAmp, rayGen_smul _ (hn _)] at hs
  simp only [rayAmp, rayGenCW_smul _ (hn _)] at hc
  simp only [rayAmp, rayGenXW_smul _ (hn _)] at hx
  exact ⟨hs, hc, hx⟩

end Periodic

/-! ## Actual waves -/

theorem rayNull_wav {u p} (hu : Good u) (hp : p ≠ 0) :
    RayNull u (wav (mat (body u)) p) := by
  have h := wav_spec hu.sliced hp
  exact ⟨hu, h.ne, h.null⟩

theorem rayVel_wav {g : G} {p} (hg : Sliced (mat g)) (hp : p ≠ 0) :
    rayVel g (wav (mat g) p) = tang (mat g) p := by
  change (Bichar.aff _ _)⁻¹ • ((mat g)⁻¹ *ᵥ _) = _
  rw [raise_wav hg hp, inv_smul_smul₀ (aff_neg hg hp).ne]

theorem inv_psym {u} (h : Good u) :
    (psym u)⁻¹ = den u • mat (body u) := by
  rw [psym, invG, mat_inv_real_smul, inv_inv, nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr h.det_ne)]

theorem arc_of_jet {u : X → G} {p : X → Param} {e : X → Energies}
    {v a t} {x ζ : ℝ → X}
    (hu : ContDiffAt ℝ 1 u (x t)) (hp : ContinuousAt p (x t))
    (he : ContDiffAt ℝ 1 e (x t))
    (hn : RayNull (u (x t)) (ζ t))
    (hs : (p (x t)).2.1.1 = tx (-2 * v) 0)
    (dx : HasDerivAt x (rayVel (body (u (x t))) (ζ t)) t)
    (dk : HasDerivAt ζ (rayDK (p (x t), j1 u (x t)) (ζ t) + a • ζ t) t) :
    Arc v a (fun t => (p (x t), j1 u (x t))) (fun t => j1 e (x t)) ζ t := by
  refine ⟨?_, ?_, hn, hs, ?_, ?_, dk⟩
  · exact (hp.prodMk (j1_cd hu (m := 0) (by simp)).continuousAt).comp dx.continuousAt
  · exact (j1_cd he (m := 0) (by simp)).continuousAt.comp dx.continuousAt
  · exact ((hu.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dx).congr_deriv
      (fderiv_apply_eq_sum_pd ..)
  · exact ((he.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dx).congr_deriv
      (fderiv_apply_eq_sum_pd ..)

/-- Coefficients matching the ray data at a spacetime point. -/
structure Ready {I : Type} (K : Set ProdK) (v : ℝ)
    (u : X → G) (p : X → Param) (e : X → Energies)
    (b : Z → Ix → Matrix I I ℝ) (l : X → LC I ℝ) (x : X) : Prop where
  reg : ContDiffAt ℝ 1 u x
  cont : ContinuousAt p x
  energy : ContDiffAt ℝ 1 e x
  mem : ((p x, j1 u x), j1 e x) ∈ K
  slope : (p x).2.1.1 = tx (-2 * v) 0
  principal : j1 (fun y => (l y).a) x = j1 (psym ∘ u) x
  lower : (l x).b = b (p x, j1 u x)

/-- Through a ready region, with frequency control. -/
structure Passage {I : Type} (K : Set ProdK) (B v : ℝ)
    (u : X → G) (p : X → Param) (e : X → Energies)
    (b : Z → Ix → Matrix I I ℝ) (l : X → LC I ℝ) (s : ℝ) (q : Phase) (t : ℝ) : Prop
    extends Through (LC.met l) {x | Ready K v u p e b l x} s q t where
  mild : MildFreq B s t (fun r => (ray (LC.met l) s q r).2)

section Passage

variable {K : Set ProdK} {B v : ℝ}
variable {u : X → G} {p : X → Param} {e : X → Energies} {s t : ℝ} {q : Phase}

section

variable {I : Type} {b : Z → Ix → Matrix I I ℝ} {l : X → LC I ℝ}

namespace Ready

variable {x : X} (h : Ready K v u p e b l x)
include h

theorem a : (l x).a = psym (u x) := congrArg Prod.fst h.principal

variable (hK : RayCompact K)
include hK

theorem good : Good (u x) := Damped.sliced (hK.damped h.mem)

theorem met : LC.met l x = den (u x) • mat (body (u x)) := by
  rw [LC.met, h.a, inv_psym (h.good hK)]

theorem pd_eq (i) :
    pd i (fun y => (l y).a) x = rayDA (p x, j1 u x) i :=
  (congrFun (congrArg Prod.snd h.principal) i).trans (pd_comp
    ((psym_cd contDiffAt_id (h.good hK)).differentiableAt one_ne_zero)
    (h.reg.differentiableAt one_ne_zero))

theorem div : LC.divA l x = rayDiv (p x, j1 u x) := by
  funext i
  simp only [LC.divA, h.pd_eq hK, rayDiv]

theorem wav_eq (ξ) :
    wav (LC.met l x) ξ = wav (mat (body (u x))) ξ := by
  rw [h.met hK, wav_scale (h.good hK).den_pos]

theorem tang_eq {ξ} (hξ : ξ ≠ 0) :
    tang (LC.met l x) ξ = rayVel (body (u x)) (wav (LC.met l x) ξ) := by
  rw [h.wav_eq hK, rayVel_wav (h.good hK).sliced hξ, h.met hK,
    tang_scale (h.good hK).den_pos]

theorem null {ξ} (hξ : ξ ≠ 0) :
    RayNull (u x) (wav (LC.met l x) ξ) := by
  rw [h.wav_eq hK]
  exact rayNull_wav (h.good hK) hξ

theorem push (hr : Regular (LC.met l) x) {ξ} (hξ : ξ ≠ 0) :
    pushCov (LC.met l) x ξ = rayDK (p x, j1 u x) (wav (LC.met l x) ξ) := by
  have he : (fun y => (LC.met l y)⁻¹) =ᶠ[𝓝 x] (fun y => (l y).a) :=
    hr.eventually.mono fun _ hy => LC.inv_met hy.sliced
  funext i
  rw [pushCov_apply hr hξ, he.pd_eq, h.pd_eq hK, Bichar.aff, LC.inv_met hr.sliced, h.a]
  rfl

end Ready

namespace Passage

local notation "Q" => ray (LC.met l) s q
local notation "x" => fun r => tx r (Prod.fst (Q r))
local notation "ζ" => fun r => cov (LC.met l) r (Q r)
local notation "z" => fun r => (p (x r), j1 u (x r))
local notation "w" => fun r => j1 e (x r)

variable (h : Passage K B v u p e b l s q t)
include h

theorem ready : Ready K v u p e b l (x t) := h.toThrough.finish

theorem mild_sp : MildFreq B s t (sp ∘ ζ) := by
  simpa only [Function.comp_def, cov, sp_wav] using h.mild

theorem sub {r} (hr : r ∈ uIcc s t) : Passage K B v u p e b l s q r :=
  ⟨h.toThrough.sub hr, fun _ ha _ hb =>
    h.mild _ (uIcc_subset_uIcc_left hr ha) _ (uIcc_subset_uIcc_left hr hb)⟩

variable (hK : RayCompact K)
include hK

theorem deriv : HasDerivAt x (rayVel (body (u (x t))) (ζ t)) t :=
  h.lives.base_deriv.congr_deriv (h.ready.tang_eq hK h.lives.finish.2)

theorem wav_eq : ζ t = wav (mat (body (u (x t)))) (Q t).2 :=
  h.ready.wav_eq hK _

theorem arc : Arc v 0 z w ζ t := by
  have hr := h.lives.finish.1
  have hn := h.lives.finish.2
  apply arc_of_jet («x» := x) («ζ» := ζ) h.ready.reg h.ready.cont h.ready.energy
    (h.ready.null hK hn) h.ready.slope (h.deriv hK)
  rw [zero_smul, add_zero]
  exact h.lives.deriv_cov.congr_deriv (h.ready.push hK hr hn)

theorem arcs :
    ∀ r ∈ uIcc s t, Arc v 0 z w ζ r ∧ (z r, w r) ∈ K :=
  fun _ hr => ⟨(h.sub hr).arc hK, (h.sub hr).ready.mem⟩

variable [DecidableEq I]

local notation "A" => fun y : Z => LC.rate (psym (Prod.fst (Prod.snd y))) (rayDiv y) (b y)

theorem rate : LC.fiberRate l t (Q t) = A (z t) (ζ t) := by
  simp only [LC.fiberRate, h.ready.a, h.ready.div hK, h.ready.lower]
  rfl

variable [Fintype I]

private theorem transport_eq
    (hc : ∀ r ∈ uIcc s t, ContinuousAt (fun d => A (z d) (ζ d)) r) :
    LC.transportHalf l s q t = rayAmp A z ζ s t :=
  (Micro.ampAlong_congr isPreconnected_uIcc
    (fun _ hr => (hc _ hr).continuousWithinAt)
    (fun _ hr => ((h.sub hr).rate hK).symm)
    left_mem_uIcc right_mem_uIcc).symm

end Passage

end

section

variable {l : X → LC SymIx ℝ}

local notation "Q" => ray (LC.met l) s q
local notation "x" => fun r => tx r (Prod.fst (Q r))
local notation "ζ" => fun r => cov (LC.met l) r (Q r)
local notation "z" => fun r => (p (x r), j1 u (x r))

theorem Passage.transport_metric (h : Passage K B v u p e form.linB l s q t)
    (hK : RayCompact K) :
    LC.transportHalf l s q t = rayAmp rayGen z ζ s t :=
  h.transport_eq hK (fun _ hr => ((h.sub hr).arc hK).gen_cont)

end

variable [TransportAPI]

theorem transport_sharp (hK : RayCompact K) (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {v u p e l s q t},
      Passage K B v u p e form.linB l s q t →
      let g := LC.met l
      let q' := ray g s q t
      Sharp D (t - s) (u (tx s q.1)) (cov g s q) (u (tx t q'.1)) (cov g t q')
        (Real.exp (-v * (t - s)) • LC.transportHalf l s q t) := by
  obtain ⟨D, hp, b⟩ := arc_bounds hK B
  refine ⟨D, hp, ?_⟩
  intro v u p e l s q t h
  dsimp only
  rw [h.transport_metric hK]
  simpa only [ray_self] using! (b (h.arcs hK) h.mild_sp).sharp

theorem transport_aux (hK : RayCompact K) (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {v u p e l s q t},
      (Passage K B v u p e (fun z => (cw z).b) l s q t ∨
       Passage K B v u p e (fun z => (xw z).b) l s q t) →
      s ≤ t → ‖Real.exp (-v * (t - s)) • LC.transportHalf l s q t‖ ≤
        D * Real.exp (-40 * (t - s)) := by
  obtain ⟨D, hp, b⟩ := arc_bounds hK B
  refine ⟨D, hp, ?_⟩
  rintro v u p e l s q t (h|h)
  · rw [h.transport_eq hK (fun _ hr => ((h.sub hr).arc hK).genCW_cont)]
    exact (b (h.arcs hK) h.mild_sp).cw
  · rw [h.transport_eq hK (fun _ hr => ((h.sub hr).arc hK).genXW_cont)]
    exact (b (h.arcs hK) h.mild_sp).xw

end Passage

/-! ## Polarization transport -/

theorem end_eq_of_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s t : ℝ}
    (h : ∀ r ∈ uIcc s t, HasDerivWithinAt f 0 (uIcc s t) r) : f t = f s := by
  have he := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) h (fun _ _ => le_of_eq (norm_zero)) left_mem_uIcc right_mem_uIcc
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using he

section

variable {v a s t r : ℝ} {z : ℝ → Z} {e : ℝ → JE} {ζ : ℝ → X}

/-- The scalar weight which goes along with the half-order amplitudes. -/
def weight (v : ℝ) (z : ℝ → Z) (s t : ℝ) : ℝ :=
  flux (z t).2.1 * Real.exp (-v * (t - s))

theorem Arc.weight_deriv (h : Arc v a z e ζ t) (s) :
    HasDerivAt (weight v z s) (weight v z s t * drift (z t) (ζ t)) t := by
  refine (h.flux_deriv.mul ((((hasDerivAt_id' t).sub_const s).const_mul _).exp)).congr_deriv ?_
  unfold weight
  ring

theorem rayAmp_deriv (h : ∀ r ∈ uIcc s t, Arc v a z e ζ r) (hr : r ∈ uIcc s t) :
    HasDerivWithinAt (rayAmp rayGen z ζ s)
      (rayGen (z r) (ζ r) * rayAmp rayGen z ζ s r) (uIcc s t) r :=
  Micro.ampAlong_hasDerivWithinAt isPreconnected_uIcc
    (fun _ hd => (h _ hd).gen_cont.continuousWithinAt) left_mem_uIcc hr

theorem rayAmp_mulVec_deriv (h : ∀ r ∈ uIcc s t, Arc v a z e ζ r) (hr : r ∈ uIcc s t)
    (k) : HasDerivWithinAt (fun r => rayAmp rayGen z ζ s r *ᵥ k)
      (rayGen (z r) (ζ r) *ᵥ rayAmp rayGen z ζ s r *ᵥ k) (uIcc s t) r := by
  simpa only [mulVec_mulVec, mulVec_zero, add_zero] using
    (rayAmp_deriv h hr).matrix_mulVec (hasDerivWithinAt_const _ _ k)

structure Reads (b : ℝ → Mat 2 10) (t : ℝ) (z : Z) (ζ : X) : Prop where
  diff : DifferentiableAt ℝ b t
  ode {l} : sC z.2.1 ζ *ᵥ l = 0 →
    (deriv b t + b t * rayGen z ζ + drift z ζ • b t) *ᵥ l = 0

variable {b : ℝ → Mat 2 10} {I : Set ℝ} {k : ℝ → G}

private theorem read_deriv (h : Arc v a z e ζ r) (hb : Reads b r (z r) (ζ r))
    (hk : HasDerivWithinAt k (rayGen (z r) (ζ r) *ᵥ k r) I r)
    (hC : sC (z r).2.1 (ζ r) *ᵥ k r = 0) (s) :
    HasDerivWithinAt (fun r => weight v z s r • (b r *ᵥ k r)) 0 I r := by
  refine ((h.weight_deriv s).hasDerivWithinAt.smul
    (hb.diff.hasDerivAt.hasDerivWithinAt.matrix_mulVec hk)).congr_deriv ?_
  rw [mulVec_mulVec, ← add_mulVec, mul_smul, ← smul_add, ← smul_mulVec,
    ← add_mulVec, hb.ode hC, smul_zero]

theorem arc_reads [TransportAPI] {K B} (hK : RayCompact K)
    (h : ∀ r ∈ uIcc s t, Arc v 0 z e ζ r ∧ (z r, e r) ∈ K)
    (hm : MildFreq B s t (sp ∘ ζ))
    (hb : ∀ r ∈ uIcc s t, Reads b r (z r) (ζ r)) :
    let P := proj1 (z s).2.1 (ζ s)
    let L := Real.exp (-v * (t - s)) • rayAmp rayGen z ζ s t
    b t * L * P = (flux (z s).2.1 / flux (z t).2.1) • (b s * P) := by
  intro P L
  apply mulVec_injective
  funext l
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  obtain ⟨D, _, bound⟩ := arc_bounds hK B
  have ns := (h s left_mem_uIcc).1.null
  let k (r) := rayAmp rayGen z ζ s r *ᵥ (P *ᵥ l)
  have hC (r) (hr : r ∈ uIcc s t) : sC (z r).2.1 (ζ r) *ᵥ k r = 0 := by
    have hs := uIcc_subset_uIcc_left hr
    have b' := bound (fun d hd => h d (hs hd)) (fun _ hx _ hy => hm _ (hs hx) _ (hs hy))
    have hsC : sC (z s).2.1 (ζ s) *ᵥ (P *ᵥ l) = 0 := by
      rw [mulVec_mulVec, sC_proj1 ns.good ns.ne ns.null, zero_mulVec]
    have eq := b'.sharp.lorenz hsC
    rw [smul_mulVec, mulVec_smul] at eq
    exact (smul_eq_zero.mp eq).resolve_left (Real.exp_ne_zero _)
  have eq : weight v z s t • (b t *ᵥ k t) = weight v z s s • (b s *ᵥ k s) :=
    end_eq_of_deriv_zero fun r hr =>
      read_deriv (h r hr).1 (hb r hr)
        (rayAmp_mulVec_deriv (fun d hd => (h d hd).1) hr _) (hC r hr) _
  have hk : k s = P *ᵥ l := by unfold k; rw [rayAmp, Micro.ampAlong_self, one_mulVec]
  rw [hk, weight, weight, sub_self, mul_zero, Real.exp_zero, mul_one, mul_smul] at eq
  unfold L
  rw [smul_mulVec, mulVec_smul, div_eq_inv_mul, mul_smul, ← eq,
    inv_smul_smul₀ (flux_pos (h t right_mem_uIcc).1.null.good).ne']

end

theorem reads_screen [RateAPI]
    {u : X → G} {x : ℝ → X} {f : ℝ → Spin.Pair} {p : ℝ → V 3} {t ζ}
    (hu : DifferentiableAt ℝ u (x t)) (h : Good (u (x t)))
    (hw : ζ = wav (mat (body (u (x t)))) (p t))
    (hx : HasDerivAt x (rayVel (body (u (x t))) ζ) t)
    (hf : Spin.Turns (fun y => mat (body (u y))) x p f t 0) (P) :
    Reads (fun r => screen (f r) * lift (u (x r))) t (P, j1 u (x t)) ζ := by
  constructor
  · have hf' : DifferentiableAt ℝ f t := differentiableAt_pi.mpr hf.diff
    exact (((screen_cd contDiffAt_id).differentiableAt one_ne_zero).comp t hf').matrix_mul
      (((lift_cd contDiffAt_id).differentiableAt one_ne_zero).comp t
        (hu.comp t hx.differentiableAt))
  · intro l hl
    simpa only [mul_zero, zero_smul, Matrix.zero_mul, sub_zero] using
      rate_screen P hu h hw hx hf hl

theorem transport_screen [RateAPI] [TransportAPI] {K B v u p e l s q t f}
    (hK : RayCompact K) (h : Passage K B v u p e form.linB l s q t)
    (hf : ∀ r ∈ uIcc s t,
      let path := ray (LC.met l) s q
      Spin.Turns (fun y => mat (body (u y))) (fun r => tx r (path r).1)
        (fun r => (path r).2) f r 0) :
    let g := LC.met l
    let q' := ray g s q t
    let us := u (tx s q.1)
    let ut := u (tx t q'.1)
    let P := proj1 us (cov g s q)
    let L := Real.exp (-v * (t - s)) • LC.transportHalf l s q t
    screen (f t) * lift ut * L * P =
      (flux us / flux ut) • (screen (f s) * lift us * P) := by
  dsimp only
  rw [h.transport_metric hK]
  let b (r) := screen (f r) * lift (u (tx r (ray (LC.met l) s q r).1))
  have eq := arc_reads (b := b) hK (h.arcs hK) h.mild_sp fun r hr => by
    have hr' := h.sub hr
    exact reads_screen (x := fun r => tx r (ray (LC.met l) s q r).1)
      (ζ := cov (LC.met l) r (ray (LC.met l) s q r)) (p := fun r => (ray (LC.met l) s q r).2)
      (hr'.ready.reg.differentiableAt one_ne_zero)
      (hr'.ready.good hK) (hr'.wav_eq hK) (hr'.deriv hK) (hf r hr) _
  simpa only [b, ray_self] using! eq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

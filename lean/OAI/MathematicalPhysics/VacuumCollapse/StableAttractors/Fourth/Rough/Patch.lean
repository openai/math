module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Strategy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Support
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw

/-!
# Window for Cauchy evolution

Preparation for the high frequency part of the corridor estimate
(ERough.3/4). We place a copy of the whole corridor in a large periodic
cell. Space variables are translated and contracted; time translated
only. Gates define a smooth extension for the coefficients and forcing,
and a localization for the very high frequency estimate.

* The torus is used on its cover; `central` specifies a copy.
* `lift` and `tile` convert affinely between this cover and optical
  coordinates; `φ` and `ψ` convert between cover and regular chart.
* `gate` and `band` are smooth cutoff and closed band of possible
  support, at signed padding widths.
* `coeff` is the chart-transformed operator; localized and extended
  as part of `setup`, the setting for `Ultra.Improve`.
* `Experiment` includes a smooth Cauchy solve in that setting.
  `active` states the causal support property; `solves` returns to
  the regular chart. No lateral boundary problem is involved.

Through this module we work at a fixed index. No propagation estimates
or asymptotic framework are needed yet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Patch

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Price

section

open scoped Accelerate Real
open Slab Set Filter Topology

variable (p : Patch)

abbrev top := p.c.width 1

/-! ## Affine coordinates -/

def period := p.k ^ 10

def τ : Fin 4 → Fin 4 := Equiv.swap 0 1

def scale (i : Fin 4) : ℝ := if i = 1 then 1 else p.period

/-- Tile to optical change-of-coordinates matrix; R is its inverse. -/
def A : Mat 4 := fun i j => if τ i = j then p.scale i else 0
def R : Mat 4 := fun i j => if τ i = j then (p.scale (τ i))⁻¹ else 0

/-- Optical coordinates of a torus point (using the cover). -/
def lift (z : X 4) : X 4 := p.c.lo + p.A.mv z

def tile (x : X 4) : X 4 := p.R.mv (x - p.c.lo)

lemma ττ (i) : τ (τ i) = i := Equiv.swap_apply_self _ _ _

lemma A_apply (v) (i) : p.A.mv v i = p.scale i * v (τ i) := by simp [A, Mat.mv]

lemma R_apply (v) (i) : p.R.mv v i = (p.scale (τ i))⁻¹ * v (τ i) := by simp [R, Mat.mv]

lemma lift_apply (z) (i) : p.lift z i = p.c.lo i + p.scale i * z (τ i) := by
  rw [lift, Pi.add_apply, A_apply]

lemma lift_U (z) : p.lift z 0 = p.c.lo 0 + p.period * z 1 := p.lift_apply z 0

lemma lift_t (z) : p.lift z 1 = p.c.lo 1 + z 0 := by
  rw [lift_apply, scale, ite_eq_left rfl, one_mul]; rfl

lemma R_head (v) : p.R.mv v 0 = v 1 := by
  rw [R_apply, show τ 0 = 1 from rfl, scale, ite_eq_left rfl, inv_one, one_mul]

lemma R_space (v) (j : Fin 3) :
    p.R.mv v j.succ = p.period⁻¹ * v (τ j.succ) := by
  rw [R_apply, scale, ite_eq_right (by intro h; exact j.succ_ne_zero (by rw [← ττ j.succ, h]; rfl))]

lemma lift_cat (z) : CAt ⊤ p.lift z :=
  (CAt.const _).add p.A.clm.contDiff.contDiffAt

lemma tile_cat (x) : CAt ⊤ p.tile x :=
  p.R.clm.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)

lemma lift_jac (z) : jac p.lift z = p.A := by
  unfold lift
  rw [jac_eq, fderiv_const_add]
  change Mat.ofCLM (fderiv ℝ p.A.clm _) = _
  rw [p.A.clm.fderiv, Mat.ofCLM_clm]

variable {p}
namespace Ok
variable (h : p.Ok)
include h

lemma period_ge : 1 ≤ p.period := one_le_pow₀ h.one

lemma period_pos : 0 < p.period := zero_lt_one.trans_le h.period_ge

lemma top_pos : 0 < p.top := h.toValid.width_pos h.pos _

lemma scale_ne (i) : p.scale i ≠ 0 := by
  unfold scale; split; exact one_ne_zero; exact h.period_pos.ne'

lemma AR (v) : p.A.mv (p.R.mv v) = v := by
  funext i; rw [A_apply, R_apply, ττ, mul_inv_cancel_left₀ (h.scale_ne _)]

lemma RA (v) : p.R.mv (p.A.mv v) = v := by
  funext i; rw [R_apply, A_apply, ττ, inv_mul_cancel_left₀ (h.scale_ne _)]

lemma det_A : p.A.det ≠ 0 := Mat.det_ne_iff.mpr (Function.LeftInverse.injective h.RA)

lemma inv_A : p.A.inv = p.R := Mat.ext_mv fun v =>
  Mat.mv_injective h.det_A (by rw [Mat.mv_inv_mv h.det_A, h.AR])

lemma tile_lift (z) : p.tile (p.lift z) = z := by rw [tile, lift, add_sub_cancel_left, h.RA]

lemma lift_tile (x) : p.lift (p.tile x) = x := by rw [lift, tile, h.AR, add_sub_cancel]

lemma offset {x} (hx : x ∈ p.c.enlarge p.k) (i : Fin 4) :
    |x i - p.c.lo i| ≤ 2 * p.k := by
  have kp : p.k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.one
  have w := (h.size i).2
  unfold Corridor.width at w
  have a : p.c.lo i - p.k⁻¹ ≤ x i := hx.1 i
  have b : x i ≤ p.c.hi i + p.k⁻¹ := hx.2 i
  price only [w, h.one, kp, a, b]

lemma period_gap : 8 * p.k^4 ≤ p.period := calc
  _ ≤ p.k * p.k^4 := mul_le_mul_of_nonneg_right (by price only [h.big]) (pow_nonneg h.pos.le _)
  _ = p.k^5 := (pow_succ' _ 4).symm
  _ ≤ _ := pow_le_pow_right₀ h.one (by decide : 5 ≤ 10)

lemma tile_small {x} (hx : x ∈ p.c.enlarge p.k) :
    ‖X.tail (p.tile x)‖ ≤ 1/4 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
  rw [tile, X.tail, R_space, Pi.sub_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr h.period_pos), inv_mul_le_iff₀ h.period_pos]
  apply (h.offset hx _).trans
  linarith only [h.period_gap, pow_le_pow_right₀ h.one (show 1 ≤ 4 by decide)]

lemma small {z} (hz : p.lift z ∈ p.c.enlarge p.k) : ‖X.tail z‖ ≤ 1/4 := by
  simpa only [h.tile_lift] using h.tile_small hz

lemma lo : p.c.lo ∈ p.c.rect :=
  ⟨le_rfl, fun i => (sub_pos.mp (h.toValid.width_pos h.pos i)).le⟩

end Ok

/-! ## Smooth gates -/

variable (p)

def gap := p.k⁻¹ / 10

/-- Signed margins from the rectangle, in units of gap. -/
def band (a : X 4) : Set (X 4) :=
  p.lift ⁻¹' Icc (fun i => p.c.lo i - a i * p.gap) (fun i => p.c.hi i + a i * p.gap)

/-- Cutoff on the tower of bands. -/
def gate (a : X 4) (z : X 4) :=
  ∏ i, (Real.smoothTransition (a i + (p.lift z i - p.c.lo i) / p.gap) *
        Real.smoothTransition (a i + (p.c.hi i - p.lift z i) / p.gap))

lemma closed_band (a) : IsClosed (p.band a) :=
  isClosed_Icc.preimage (continuous_iff_continuousAt.mpr fun z => (p.lift_cat z).continuousAt)

lemma gate_cat (a) (z) : CAt ⊤ (p.gate a) z := by
  unfold gate
  refine contDiffAt_prod fun i _ => ?_
  have ci := CAt.pi_iff.mp (p.lift_cat z) i
  apply ContDiffAt.mul <;> refine CAt.chain Real.smoothTransition.contDiff.contDiffAt ?_
  · exact (CAt.const _).add ((ci.sub (CAt.const _)).div_const _)
  · exact (CAt.const _).add (((CAt.const _).sub ci).div_const _)

lemma gate_bound (a) (z) : p.gate a z ∈ Icc (0:ℝ) 1 := by
  have nn := Real.smoothTransition.nonneg
  have le := Real.smoothTransition.le_one
  refine ⟨Finset.prod_nonneg (fun _ _ => mul_nonneg (nn _) (nn _)), ?_⟩
  exact Finset.prod_le_one₀ (fun _ _ => mul_nonneg (nn _) (nn _)) (fun _ _ =>
    (mul_le_of_le_one_left (nn _) (le _)).trans (le _))

variable {p} {a b : X 4} {z : X 4}

lemma band_iff : z ∈ p.band a ↔ ∀ i, p.lift z i ∈
    Icc (p.c.lo i - a i * p.gap) (p.c.hi i + a i * p.gap) :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

namespace Ok
variable (h : p.Ok)
include h

lemma gap_pos : 0 < p.gap := div_pos (inv_pos.mpr h.pos) (by norm_num)

lemma band_mono (hab : ∀ i, a i ≤ b i) : p.band a ⊆ p.band b := by
  intro z hz
  refine band_iff.mpr fun i => ?_
  obtain ⟨l, r⟩ := band_iff.mp hz i
  have m := mul_le_mul_of_nonneg_right (hab i) h.gap_pos.le
  exact ⟨(sub_le_sub_left m _).trans l, r.trans (add_le_add_right m _)⟩

lemma band_rect (hz : p.lift z ∈ p.c.rect) (ha : ∀ i, 0 ≤ a i) : z ∈ p.band a := by
  apply h.band_mono (a := fun _ => 0) ha
  simpa [band, Corridor.rect] using hz

lemma band_big (hz : z ∈ p.band a) (ha : ∀ i, a i ≤ 10) : p.lift z ∈ p.c.enlarge p.k := by
  have b := h.band_mono (b := fun _ => 10) ha hz
  have e : 10 * p.gap = p.k⁻¹ := by unfold gap; ring
  simpa only [band, e, mem_preimage, Corridor.enlarge] using b

lemma band_nhds (hz : z ∈ p.band a) (hab : ∀ i, a i < b i) :
    ∀ᶠ y in 𝓝 z, y ∈ p.band b := by
  simp only [band_iff, eventually_all]
  intro i
  obtain ⟨l, r⟩ := band_iff.mp hz i
  have m := mul_lt_mul_of_pos_right (hab i) h.gap_pos
  apply (CAt.pi_iff.mp (p.lift_cat z) i).continuousAt.eventually
  exact Icc_mem_nhds ((sub_lt_sub_left m _).trans_le l) (r.trans_lt (add_lt_add_right m _))

lemma gate_mem (hz : p.gate a z ≠ 0) : z ∈ p.band a := by
  rw [gate, Finset.prod_ne_zero_iff] at hz
  refine band_iff.mpr fun i => ?_
  have hi := hz i (Finset.mem_univ i)
  simp only [ne_eq, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos, not_or, not_le] at hi
  constructor <;> price only [hi, h.gap_pos]

lemma gate_one (hz : z ∈ p.band b) (hab : ∀ i, b i + 1 ≤ a i) :
    p.gate a z = 1 := by
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨l, r⟩ := band_iff.mp hz i
  rw [Real.smoothTransition.one_of_one_le, one_mul, Real.smoothTransition.one_of_one_le] <;>
    price only [l, r, h.gap_pos, hab i]

end Ok

/-! ## Periodic extension -/

open Torus.Fold
open Torus.Fold renaming space → foldSpace

def central (z : X 4) := ‖X.tail z‖ ≤ π

lemma fold_central (z) : central (foldSpace z) := space_norm z

lemma Ok.at_center (h : p.Ok) (hz : p.lift z ∈ p.c.enlarge p.k) : central z :=
  (h.small hz).trans (by linarith only [Real.two_le_pi])

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : X 4 → V}

/-- Germ agreement with the given field on the central cell. -/
structure Extends (w : St V) (f : X 4 → V) : Prop where
  agrees {z : X 4} : central z → w.val =ᶠ[𝓝 z] f

lemma Extends.eq {w} (h : Extends w f) (hz : central z) : w z = f z :=
  (h.agrees hz).self_of_nhds

lemma read_fold (w : St V) (z) : w (foldSpace z) = w z := w.per _ _

open Classical in
def periodize (f : X 4 → V) : St V :=
  if h : ∃ w, Extends w f then h.choose else 0

lemma ext_of (p : Patch) (h : p.Ok) (sm : ∀ z, CAt ⊤ f z)
    (v : V) (quiet : ∀ z, p.lift z ∉ p.c.enlarge p.k → f z = v) :
    Extends (periodize f) f := by
  have quiet' : ∀ y, ‖y.tail‖ ∈ Icc (π-1) (π+1) → f y = v := fun y hy =>
    quiet y fun hx => by linarith only [hy.1, h.small hx, Real.two_le_pi]
  have cs : ContDiff ℝ (⊤:ℕ∞) (f ∘ foldSpace) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact ((sm _).chain (contDiffAt_id.add (CAt.const _))).congr
      (comp_space_near zero_lt_one quiet' z)
  have per (z) (k) : (f ∘ foldSpace) (z + stepT k) = f (foldSpace z) :=
    congrArg f (space_step z k)
  have ex : ∃ w, Extends w f :=
    ⟨⟨_, cs, per⟩, ⟨fun hz => comp_space_germ zero_lt_one quiet' hz⟩⟩
  rw [periodize, dite_eq_left ex]
  exact ex.choose_spec

/-! ## Localization

The equation is set up on the cover with a coefficient extension:
use the coefficients of a point moved back into the large patch.
This keeps U null and monotone *throughout* the cover.

Outlet and inlet are the barriers of the tile estimate; increasing
outlet points *out*. Outlet cuts off both the top U face (slanted)
and the far spatial region. Where inlet lives, a somewhat smaller
patch, the outlet is just affine. We need no derivative margin
on the inlet function.
-/

variable (p)

/-- Large patch, carries coefficients. -/
def land : Set (X 4) := p.lift ⁻¹' p.c.enlarge p.k
/-- Smaller patch with extension identity. -/
def field : Set (X 4) := p.band (fun _ => 5)
/-- Actual rectangle. -/
def lot : Set (X 4) := p.lift ⁻¹' p.c.rect
/-- Inner measurement region on the cover. -/
def hear : Set (X 4) := p.lift ⁻¹' p.c.inner p.k

def roof (z) := p.c.exit p.k (p.lift z)

def retract (z : X 4) := p.gate (fun _ => 8) z • z

def out (z) := p.gate (fun _ => 8) z * p.roof z
def ins (z) := 2 * p.gate (fun _ => 2) z - 1

def outlet := periodize p.out
def inlet := periodize p.ins

lemma roof_eq (z) : p.roof z =
    p.period * z 1 - p.c.width 0 + p.k⁻¹ / 2 + z 0 * p.k⁻¹^4 := by
  rw [roof, Corridor.exit, lift_U, lift_t, Corridor.width]
  ring

lemma roof_cat (z) : CAt ⊤ p.roof z := by
  have pr (i) : CAt ⊤ (fun z : X 4 => z i) z :=
    CAt.pi_iff.mp (show CAt ⊤ id z from contDiffAt_id) i
  rw [funext p.roof_eq]
  exact ((((CAt.const _).mul (pr _)).sub (CAt.const _)).add (CAt.const _)).add
    ((pr _).mul (CAt.const _))

lemma retract_cat (z) : CAt ⊤ p.retract z := (p.gate_cat _ _).smul contDiffAt_id

lemma closed_lot : IsClosed p.lot :=
  isClosed_Icc.preimage (continuous_iff_continuousAt.mpr fun z => (p.lift_cat z).continuousAt)

variable {p}

lemma hear_iff : z ∈ p.hear ↔ z ∈ p.lot ∧ p.roof z < 0 := Iff.rfl

lemma lot_time (hz : z ∈ p.lot) : z 0 ∈ Icc 0 p.top := by
  have a := hz.1 1
  have b := hz.2 1
  rw [lift_t] at a b
  unfold top Corridor.width
  constructor <;> linarith only [a, b]

lemma roof_gap (hz : p.roof z < 0) (ht : 0 ≤ z 0) :
    p.lift z 0 < p.c.hi 0 - p.k⁻¹/2 := by
  rw [roof, Corridor.exit, lift_t, add_sub_cancel_left] at hz
  linarith only [hz, show 0 ≤ z 0 * p.k⁻¹^4 from mul_nonneg ht (by positivity)]

namespace Ok
variable (h : p.Ok)
include h

lemma field_sub : p.field ⊆ p.land := fun _ hz => h.band_big hz (by intro; norm_num)

lemma lot_sub : p.lot ⊆ p.field := fun _ hz => h.band_rect hz (by intro; norm_num)

lemma field_open (hz : z ∈ p.field) : ∀ᶠ y in 𝓝 z, y ∈ p.land :=
  (h.band_nhds (b := fun _ => 10) hz (by intro; norm_num)).mono fun _ hy =>
    h.band_big hy (fun _ => le_rfl)

lemma gate_large (hz : z ∈ p.field) : ∀ᶠ y in 𝓝 z, p.gate (fun _ => 8) y = 1 :=
  (h.band_nhds (b := fun _ => 6) hz (by intro; norm_num)).mono fun _ hy =>
    h.gate_one hy (by intro; norm_num)

lemma gate_zero (hz : z ∉ p.land) (ha : ∀ i, a i ≤ 10) : p.gate a z = 0 :=
  of_not_not fun hn => hz (h.band_big (h.gate_mem hn) ha)

lemma retract_mem (z) : p.retract z ∈ p.land := by
  let r := p.gate (fun _ => 8) z
  by_cases nr : r = 0
  · change p.lift (r • z) ∈ p.c.enlarge p.k
    rw [nr, zero_smul, lift, Mat.mv_zero, add_zero]
    exact h.bodies h.lo
  · have gz := p.gate_bound (fun _ => 8) z
    have m := h.band_big (h.gate_mem nr) (by intro; norm_num)
    have e : p.lift (r • z) = (1-r) • p.c.lo + r • p.lift z := by
      rw [lift, lift, Mat.mv_smul]
      module
    change p.lift (r • z) ∈ p.c.enlarge p.k
    rw [e]
    exact (convex_Icc _ _) (h.bodies h.lo) m (sub_nonneg.mpr gz.2) gz.1 (sub_add_cancel ..)

lemma retract_eq (hz : z ∈ p.field) : p.retract =ᶠ[𝓝 z] id :=
  (h.gate_large hz).mono fun _ hy => by rw [retract, hy, one_smul, id]

lemma plant {F : X 4 → V} (sm : COn ⊤ F p.land) :
    Extends (periodize (F ∘ p.retract)) (F ∘ p.retract) := by
  refine ext_of p h (fun z => (sm _ (h.retract_mem z)).chain (p.retract_cat z)) (F 0) ?_
  intro z hz
  rw [Function.comp_apply, retract, h.gate_zero hz (by intro; norm_num), zero_smul]

lemma out_ext : Extends p.outlet p.out := by
  refine ext_of p h (fun z => (p.gate_cat _ _).mul (p.roof_cat z)) 0 ?_
  intro z hz
  rw [out, h.gate_zero hz (by intro; norm_num), zero_mul]

lemma ins_ext : Extends p.inlet p.ins := by
  refine ext_of p h ?_ (-1) ?_
  · exact fun z => ((CAt.const _).mul (p.gate_cat _ z)).sub (CAt.const _)
  · intro z hz
    rw [ins, h.gate_zero hz (by intro; norm_num), mul_zero, zero_sub]

lemma out_field (hz : z ∈ p.field) : p.outlet.val =ᶠ[𝓝 z] p.roof := by
  refine (h.out_ext.agrees (h.at_center (h.field_sub hz))).trans ?_
  exact (h.gate_large hz).mono fun _ hy => by rw [out, hy, one_mul]

lemma in_band (hz : central z) (hi : -1 < p.inlet z) : z ∈ p.band (fun _ => 2) := by
  rw [h.ins_ext.eq hz, ins] at hi
  exact h.gate_mem (by intro e; rw [e] at hi; norm_num at hi)

lemma in_field (hz : central z) (hi : -1 < p.inlet z) : z ∈ p.field :=
  h.band_mono (by intro; norm_num) (h.in_band hz hi)

lemma in_lot (hz : z ∈ p.lot) : p.inlet z = 1 := by
  rw [h.ins_ext.eq (h.at_center (h.bodies hz)), ins,
    h.gate_one (h.band_rect (a := fun _ => 0) hz (fun _ => le_rfl)) (by intro; norm_num)]
  norm_num

lemma out_negative (hz : central z) (ho : p.outlet z < 0) :
    z ∈ p.land ∧ p.roof z < 0 := by
  rw [h.out_ext.eq hz, out] at ho
  exact ⟨h.band_big (h.gate_mem (left_ne_zero_of_mul ho.ne)) (by intro; norm_num),
    neg_of_mul_neg_right ho (p.gate_bound _ _).1⟩

lemma hear_neg (hz : z ∈ p.hear) : p.outlet z < 0 := by
  rw [(h.out_field (h.lot_sub hz.1)).self_of_nhds]
  exact hz.2

lemma in_near (hz : central z) (hi : -1 < p.inlet z) {y}
    (d : dist y z ≤ (p.k ^ 20)⁻¹) : y ∈ p.field := by
  refine band_iff.mpr fun i => ?_
  obtain ⟨l, r⟩ := band_iff.mp (h.in_band hz hi) i
  have change : |p.lift y i - p.lift z i| ≤ p.gap := by
    rw [lift_apply, lift_apply, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    have : |y (τ i) - z (τ i)| ≤ _ := (norm_le_pi_norm (y-z) _).trans d
    apply le_trans (mul_le_mul_of_nonneg_left this (abs_nonneg _))
    unfold gap scale period; split <;> price +logs only [h.big]
  constructor <;> linarith only [l, r, abs_le.mp change, h.gap_pos]

end Ok

/-! ## Chart -/

def φ (p : Patch) := p.c.B.y ∘ p.lift

def ψ (p : Patch) := p.tile ∘ p.c.B.inv

namespace Ok

variable (h : p.Ok)
include h

lemma at_patch (hz : z ∈ p.land) : p.φ z ∈ p.c.B.patch :=
  ⟨_, h.sub hz, rfl⟩

lemma φ_cat (hz : z ∈ p.land) : CAt ⊤ p.φ z :=
  (h.box.smooth_y _ (h.sub hz)).chain (p.lift_cat _)

lemma ψ_cat {x} (hx : x ∈ p.c.B.patch) : CAt ⊤ p.ψ x :=
  (p.tile_cat _).chain (h.box.smooth_inv _ hx)

lemma φ_jac_germ (hz : z ∈ p.land) :
    jac p.φ =ᶠ[𝓝 z] fun y => (p.c.B.J (p.lift y)).mm p.A := by
  filter_upwards [(p.lift_cat z).continuousAt.eventually
      (h.box.open_dom.eventually_mem (h.sub hz))] with y hy
  rw [φ, jac_comp ((h.box.smooth_y _ hy).diff le_top) ((p.lift_cat y).diff le_top), lift_jac]
  rfl

lemma φ_jac (hz : z ∈ p.land) : jac p.φ z = (p.c.B.J (p.lift z)).mm p.A :=
  (h.φ_jac_germ hz).self_of_nhds

lemma φ_det (hz : z ∈ p.land) : (jac p.φ z).det ≠ 0 := by
  rw [h.φ_jac hz, Mat.det_mm]
  exact mul_ne_zero (h.box.det_J _ (h.sub hz)) h.det_A

lemma φψ {x} (hx : x ∈ p.c.B.patch) : p.φ (p.ψ x) = x := by
  obtain ⟨u, hu, rfl⟩ := hx
  simp only [φ, ψ, Function.comp_apply, h.box.inv_y hu, h.lift_tile]

lemma inv_germ (hz : z ∈ p.land) : p.ψ ∘ p.φ =ᶠ[𝓝 z] id := by
  refine ((p.lift_cat _).continuousAt.eventually
    (h.box.open_dom.eventually_mem (h.sub hz))).mono fun y hy => ?_
  change p.tile (p.c.B.inv (p.c.B.y _)) = y
  rw [h.box.inv_y hy, h.tile_lift]

lemma hear_image : p.φ '' p.hear = p.c.inside p.k := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨p.lift z, hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨p.tile x, ?_, ?_⟩
    · rwa [hear, mem_preimage, h.lift_tile]
    · rw [φ, Function.comp_apply, h.lift_tile]

lemma compact_pts : IsCompact p.c.pts :=
  isCompact_Icc.image_of_continuousOn fun _ hx =>
    (h.box.smooth_y _ (h.sub (h.bodies hx))).continuousAt.continuousWithinAt

end Ok

/-! ## Source extension -/

/-- Source gate parameter: wide in time, strictly inside in space. -/
def thin : X 4 := fun i => if i = 1 then 2 else -1

lemma Ok.thin_field (h : p.Ok) (hz : z ∈ p.band thin) : z ∈ p.field :=
  h.band_mono (by intro; unfold thin; split <;> norm_num) hz

lemma Ok.thin_lot (h : p.Ok) (hz : z ∈ p.band thin) (ht : z 0 ∈ Icc 0 p.top) :
    z ∈ p.lot := by
  have point (i) : p.lift z i ∈ Icc (p.c.lo i) (p.c.hi i) := by
    by_cases e : i = 1
    · subst i; rw [lift_t]
      obtain ⟨l, r⟩ := ht
      unfold top Corridor.width at r
      constructor <;> linarith only [l, r]
    · have b := band_iff.mp hz i
      rw [thin, ite_eq_right e] at b
      constructor <;> linarith only [b.1, b.2, h.gap_pos]
  exact ⟨fun i => (point i).1, fun i => (point i).2⟩

variable {Z : Set (X 4)}

lemma Ok.thin_one (h : p.Ok) (adm : p.c.Admissible p.k Z)
    (hz : z ∈ p.lot) (mem : p.φ z ∈ Z) (gapU : p.lift z 0 < p.c.hi 0 - p.k⁻¹/2) :
    p.gate thin z = 1 := by
  apply h.gate_one (b := fun i => if i = 1 then 0 else -2)
  · refine band_iff.mpr fun i => ?_
    by_cases e : i = 1
    · rw [ite_eq_left e, zero_mul, sub_zero, add_zero]
      exact ⟨hz.1 i, hz.2 i⟩
    rw [ite_eq_right e, gap]
    have ik := (inv_pos.mpr h.pos).le
    have b : p.lift z i ∈ Icc (p.c.lo i + p.k⁻¹) (p.c.hi i - p.k⁻¹/2) := by
      cases i using coordCases with
      | u => exact ⟨adm.lower _ hz mem, gapU.le⟩
      | t => contradiction
      | y j =>
        obtain ⟨a, b⟩ := adm.lateral _ hz mem j
        exact ⟨a, b.trans (sub_le_sub_left (half_le_self ik) _)⟩
    constructor <;> linarith only [ik, b.1, b.2]
  · intro i; unfold thin; split <;> norm_num

/-- Wanted forcing on the slab. Locally the cutoff of the physical
forcing with multiplier. Outside source band, zero germ. -/
structure Seed (p : Patch) (a : X 4 → ℝ) (f : X 4 → V) (F : St V) : Prop where
  quiet : ∀ z, central z → z ∉ p.band thin → F.val =ᶠ[𝓝 z] 0
  hit : ∀ z, z ∈ p.lot → F.val =ᶠ[𝓝 z] fun y => p.gate thin y • a y • f (p.φ y)

namespace Ok
variable (h : p.Ok) {a : X 4 → ℝ}
include h

lemma seed (ha : COn ⊤ a p.land) (hf : Nice f p.c.pts Z) :
    ∃ F, p.Seed a f F := by
  obtain ⟨S, o, sub, s⟩ := hf.smooth
  obtain ⟨L, hL, i, j⟩ := exists_compact_between h.compact_pts o sub
  obtain ⟨g, c, e, -, -⟩ := extend_on hL o j s 0
  let u := fun z => p.gate thin z • a z • g (p.φ z)
  have silent (z) (hz : z ∉ p.band thin) : u =ᶠ[𝓝 z] 0 := by
    filter_upwards [(p.closed_band thin).isOpen_compl.eventually_mem hz] with y hy
    have : p.gate thin y = 0 := of_not_not (fun ne => hy (h.gate_mem ne))
    simp only [u, this, zero_smul, Pi.zero_apply]
  have ext : Extends (periodize u) u := by
    refine ext_of p h ?_ 0 ?_
    · intro z
      by_cases b : z ∈ p.band thin
      · have hz := h.field_sub (h.thin_field b)
        exact (p.gate_cat _ _).smul ((ha _ hz).smul ((c _).chain (h.φ_cat hz)))
      exact (CAt.const 0).congr (silent z b)
    · intro z hz
      exact (silent z (fun b => hz (h.field_sub (h.thin_field b)))).self_of_nhds
  refine ⟨periodize u, fun z hz n => (ext.agrees hz).trans (silent z n), ?_⟩
  intro z m
  have hz := h.field_sub (h.lot_sub m)
  refine (ext.agrees (h.at_center hz)).trans ?_
  have gnh : L ∈ 𝓝 (p.φ z) := mem_interior_iff_mem_nhds.mp (i ⟨_, m, rfl⟩)
  filter_upwards [(h.φ_cat hz).continuousAt.eventually (eventually_mem_set.mpr gnh)] with y hy
  unfold u
  rw [e hy]

variable {F : St V}

lemma seed_origin (hf : Nice f p.c.pts Z) (s : p.Seed a f F)
    (hz : central z) (t : z 0 ∈ Icc 0 p.top) (n : F z ≠ 0) :
    z ∈ p.lot ∧ p.φ z ∈ Z := by
  have m := h.thin_lot (of_not_not fun b => n (s.quiet _ hz b).self_of_nhds) t
  rw [(s.hit z m).self_of_nhds] at n
  refine ⟨m, of_not_not fun nz => n ?_⟩
  dsimp only
  rw [hf.support (p.φ z) ⟨_, m, rfl⟩ nz, smul_zero, smul_zero]

lemma seed_eq (adm : p.c.Admissible p.k Z) (hf : Nice f p.c.pts Z)
    (s : p.Seed a f F) (hz : z ∈ p.hear) : F z = a z • f (p.φ z) := by
  rw [(s.hit z hz.1).self_of_nhds]
  dsimp only
  by_cases mem : p.φ z ∈ Z
  · rw [h.thin_one adm hz.1 mem (roof_gap hz.2 (lot_time hz.1).1), one_smul]
  · rw [hf.support (p.φ z) ⟨_, hz.1, rfl⟩ mem, smul_zero, smul_zero]

end Ok

lemma Seed.smul {a : X 4 → ℝ} {F : St V} (s : p.Seed a f F) (r : ℝ) :
    p.Seed a (r • f) (r • F) where
  quiet z hz b := by
    filter_upwards [s.quiet z hz b] with y e
    rw [SM.smul_apply, e, Pi.zero_apply, smul_zero]
  hit z hz := by
    filter_upwards [s.hit z hz] with y e
    rw [SM.smul_apply, e, Pi.smul_apply]
    rw [smul_comm r, smul_comm r]

end

/-! ## Frame geometry -/

section

open scoped Accelerate
open Mat Box

lemma eta_lorentz : IsLorentz η := by
  let x : X 4 := ![1, 1, 0, 0]
  refine ⟨?_, x, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [eta_bil, x]
  intro v n e
  have d : -(v 1) - v 0 = 0 := by simpa [eta_bil, x] using e
  rw [eta_bil]
  by_contra! h
  apply n
  have a : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by price +ideal only [d, h]
  funext i
  fin_cases i
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  · exact a.2.2.2

open ER

lemma box_lorentz {B : Box} (h : B.Valid) {x} (hx : x ∈ B.dom) :
    IsLorentz (B.metric x) := by
  have d : (B.frame x).tp.det ≠ 0 := by rw [det_tp]; exact h.det_fr _ hx
  rw [← pull_inv_cancel (B.metric x) d, box_frame h hx]
  exact eta_lorentz.pull (by simpa using d)

lemma box_temporal {B : Box} (h : B.Valid) {y} (hy : y ∈ B.patch) :
    Temporal (tensor B.g y) := by
  constructor
  · obtain ⟨x, hx, rfl⟩ := hy
    have a := (box_lorentz h hx).smul (h.depth_pos _ hx)
    rw [metric, smul_smul, mul_inv_cancel₀ (h.depth_pos _ hx).ne', one_smul] at a
    have d := h.det_J _ hx
    rw [← pull_inv_cancel (tensor _ _) d]
    exact a.pull (by simpa)
  · change (tensor B.g y).inv.bil (axis (X 4) 0) (axis (X 4) 0) < 0
    rw [bil_axis_axis]
    exact h.temporal _ hy

variable (p : Patch)

/-- Conformal representative of the metric in tile coordinates. -/
def g (z) := (p.c.B.metric (p.lift z)).pull p.A

/-- Columns: frame vectors in torus coordinates. -/
def frame (z) := p.R.mm (p.c.B.frame (p.lift z)).tp

def vec (i : Fin 4) (z) := p.R.mv (p.c.B.fr i (p.lift z))

def lt (z) := p.c.B.L (p.lift z) 1

lemma frame_t (z i) : p.frame z 0 i = p.c.B.fr i (p.lift z) 1 :=
  p.R_head _

lemma vec_axis (z i) : (p.frame z).mv (axis (X 4) i) = p.vec i z :=
  funext fun _ => mv_axis_apply _ _ _

variable {p}
namespace Ok
variable (h : p.Ok) {z} (hz : z ∈ p.land)
include h hz

lemma g_lorentz : IsLorentz (p.g z) :=
  (box_lorentz h.box (h.sub hz)).pull h.det_A

lemma frame_det : (p.frame z).det ≠ 0 := by
  rw [frame, ← h.inv_A, det_mm, det_tp]
  exact mul_ne_zero (by simpa using h.det_A) (h.box.det_fr _ (h.sub hz))

lemma eta : (p.g z).pull (p.frame z) = η := by
  rw [g, ← pull_mm, frame, ← mm_assoc, ← h.inv_A, mm_inv h.det_A, one_mm]
  exact box_frame h.box (h.sub hz)

lemma g_inv : (p.g z).inv = η.pull (p.frame z).tp := by
  rw [← pull_inv_cancel (p.g z) (h.frame_det hz), h.eta hz, inv_pull, eta_inv,
    Mat.inv_inv (h.frame_det hz)]

lemma lt_lb : p.k⁻¹ ≤ p.lt z := h.temporal _ hz

lemma lt_pos : 0 < p.lt z := (inv_pos.mpr h.pos).trans_le (h.lt_lb hz)

lemma t_col : p.frame z 0 = ![1, p.lt z, 0, 0] := by
  funext i
  rw [frame_t]
  cases i using Axial.frameCases with
  | d => exact h.box.D_t _ (h.sub hz)
  | l => rfl
  | e i =>
    refine (h.box.E_t i _ (h.sub hz)).trans ?_
    fin_cases i <;> rfl

lemma gtt : (p.g z).inv 0 0 = -(2 * p.lt z) := by
  have col : (p.frame z).tp.mv (axis (X 4) 0) = p.frame z 0 :=
    funext fun _ => mv_axis_apply _ _ _
  rw [← bil_axis_axis (p.g z).inv, h.g_inv hz, pull_bil, col, h.t_col hz, eta_bil]
  simp
  ring

lemma temp : Temporal (p.g z) := by
  refine ⟨h.g_lorentz hz, ?_⟩
  change (p.g z).inv.bil (axis (X 4) 0) (axis (X 4) 0) < 0
  rw [bil_axis_axis, h.gtt hz]
  exact neg_lt_zero.mpr (mul_pos (by norm_num) (h.lt_pos hz))

lemma time_mv (w) : (p.frame z).mv w 0 = w 0 + p.lt z * w 1 := by
  simp [mv, h.t_col hz, Fin.sum_univ_four]

lemma U_mv (w) : (p.frame z).mv w 1 =
    p.period⁻¹ * (p.c.B.L (p.lift z) 0 * w 1) := by
  have col : (p.c.B.frame (p.lift z)).tp 0 = ![0, p.c.B.L (p.lift z) 0, 0, 0] := by
    funext i
    cases i using Axial.frameCases with
    | d => exact h.box.D_U _ (h.sub hz)
    | l => rfl
    | e i =>
      refine (h.box.E_U i _ (h.sub hz)).trans ?_
      fin_cases i <;> rfl
  rw [frame, mm_mv, R_apply, show τ 1 = 0 from rfl, scale, ite_eq_right (by decide)]
  simp only [mv, col, Fin.sum_univ_four]
  simp

lemma metric_vec (i j) : (p.g z).bil (p.vec i z) (p.vec j z) = η i j := by
  rw [← vec_axis, ← vec_axis, ← pull_bil, h.eta hz, bil_axis_axis]

lemma D_future : Future (p.g z) dtCov (p.vec 0 z) := by
  constructor
  · rw [h.metric_vec hz]
    exact le_refl 0
  · have e : p.vec 0 z 0 = 1 := by rw [vec, R_head]; exact h.box.D_t _ (h.sub hz)
    simp [dtCov, e]

lemma g_coord :
    p.g z = (p.c.B.depth (p.lift z))⁻¹ •
      (tensor p.c.B.g (p.φ z)).pull (jac p.φ z) := by
  rw [h.φ_jac hz, pull_mm, g, metric, smul_pull]
  rfl

lemma jac_vec (i) : (jac p.φ z).mv (p.vec i z) =
    (p.c.B.J (p.lift z)).mv (p.c.B.fr i (p.lift z)) := by
  rw [h.φ_jac hz, mm_mv, vec, h.AR]

lemma temp_reg : Temporal (tensor p.c.B.g (p.φ z)) :=
  box_temporal h.box (h.at_patch hz)

lemma depth_pos : 0 < p.c.B.depth (p.lift z) := h.box.depth_pos _ (h.sub hz)

lemma φ_future (v) :
    Future (tensor p.c.B.g (p.φ z)) dtCov ((jac p.φ z).mv v) ↔ Future (p.g z) dtCov v := by
  have d := inv_pos.mpr (h.depth_pos hz)
  have t := ((h.temp_reg hz).pull (h.φ_det hz)).smul d
  rw [← h.g_coord hz] at t
  have a : 0 < (jac p.φ z).tp.mv dtCov ⬝ᵥ p.vec 0 z := by
    rw [dotProduct_comm, dot_tp_mv, h.jac_vec hz]
    simpa [dtCov] using h.box.future _ (h.sub hz)
  rw [(h.temp hz).future_iff ((h.temp hz).isTime_of_pos t (h.D_future hz) a),
    h.g_coord hz, future_smul d, future_pull]

lemma future_frame {w} (hf : Future (p.g z) dtCov ((p.frame z).mv w)) :
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 2 ^ 2 + w 3 ^ 2 ≤ 2 * w 0 * w 1 := by
  obtain ⟨b, a⟩ := hf
  rw [← pull_bil, h.eta hz, eta_bil] at b
  have u : 0 ≤ w 0 + p.lt z * w 1 := by simpa [dtCov, h.time_mv hz] using a
  price only [h.lt_pos hz, b, u]

lemma outward {v} (hf : Future (p.g z) dtCov v) : 0 ≤ v 1 := by
  obtain ⟨w, rfl⟩ := mv_surjective (h.frame_det hz) v
  rw [h.U_mv hz]
  exact mul_nonneg (inv_pos.mpr h.period_pos).le
    (mul_nonneg (h.box.L_U _ (h.sub hz)).le (h.future_frame hz hf).2.1)

lemma components {w} (hf : Future (p.g z) dtCov ((p.frame z).mv w)) (i) :
    |w i| ≤ p.k * (p.frame z).mv w 0 := by
  rw [h.time_mv hz]
  obtain ⟨a, b, c⟩ := h.future_frame hz hf
  apply le_trans (b := w 0 + w 1) _ (by price only [a, b, h.lt_lb hz, h.one])
  have q : w 2 ^ 2 + w 3 ^ 2 ≤ (w 0 + w 1)^2 := by
    linarith only [c, sq_nonneg (w 0), sq_nonneg (w 1)]
  apply le_of_sq_le_sq _ (add_nonneg a b)
  rw [sq_abs]
  fin_cases i
  · exact pow_le_pow_left₀ a (le_add_of_nonneg_right b) _
  · exact pow_le_pow_left₀ b (le_add_of_nonneg_left a) _
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans q
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans q

/-- Coordinate speed in a tile. Made tiny by design: we won't
see periodic copies in domain-of-dependence arguments. -/
lemma slow {v} (hf : Future (p.g z) dtCov v) :
    ‖X.tail v‖ ≤ p.k⁻¹^2 * v 0 := by
  have pos : 0 ≤ v 0 := by simpa [dtCov] using hf.2
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) pos)).mpr fun j => ?_
  obtain ⟨w, e⟩ := mv_surjective (h.frame_det hz) v
  have br := (h.short _ hz).fr
  simp only [pds_nil, List.length_nil, zero_add, pow_one] at br
  have total : ‖(p.c.B.frame (p.lift z)).tp.mv w (τ j.succ)‖ ≤ 4 * (p.k * (p.k * v 0)) := by
    apply (norm_sum_le_of_le _ _ (n := fun _ => p.k * (p.k * v 0))).trans
    · simp
    · intro i _
      rw [norm_mul, Mat.tp]
      exact mul_le_mul ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans br))
        (e ▸ h.components hz (e.symm ▸ hf) i) (norm_nonneg _) h.pos.le
  conv_lhs => rw [← e, X.tail, frame, mm_mv, R_space, norm_mul]
  apply (mul_le_mul_of_nonneg_left total (norm_nonneg _)).trans
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h.period_pos),
    inv_mul_le_iff₀ h.period_pos]
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ pos
  rw [inv_pow, ←div_eq_mul_inv, le_div_iff₀ (pow_pos h.pos _)]
  linarith only [h.period_gap, pow_pos h.pos 4]

end Ok

/-! ## Equation on the cover

Choose the acceleration operator in tile coordinates. Change of
variables includes renormalization by `factor`; component variables
are unchanged.
-/

open Wave
open Slab Filter Topology

variable (p)

def factor (z) :=
  (p.c.B.depth (p.lift z) * ((p.g z).inv 0 0)⁻¹) *
    (tensor p.c.B.g (p.φ z)).inv 0 0

def bend (z) (i : Fin 4) :=
  ∑ j, ∑ k, (wpOf (p.g z)).ell j k * pds [j, k] p.φ z i

/-- Transformed equation, with principal metric `g`. See `lift_principal`,
`lift_first`, `lift_eqn` for the formulas. -/
def coeff (s : Shape) (z : X 4) : Coeff s.Idx :=
  (wpOf (p.g z), fun
    | none => p.factor z • (p.c.B.wave s (p.φ z)).low none
    | some i => ∑ j, (jac p.φ z).inv i j •
      (p.factor z • (p.c.B.wave s (p.φ z)).low (some j) +
        p.bend z j • (fun a b => if a = b then (1:ℝ) else 0)))

def setup (s : Shape) : Ultra.Setup s.Idx where
  base := periodize (p.coeff s ∘ p.retract)
  outlet := p.outlet
  inlet := p.inlet

lemma regular_p (s : Shape) (y) :
    (p.c.B.wave s y).p = wpOf (tensor p.c.B.g y) := by cases s <;> rfl

namespace Ok
variable {p} (h : p.Ok) {z} (hz : z ∈ p.land)
include h hz

lemma regular_cat (s) : CAt ⊤ (p.c.B.wave s) (p.φ z) := by
  have g := h.box.smooth_g _ (h.at_patch hz)
  have t := h.temp_reg hz
  have a := h.box.smooth_a _ (h.at_patch hz)
  cases s with
  | red =>
    refine Frozen.eWave_cAt (g.lower le_top) t ?_
    apply CAt.pi_iff.mpr
    rintro (⟨i⟩ | ⟨k, i⟩ | _ | ⟨i⟩)
    · exact CAt.pi_iff.mp a i
    · exact CAt.pi_iff.mp (a.pd k (l := ⊤) le_top) i
    · exact CAt.const 0
    · exact CAt.const 0
  | x => exact Frozen.xWave_cAt (g.lower le_top) t (a.lower le_top)
  | c => exact Frozen.cWave_cAt (g.lower le_top) t (a.lower le_top)

lemma depth_cat : CAt ⊤ (p.c.B.depth ∘ p.lift) z :=
  (h.box.smooth_depth _ (h.sub hz)).chain (p.lift_cat _)

lemma greg_cat : CAt ⊤ (fun y => tensor p.c.B.g (p.φ y)) z :=
  CAt.pi_iff.mpr fun _ => CAt.pi_iff.mpr fun _ =>
    CAt.pi_iff.mp ((h.box.smooth_g _ (h.at_patch hz)).chain (h.φ_cat hz)) _

lemma g_cat : CAt ⊤ p.g z := by
  have j : CAt ⊤ (fun y => p.c.B.J (p.lift y)) z :=
    (jac_reg ((h.box.smooth_y _ (h.sub hz)).lower le_top)).chain (p.lift_cat _)
  exact CAt.pull (((h.depth_cat hz).inv (h.depth_pos hz).ne').smul
    ((h.greg_cat hz).pull j)) (CAt.const _)

lemma factor_cat : CAt ⊤ p.factor z :=
  ((h.depth_cat hz).mul
    ((CAt.pi_iff.mp (CAt.pi_iff.mp ((h.g_cat hz).matInv (h.g_lorentz hz).det) 0) 0).inv
      (h.temp hz).inv_zero_neg.ne)).mul
    (CAt.pi_iff.mp (CAt.pi_iff.mp ((h.greg_cat hz).matInv (h.temp_reg hz).lorentz.det) 0) 0)

lemma factor_pos : 0 < p.factor z :=
  mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (h.depth_pos hz)
    (inv_neg''.mpr (h.temp hz).inv_zero_neg)) (h.temp_reg hz).inv_zero_neg

lemma coeff_cat (s) : CAt ⊤ (p.coeff s) z := by
  have wp := (h.temp hz).cAt_wpOf.chain (h.g_cat hz)
  have low (i) : CAt ⊤ (fun y => p.factor y • (p.c.B.wave s (p.φ y)).low i) z :=
    (h.factor_cat hz).smul (CAt.pi_iff.mp ((h.regular_cat hz s).chain (h.φ_cat hz)).snd i)
  have bend (i) : CAt ⊤ (fun y => p.bend y i) z :=
    ContDiffAt.sum fun _ _ => ContDiffAt.sum fun _ _ =>
      (CAt.pi_iff.mp (CAt.pi_iff.mp ((WP.cAt_ell _).chain wp) _) _).mul
        (CAt.pi_iff.mp ((h.φ_cat hz).pds _ le_top) i)
  have j : CAt ⊤ (fun y => (jac p.φ y).inv) z :=
    (jac_reg ((h.φ_cat hz).lower le_top)).matInv (h.φ_det hz)
  refine wp.prodMk (CAt.pi_iff.mpr ?_)
  rintro (_|i)
  · exact low none
  · exact ContDiffAt.sum fun _ _ => (CAt.pi_iff.mp (CAt.pi_iff.mp j i) _).smul
      ((low _).add ((bend _).smul (CAt.const _)))

lemma lift_principal (s) :
    (p.coeff s z).p.ell.pull (jac p.φ z).tp =
      p.factor z • (p.c.B.wave s (p.φ z)).p.ell := by
  rw [regular_p, (h.temp_reg hz).ell_wpOf]
  change (wpOf (p.g z)).ell.pull _ = _
  rw [(h.temp hz).ell_wpOf, smul_pull]
  have e : (p.g z).inv.pull (jac p.φ z).tp =
      p.c.B.depth (p.lift z) • (tensor p.c.B.g (p.φ z)).inv := by
    rw [h.g_coord hz, inv_smul, _root_.inv_inv, smul_pull, inv_pull, tp_inv, inv_pull_cancel]
    simpa using h.φ_det hz
  rw [e, smul_smul, smul_smul, factor,
    mul_inv_cancel_right₀ (h.temp_reg hz).inv_zero_neg.ne, mul_comm]

lemma lift_first (s) (i) :
    (∑ j, jac p.φ z i j • (p.coeff s z).low (some j)) =
      p.factor z • (p.c.B.wave s (p.φ z)).low (some i) +
        p.bend z i • (fun a b => if a = b then (1:ℝ) else 0) := by
  simp only [coeff, Coeff.low, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← mm_apply, mm_inv (h.φ_det hz), Mat.one]
  simp [ite_smul, Finset.sum_add_distrib]

variable {s : Shape}

lemma lift_trace {u : Field s} (c : CAt ⊤ u (p.φ z)) :
    (pds [0, 0] (u ∘ p.φ) z - (p.coeff s z).p.acc (u ∘ p.φ) z) =
      p.factor z • (pds [0, 0] u (p.φ z) - (p.c.B.wave s (p.φ z)).p.acc u (p.φ z)) +
      ∑ i, p.bend z i • pd i u (p.φ z) := by
  simp only [pds_cons, pds_nil]
  have g : CAt 2 p.φ z := (h.φ_cat hz).lower le_top
  have d := c.lower (show (2 : ℕ∞) ≤ ⊤ from le_top)
  rw [WP.acc_eq_trace (u := u ∘ p.φ) _ (d.chain g), WP.acc_eq_trace _ d]
  have comp := trace_comp (p.coeff s z).p.ell d g
  simp only [pds_cons, pds_nil, h.lift_principal hz, pd_jac_apply g, Pi.smul_apply, smul_eq_mul]
    at comp
  rw [comp]
  simp only [Finset.smul_sum, smul_smul]
  rfl

lemma lift_lower {u : Field s} (c : CAt ⊤ u (p.φ z)) :
    (p.coeff s z).lower (jet (u ∘ p.φ) (pd 0 (u ∘ p.φ)) z) =
      p.factor z • (p.c.B.wave s (p.φ z)).lower (jet u (pd 0 u) (p.φ z)) +
      ∑ i, p.bend z i • pd i u (p.φ z) := by
  set L := p.coeff s z
  set M := p.c.B.wave s (p.φ z)
  funext a
  have entry (b i) :
      ∑ j, L.low (some j) a b * jac p.φ z i j =
        p.factor z * M.low (some i) a b + p.bend z i * if a = b then 1 else 0 := by
    have m := congrFun (congrFun (h.lift_first hz s i) a) b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at m
    simp_rw [mul_comm (L.low _ _ _)]
    exact m
  have one (b) : ∑ j, L.low (some j) a b * pd j (u ∘ p.φ) z b =
      ∑ i, (p.factor z * M.low (some i) a b + p.bend z i * if a = b then 1 else 0) *
        pd i u (p.φ z) b := by
    unfold Function.comp
    simp_rw [pd_comp _ (c.diff le_top) ((h.φ_cat hz).diff le_top),
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp_rw [← entry]
    rfl
  have none_eq : L.low none = p.factor z • M.low none := rfl
  have jet_s (w : Field s) (x) (i) : jet w (pd 0 w) x (some i) = pd i w x := by
    cases i using Fin.cases <;> simp [jet]
  simp only [Coeff.lower, Pi.add_apply, Pi.smul_apply, Fintype.sum_option, jet_s,
    Finset.sum_apply, smul_eq_mul, none_eq, mul_add]
  rw [Finset.sum_comm]
  simp_rw [one]
  rw [Finset.sum_comm]
  simp [jet, add_mul, Finset.sum_add_distrib, mul_assoc, ite_mul, mul_ite, Finset.mul_sum, add_assoc]

omit h hz in
lemma acc_eq (l : Coeff s.Idx) (w : Field s) (x) :
    pds [0, 0] w x - l.acc w x =
    (pds [0, 0] w x - l.p.acc w x) - l.lower (jet w (pd 0 w) x) :=
  (sub_sub ..).symm

lemma lift_eqn {u : Field s} (c : CAt ⊤ u (p.φ z)) :
    (pds [0, 0] (u ∘ p.φ) z - (p.coeff s z).acc (u ∘ p.φ) z) =
      p.factor z • (pds [0, 0] u (p.φ z) - (p.c.B.wave s (p.φ z)).acc u (p.φ z)) := by
  rw [acc_eq, acc_eq, h.lift_trace hz c, h.lift_lower hz c,
    add_sub_add_right_eq_sub, ← smul_sub]

omit hz

lemma base_ext (s : Shape) :
    Extends (p.setup s).base (p.coeff s ∘ p.retract) :=
  h.plant (fun _ hz => h.coeff_cat hz s)

lemma base_eq (s) (hz : z ∈ p.field) : (p.setup s).base.val =ᶠ[𝓝 z] p.coeff s :=
  ((h.base_ext s).agrees (h.at_center (h.field_sub hz))).trans
    ((h.retract_eq hz).mono fun _ e => congrArg (p.coeff s) e)

lemma placed (s) (y) : ∃ z ∈ p.land, (p.setup s).base y = p.coeff s z := by
  rw [← read_fold _ y]
  exact ⟨_, h.retract_mem _, (h.base_ext s).eq (fold_central y)⟩

lemma is_wave (s) : Ultra.IsWave (p.setup s).base := by
  intro y
  obtain ⟨z, hz, e⟩ := h.placed s y
  rw [e]
  exact (h.temp hz).wpOf_good

end Ok
end

/-! ## Cauchy problem and domain of dependence -/

open scoped Accelerate Real
open Slab Wave Set Filter Topology

variable {s : Shape} {p : Patch}

abbrev FieldT (s : Shape) := St (s.Idx → ℝ)

/-- Read off forcing from torus solution. -/
def drive (p : Patch) : FieldT s →ₗ[ℝ] FieldT s :=
  Ultra.applyOp (p.setup s).base

lemma drive_eq (p : Patch) (u : FieldT s) :
    Ultra.op (p.setup s).base u = (p.drive u).val := Ultra.op_eq_iff.mpr rfl

/-- Ordinary Cauchy problem tied to a physical source. -/
structure Trial (p : Patch) (f : Field s) (u : FieldT s) : Prop where
  seed : p.Seed p.factor f (p.drive u)
  data : Ultra.data 0 u = 0

/-- Return from tile to regular chart. -/
def result (p : Patch) (u : FieldT s) : Field s := u.val ∘ p.ψ

def live (u : FieldT s) (z : X 4) := u z ≠ 0 ∨ ∃ i, pd i u z ≠ 0

/-- Cauchy solve together with valid patch and admissible support conditions.
The trial part doesn't depend on Z; we stratify this way so that a `Trial`
can be picked without seeing Z, as needed for the `Algorithm`. See `experiment`. -/
structure Experiment (p : Patch) (Z : Set (X 4)) (f : Field s) (u : FieldT s)
    : Prop extends p.Ok, p.Trial f u where
  adm : p.c.Admissible p.k Z
  nice : Nice f p.c.pts Z

variable {Z : Set (X 4)} {f : Field s} {u : FieldT s}

lemma Experiment.smul (h : p.Experiment Z f u) (r : ℝ) :
    p.Experiment Z (r • f) (r • u) where
  toOk := h.toOk
  adm := h.adm
  nice := h.nice.smul r
  seed := by rw [map_smul]; exact h.seed.smul r
  data := by rw [map_smul, h.data, smul_zero]

open Classical in
def pick (p : Patch) (f : Field s) : FieldT s :=
  if h : ∃ u, p.Trial f u then h.choose else 0

lemma experiment (h : p.Ok) (adm : p.c.Admissible p.k Z) (hf : Nice f p.c.pts Z) :
    p.Experiment Z f (p.pick f) := by
  suffices e : ∃ u, p.Trial f u by
    rw [pick, dite_eq_left e]
    exact ⟨h, e.choose_spec, adm, hf⟩
  let G := (p.setup s).base
  obtain ⟨F, seed⟩ := h.seed (fun _ => h.factor_cat) hf
  let d : Sp (s.Idx → ℝ) := 0
  obtain ⟨u, c, per, eqn, hd, hv⟩ :=
    LinearEq.exists_smooth_global G.smooth (fun t => (Slab.slice t G).per) (h.is_wave _)
      F.smooth (fun t => (Slab.slice t F).per) d.smooth d.smooth d.per d.per 0
  have step (x) (k) : u (x + stepT k) = u x := by
    rw [← X.cons_tail x, stepT, ← X.cons_add, add_zero]
    exact per _ _ _
  let v : FieldT s := ⟨u, c, step⟩
  have e : p.drive v = F := Ultra.op_eq_iff.mp (funext fun z => sub_eq_iff_eq_add'.mpr (eqn z))
  exact ⟨v, e.symm ▸ seed, Prod.ext (SM.val_injective hd) (SM.val_injective hv)⟩

abbrev operator (p : Patch) (s : Shape) : LinearEq s.Idx := (p.setup s).base
def spacetime (p : Patch) (s : Shape) := ST.coord univ
  (fun z => ((p.operator s z).p).metric)

namespace Ok
variable (h : p.Ok)
include h

lemma regular_space (s) : (p.spacetime s).Regular 1 := by
  refine ST.regular_coord_temporal (by simp [Thick]) ?_
  intro z _
  have ok := h.is_wave s z
  have c : CAt ⊤ (p.operator s).prin z := (p.setup s).base.smooth.contDiffAt.fst
  exact ⟨(CAt.chain (f := (p.operator s).prin) ok.cAt_metric c).lower le_top,
    Eventually.of_forall fun y => (h.is_wave s y).temporal⟩

lemma slow_space (s) (z v) (fut : Future ((p.operator s z).p).metric dtCov v) :
    ‖X.tail v‖ ≤ p.k⁻¹^2 * v 0 ∧ 0 ≤ v 1 := by
  obtain ⟨z, hz, e⟩ := h.placed s z
  rw [operator, e] at fut
  have hf := (h.temp hz).wpOf_future.mp fut
  exact ⟨h.slow hz hf, h.outward hz hf⟩

lemma regular_patch : (ST.coord p.c.B.patch (ER.tensor p.c.B.g)).Regular 1 := by
  refine ST.regular_coord_temporal ?_ ?_
  · unfold Thick; rw [h.box.open_patch.interior_eq]; exact subset_closure
  intro z hz
  have c := (h.box.smooth_g z hz).lower (show 1 ≤ _ from le_top)
  exact ⟨CAt.pi_iff.mpr fun _ => CAt.pi_iff.mpr fun _ => CAt.pi_iff.mp c _,
    (h.box.open_patch.eventually_mem hz).mono fun _ => box_temporal h.box⟩

lemma φ_causal {I} {x : ℝ → X 4} (hx : (p.spacetime s).Causal x I)
    (m : MapsTo x I p.lot) :
    (ST.coord p.c.B.patch (ER.tensor p.c.B.g)).Causal (p.φ ∘ x) I := by
  have e (t) (ht : t ∈ I) := h.lot_sub (m ht)
  have land (t) (ht : t ∈ I) := h.field_sub (e t ht)
  refine ⟨fun t ht => h.at_patch (land t ht),
    fun t ht => ((h.φ_cat (land t ht)).continuousAt.comp_continuousWithinAt (hx.cont t ht)),
    fun t ht f0 hf => ?_⟩
  let f : X 4 → ℝ := f0
  have mem := h.at_patch (land t ht)
  have cf : CAt 1 f (p.φ (x t)) :=
    ((Atlas.funcAt_euclid mem).mp hf.reg).cAt (h.box.open_patch.mem_nhds mem)
  have cφ := (h.φ_cat (land t ht)).lower (show 1 ≤ _ from le_top)
  refine hx.test t ht (f ∘ p.φ) ((ST.tempoAt_coord (h.regular_space _) trivial
    (cf.chain cφ)).mpr ?_)
  intro v fut ne
  change 0 < fderiv ℝ (f ∘ p.φ) (x t) v
  rw [fderiv_comp _ cf.diff1 cφ.diff1, ContinuousLinearMap.comp_apply, ← jac_mv]
  refine (ST.tempoAt_coord h.regular_patch mem cf).mp hf _ ?_ ?_
  · rw [operator, (h.base_eq s (e t ht)).self_of_nhds] at fut
    exact (h.φ_future (land t ht) _).mpr ((h.temp (land t ht)).wpOf_future.mp fut)
  · exact fun eq => ne (Mat.mv_injective (h.φ_det (land t ht)) (by rw [eq, Mat.mv_zero]))

lemma speed_limit {D : Set (X 4)} {x y} (q : (p.spacetime s).LeIn D x y) :
    dist (X.tail x) (X.tail y) ≤ p.k⁻¹^2 * (y 0 - x 0) := by
  let t : X 4 →L[ℝ] ℝ := (p.k⁻¹^2) • ContinuousLinearMap.proj 0
  rw [mul_sub]
  change dist (X.tailL 3 x) (X.tailL 3 y) ≤ t y - t x
  refine ST.LeIn.dist_le_coord q (h.regular_space _) (fun _ _ => (X.tailL 3).contDiff.contDiffAt)
    (fun _ _ => t.contDiff.contDiffAt) ?_
  intro z _ v hf
  rw [t.fderiv, (X.tailL 3).fderiv]
  exact (h.slow_space s z v hf).1

lemma U_increases {x : ℝ → X 4} (q : (p.spacetime s).Causal x (Icc 0 1)) :
    MonotoneOn (fun r => p.lift (x r) 0) (Icc 0 1) := by
  let u : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have e : MonotoneOn (u ∘ x) (Icc 0 1) := by
    refine ST.Causal.monotone_coord q (h.regular_space _) ordConnected_Icc
      (fun _ _ => u.contDiff.contDiffAt) ?_
    intro t _ v hf
    rw [u.fderiv]
    exact (h.slow_space s _ _ hf).2
  simp only [lift_U]
  exact fun _ a _ b r => add_le_add le_rfl (mul_le_mul_of_nonneg_left (e a b r) h.period_pos.le)

/-- Trapping: a path from the closed source footprint to below the
outlet in the central cell cannot go out of the lot and back. -/
lemma trap (adm : p.c.Admissible p.k Z) {D : Set (X 4)} {a b}
    (d : ∀ z ∈ D, z 0 ∈ Icc 0 p.top) (q : (p.spacetime s).LeIn D a b)
    (m : a ∈ p.lot) (mem : p.φ a ∈ Z) (n : p.roof b < 0) :
    b ∈ p.hear ∧ p.φ b ∈ Z := by
  obtain ⟨x, cx, dx, rfl, rfl⟩ := q
  have ct : ContinuousOn (x : ℝ → X 4) (Icc 0 1) := cx.cont
  have e1 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have time {t} (ht : t ∈ Icc (0:ℝ) 1) := d _ (dx ht)
  let H : Set ℝ := x ⁻¹' p.lot
  have causal (t) (ht : t ∈ Icc (0:ℝ) 1) (sub : Icc 0 t ⊆ H) : p.φ (x t) ∈ Z := by
    have d := h.φ_causal (cx.mono (Icc_subset_Icc_right ht.2)) sub
    exact adm.causal _ _ mem (d.leIn ht.1 Subset.rfl (fun _ hr => ⟨_, sub hr, rfl⟩))
  suffices all : Icc 0 1 ⊆ H from ⟨⟨all e1, n⟩, causal 1 e1 all⟩
  have cl : IsClosed (H ∩ Icc 0 1) := by
    rw [inter_comm]
    exact ct.preimage_isClosed_of_isClosed isClosed_Icc p.closed_lot
  apply cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset m
  intro t ht sub
  have ht' := Ico_subset_Icc_self ht
  have tm : x t ∈ p.lot := sub (right_mem_Icc.mpr ht.1)
  have tz := causal t ht' sub
  have gap := (h.U_increases cx ht' e1 ht.2.le).trans_lt (roof_gap n (time e1).1)
  have a : p.gate thin (x t) ≠ 0 := by rw [h.thin_one adm tm tz gap]; exact one_ne_zero
  have b := (ct t ht').eventually ((p.gate_cat _ _).continuousAt.eventually_ne a)
  have gt : Icc (0:ℝ) 1 ∈ 𝓝[>] t :=
    mem_of_superset (Ioc_mem_nhdsGT ht.2) fun _ e => ⟨ht.1.trans e.1.le, e.2⟩
  filter_upwards [gt, b.filter_mono (nhdsWithin_le_of_mem gt)] with r hr l
  exact h.thin_lot (h.gate_mem l) (time hr)

end Ok

open Wave.Energy

namespace Experiment
open scoped VPrice

private lemma no_live (g : p.Experiment Z f u) {D M : Set (X 4)} {z}
    (t : z 0 ∈ Icc 0 p.top)
    (hp : Footprint univ (fun y => ((p.operator s).prin y).metric)
      0 p.top D M (p.operator s).prin)
    (nx : NoExit univ (fun y => ((p.operator s).prin y).metric) D M z)
    (zero : ∀ y ∈ M, p.drive u y = 0) : ¬live u z := by
  intro n
  have h := g.toOk
  let L := p.operator s
  have cq : Quiet L.prin u.val (pd 0 u) M := by
    have sm (y) : CAt ⊤ L y := (p.setup s).base.smooth.contDiffAt
    refine Quiet.of_linear ⟨fun y _ => ((sm y).lower le_top).fst, fun _ _ => h.is_wave _ _⟩
      (fun y _ => (sm y).snd.continuousAt.continuousWithinAt) (fun y _ =>
        CAt.lower u.smooth.contDiffAt le_top) ?_
    intro y m
    rw [← sub_eq_zero]
    change Ultra.op (p.setup s).base u y = 0
    rw [drive_eq]
    exact zero y m
  have hd (y) (_ : y ∈ M) (e : y 0 = 0) : u y = 0 ∧ pd 0 u y = 0 := by
    rw [← X.cons_tail y, e]
    have a := congrArg (Ultra.atPt (X.tail y)) g.data
    exact ⟨congrArg Prod.fst a, congrArg Prod.snd a⟩
  have eq := (hp.zero cq hd nx).self_of_nhdsWithin t
  rcases n with nu|⟨i, nd⟩
  · exact nu (congrFun eq none)
  · apply nd
    cases i using Fin.cases with
    | zero => exact congrFun eq (some 0)
    | succ i => simpa [jet] using congrFun eq (some i.succ)

/-- Support of the first jet in the actually retained region. -/
lemma active (g : p.Experiment Z f u)
    {z} (cen : central z) (t : z 0 ∈ Icc 0 p.top) (o : p.outlet z < 0) (n : live u z) :
    z ∈ p.hear ∧ p.φ z ∈ Z := by
  by_contra no
  have h := g.toOk
  obtain ⟨hz, r⟩ := h.out_negative cen o
  -- For finite propagation use M, a region inside the central cell
  -- omitting the closed support. D is its enclosing compact cylinder.
  let S := slab (Icc 0 p.top)
  let D := S ∩ {y | ‖X.tail y‖ ≤ 1}
  let B := p.lot ∩ p.φ ⁻¹' Z
  let M := (S ∩ {y | ‖X.tail y‖ < 1}) ∩ Bᶜ
  have clB : IsClosed B :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ m => (h.φ_cat (h.field_sub (h.lot_sub m))).continuousAt.continuousWithinAt)
      p.closed_lot g.adm.closed
  have compact : IsCompact D := by
    have cl : IsClosed D := (isClosed_Icc.preimage (continuous_apply _)).inter
      (isClosed_le X.continuous_tail.norm continuous_const)
    have s : IsCompact (Icc 0 p.top ×ˢ Metric.closedBall (0 : X 3) 1) :=
      isCompact_Icc.prod (isCompact_closedBall ..)
    apply (s.image X.continuous_cons).of_isClosed_subset cl
    rintro y ⟨a, (b : ‖X.tail y‖ ≤ 1)⟩
    exact ⟨(y 0, X.tail y), ⟨a, by simpa⟩, X.cons_tail y⟩
  let L := p.operator s
  have hp : Footprint univ (fun y => (L.prin y).metric) 0 p.top D M L.prin := {
    reg := h.regular_space _
    compact := compact
    chart := subset_univ _
    sub := fun y m => ⟨m.1.1, (show ‖X.tail y‖ < 1 from m.1.2).le⟩
    slab := fun _ m => m.1.1
    open_rel := fun y m => inter_mem (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((isOpen_lt X.continuous_tail.norm continuous_const).mem_nhds m.1.2)))
      (nhdsWithin_le_nhds (clB.isOpen_compl.mem_nhds m.2))
    cone := fun _ _ _ h => h }
  -- The causal past stays in M by trapping and the speed limit.
  have nx : NoExit univ (fun y => (L.prin y).metric) D M z := by
    have small := h.small hz
    refine ⟨⟨t, small.trans (by norm_num)⟩, ?_⟩
    intro y q
    have ty : y 0 ∈ Icc 0 p.top := q.left_mem.1
    refine ⟨⟨ty, ?_⟩, fun b => no (h.trap g.adm (D := D) (fun _ m => m.1) q b.1 b.2 r)⟩
    have speed := h.speed_limit (s := s) q
    have close : dist (X.tail y) (X.tail z) ≤ 1/2 := speed.trans (by
      have w : z 0 - y 0 ≤ p.k :=
        (sub_le_self _ ty.1).trans (t.2.trans (h.size 1).2)
      apply (mul_le_mul_of_nonneg_left w (sq_nonneg _)).trans
      price +logs only [h.big])
    change ‖X.tail y‖ < 1
    vprice only [small, close]
  refine (g.no_live t hp nx ?_) n
  intro y m
  have cen : central y :=
    (show ‖X.tail y‖ < 1 from m.1.2).le.trans (by linarith only [Real.two_le_pi])
  exact of_not_not fun ne => m.2 (h.seed_origin g.nice g.seed cen m.1.1 ne)

variable (g : p.Experiment Z f u)
include g

lemma smooth : COn ⊤ (p.result u) p.c.B.patch :=
  fun _ m => u.smooth.contDiffAt.comp _ (g.toOk.ψ_cat m)

lemma germ {z} (hz : z ∈ p.land) :
    (p.result u ∘ p.φ) =ᶠ[𝓝 z] u.val :=
  (g.toOk.inv_germ hz).mono fun _ e => congrArg u.val e

/-- Back in the regular chart we have solved the physical equation on
the slanted domain, with the required support. -/
lemma solves : p.c.Sol p.k Z f (p.result u) := by
  have h := g.toOk
  have land : p.hear ⊆ p.land := fun _ hz => h.field_sub (h.lot_sub hz.1)
  constructor
  · rw [← h.hear_image]
    refine ⟨⟨_, h.box.open_patch, ?_, g.smooth⟩, ?_⟩
    · rintro _ ⟨_, m, rfl⟩; exact h.at_patch (land m)
    · rintro _ ⟨z, m, rfl⟩ n
      have e : p.result u (p.φ z) = u z := (g.germ (land m)).self_of_nhds
      rw [e]
      exact of_not_not fun l => n (g.active (h.at_center (land m)) (lot_time m.1)
        (h.hear_neg m) (.inl l)).2
  · rw [← h.hear_image]
    rintro _ ⟨z, m, rfl⟩
    apply smul_right_injective _ (h.factor_pos (land m)).ne'
    dsimp only
    rw [← h.lift_eqn (land m) (g.smooth _ (h.at_patch (land m)))]
    rw [← h.seed_eq g.adm g.nice g.seed m, ← drive_eq]
    rw [Ultra.op, (h.base_eq _ (h.lot_sub m.1)).self_of_nhds,
      pds_congr _ (g.germ (land m)), Coeff.acc_congr _ (g.germ (land m))]

end Experiment

lemma bounded_upr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X 4 → E} {S : Set (X 4)} (c : IsCompact S) (sm : COn ⊤ u S) (n : ℕ) :
    ∃ M, Upr u S n M := by
  let A := {w : List (Fin 4) | w.length ≤ n}
  have : Fintype A := (List.finite_length_le _ _).fintype
  obtain ⟨M, h⟩ := c.exists_bound_of_continuousOn (f := fun x (w : A) => pds w.val u x)
    (continuousOn_pi.mpr fun w x hx =>
      ((sm x hx).pds _ (l := 0) le_top).continuousAt.continuousWithinAt)
  exact ⟨M, fun x hx w hw =>
    (norm_le_pi_norm (fun v : A => pds v.val u x) ⟨w, hw⟩).trans (h x hx)⟩

lemma Experiment.bounded (g : p.Experiment Z f u) (n : ℕ) :
    ∃ M, Upr (p.result u) (p.c.inside p.k) n M := by
  have sm : COn ⊤ (p.result u) p.c.pts := by
    rintro _ ⟨x, m, rfl⟩
    exact g.smooth _ ⟨_, g.sub (g.toOk.bodies m), rfl⟩
  obtain ⟨M, m⟩ := bounded_upr g.toOk.compact_pts sm n
  exact ⟨M, m.on (image_mono inter_subset_left)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Patch

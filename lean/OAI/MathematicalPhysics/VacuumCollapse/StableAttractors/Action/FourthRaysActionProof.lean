module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysLeg
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysLyapunov
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTangent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath

/-!
# Triangular displacement transport (ERays.5)

* Algebra of action forms on regular null data (`Cone`).
* The pointwise drift inequality for the forms. `Leg.Study` inspects
  initial derivatives along a ray. The excess over the diagonal rate
  is controlled by the higher blocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ER.PolyRel.Tactic ER.Tensor
open Fourth ER ER.Raw Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise Accelerate FastAdditive

lemma block_cases (b : Block) : b = 0 ∨ b = 1 ∨ b = 2 := by
  fin_cases b <;> simp

/-! ## Algebra of the action forms -/

section Pair

variable (k : Shape) (b : Block) (g : Ten ℝ) (n : Norms) (ξ : X 4)

lemma blockPair_symm (u v : k.Idx → ℝ) :
    blockPair k b g n ξ u v = blockPair k b g n ξ v u := by
  cases k with
  | x | c => exact bil_comm ..
  | red =>
    rcases block_cases b with rfl | rfl | rfl
    · exact congrArg (· * _) (bil_comm ..)
    · exact deWitt_comm ..
    · exact congrArg (· / _) (bil_comm ..)

lemma transpose_form' : (form k b g n ξ).transpose = form k b g n ξ :=
  Matrix.ext fun _ _ => congrArg (_ * ·) (blockPair_symm ..)

lemma blockPair_linear (u : k.Idx → ℝ) : IsLinearMap ℝ (blockPair k b g n ξ u) := by
  cases k with
  | x | c => dsimp only [blockPair]; polylinear
  | red =>
    change IsLinearMap ℝ (fun w : Ten ℝ => redPair b g n ξ u w)
    rcases block_cases b with rfl | rfl | rfl <;>
      simp only [redPair, div_eq_mul_inv] <;> polylinear

lemma blockPair_sum (u v : k.Idx → ℝ) :
    ∑ i, v i * blockPair k b g n ξ u (Pi.single i 1) = blockPair k b g n ξ u v := by
  let L := (blockPair_linear k b g n ξ u).mk' _
  change ∑ i, v i • L (Pi.single i 1) = L v
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext i; simp [Pi.single_apply]

lemma q_eq' (w : k.Idx → ℝ) :
    q k b g n ξ w = weight g ξ * blockPair k b g n ξ w w := by
  simp only [q, dotProduct, Matrix.mulVec, form, Matrix.of_apply, mul_assoc]
  simp_rw [mul_comm (blockPair ..), ← Finset.mul_sum, blockPair_sum]
  simp_rw [blockPair_symm _ _ _ _ _ _ w, mul_left_comm (w _) (weight _ _), ← Finset.mul_sum,
    blockPair_sum]

lemma weight_scale {a : ℝ} (ha : a ≠ 0) : weight g (a • ξ) = weight g ξ := by
  rw [weight, mv_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_left_comm, freq_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]
  rfl

lemma symC_scale (u : Ten ℝ) (a : ℝ) (h : Ten ℝ) :
    symC u (a • ξ) h = a • symC u ξ h := by ein_tensor [symC, mv]

variable {a : ℝ} (ha : a ≠ 0)
include ha

lemma partner_scale (u : Ten ℝ) : timePartner u (a • ξ) = a⁻¹ • timePartner u ξ := by
  unfold timePartner
  rw [mv_smul, Pi.smul_apply, smul_eq_mul, mul_inv]
  ein_tensor [partner, quad, bil] with [inv_mul_cancel₀ ha]

lemma readX_scale (u : Ten ℝ) (η : X 4) (h : Ten ℝ) :
    readX u (a • ξ) (a⁻¹ • η) h = a⁻¹ • readX u ξ η h := by
  simp only [readX, mv_smul, bil_scale]
  ein_tensor [mv] with [inv_mul_cancel₀ ha]

lemma liftC_scale (u : Ten ℝ) (η c : X 4) :
    liftC g u (a • ξ) (a⁻¹ • η) (a • c) = liftC g u ξ η c := by
  unfold liftC
  rw [bil_scale]
  congr 1
  ein_tensor [symMul] with [inv_mul_cancel₀ ha]

lemma proj_scale (u : Ten ℝ) (η : X 4) (h : Ten ℝ) :
    projTT g u (a • ξ) (a⁻¹ • η) h = projTT g u ξ η h := by
  unfold projTT
  rw [readX_scale _ ha, symC_scale, liftC_scale _ _ ha]
  congr 1
  ein_tensor [symJ, symMul, mv] with [inv_mul_cancel₀ ha]

lemma blockPair_scale (u v : k.Idx → ℝ) :
    blockPair k b g n (a • ξ) u v = blockPair k b g n ξ u v := by
  cases k with
  | x | c => rfl
  | red =>
    rcases block_cases b with rfl | rfl | rfl <;> dsimp only [blockPair, redPair]
    · rw [partner_scale _ ha, readX_scale _ ha, readX_scale _ ha, bil_scale, freq_smul,
        mul_pow, sq_abs, inv_pow]
      field_simp
    · rw [partner_scale _ ha, proj_scale _ _ ha, proj_scale _ _ ha]
    · rw [symC_scale, symC_scale, bil_scale, freq_smul, mul_pow, sq_abs,
        mul_div_mul_left _ _ (pow_ne_zero _ ha)]

theorem form_smul' : form k b g n (a • ξ) = form k b g n ξ := by
  ext i j
  simp only [form, Matrix.of_apply, weight_scale _ _ ha, blockPair_scale _ _ _ _ _ ha]

lemma q_scale (u : k.Idx → ℝ) : q k b g n (a • ξ) u = q k b g n ξ u := by
  simp only [q, form_smul' _ _ _ _ _ ha]

end Pair

/-- Pointwise inputs to action forms. -/
abbrev State := Ten ℝ × Norms × X 4

def regular (p : State) : Prop := Cone p.1 p.2.2

section Smooth

variable (k : Shape) (b : Block) {p : State} (hp : regular p)
include hp

lemma state_freq : CAt ⊤ (fun p => freq p.2.2) p :=
  (Cone.freq_sm hp).comp p (f := fun p => p.2.2) contDiffAt_snd.snd

lemma state_flux : CAt ⊤ (fun p => flux p.1 p.2.2) p :=
  (Cone.flux_sm hp).comp p (contDiffAt_fst.prodMk contDiffAt_snd.snd)

lemma state_inv : CAt ⊤ (fun p => invTen p.1) p :=
  (invTen_cAt (Cone.det hp)).comp _ contDiffAt_fst

lemma state_partner : CAt ⊤ (fun p => timePartner (invTen p.1) p.2.2) p := by
  have hu := state_inv hp
  have hn : CAt ⊤ (fun p => mv (invTen p.1) p.2.2 0) p := by polysmooth
  have hi := hn.inv (Cone.time hp)
  unfold timePartner
  polysmooth

lemma state_block (u v : k.Idx → ℝ) :
    CAt ⊤ (fun p => blockPair k b p.1 p.2.1 p.2.2 u v) p := by
  cases k with
  | x | c => dsimp only [blockPair]; polysmooth
  | red =>
    have hu := state_inv hp
    have hp' := state_partner hp
    have hf := state_freq hp
    rcases block_cases b with rfl | rfl | rfl <;> dsimp only [blockPair, redPair]
    · polysmooth
    · polysmooth
    · apply ContDiffAt.div _ (hf.pow 2) (pow_ne_zero _ (Cone.freq_pos hp).ne')
      change CAt _ _ _
      polysmooth

theorem state_form :
    CAt ⊤ (fun p => form k b p.1 p.2.1 p.2.2) p :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    ((state_flux hp).div (state_freq hp) (Cone.freq_pos hp).ne').mul (state_block k b hp _ _)

end Smooth

section Bare

variable (k : Shape) (b : Block)

/-- Scalar stripped off the algebraic block norms. -/
def factor (g : Ten ℝ) (ξ : X 4) : ℝ :=
  flux g ξ * Real.exp (2 * power k b * Real.log (freq ξ))

/-- Bare squared norm on a block; formulas `bareTT`, `bareX`, `bareC` (and
`bare_x`, `bare_c` for standalone auxiliaries). -/
def bare (g : Ten ℝ) (n : Norms) (ξ : X 4) (w : k.Idx → ℝ) : ℝ :=
  q k b g n ξ w / factor k b g ξ

variable {g : Ten ℝ} {ξ : X 4}

lemma Cone.factor_pos (h : Cone g ξ) : 0 < factor k b g ξ :=
  mul_pos h.flux_pos (Real.exp_pos _)

lemma state_factor {p : State} (hp : regular p) : CAt ⊤ (fun p => factor k b p.1 p.2.2) p :=
  (state_flux hp).mul (contDiffAt_const.mul ((state_freq hp).log (Cone.freq_pos hp).ne')).exp

lemma state_q {p : State} (hp : regular p) (w : k.Idx → ℝ) :
    CAt ⊤ (fun x => q k b x.1.1 x.1.2.1 x.1.2.2 x.2) (p, w) := by
  have hs := (state_form k b hp).comp (p, w) (f := Prod.fst) contDiffAt_fst
  unfold q
  refine ContDiffAt.sum fun i _ => (contDiffAt_pi.mp contDiffAt_snd i).mul ?_
  exact ContDiffAt.sum fun j _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hs i) j).mul (contDiffAt_pi.mp contDiffAt_snd j)

lemma state_bare {p : State} (hp : regular p) (w : k.Idx → ℝ) :
    CAt ⊤ (fun x => bare k b x.1.1 x.1.2.1 x.1.2.2 x.2) (p, w) :=
  (state_q k b hp w).div ((state_factor k b hp).comp (p, w) (f := Prod.fst) contDiffAt_fst)
    (Cone.factor_pos k b hp).ne'

namespace Cone
variable (h : Cone g ξ) (n : Norms)
include h

lemma q_factor (w : k.Idx → ℝ) :
    q k b g n ξ w = factor k b g ξ * bare k b g n ξ w := by
  rw [bare, mul_div_cancel₀ _ (h.factor_pos k b).ne']

lemma bare_middle (hb : power k b = -1/2) (w : k.Idx → ℝ) :
    bare k b g n ξ w = blockPair k b g n ξ w w := by
  rw [bare, div_eq_iff (h.factor_pos k b).ne', factor, hb, q_eq',
    show (2 : ℝ) * (-1/2) = -1 by norm_num,
    neg_one_mul, Real.exp_neg, Real.exp_log h.freq_pos, mul_comm (weight _ _)]
  rfl

lemma bare_c (w : X 4) : bare .c b g n ξ w = quad n.2 w := h.bare_middle .c b n rfl w

lemma bare_x (w : X 4) : bare .x b g n ξ w = quad n.1 w := h.bare_middle .x b n rfl w

end Cone
end Bare

section Split

/-- Gauge readout. -/
abbrev xRead (g : Ten ℝ) (ξ : X 4) := readX (invTen g) ξ (timePartner (invTen g) ξ)

/-- TT part. -/
abbrev ttPart (g : Ten ℝ) (ξ : X 4) := projTT g (invTen g) ξ (timePartner (invTen g) ξ)

/-- Constraint lift. -/
abbrev cLift (g : Ten ℝ) (ξ : X 4) := liftC g (invTen g) ξ (timePartner (invTen g) ξ)

namespace Cone
variable {g : Ten ℝ} {ξ : X 4} (h : Cone g ξ) (n : Norms)
include h

lemma bareTT (w : Ten ℝ) :
    bare .red 1 g n ξ w = deWitt (invTen g) (ttPart g ξ w) (ttPart g ξ w) :=
  h.bare_middle .red 1 n rfl w

lemma bareX (w : Ten ℝ) : bare .red 0 g n ξ w = quad n.1 (xRead g ξ w) := by
  rw [bare, div_eq_iff (h.factor_pos _ _).ne', q_eq', factor,
    show 2 * power .red 0 = 1 by norm_num [power], one_mul, Real.exp_log h.freq_pos]
  change flux g ξ / freq ξ * (quad n.1 (xRead g ξ w) * freq ξ ^ 2) = _
  have := h.freq_pos
  field_simp

lemma bareC (w : Ten ℝ) : bare .red 2 g n ξ w = quad n.2 (cRead g ξ w) := by
  rw [bare, div_eq_iff (h.factor_pos _ _).ne', q_eq', factor,
    show 2 * power .red 2 = -(3 : ℕ) by norm_num [power], neg_mul,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log h.freq_pos]
  change flux g ξ / freq ξ * (quad n.2 (cRead g ξ w) / freq ξ ^ 2) = _
  ring

lemma XJ (u : X 4) : xRead g ξ (symJ g ξ u) = u := readX_left h.inv h.pair u

lemma CJ (u : X 4) : cRead g ξ (symJ g ξ u) = 0 := by
  rw [cRead, symC_symJ h.inv, h.null, zero_smul]

lemma TJ (u : X 4) : ttPart g ξ (symJ g ξ u) = 0 := projTT_symJ h.inv h.pair _

lemma CT (w : Ten ℝ) : cRead g ξ (ttPart g ξ w) = 0 := symC_projTT h.inv h.pair _

omit h in
lemma TTlinear (g : Ten ℝ) (ξ : X 4) : IsLinearMap ℝ (ttPart g ξ) := by
  unfold ttPart
  polylinear

lemma bareTT_kernel (w : Ten ℝ) (hc : cRead g ξ w = 0) :
    bare .red 1 g n ξ w = deWitt (invTen g) w w := by
  obtain ⟨e, he⟩ := h.screen
  have r : readTT e (ttPart g ξ w) = readTT e w := by
    unfold ttPart projTT
    unfold cRead at hc
    rw [hc, (liftC_linear ..).map_zero, sub_zero, (readTT_linear e).map_sub,
      readTT_symJ he, sub_zero]
  rw [h.bareTT, deWitt_screen h.inv h.pair he (h.CT w) (h.CT w), r,
    ← deWitt_screen h.inv h.pair he hc hc]

variable {n}

lemma bare_nonneg (hn : Positive n) (k : Shape) (b : Block) (w : k.Idx → ℝ) :
    0 ≤ bare k b g n ξ w := by
  cases k with
  | x => rw [h.bare_x]; exact hn.1.nonneg _
  | c => rw [h.bare_c]; exact hn.2.nonneg _
  | red =>
    rcases block_cases b with rfl | rfl | rfl
    · rw [h.bareX]; exact hn.1.nonneg _
    · obtain ⟨_, he⟩ := h.screen
      rw [h.bareTT, deWitt_screen h.inv h.pair he (h.CT w) (h.CT w), ← len_sq_dot]
      positivity
    · rw [h.bareC]; exact hn.2.nonneg _

lemma q_nn (hn : Positive n) (k : Shape) (b : Block) (w : k.Idx → ℝ) :
    0 ≤ q k b g n ξ w := by
  rw [h.q_factor]
  exact mul_nonneg (h.factor_pos ..).le (h.bare_nonneg hn ..)

/-- Sum over blocks positive definite. -/
lemma definite (hn : Positive n) (k : Shape) {w : k.Idx → ℝ} (hw : w ≠ 0) :
    0 < ∑ b, q k b g n ξ w := by
  have nn (b) (_ : b ∈ Finset.univ) := h.q_nn hn k b w
  apply (Finset.sum_nonneg nn).lt_of_ne'
  intro he
  apply hw
  have z (b) : bare k b g n ξ w = 0 := by
    rw [bare, (Finset.sum_eq_zero_iff_of_nonneg nn).mp he b (Finset.mem_univ _), zero_div]
  have kill {N : Ten ℝ} (hp : Mat.PosDef (unpack N)) {v : X 4} (hv : quad N v = 0) : v = 0 :=
    by_contra fun hv' => (hp.pos _ hv').ne' hv
  cases k with
  | x => exact kill hn.1 ((h.bare_x 0 ..).symm.trans (z 0))
  | c => exact kill hn.2 ((h.bare_c 0 ..).symm.trans (z 0))
  | red =>
    have c := kill hn.2 ((h.bareC ..).symm.trans (z 2))
    have x := kill hn.1 ((h.bareX ..).symm.trans (z 0))
    obtain ⟨e, s⟩ := h.screen
    have d := z 1
    rw [h.bareTT_kernel _ _ c, deWitt_screen h.inv h.pair s c c, ← len_sq_dot] at d
    have d0 : readTT e w = 0 := by simpa using d
    refine (gauge_of_read_zero h.inv h.pair s c d0).trans ?_
    rw [← xRead, x, (symJ_linear ..).map_zero]

end Cone

/-- Scale independently on the three algebraic blocks. -/
def blend (g : Ten ℝ) (ξ : X 4) (w : Ten ℝ) (x t c : ℝ) : Ten ℝ :=
  x • symJ g ξ (xRead g ξ w) + t • ttPart g ξ w + c • cLift g ξ (cRead g ξ w)

lemma blend_one (g : Ten ℝ) (ξ : X 4) (w : Ten ℝ) : blend g ξ w 1 1 1 = w := by
  simp only [blend, ttPart, xRead, cRead, cLift, projTT, one_smul]
  abel

/-- Squared norm after scaling independently in each block. -/
lemma Cone.blend_total {g : Ten ℝ} {ξ : X 4} (h : Cone g ξ) (n : Norms)
    (w : Ten ℝ) (x t c : ℝ) :
    ∑ b, q .red b g n ξ (blend g ξ w x t c) =
      x^2 * q .red 0 g n ξ w + t^2 * q .red 1 g n ξ w + c^2 * q .red 2 g n ξ w := by
  rw [Fin.sum_univ_three]
  simp only [h.q_factor, h.bareX, h.bareTT, h.bareC]
  have pt : IsLinearMap ℝ (projTT g (invTen g) ξ (timePartner (invTen g) ξ)) := TTlinear g ξ
  have cj : ∀ v, symC (invTen g) ξ (symJ g ξ v) = 0 := h.CJ
  simp only [blend, xRead, cRead, cLift, ttPart, (readX_linear ..).map_add,
    (readX_linear ..).map_smul, pt.map_add, pt.map_smul, (symC_linear ..).map_add,
    (symC_linear ..).map_smul, cj, symC_projTT h.inv h.pair, liftC_right h.inv h.pair,
    projTT_symJ h.inv h.pair, projTT_idem h.inv h.pair, projTT_liftC h.inv h.pair,
    readX_left h.inv h.pair, readX_projTT h.inv h.pair, readX_liftC h.inv h.pair,
    smul_zero, add_zero, zero_add, quad_scale, deWitt_scale]
  rw [mul_left_comm _ (x^2), mul_left_comm _ (t^2), mul_left_comm _ (c^2)]

end Split

/-! ## Uniformity on normalized states -/

/-- Compact set of regular states. -/
def states (A : ℝ) : Set State := closure
  {p | regular p ∧ Positive p.2.1 ∧ conditioning p.1 p.2.1 ≤ A ∧ ‖p.2.2‖ = 1}

lemma in_states {g : Ten ℝ} {ξ : X 4} {n : Norms} {A : ℝ} (hc : Cone g ξ)
    (hp : Positive n) (ha : conditioning g n ≤ A) (hξ : ‖ξ‖ = 1) :
    (g, n, ξ) ∈ states A :=
  subset_closure ⟨hc, hp, ha, hξ⟩

private lemma cond_bounds {g : Ten ℝ} {ξ : X 4} {n : Norms} {A : ℝ} (hc : Cone g ξ)
    (ha : conditioning g n ≤ A) :
    temporalSize (unpack g) ≤ A ∧ ‖g‖ ≤ A ∧ ‖n‖ ≤ A ∧
      ‖invTen n.1‖ ≤ A ∧ ‖invTen n.2‖ ≤ A := by
  have hg : ‖g‖ ≤ temporalSize (unpack g) :=
    calc
      _ = ‖unpack g‖ := (norm_unpack _).symm
      _ ≤ _ := le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _))
        hc.temporal.lapse_pos.le
  unfold conditioning at ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hg, ha, norm_nonneg g, norm_nonneg n, norm_nonneg (invTen n.1),
      norm_nonneg (invTen n.2)]

lemma compact_states (A : ℝ) : IsCompact (states A) := by
  refine (isCompact_closedBall (0 : State) (max A 1)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  rintro ⟨g, n, ξ⟩ ⟨hc, _, ha, he⟩
  obtain ⟨_, hg, hn, _⟩ := cond_bounds hc ha
  rw [Metric.mem_closedBall, dist_zero_right]
  exact max_le (hg.trans (le_max_left ..))
    (max_le (hn.trans (le_max_left ..)) (he.le.trans (le_max_right ..)))

/-- Positivity in the limit under the conditioning bound. Pass a
quadratic inequality from positivity (test against `v + r N⁻¹eᵢ`) to the limit. -/
private lemma pos_limit {α : Type} {l : Filter α} [l.NeBot] {f : α → Ten ℝ} {N : Ten ℝ}
    {A : ℝ} (ht : Tendsto f l (𝓝 N))
    (he : ∀ᶠ x in l, Mat.PosDef (unpack (f x)) ∧ ‖invTen (f x)‖ ≤ A) :
    Mat.PosDef (unpack N) := by
  refine ⟨unpack_symm _, fun v hv => ?_⟩
  obtain ⟨i, hi : v _ ≠ 0⟩ := Function.ne_iff.mp hv
  have d (r : ℝ) : 0 ≤ |A| * (r*r) + (2*v i) * r + quad N v := by
    have c : CAt 0 (fun N => quad N v) N := by polysmooth
    refine ge_of_tendsto (tendsto_const_nhds.add (c.continuousAt.tendsto.comp ht)) ?_
    filter_upwards [he] with x h
    have hb : invTen (f x) s(i, i) ≤ |A| :=
      (le_abs_self _).trans ((norm_le_pi_norm _ _).trans (h.2.trans (le_abs_self _)))
    have hp : 0 ≤ quad (f x) (v + r • mv (invTen (f x)) (Pi.single i 1)) := h.1.nonneg _
    refine hp.trans (le_of_eq_of_le ?_ (add_le_add_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hb (mul_self_nonneg r)) _) _))
    ein_tensor [Function.comp_apply, quad, bil, mv, Pi.single_apply] with [invTen_isInv h.1.det]
  have h := discrim_le_zero d
  unfold discrim at h
  change 0 < quad N v
  by_contra! hh
  linarith only [h, sq_pos_of_ne_zero hi,
    mul_nonpos_of_nonneg_of_nonpos (abs_nonneg A) hh]

lemma states_properties {A : ℝ} {p : State} (hp : p ∈ states A) : regular p ∧ Positive p.2.1 := by
  unfold states at hp
  generalize hs : {p | _} = S at hp
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  have ht : Tendsto id (𝓝[S] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := eventually_mem_nhdsWithin (s := S) (a := p)
  subst S
  have hg := (isCompact_temporal 3 A).isClosed.mem_of_tendsto
    ((continuous_unpack.tendsto _).comp ht.fst_nhds)
    (he.mono fun _ h => ⟨Cone.temporal h.1, (cond_bounds h.1 h.2.2.1).1⟩)
  refine ⟨⟨hg.1, ?_, ?_⟩, ?_, ?_⟩
  · have hu : CAt ⊤ (fun p => invTen p.1) p :=
      (invTen_cAt hg.1.lorentz.det).comp _ contDiffAt_fst
    have c : CAt ⊤ (fun p => quad (invTen p.1) p.2.2) p := by polysmooth
    exact isClosed_singleton.mem_of_tendsto (c.continuousAt.tendsto.comp ht)
      (he.mono fun _ h => Cone.null h.1)
  · have h : ‖p.2.2‖ = 1 :=
      isClosed_singleton.mem_of_tendsto ht.snd_nhds.snd_nhds.norm (he.mono fun _ h => h.2.2.2)
    exact norm_pos_iff.mp (by rw [h]; norm_num)
  · exact pos_limit ht.snd_nhds.fst_nhds.fst_nhds
      (he.mono fun _ h => ⟨h.2.1.1, (cond_bounds h.1 h.2.2.1).2.2.2.1⟩)
  · exact pos_limit ht.snd_nhds.fst_nhds.snd_nhds
      (he.mono fun _ h => ⟨h.2.1.2, (cond_bounds h.1 h.2.2.1).2.2.2.2⟩)

def total (k : Shape) (p : State) (w : k.Idx → ℝ) := ∑ b, q k b p.1 p.2.1 p.2.2 w

lemma q_smul (k : Shape) (b : Block) (g : Ten ℝ) (n : Norms) (ξ : X 4)
    (r : ℝ) (w : k.Idx → ℝ) :
    q k b g n ξ (r • w) = r^2 * q k b g n ξ w := by
  simp only [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]

lemma total_smul (k : Shape) (p : State) (r : ℝ) (w : k.Idx → ℝ) :
    total k p (r • w) = r^2 * total k p w := by
  simp only [total, q_smul, Finset.mul_sum]

lemma state_total (k : Shape) {p : State} (hp : regular p) (w : k.Idx → ℝ) :
    ContinuousAt (fun x => total k x.1 x.2) (p, w) :=
  (ContDiffAt.sum fun b _ => state_q k b hp w).continuousAt

lemma total_nn {k : Shape} {A : ℝ} {p : State} (hp : p ∈ states A) (w : k.Idx → ℝ) :
    0 ≤ total k p w :=
  Finset.sum_nonneg fun _ _ =>
    Cone.q_nn (states_properties hp).1 (states_properties hp).2 ..

/-- Uniform comparison to the total action on normalized data;
`of_unit` extends by homogeneity. -/
lemma ratio_bound (k : Shape) {A : ℝ}
    {Y E : Type} [TopologicalSpace Y] [SeminormedAddGroup E] {K : Set Y}
    (hc : IsCompact K)
    (B : State → (k.Idx → ℝ) → Y → E)
    (hb : ∀ p ∈ states A, ∀ w, ∀ y ∈ K,
      ContinuousAt (fun t => B t.1.1 t.1.2 t.2) ((p, w), y)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ states A, ∀ w, ‖w‖ = 1 → ∀ y ∈ K, ‖B p w y‖ ≤ C * total k p w := by
  have pos p (hp : p ∈ states A) w (hw : w ∈ Metric.sphere 0 1) : 0 < total k p w :=
    Cone.definite (states_properties hp).1 (states_properties hp).2 k
      (by rintro rfl; simp at hw)
  obtain ⟨C, h⟩ := (((compact_states A).prod (isCompact_sphere (0 : k.Idx → ℝ) 1)).prod hc)
    |>.exists_bound_of_continuousOn (f := fun t => ‖B t.1.1 t.1.2 t.2‖ / total k t.1.1 t.1.2)
      (fun ⟨⟨p, w⟩, y⟩ ⟨⟨hp, hw⟩, hy⟩ =>
        let t := (state_total k (states_properties hp).1 w).comp
          (f := Prod.fst) (x := ((p, w), y)) continuousAt_fst
        ((hb p hp w y hy).norm.div t (pos p hp w hw).ne').continuousWithinAt)
  refine ⟨max C 1, le_max_right .., fun p hp w hw y hy => ?_⟩
  have hm : w ∈ Metric.sphere 0 1 := by simpa using hw
  apply (div_le_iff₀ (pos p hp w hm)).mp
  have a := h ((p, w), y) ⟨⟨hp, hm⟩, hy⟩
  rw [Real.norm_eq_abs] at a
  exact le_max_of_le_left ((le_abs_self _).trans a)

lemma unit_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E} (hw : w ≠ 0) :
    ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw]

lemma of_unit {k : Shape} (F : (k.Idx → ℝ) → ℝ)
    (hs : ∀ (r : ℝ) w, F (r • w) = r^2 * F w)
    {C : ℝ} {p : State} (h : ∀ w, ‖w‖ = 1 → F w ≤ C * total k p w)
    (w) : F w ≤ C * total k p w := by
  by_cases hw : w = 0
  · subst w
    rw [← zero_smul ℝ (0 : k.Idx → ℝ), hs, total_smul]
    simp
  have hu := h _ (unit_norm hw)
  rw [hs, total_smul, mul_left_comm C] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

/-- Uniform upper and lower bounds on the forms. -/
theorem form_bounds' (k : Shape) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n ξ}, Cone g ξ → Positive n → conditioning g n ≤ A →
      (∀ b, ‖form k b g n ξ‖ ≤ C) ∧ ∀ w, w ⬝ᵥ w ≤ C * ∑ b, q k b g n ξ w := by
  obtain ⟨B, hb⟩ := (compact_states A).exists_bound_of_continuousOn
    (f := fun p b => form k b p.1 p.2.1 p.2.2) (fun _ hp => ContinuousAt.continuousWithinAt
      (continuousAt_pi.mpr fun b => (state_form k b (states_properties hp).1).continuousAt))
  obtain ⟨C, hc, h⟩ := ratio_bound k (A := A) (isCompact_singleton (X := Unit) (x := ()))
    (fun _ w _ => len w ^ 2) (fun _ _ _ _ _ => by fun_prop)
  refine ⟨max B C, lt_of_lt_of_le (by norm_num) (hc.trans (le_max_right ..)),
    fun {g n ξ} c hn ha => ?_⟩
  have ne := inv_ne_zero (norm_ne_zero_iff.mpr c.ne)
  let p := (g, n, ‖ξ‖⁻¹ • ξ)
  have hp : p ∈ states A := in_states (c.scale ne) hn ha (unit_norm c.ne)
  constructor
  · intro b
    rw [← form_smul' _ _ _ _ _ ne]
    exact le_max_of_le_left ((norm_le_pi_norm _ b).trans (hb p hp))
  · simp_rw [← q_scale _ _ _ _ ξ ne, ← len_sq_dot]
    refine of_unit (p := p) _ (fun r w => ?_) (fun w hw => ?_)
    · rw [len_smul, mul_pow, sq_abs]
    · exact ((le_abs_self _).trans (h p hp w hw () rfl)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (total_nn hp w))

/-! ## Hamilton field and initiating rays -/

lemma hamil_formula {g : TenF} {x : X 4} (hg : CAt 1 g x)
    (ht : Temporal (tensor g x)) (ξ : X 4) :
    Ray.hamil (fun p => (tensor g p.1).inv.bil p.2 p.2) (x, ξ) =
      (2 : ℝ) • (mv (invTen (g x)) ξ, freqDrift (invTen (g x)) (grad4 g x) ξ) := by
  unfold tensor
  simp only [← invTen_unpack]
  apply Ray.omega_ext
  intro y
  rw [Ray.omega_hamil]
  have hd := ht.lorentz.det
  have tu := (((TangentAt.of_fderiv ((invTen_cAt hd).diff le_top)
    (fderiv_invTen hd _)).comp (TangentAt.of_fderiv (hg.diff le_rfl) rfl)).comp
    (TangentAt.clm (.fst ℝ (X 4) (X 4)) (s := univ) (x := (x, ξ)) (v := y))).poly
  have tξ := (TangentAt.clm (.snd ℝ (X 4) (X 4)) (s := univ) (x := (x, ξ)) (v := y)).poly
  change fderiv ℝ (fun p => quad (invTen (g p.1)) p.2) (x, ξ) y = _
  refine ((TangentAt.of_rel (quad
    (withU (invTen (g x)) (fderiv ℝ g x y.1)) (withVar ξ y.2)) ?_).fderiv_eq).trans ?_
  · polyrel0
    · exact tu _
    · exact tξ _
  · rw [fderiv_eq_sum]
    change (quad (withU _ (∑ i, y.1 i • grad4 g x i)) _).snd = _
    ein_dual [withU, quad, bil, raiseBoth, Ray.omega, Ray.taut,
      freqDrift, mv, Prod.smul_fst, Prod.smul_snd]

lemma v_eq_hamil' {g : TenF} {x : X 4} (hg : CAt 1 g x)
    (ht : Temporal (tensor g x)) (ξ : X 4) :
    let H := Ray.hamil (fun p => (tensor g p.1).inv.bil p.2 p.2) (x, ξ)
    v g x ξ = (H.1 0)⁻¹ • H := by
  rw [hamil_formula hg ht]
  simp [v, smul_smul]

/-- Realize regular cone data locally along a true ray. -/
lemma Leg.instantiate {f : Frozen} {g : TenF} {x ξ : X 4} (hg : CAt 2 g x) (ha : CAt 0 f.a x)
    (hc : Cone (g x) ξ) (hp : 0 ≤ mv (invTen (g x)) ξ 0) :
    ∃ l : Leg, l.g = g ∧ l.f = f ∧ l.x l.s = x ∧ l.ξ l.s = ξ ∧
      ∃ L t, l.s < t ∧ l.Ready L t := by
  let l : Leg := ⟨g, f, x 0, (X.tail x, X.tail ξ)⟩
  have e : Ray.event l.s l.z = x := X.cons_tail x
  have ex : l.x l.s = x := by rw [Leg.x, l.start_pose, e]
  refine ⟨l, rfl, rfl, ex, ?_, ?_⟩
  · rw [Leg.ξ, l.start_pose, momentum, Ray.momentum, e]
    apply Ray.cov_tail hc.temporal
    · rw [Pi.zero_apply, neg_zero]
      exact (cone_iff'.mp hc).2.1
    · rw [← invTen_unpack]
      exact hp
  have good : Ray.Good l.G 0 l.s l.z := by
    constructor <;> rw [e]
    · exact tensor_temporalAt hg hc.temporal
    · exact contDiffAt_const
    · exact (Ray.radicand_zero_pos hc.temporal).mpr hc.tail
  have hs : l.Valid l.s := ⟨good.flows⟩
  rw [← ex] at ha
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hs.eventually.and (hs.dx.continuousAt.eventually (ha.eventually (by decide))))
  have lt : l.s < l.s + ε := lt_add_of_pos_right _ hε
  have sub : l.I (l.s + ε) ⊆ Metric.closedBall l.s ε := by
    rw [Leg.I, uIcc_of_le lt.le, Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (sub_le_self _ hε.le) le_rfl
  have c : l.Calm (l.s + ε) :=
    ⟨(h (sub right_mem_uIcc)).1, fun _ hr => (h (sub hr)).2⟩
  obtain ⟨_, a⟩ := c.ready
  exact ⟨_, _, lt, a⟩

/-! ## Homogeneity of excess -/

section ChangeFreq

variable (k : Shape) (b : Block) (s : Frozen) (g : TenF) (n : NormsF)

/-- Action form evaluated on spacetime data and covector. -/
abbrev fieldQ (p : X 4 × X 4) := form k b (g p.1) (n p.1) p.2

abbrev energy (Q : Matrix k.Idx k.Idx ℝ) (u : k.Idx → ℝ) := u ⬝ᵥ (Q *ᵥ u)

/-- Derivative in the Hamilton direction along transported displacement. -/
def changeQ (s : Frozen) (g : TenF) (x ξ : X 4)
    (Q : X 4 × X 4 → Matrix k.Idx k.Idx ℝ) (u : k.Idx → ℝ) :=
  energy k (fderiv ℝ Q (x, ξ) (v g x ξ)) u +
    2 * (u ⬝ᵥ (Q (x, ξ) *ᵥ (Wave.gen (k.wave s g) x ξ *ᵥ u)))

/-- Excess of the squared form derivative over the diagonal law. -/
def excess (x ξ : X 4) (σ : ℝ) (w : k.Idx → ℝ) :=
  changeQ k s g x ξ (fieldQ k b g n) w - 2 * rate k b s g x ξ σ * q k b (g x) (n x) ξ w

variable {g n} {x ξ : X 4} {a : ℝ}

lemma fieldQ_reg (hc : Cone (g x) ξ) (hg : CAt 1 g x) (hn : CAt 1 n x) :
    CAt 1 (fieldQ k b g n) (x, ξ) :=
  ((state_form k b (p := (g x, n x, ξ)) hc).of_le (by decide)).comp (x, ξ)
    (f := fun p => (g p.1, n p.1, p.2)) ((hg.comp _ contDiffAt_fst).prodMk
      ((hn.comp _ contDiffAt_fst).prodMk contDiffAt_snd))

lemma v_scale (g : TenF) (x ξ : X 4) (ha : a ≠ 0) :
    v g x (a • ξ) = ((v g x ξ).1, a • (v g x ξ).2) := by
  unfold v
  dsimp only [Prod.smul_fst, Prod.smul_snd]
  rw [mv_smul, Pi.smul_apply, smul_eq_mul, mul_inv]
  apply Prod.ext
  · dsimp only [Prod.smul_fst]
    rw [mul_comm a⁻¹, mul_smul, inv_smul_smul₀ ha]
  · dsimp only [Prod.smul_snd]
    ein_tensor [freqDrift, mv_smul, bil] with [inv_mul_cancel₀ ha]

lemma logRate_scale (c : Cone (g x) ξ) (ha : a ≠ 0) :
    logRate g x (a • ξ) = logRate g x ξ := by
  let f ξ := Real.log (freq ξ)
  let D : X 4 ≃L[ℝ] X 4 := .smulLeft (Units.mk0 a ha)
  have e : f ∘ D =ᶠ[𝓝 ξ] fun p => Real.log |a| + f p := by
    filter_upwards [c.freq_sm.continuousAt.eventually_ne c.freq_pos.ne'] with p hp
    change Real.log (freq (a • p)) = _
    rw [freq_smul, Real.log_mul (abs_ne_zero.mpr ha) hp]
  have df := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_add, D.comp_right_fderiv] at df
  rw [logRate, v_scale _ _ _ ha]
  exact DFunLike.congr_fun df (v g x ξ).2

/-- Excess invariant under nonzero frequency rescaling. This will let
us calculate excess by first frequency-normalizing, then realizing the
normalized data on a short ray by `Leg.instantiate`. -/
lemma excess_scale (c : Cone (g x) ξ) (ha : a ≠ 0)
    (σ : ℝ) (w : k.Idx → ℝ) :
    excess k b s g n x (a • ξ) σ w = excess k b s g n x ξ σ w := by
  have e (p : X 4 × X 4) : fieldQ k b g n (p.1, a • p.2) = fieldQ k b g n p :=
    form_smul' _ _ _ _ _ ha
  have d (z : X 4 × X 4) : fderiv ℝ (fieldQ k b g n) (x, a • ξ) (z.1, a • z.2) =
      fderiv ℝ (fieldQ k b g n) (x, ξ) z :=
    fderiv_intertwines (x := (x, ξ)) (f := fieldQ k b g n)
      (Ray.dilEquiv ha) (.refl ℝ _) (.of_forall e) z
  simp only [excess, changeQ, rate, scaleRate, v_scale _ _ _ ha, logRate_scale c ha, d (v g x ξ),
    Wave.gen_smul _ _ _ ha, q_scale _ _ _ _ _ ha, e (x, ξ)]

end ChangeFreq

/-! ## Initial derivatives -/

private lemma quad_deriv {ι : Type} [Fintype ι] {t : ℝ} {T : Set ℝ}
    {Q : ℝ → Matrix ι ι ℝ} {dQ} {u : ℝ → ι → ℝ} {du}
    (hQ : HasDerivWithinAt Q dQ T t) (hu : HasDerivWithinAt u du T t)
    (hs : (Q t).transpose = Q t) :
    HasDerivWithinAt (fun t => u t ⬝ᵥ (Q t *ᵥ u t))
      (u t ⬝ᵥ (dQ *ᵥ u t) + 2 * (u t ⬝ᵥ (Q t *ᵥ du))) T t := by
  have e : du ⬝ᵥ (Q t *ᵥ u t) = u t ⬝ᵥ (Q t *ᵥ du) := by
    conv_lhs => rw [← hs]
    ein_tensor [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have v (i) := hasDerivWithinAt_pi.mp hu i
  have q (i j) := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hQ i) j
  apply (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (v i).fun_mul (HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun j _ => (q i j).fun_mul (v j)))).congr_deriv
  ein_tensor [Matrix.mulVec, dotProduct] with [e]

namespace Leg

variable (l : Leg) (n : NormsF) (σ : ℝ) (k : Shape) (b : Block)

/-- The data for inspecting initial derivatives. The nontrivial interval
is used only to identify derivatives. -/
structure Study (L : ℝ → ℝ) (t : ℝ) : Prop extends l.Ready L t where
  lt : l.s < t
  regN : CAt 1 n (l.x l.s)
  decay : Decay l.f l.g n (l.x l.s) σ

/-- Bare squared norm along gain-normalized transport. -/
abbrev B (L : ℝ → ℝ) (w : k.Idx → ℝ) (r) :=
  bare k b (l.metric r) (n (l.x r)) (l.ξ r) (l.P L k r *ᵥ w)

/-- Excess at initial point. -/
abbrev D (w : k.Idx → ℝ) := excess k b l.f l.g n (l.x l.s) (l.ξ l.s) σ w

abbrev F (r) := factor k b (l.metric r) (l.ξ r)

variable {l n σ} {L : ℝ → ℝ} {t : ℝ}

lemma Valid.d_factor (h : l.Valid t) :
    HasDerivAt (l.F k b)
      ((l.fluxRate t + 2 * power k b * logRate l.g (l.x t) (l.ξ t)) * l.F k b t) t := by
  have df := ((h.cone.freq_sm.log h.cone.freq_pos.ne').differentiableAt (by decide))
    |>.hasFDerivAt.comp_hasDerivAt t h.dξ
  have e : ∀ᶠ r in 𝓝 t, Real.exp (l.logFlux (l.point r)) = flux (l.metric r) (l.ξ r) :=
    h.eventually.mono fun _ hr => Real.exp_log hr.cone.flux_pos
  have dg := h.dlog.exp.congr_of_eventuallyEq (f₁ := fun r => flux (l.metric r) (l.ξ r))
    (e.mono fun _ hr => hr.symm)
  change HasDerivAt (fun r => Real.log (freq (l.ξ r)))
    (logRate l.g (l.x t) (l.ξ t)) t at df
  apply (dg.fun_mul (df.const_mul (2 * power k b)).exp).congr_deriv
  simp only [Function.comp_apply, e.self_of_nhds, F, factor]
  ring

namespace Study
variable (h : l.Study n σ L t)
include h

lemma uniqueDiff : UniqueDiffWithinAt ℝ (l.I t) l.s := by
  rw [I, uIcc_of_le h.lt.le]
  exact uniqueDiffOn_Icc h.lt _ (left_mem_Icc.mpr h.lt.le)

lemma initial (w : k.Idx → ℝ) :
    l.B n k b L w l.s = bare k b (l.metric l.s) (n (l.x l.s)) (l.ξ l.s) w := by
  rw [B, h.P_self, Matrix.one_mulVec]

omit h in
private lemma balance_arith (a b q s f p r d x : ℝ) (hx : 0 < x) :
    ((a+2*(b-(s-f/2)*q))*x-q*((f+2*p*r)*x))/x^2 =
      (a+2*b-2*(s+p*r+d)*q)/x + 2*d*(q/x) := by field_simp; ring

/-- Scalar rates cancel. The derivative of the block form on
physical displacement (`changeQ`) contains expected growth at
`2 * rate`; after scalar factors are stripped off, only `2 * damp` remains,
plus the excess scaled by inverse factor. -/
lemma d_bare (w) :
    HasDerivWithinAt (l.B n k b L w)
      (l.D n σ k b w / l.F k b l.s + 2 * damp k b σ * l.B n k b L w l.s)
      (l.I t) l.s := by
  have c := h.start.cone
  have dq := ((fieldQ_reg k b c (h.start.smooth.of_le (by decide)) h.regN).diff le_rfl)
    |>.hasFDerivAt.comp_hasDerivAt _ h.start.dpoint
  have a := quad_deriv dq.hasDerivWithinAt (h.d_P k w left_mem_uIcc) (transpose_form' ..)
  have f := c.factor_pos k b
  refine (a.div (h.start.d_factor k b).hasDerivWithinAt f.ne').congr_deriv ?_
  rw [h.P_self, Matrix.one_mulVec, h.initial, ← h.start.pure, pureGen,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_smul, l.gr_eq]
  exact balance_arith _ _ _ _ _ _ _ (damp k b σ) _ f

/-- Recipe to calculate excess from the bare derivative. -/
lemma balance (w) {d} (hd : HasDerivWithinAt (l.B n k b L w) d (l.I t) l.s) :
    l.D n σ k b w = l.F k b l.s * (d - 2 * damp k b σ * l.B n k b L w l.s) := by
  have e := (hd.derivWithin h.uniqueDiff).symm.trans ((h.d_bare k b w).derivWithin h.uniqueDiff)
  rw [e, add_sub_cancel_right, mul_div_cancel₀ _ (h.start.cone.factor_pos k b).ne']

/-! ### Diagonal bounds -/

/-- Criterion: when bare square is an auxiliary quadratic,
excess nonpositive by Lyapunov. -/
private lemma exact_aux (w) (j : Lyapunov.Side) (W : ℝ → X 4)
    (dr : HasDerivWithinAt W (l.speed l.s •
      j.drift l.f l.g (l.x l.s) (l.ξ l.s) (W l.s)) (l.I t) l.s)
    (e : ∀ r ∈ l.I t, l.B n k b L w r = quad (j.norm (n (l.x r))) (W r))
    (dm : damp k b σ = σ) : l.D n σ k b w ≤ 0 := by
  obtain ⟨d, hd, le⟩ := Lyapunov.instantaneous j
    ⟨h.start.cone.null, h.start.cone.time, h.start.dx.hasDerivWithinAt⟩
    (h.regN.diff le_rfl) h.decay dr
  rw [h.balance k b w (hd.congr_of_mem e left_mem_uIcc), dm, e _ left_mem_uIcc]
  exact mul_nonpos_of_nonneg_of_nonpos (h.start.cone.factor_pos k b).le (sub_nonpos.mpr le)

lemma mono_c (w) : l.D n σ .c b w ≤ 0 :=
  h.exact_aux .c b w .c _ (h.d_P .c w left_mem_uIcc)
    (fun _ hr => (h.cut hr).cone.bare_c b ..) rfl

lemma mono_x (w) : l.D n σ .x b w ≤ 0 :=
  h.exact_aux .x b w .x _ (h.d_P .x w left_mem_uIcc)
    (fun _ hr => (h.cut hr).cone.bare_x b ..) rfl

local notation "g₁" => (l.metric l.s)
local notation "ξ₁" => (l.ξ l.s)

lemma mono_top (w) : l.D n σ .red 2 w ≤ 0 := by
  refine h.exact_aux _ _ _ .c _ (h.d_P .c (cRead g₁ ξ₁ w) left_mem_uIcc) ?_ rfl
  intro r hr
  have hr := h.cut hr
  rw [B, hr.cone.bareC, hr.pureC]
  rfl

lemma mono_gauge (w) : l.D n σ .red 0 (symJ g₁ ξ₁ w) ≤ 0 := by
  refine h.exact_aux _ _ _ .x _ (h.d_P .x w left_mem_uIcc) ?_ rfl
  intro r hr
  have hr := h.cut hr
  rw [B, hr.cone.bareX, hr.pureJ, hr.cone.XJ]
  rfl

lemma tt_kernel {w} (hw : cRead g₁ ξ₁ w = 0) :
    l.D n σ .red 1 w = 0 := by
  rw [h.balance .red 1 w ((hasDerivWithinAt_const _ _ (deWitt (l.u l.s) w w)).congr_of_mem
    (fun _ hr => ((h.cut hr).cone.bareTT_kernel _ _ ((h.cut hr).kernel hw)).trans
      ((h.cut hr).conserved hw hw)) left_mem_uIcc)]
  simp [damp]

/-- TT excess insensitive to gauge, by invariance of the
gauge subspace *along* normalized transport. -/
lemma tt_shift (w v) :
    l.D n σ .red 1 (symJ g₁ ξ₁ v + w) = l.D n σ .red 1 w := by
  have e : EqOn (l.B n .red 1 L (symJ g₁ ξ₁ v + w)) (l.B n .red 1 L w) (l.I t) := by
    intro r hr
    have hr := h.cut hr
    simp only [B, Matrix.mulVec_add, hr.pureJ, hr.cone.bareTT, (Cone.TTlinear ..).map_add,
      hr.cone.TJ, zero_add]
  have d := h.d_bare .red 1 w
  rw [h.balance .red 1 _ (d.congr_of_mem (fun _ hr => e hr) left_mem_uIcc),
    e left_mem_uIcc, add_sub_cancel_right, mul_div_cancel₀ _ (h.start.cone.factor_pos _ _).ne']

end Study
end Leg

/-! ### A crude bound by compactness

In excess normalized by the total squared size, one loses only linear
in the first-derivative data. Use the balance formula, expressing
the bare derivative as a differential in state and amplitude.
-/

namespace Crude

/-- First order data for calculating the bare derivative: gradients,
auxiliary data, and damping rate. The derivative scales linearly in these. -/
abbrev Jet := Four (Ten ℝ) × Four Norms × Aux ℝ × ℝ

/-- Rate of (state, amplitude) on gain-normalized transport. -/
def speedAt (p : State) (w : Ten ℝ) (j : Jet) : State × Ten ℝ :=
  let g := p.1
  let u := invTen g
  let ξ := p.2.2
  (mv u ξ 0)⁻¹ •
    ((gDrift u j.1 ξ, ∑ i, (mv u ξ i) • j.2.1 i, freqDrift u j.1 ξ),
      eDrift g u j.1 j.2.2.1 ξ w)

variable (b : Block)

abbrev obs (x : State × Ten ℝ) := bare .red b x.1.1 x.1.2.1 x.1.2.2 x.2

/-- Excess in terms of initial jet. -/
def value (p : State) (w : Ten ℝ) (j : Jet) :=
  factor .red b p.1 p.2.2 *
    (fderiv ℝ (obs b) (p, w) (speedAt p w j) - 2*damp .red b j.2.2.2 * obs b (p, w))

private lemma e_scale (g u : Ten ℝ) (p : Four (Ten ℝ)) (a : Aux ℝ) (ξ : X 4) (w : Ten ℝ) (r : ℝ) :
    eDrift g u (r • p) (r • a) ξ w = r • eDrift g u p a ξ w := by
  have h : IsLinearMap ℝ (fun r : ℝ => eDrift g u (r • p) (r • a) ξ w) := by polylinear
  simpa using h.map_smul r 1

private lemma freq_scale (u : Ten ℝ) (p : Four (Ten ℝ)) (ξ : X 4) (r : ℝ) :
    freqDrift u (r • p) ξ = r • freqDrift u p ξ := by ein_tensor [freqDrift, bil]

lemma speed_scale (p w j) (r : ℝ) : speedAt p w (r • j) = r • speedAt p w j := by
  dsimp only [speedAt, Prod.smul_fst, Prod.smul_snd]
  rw [e_scale, freq_scale, smul_comm r]
  congr 1
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl <;>
    simp only [Prod.smul_fst, Prod.smul_snd, gDrift, Pi.smul_apply, Finset.smul_sum]
  · simp_rw [smul_comm r]
  · simp_rw [smul_comm r]

lemma value_scale (p w j) (r : ℝ) : value b p w (r • j) = r * value b p w j := by
  have d : damp .red b (r • j).2.2.2 = r * damp .red b j.2.2.2 := by
    rcases block_cases b with rfl | rfl | rfl <;> simp [damp]
  unfold value
  rw [d, speed_scale, map_smul, smul_eq_mul]
  ring

abbrev Input := (State × Ten ℝ) × Jet

lemma speed_reg {z : Input} (hp : regular z.1.1) :
    CAt ⊤ (fun z => speedAt z.1.1 z.1.2 z.2) z := by
  have u := show CAt ⊤ (fun z => invTen z.1.1.1) z from
    (state_inv hp).comp z (f := fun z => z.1.1) contDiffAt_fst.fst
  have m : CAt ⊤ (fun z => mv (invTen z.1.1.1) z.1.1.2.2) z := by polysmooth
  unfold speedAt
  dsimp only
  refine ((contDiffAt_pi.mp m 0).inv (Cone.time hp)).smul
    ((ContDiffAt.prodMk ?_ (ContDiffAt.prodMk (ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp m i).smul (contDiffAt_pi.mp contDiffAt_snd.snd.fst i)) ?_)).prodMk ?_)
  all_goals change CAt _ _ _; polysmooth

lemma value_reg {z : Input} (hp : regular z.1.1) :
    CAt ⊤ (fun z => value b z.1.1 z.1.2 z.2) z := by
  have d : CAt ⊤ (fun z => damp .red b z.2.2.2.2) z := by
    rcases block_cases b with rfl | rfl | rfl <;> simp only [damp] <;>
      first | exact contDiffAt_const | exact contDiffAt_snd.snd.snd.snd
  have h : CAt ⊤ (obs b) z.1 := state_bare .red b hp _
  exact ((state_factor .red b hp).comp z (f := fun z => z.1.1) contDiffAt_fst.fst).mul
    ((((h.fderiv_right (by simp)).comp z contDiffAt_fst).clm_apply (speed_reg hp)).sub
      ((contDiffAt_const.mul d).mul (h.comp z contDiffAt_fst)))

end Crude

namespace Leg

variable (l : Leg) (n : NormsF) (σ : ℝ)

abbrev state (r : ℝ) : State := (l.metric r, n (l.x r), l.ξ r)

abbrev jet : Crude.Jet := (l.p l.s, grad4 n (l.x l.s), l.a l.s, σ)

def size : ℝ := 1 + ‖l.p l.s‖ + ‖grad4 n (l.x l.s)‖ + ‖l.a l.s‖ + |σ|

lemma one_le : 1 ≤ l.size n σ := by
  unfold size
  rw [add_assoc, add_assoc, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

lemma norm_jet : ‖l.jet n σ‖ ≤ l.size n σ := by
  simp only [jet, size, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;>
    linarith only [norm_nonneg (l.p l.s), norm_nonneg (grad4 n (l.x l.s)), norm_nonneg (l.a l.s),
      abs_nonneg σ]

variable {l n σ} {L : ℝ → ℝ} {t : ℝ}

/-- Excess in terms of initial jet, by the balance formula. -/
lemma Study.value (h : l.Study n σ L t) (b) (w : Ten ℝ) :
    l.D n σ .red b w = Crude.value b (l.state n l.s) w (l.jet n σ) := by
  let path r := (l.state n r, l.P L .red r *ᵥ w)
  have e : path l.s = (l.state n l.s, w) := by simp [path, h.P_self]
  have dn := (h.regN.diff le_rfl).hasFDerivAt.comp_hasDerivAt _ h.start.dx
  rw [map_smul, fderiv_eq_sum] at dn
  have dp := h.d_P .red w left_mem_uIcc
  rw [h.P_self, Matrix.one_mulVec] at dp
  have dx := dn.prodMk h.start.dξ
  have ds := h.start.dg.prodMk dx
  have d : HasDerivWithinAt path
      (Crude.speedAt (l.state n l.s) w (l.jet n σ)) (l.I t) l.s :=
    ds.hasDerivWithinAt.prodMk dp
  have c : CAt ⊤ (Crude.obs b) (path l.s) := state_bare .red b (p := l.state n l.s) h.start.cone _
  have hd := (c.diff le_top).hasFDerivAt.comp_hasDerivWithinAt _ d
  rw [e] at hd
  rw [h.balance .red b w hd, h.initial]
  rfl

variable (l n σ) (k : Shape) (b : Block)

lemma D_quadratic : ∃ M : Matrix k.Idx k.Idx ℝ, ∀ w, l.D n σ k b w = w ⬝ᵥ (M *ᵥ w) := by
  let p := l.point l.s
  let Q := fieldQ k b l.g n
  refine ⟨fderiv ℝ Q p (l.vel l.s) + (2 : ℝ) • (Q p * l.gen k l.s) -
    (2 * rate k b l.f l.g p.1 p.2 σ) • Q p, fun w => ?_⟩
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  rfl

lemma D_smul (r : ℝ) (w) : l.D n σ k b (r • w) = r^2 * l.D n σ k b w := by
  obtain ⟨_, h⟩ := l.D_quadratic n σ k b
  simp only [h, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, sq, mul_assoc]

/-- Scale one input before applying the crude bound to get the refined estimate. -/
lemma D_polar (r : ℝ) (w v) :
    r * l.D n σ k b (w+v) =
      l.D n σ k b (r • w + v) + (r-r^2) * l.D n σ k b w - (1-r) * l.D n σ k b v := by
  obtain ⟨_, h⟩ := l.D_quadratic n σ k b
  simp only [h, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Crude bound on excess: relative to total action we lose an amount
linear in jet size. -/
def CrudeBound (C : ℝ) := ∀ b w,
  |l.D n σ .red b w| ≤ C * l.size n σ * total .red (l.state n l.s) w

/-- Uniform crude bound by compactness and scaling. -/
lemma crude_bound (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {l : Leg} {n σ L t}, l.Study n σ L t → l.state n l.s ∈ states A →
      l.CrudeBound n σ C := by
  obtain ⟨C, hc, hb⟩ := ratio_bound .red (A := A)
    (isCompact_closedBall (0 : Crude.Jet) 1) (fun p w j b => Crude.value b p w j)
    (fun p hp w j _ => continuousAt_pi.mpr fun b =>
      (Crude.value_reg b (z := ((p, w), j)) (states_properties hp).1).continuousAt)
  refine ⟨C, hc, fun {l n σ L t} h hp b =>
    of_unit _ (fun r w => by rw [l.D_smul, abs_mul, abs_sq]) (fun w hw => ?_)⟩
  have hs : 0 < l.size n σ := zero_lt_one.trans_le (l.one_le n σ)
  have hj : (l.size n σ)⁻¹ • l.jet n σ ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs)]
    exact (inv_mul_le_iff₀ hs).mpr (by rw [mul_one]; exact l.norm_jet n σ)
  have d := (norm_le_pi_norm _ b).trans (hb _ hp w hw _ hj)
  rw [Crude.value_scale, ← h.value, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hs)] at d
  rw [mul_comm C, mul_assoc]
  exact (inv_mul_le_iff₀ hs).mp d

variable {l n σ} {C ε : ℝ}

/-! ### Refined estimate -/

/-- Young's inequality, applied to the quadratic polynomial of excess.
If on `d` it is nonpositive, and the sum-norm on
`r • d + e` is `r^2 x + y`, the excess on `d + e` obeys the target.
-/
lemma young (hc : l.CrudeBound n σ C) (c : 1 ≤ C) (he : ε ∈ Ioc 0 1)
    (d e : Ten ℝ) (hd : l.D n σ .red b d ≤ 0)
    {x y : ℝ} (hy : 0 ≤ y)
    (ht : ∀ r : ℝ, total .red (l.state n l.s) (r • d + e) = r^2*x+y) :
    l.D n σ .red b (d+e) ≤ ε*x + 2*C^2 * (l.size n σ)^2/ε*y := by
  let B := C * l.size n σ
  let r := ε/B
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le c (l.one_le n σ)
  have hp : 0 < B := zero_lt_one.trans_le hB
  have hr : 0 < r := div_pos he.1 hp
  have hr' : r ≤ 1 := (div_le_one hp).mpr (he.2.trans hB)
  have hh (t : ℝ) : |l.D n σ .red b (t • d + e)| ≤ B * (t^2*x+y) := by
    rw [← ht]
    exact hc ..
  have herr : -(B*y) ≤ (1-r) * l.D n σ .red b e := by
    have lo := (abs_le.mp (hh 0)).1
    simp only [zero_smul, zero_add, sq, zero_mul] at lo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hr'))
    linarith only [mul_nonneg hr.le (mul_nonneg hp.le hy)]
  apply le_of_mul_le_mul_left _ hr
  rw [l.D_polar]
  have hr2 : 0 ≤ r-r^2 := by simpa [mul_sub, sq] using mul_nonneg hr.le (sub_nonneg.mpr hr')
  apply le_trans (sub_le_sub (add_le_add (abs_le.mp (hh r)).2
    (mul_nonpos_of_nonneg_of_nonpos hr2 hd)) herr)
  apply le_of_eq
  rw [mul_assoc (2 : ℝ) (C^2), ← mul_pow]
  change _ = r * (ε*x + 2*B^2/ε*y)
  dsimp only [r]
  have := he.1
  field_simp
  ring

abbrev initialQ (l : Leg) (n : NormsF) (k : Shape) (w) (b) :=
  q k b (l.metric l.s) (n (l.x l.s)) (l.ξ l.s) w

namespace Study

variable (h : l.Study n σ L t) (hc : l.CrudeBound n σ C)
  (c : 1 ≤ C) (he : ε ∈ Ioc 0 1)
include h

lemma nn (w) : 0 ≤ l.initialQ n k w b := h.start.cone.q_nn h.decay.pos ..

local notation "g₁" => (l.metric l.s)
local notation "ξ₁" => (l.ξ l.s)
local notation "Q₀" => (l.initialQ n Shape.red)

include hc c he

lemma bound_gauge (w) :
    l.D n σ .red 0 w ≤ ε * Q₀ w 0 +
      2*C^2 * (l.size n σ)^2/ε * (Q₀ w 1 + Q₀ w 2) := by
  conv_lhs =>
    rw [← blend_one g₁ ξ₁ w, blend, one_smul, add_assoc]
  exact young 0 hc c he _ _ (h.mono_gauge _) (add_nonneg (h.nn ..) (h.nn ..))
    (fun r => by
      simpa only [total, blend, one_pow, one_mul, add_assoc] using
        h.start.cone.blend_total (n _) w r 1 1)

lemma bound_tt (w) :
    l.D n σ .red 1 w ≤ ε * Q₀ w 1 + 2*C^2 * (l.size n σ)^2/ε * Q₀ w 2 := by
  conv_lhs =>
    rw [← blend_one g₁ ξ₁ w, blend, one_smul, one_smul, add_assoc, h.tt_shift]
  exact young 1 hc c he _ _ (h.tt_kernel (h.start.cone.CT w)).le (h.nn ..)
    (fun r => by
      simpa only [total, blend, one_pow, one_mul, sq, zero_smul, zero_mul, zero_add] using
        h.start.cone.blend_total (n _) w 0 r 1)

/-- Refined triangular bound on excess by blocks. -/
theorem bound (w) :
    l.D n σ k b w ≤ 2*ε * l.initialQ n k w b +
      2*C^2 * (l.size n σ)^2/ε * (∑ j, if b < j then l.initialQ n k w j else 0) := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (show ε ≤ 2*ε by linarith only [he.1]) (h.nn ..)) _)
  have nn := add_nonneg (mul_nonneg he.1.le (h.nn k b w))
    (mul_nonneg (show 0 ≤ 2*C^2 * (l.size n σ)^2/ε from div_nonneg (by positivity) he.1.le)
      (Finset.sum_nonneg (s := Finset.univ) fun j _ => ite_nonneg (p := b < j) (h.nn k j w) le_rfl))
  cases k with
  | c => exact (h.mono_c b w).trans nn
  | x => exact (h.mono_x b w).trans nn
  | red =>
    rcases block_cases b with rfl | rfl | rfl
    · simp +decide only [Fin.sum_univ_three, ↓reduceIte, zero_add]
      exact h.bound_gauge hc c he w
    · simp +decide only [Fin.sum_univ_three, ↓reduceIte, zero_add]
      exact h.bound_tt hc c he w
    · exact (h.mono_top w).trans nn

end Study
end Leg

lemma positive_normalize {g : Ten ℝ} {ξ : X 4} (h : Cone g ξ) :
    ∃ a : ℝ, a ≠ 0 ∧ ‖a • ξ‖ = 1 ∧ 0 ≤ mv (invTen g) (a • ξ) 0 := by
  have p := inv_pos.mpr (norm_pos_iff.mpr h.ne)
  rcases le_total 0 (mv (invTen g) ξ 0) with hp | hp
  · exact ⟨_, p.ne', unit_norm h.ne, by rw [mv_smul]; exact mul_nonneg p.le hp⟩
  · exact ⟨_, neg_ne_zero.mpr p.ne', by rw [neg_smul, norm_neg, unit_norm h.ne], by
      rw [mv_smul]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p.le) hp⟩

/-- Pointwise triangular inequality. -/
theorem drift' (k : Shape) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Frozen) (G : TenF) (n : NormsF) (x ξ : X 4) (σ ε : ℝ),
      Cone (G x) ξ → Decay s G n x σ → conditioning (G x) (n x) ≤ A →
      CAt 2 G x → CAt 0 s.a x → CAt 1 n x → ε ∈ Set.Ioc 0 1 → ∀ b u,
      (let R := fun j => q k j (G x) (n x) ξ u
       changeQ k s G x ξ (fieldQ k b G n) u ≤ 2 * (rate k b s G x ξ σ + ε) * R b +
         C * cost s G n x σ / ε * (∑ j, if b < j then R j else 0)) := by
  obtain ⟨C, c, hC⟩ := Leg.crude_bound A
  have cp : 0 < C := zero_lt_one.trans_le c
  refine ⟨2*C^2, by positivity, ?_⟩
  intro s G n x ξ σ ε hc hd hA hg ha hn he b w
  obtain ⟨a, hne, hunit, hpos⟩ := positive_normalize hc
  obtain ⟨l, rfl, rfl, rfl, eq, L, t, hlt, hr⟩ := Leg.instantiate hg ha (hc.scale hne) hpos
  have h : l.Study n σ L t := ⟨hr, hlt, hn, hd⟩
  rw [← eq] at hunit
  have d := h.bound k b (hC h (in_states h.start.cone hd.pos hA hunit)) c he w
  dsimp only
  rw [mul_add, add_mul, add_assoc, ← sub_le_iff_le_add']
  unfold Leg.D at d
  rw [eq, excess_scale _ _ _ hc hne] at d
  simp only [Leg.initialQ, eq, q_scale _ _ _ _ _ hne] at d
  exact d

-- Public strict interface proxy (Lyapunov imported privately).

lemma decay_strict' {s : Frozen} {g : TenF} {n : NormsF} {x : X 4}
    (h : s.Damped g n x) : Decay s g n x (-100) := decay_of_strict h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Plant
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Mechanics of extending columns

To extend the column to a fixed box, we work on the entire space and
smoothly cut each single-step displacement off to zero. These
extensions, including cutoffs, will themselves be parallel-evaluable.
This file defines precisely the column construction used for that.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Set Filter Metric NC
open scoped Topology

variable {d : ℕ}

structure Paint (d : ℕ) where
  link : PC d → ℝ
  leg : Bool → SyncBranch d → PC d → ℝ

namespace Stage
variable (P : Stage d)

/-- Spare margin in thin box. It widens a little on approaching the root,
so a small displacement in the root-unit narrow (momentum) coordinate
will fit the next margin. This set is still given in depth coordinates. -/
def thinPlus (i : ℕ) : Set (PC d) :=
  {z | ‖z.1‖ ≤ (3/2)*P.R ∧ ‖z.2‖ ≤ P.τ i * ((5+P.τ i)/4 * P.R)}

/-- Cutoff displacement in root units. -/
def linkError (W : Paint d) (b : Bool) (i : ℕ) (x : Loc d) : PC d :=
  let z := P.depth (i+1) x.2
  W.link z • (P.units i (((P.link b i).map b).f (x.1,z)) - x.2)

def legError (W : Paint d) (b : Bool) (i : ℕ) (x : Loc d) : PC d :=
  let z := P.depth i x.2
  ∑ᶠ t ∈ P.legs b, W.leg b t z •
    (P.units i (((P.leg b t i).map b).f (x.1,t.word.act z)) - x.2)

structure Painted (W : Paint d) : Prop where
  link : NCOn W.link univ ∧ tsupport W.link ⊆ interior P.strip
  leg (b) : ∀ t ∈ P.legs b, NCOn (W.leg b t) univ ∧
    tsupport (W.leg b t) ⊆ interior (P.input t)
  thin (i) : P.thin i ⊆ P.thinPlus i
  strip (i) : P.thinPlus (i+1) ⊆ P.strip
  stepLink (b i) : ∀ p ∈ P.patch, ∀ z ∈ P.thinPlus (i+1),
    let y := ((P.link b i).map b).f (p,z)
    y ∈ P.thinPlus i ∧
    P.units i y = P.units (i+1) z + P.linkError W b i (p,P.units (i+1) z)
  stepLeg (b i) : ∀ t ∈ P.legs b, ∀ p ∈ P.patch, ∀ z ∈ P.band t i,
    let y := ((P.leg b t i).map b).f (p,t.word.act z)
    z ∈ P.input t ∧ y ∈ P.thinPlus i ∧
    P.units i y = P.units i z + P.legError W b i (p,P.units i z)

structure Decays (k N : ℕ) (ε : ℝ) (e : ℕ → Loc d → PC d) : Prop where
  bound : CEst k (wide ⊤ (fun _ : ℕ => P.patch ×ˢ univ)) Prod.snd (fun _ => 1)
    (fun y => e y.1) (fun y => P.τ y.1 ^ N)
  small (i) : ∀ p ∈ P.patch, ∀ z, CBound 1 (fun z => e i (p,z)) z (ε * P.τ i ^ N)

end Stage

structure Plant.Painting (P : Plant d) (W : Paint d) : Prop where
  painted : P.Painted W
  link (b) : P.Decays 2 1 (1/100) (P.linkError W b)
  leg (b) : P.Decays 2 1 (1/100) (P.legError W b)
  zero (b x) : P.co b 0 x = x.2
  succ (b i x) : P.co b (i+1) x = P.co b i (x.1, x.2 + P.linkError W b i x)
  coLeg (b i x) : P.coLeg b i x = P.co b i (x.1, x.2 + P.legError W b i x)

/-- A stage with fixed-radius tube estimates for every oriented prefix of
a link (`Trip.Slim`). These are for the direction toward root. -/
def Stage.Sturdy {d : ℕ} (P : Stage d) : Prop :=
  ∀ b, Trip.Slim Atom.Legit (fun y => P.τ y.1) 2
    (wide ⊤ (fun _ => P.patch ×ˢ P.strip)) (fun y => P.link b y.1) b Prod.snd
    (fun y => ((P.link b y.1).map b).eval y.2)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Basic installation geometry

Conventions and elementary estimates for the columns, also useful for
working with the installation later.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Stage
open Filter Set Metric
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

variable {d : ℕ} (P : Stage d)

/-! ## Radix -/

theorem one_le_M : 1 ≤ P.M := one_le_pow₀ (by norm_num)

theorem τ_zero : P.τ 0 = 1 := by rw [τ, pow_zero, inv_one]

theorem τ_succ (i : ℕ) : P.τ (i+1) = P.τ i / P.M := by
  rw [τ, τ, pow_succ, mul_inv, div_eq_mul_inv]

theorem τ_le_one (i : ℕ) : P.τ i ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ P.one_le_M)

theorem τ_pow (i N : ℕ) : P.τ i ^ N = (P.M⁻¹ ^ N) ^ i := by
  rw [τ, ← inv_pow, pow_right_comm]

variable {N C : ℕ}

theorem Valid.two_le_M {P : Stage d} (h : P.Valid N C) : 2 ≤ P.M :=
  le_self_pow₀ (by norm_num) h.radix.ne'

theorem Valid.tendsto_tau {P : Stage d} (h : P.Valid N C) : Tendsto P.τ atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by est [h.two_le_M])).inv_tendsto_atTop

/-! ## Linear algebra of the units -/

theorem op_prod_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] E} {K : F →L[ℝ] F} {r : ℝ}
    (h : ‖L‖ ≤ r) (h' : ‖K‖ ≤ r) :
    ‖L.prodMap K‖ ≤ r := by
  have nn := (norm_nonneg _).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ nn fun x => ?_
  rw [Prod.norm_def, Prod.norm_def x]
  exact max_le
    ((L.le_of_opNorm_le h x.1).trans (mul_le_mul_of_nonneg_left (le_max_left ..) nn))
    ((K.le_of_opNorm_le h' x.2).trans (mul_le_mul_of_nonneg_left (le_max_right ..) nn))

private theorem op_smul_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (ht : 0 ≤ t) :
    ‖t • ContinuousLinearMap.id ℝ E‖ ≤ t := by
  rw [norm_smul, Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_right ht ContinuousLinearMap.norm_id_le

def unitsL (i : ℕ) : PC d →L[ℝ] PC d :=
  (P.τ i ^ 3 • ContinuousLinearMap.id ℝ _).prodMap
    ((P.τ i)⁻¹ • ContinuousLinearMap.id ℝ _)

def depthL (i : ℕ) : PC d →L[ℝ] PC d :=
  ((P.τ i ^ 3)⁻¹ • ContinuousLinearMap.id ℝ _).prodMap
    (P.τ i • ContinuousLinearMap.id ℝ _)

def linkL : PC d →L[ℝ] PC d :=
  ((P.M ^ 3)⁻¹ • ContinuousLinearMap.id ℝ _).prodMap
    (P.M • ContinuousLinearMap.id ℝ _)

/-- From unscaled-convergence coordinates (u,X) to depth coordinates (u,v). -/
def narrow (i : ℕ) : PC d →L[ℝ] PC d :=
  (ContinuousLinearMap.id ℝ _).prodMap (P.τ i • ContinuousLinearMap.id ℝ _)

/-- From depth coordinates (u,v) to (u,X). -/
def expand (i : ℕ) : PC d →L[ℝ] PC d :=
  (ContinuousLinearMap.id ℝ _).prodMap ((P.τ i)⁻¹ • ContinuousLinearMap.id ℝ _)

/-- Conjugated link model between the unscaled coordinates. -/
def squeeze : PC d →L[ℝ] PC d :=
  ((P.M ^ 3)⁻¹ • ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.id ℝ _)

theorem unitsL_coe (i) : (P.unitsL i : PC d → _) = P.units i := rfl
theorem depthL_coe (i) : (P.depthL i : PC d → _) = P.depth i := rfl
theorem linkL_coe : (P.linkL : PC d → _) = P.linkModel := rfl

theorem narrow_apply (i) (z) : P.narrow i z = (z.1, P.τ i • z.2) := rfl

theorem expand_apply (i) (z) : P.expand i z = (z.1, (P.τ i)⁻¹ • z.2) := rfl

theorem squeeze_apply (z) : P.squeeze z = ((P.M ^ 3)⁻¹ • z.1, z.2) := rfl

theorem inv_tau_ge (i) : 1 ≤ (P.τ i)⁻¹ :=
  (one_le_inv₀ (P.τ_pos i)).mpr (P.τ_le_one i)

theorem unitsL_le (i) : ‖P.unitsL i‖ ≤ (P.τ i)⁻¹ :=
  op_prod_le ((op_smul_le _ (pow_nonneg (P.τ_pos i).le _)).trans
    ((pow_le_one₀ (P.τ_pos i).le (P.τ_le_one i)).trans (P.inv_tau_ge i)))
    (op_smul_le _ (inv_nonneg.2 (P.τ_pos i).le))

theorem depthL_le (i) : ‖P.depthL i‖ ≤ (P.τ i ^ 3)⁻¹ :=
  op_prod_le (op_smul_le _ (inv_nonneg.2 (pow_nonneg (P.τ_pos i).le _)))
    ((op_smul_le _ (P.τ_pos i).le).trans ((P.τ_le_one i).trans
      (by rw [← inv_pow]; exact one_le_pow₀ (P.inv_tau_ge i))))

theorem narrow_le (i) : ‖P.narrow i‖ ≤ 1 :=
  op_prod_le ContinuousLinearMap.norm_id_le
    ((op_smul_le _ (P.τ_pos i).le).trans (P.τ_le_one i))

theorem expand_le (i) : ‖P.expand i‖ ≤ (P.τ i)⁻¹ :=
  op_prod_le (ContinuousLinearMap.norm_id_le.trans (P.inv_tau_ge i))
    (op_smul_le _ (inv_nonneg.2 (P.τ_pos i).le))

private theorem wide_squeeze_le :
    ‖(P.M ^ 3)⁻¹ • ContinuousLinearMap.id ℝ (Rn d)‖ ≤ 1 :=
  (op_smul_le _ (inv_nonneg.2 (pow_nonneg P.M_pos.le _))).trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ P.one_le_M))

theorem linkL_le : ‖P.linkL‖ ≤ P.M :=
  op_prod_le (P.wide_squeeze_le.trans P.one_le_M) (op_smul_le _ P.M_pos.le)

theorem squeeze_le : ‖P.squeeze‖ ≤ 1 :=
  op_prod_le P.wide_squeeze_le ContinuousLinearMap.norm_id_le

theorem depth_units (i : ℕ) (z : PC d) : P.depth i (P.units i z) = z :=
  Prod.ext (inv_smul_smul₀ (pow_ne_zero _ (P.τ_pos i).ne') _) (smul_inv_smul₀ (P.τ_pos i).ne' _)

theorem units_depth (i : ℕ) (z : PC d) : P.units i (P.depth i z) = z :=
  Prod.ext (smul_inv_smul₀ (pow_ne_zero _ (P.τ_pos i).ne') _) (inv_smul_smul₀ (P.τ_pos i).ne' _)

theorem narrow_expand (i : ℕ) (z : PC d) : P.narrow i (P.expand i z) = z :=
  Prod.ext rfl (smul_inv_smul₀ (P.τ_pos i).ne' _)

theorem expand_narrow (i : ℕ) (z : PC d) : P.expand i (P.narrow i z) = z :=
  Prod.ext rfl (inv_smul_smul₀ (P.τ_pos i).ne' _)

theorem units_link (i : ℕ) (z : PC d) :
    P.units i (P.linkModel z) = P.units (i+1) z := by
  simp only [units, linkModel, smul_smul, τ_succ, div_pow, inv_div]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm _ P.M]

theorem link_narrow (i : ℕ) (z : PC d) :
    P.linkModel (P.narrow (i+1) z) = P.narrow i (P.squeeze z) := by
  simp only [linkModel, narrow_apply, squeeze_apply, smul_smul,
    τ_succ, mul_div_cancel₀ _ P.M_pos.ne']

/-! ## Boxes -/

theorem strip_compact : IsCompact P.strip := by
  simp only [strip, ← mem_closedBall_zero_iff]
  exact (isCompact_closedBall ..).prod (isCompact_closedBall ..)

theorem narrow_box {z} (hz : z ∈ P.box) (i) : P.narrow i z ∈ P.thin i := by
  rw [box, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hz
  exact ⟨hz.1, by
    rw [narrow_apply, norm_smul, Real.norm_of_nonneg (P.τ_pos i).le]
    exact mul_le_mul_of_nonneg_left hz.2 (P.τ_pos i).le⟩

namespace Valid

variable {P} (h : P.Valid N C)
include h

theorem thin_plus (i) : P.thin i ⊆ P.thinPlus i := by
  rintro z ⟨a,b⟩
  have hr : 0 < P.R := h.req.pos
  exact ⟨by est [a, hr], b.trans (mul_le_mul_of_nonneg_left (by est [hr, P.τ_pos i])
    (P.τ_pos i).le)⟩

theorem thin_disk (i) : P.thinPlus i ⊆ P.disk := by
  rintro z ⟨a,b⟩
  rw [disk, mem_closedBall_zero_iff, Prod.norm_def]
  have hr : 0 < P.R := h.req.pos
  refine (max_le (a.trans ?_) (b.trans ?_)).trans h.spacing.room
  · est [hr]
  · est [hr, P.τ_pos i, P.τ_le_one i]

end Valid

/-! ## Trip structure -/

theorem col_start (b i) : (P.col b i).start b = P.seat b i := by
  cases i <;>
    simp only [col, link, Trip.start_concat, Trip.nil_start, Trip.start_oriented]

theorem col_finish (b i) : (P.col b i).finish b = P.seat b 0 := by
  induction i with
  | zero => rw [col, Trip.nil_finish]
  | succ i ih => rw [col, Trip.finish_concat, ih]

theorem reach_start (b t i) : (P.reach b t i).start b = P.work i := by
  rw [reach, Trip.start_concat, leg, Trip.start_oriented]

theorem reach_finish (b t i) : (P.reach b t i).finish b = P.seat b 0 := by
  rw [reach, Trip.finish_concat, col_finish]

theorem join_link (b i) : (P.link b i).finish b = (P.col b i).start b := by
  rw [col_start, link, Trip.finish_oriented]

theorem join_leg (b t i) : (P.leg b t i).finish b = (P.col b i).start b := by
  rw [col_start, leg, Trip.finish_oriented]

theorem col_succ (b i) :
    (P.col b (i+1)).map b = (P.col b i).map b * (P.link b i).map b :=
  Trip.map_concat (P.join_link b i)

theorem reach_map (b t i) :
    (P.reach b t i).map b = (P.col b i).map b * (P.leg b t i).map b :=
  Trip.map_concat (P.join_leg b t i)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Stage

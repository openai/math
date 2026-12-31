module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Mark
public import OAI.ArithmeticGeometry.Langlands.LAND.BeamAPI
public import OAI.Probability.Langlands.ProbabilityDefs

/-! # Pulses -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands Probability.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac
open Measurements ProbabilityTheory
open scoped NNRat

variable [LMS.RevalueAPI.{0}] [Serre.Available.{0}]
    {I J : Type} {c : Clock I} {V : UFrame J}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {K : Ribbon C} {hK : Tempered K}
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval}
    {s : Loom c.U V C e} {p : Pack s}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


omit [LMS.RevalueAPI.{0}] [Serre.Available.{0}] [TensorMeasured C] [QLinear C] in
lemma size_shelf (c : Clock I) (K : Ribbon C) (h : Tempered K) (t : ℚ≥0) (i : I) :
    len C (shelf K (c.binary t) i).obj = 1 :=
  (length_shelf c K h ..).trans (Clock.bitMass _)

variable (c K hK) in
@[instance_reducible] def bean (hK : Tempered K) (t : ℚ≥0) : Bean c.U C where
  X := ⟨(watchPlan c C).repr (observe c K hK (c.binary t)), by
    change Live c.U (fun i => len C (shelf K (c.binary t) i).obj)
    simp [size_shelf c K hK, Live.one]⟩
  size := size_shelf c K hK t

def varSq (t : ℚ≥0) (y : E) := (t : ℝ) * Real.log 2 * ‖y‖ ^ 2
def radius (t : ℚ≥0) (y : E) := Real.sqrt (varSq t y)

local notation "Ω" => bean c K hK
local notation "F" => Frame.obs c K hK
local notation "q" => Spool.q c.U C


variable (c K hK) in
structure Pulse {s : Loom c.U V C e} (p : Pack s)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x (t : ℚ≥0) (y : E) : Mark p (Ω t)
  radius_lim t y : Tendsto (fun j => dist (x t y j) 0) V.f (𝓝 (radius t y))
  horiz_lim t y z :
    Tendsto (fun j => dist (x t y j) (x t z j)) V.f (𝓝 (radius t (y - z)))
  orth_lim t t' y z :
    Tendsto (fun j => dist ((x t y).cyl _ j) ((x t' z).lcyl _ j))
      V.f (𝓝 (Real.sqrt (varSq t y + varSq t' z)))
  call_lim t y k :
    Tendsto (fun j => gap ((x t y).lcyl _ j) (shift ((x t y).cyl _ j) k))
      V.f (𝓝 (callPayoff (gaussianReal 0 (2 * varSq t y).toNNReal) k))
  join (t t' : ℚ≥0) : Switch s (Ω t * Ω t') (Ω (t+t'))
  glowing t t' :
    ∃ i : (F).Iso ((c.binary t).tensor (c.binary t')) (c.binary (t+t')),
      (q).map (join t t').f = (((F).mul _ _).trans i.toIsoA).hom
  combine t t' y :
    ∃ m, Mark.Move (join t t') m (x (t+t') ((1/2 : ℝ) • y)) ∧
      Tendsto (fun j => dist ((x t y).cyl _ j) (m j)) V.f (𝓝 (radius (t+t') y / 2)) ∧
      Tendsto (fun j => dist ((x t' y).lcyl _ j) (m j)) V.f (𝓝 (radius (t+t') y / 2))
  gate t (M : (c.binary t).Mat (c.binary t)) :
    LAND.Live M →
      ∃ g : Switch s (Ω t) (Ω t), ((q).map g.f).IsIso ∧ (q).map g.f = (F).map _ _ M ∧
        ∀ y, ∃ m, Mark.Move g (x t y) m ∧ Tendsto (fun j => dist (m j) (x t y j)) V.f (𝓝 0)

section
omit [LMS.RevalueAPI.{0}] [Serre.Available.{0}]
section
omit [NormedSpace ℝ E]

lemma varSq_nonneg (t : ℚ≥0) (y : E) : 0 ≤ varSq t y := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold varSq
  positivity

lemma varSq_add (t t' : ℚ≥0) (y : E) : varSq (t+t') y = varSq t y + varSq t' y := by
  simp [varSq, add_mul]

lemma radius_sq (t : ℚ≥0) (y : E) : radius t y ^ 2 = varSq t y :=
  Real.sq_sqrt (varSq_nonneg t y)

lemma radius_nonneg (t : ℚ≥0) (y : E) : 0 ≤ radius t y := Real.sqrt_nonneg _

@[simp] lemma radius_zero (t : ℚ≥0) : radius t (0 : E) = 0 := by simp [radius, varSq]

end

lemma varSq_smul (t : ℚ≥0) (r : ℝ) (y : E) : varSq t (r • y) = r ^ 2 * varSq t y := by
  rw [varSq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, varSq, mul_left_comm]

lemma radius_smul (t : ℚ≥0) (r : ℝ) (y : E) : radius t (r • y) = |r| * radius t y := by
  rw [radius, varSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, radius]

end

namespace Pulse

variable (P : Pulse c K hK p E) (w : Vista V e.system)

lemma exists_rep (t : ℚ≥0) (y : E) : ∃ z, (w.row _).Rep (P.x t y) z :=
  ((w.row _).rep_iff _).mpr (BT.bounded_zero.of_tendsto_dist
    ((P.radius_lim t y).congr fun _ => dist_comm ..))

def val (t : ℚ≥0) (y : E) : w.M (p.row (Ω t)) := (P.exists_rep w t y).choose

lemma rep (t : ℚ≥0) (y : E) : (w.row _).Rep (P.x t y) (P.val w t y) :=
  (P.exists_rep w t y).choose_spec

def L (t t' : ℚ≥0) (y : E) := p.cyl w (P.val w t y) (Ω t')
def R' (t t' : ℚ≥0) (y : E) := p.lcyl w (Ω t) (P.val w t' y)

lemma repL (t t' : ℚ≥0) (y : E) :
    (w.row _).Rep ((P.x t y).cyl _) (P.L w t t' y) :=
  Pack.rep_cyl (P.rep w t y) _

lemma repR (t t' : ℚ≥0) (y : E) :
    (w.row _).Rep ((P.x t' y).lcyl _) (P.R' w t t' y) :=
  Pack.rep_lcyl _ (P.rep w t' y)

lemma radius_le (t : ℚ≥0) (y : E) : dist (P.val w t y) 0 ≤ radius t y :=
  (P.rep w t y).dist_le (w.row _).rep_zero (P.radius_lim t y)

@[simp] lemma val_zero (t : ℚ≥0) : P.val w t 0 = 0 := by simpa using P.radius_le w t 0

def loss (t : ℚ≥0) (y : E) := Real.sqrt (radius t y ^ 2 - dist (P.val w t y) 0 ^ 2)

lemma join_estimate (t t' : ℚ≥0) (y : E)
    (full : dist (P.L w t t' y) (P.R' w t t' y) = radius (t+t') y) :
    dist (w.M.act (p.spin (P.join t t')) (P.L w t t' y))
      (P.val w (t+t') ((1/2 : ℝ) • y)) = radius (t+t') y / 2 ∧
    dist (w.M.act (p.spin (P.join t t')) (P.R' w t t' y))
      (P.val w (t+t') ((1/2 : ℝ) • y)) = radius (t+t') y / 2 ∧
    P.loss w t y ≤ P.loss w (t+t') ((1/2 : ℝ) • y) := by
  have hx := P.repL w t t' y
  have hy := P.repR w t t' y
  obtain ⟨m, hm, hx', hy'⟩ := P.combine t t' y
  obtain ⟨z, hz⟩ := ((w.row _).rep_iff m).mpr (hx.bounded.of_tendsto_dist hx')
  have ax := hx.dist_le hz hx'
  have ay := hy.dist_le hz hy'
  have tri := dist_triangle_right (P.L w t t' y) (P.R' w t t' y) z
  have eq := (Pack.rep_move hm hz).unique (P.rep w _ _)
  rw [← eq, w.M.dist_act, w.M.dist_act]
  have di : dist (P.L w t t' y) z = radius (t+t') y / 2 := by linarith
  refine ⟨di, by linarith, ?_⟩
  have residual := hx.residual_triangle hz (w.row _).rep_zero
    ((P.radius_lim t y).congr fun _ => (Mark.radius_cyl ..).symm) hx'
    ((P.radius_lim _ _).congr' ((Mark.radius_move hm).mono fun _ h => h.symm))
  rw [di, sub_self, Real.sqrt_zero, zero_add, L, Pack.cyl_radius] at residual
  rw [loss, loss, ← eq, ← w.M.act_zero (p.spin (P.join t t')), w.M.dist_act]
  exact residual

lemma call (t : ℚ≥0) (y : E) (k : ℝ) :
    gap (P.R' w t t y) (shift (P.L w t t y) k) =
      callPayoff (gaussianReal 0 (2 * varSq t y).toNNReal) k :=
  tendsto_nhds_unique ((P.repR w t t y).tendsto_gap
    ((w.row _).rep_shift (P.repL w t t y) k)) (P.call_lim t y k)

end Pulse
end OAI.ArithmeticGeometry.Langlands.LAND.Local

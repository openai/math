module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Train.SpeedDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleScaleBasic
public import OAI.MathematicalPhysics.NewtonianGravity.One.TrainNC
public import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
public import OAI.MathematicalPhysics.NewtonianGravity.LegDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.BasisLeg
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Speed, units and angular momentum

Paper I §J. Algebra and regularity (NC) of the straight formulas.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Train

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

variable {ι κ : Type} {d : ℕ}

lemma norm_ray (i : Option κ) (s : Side) {v : V d} (hv : v ≠ 0) :
    ‖ray i (s.time 1) v‖ = 1 := by
  rw [ray, norm_smul, norm_unitDir hv, mul_one, Real.norm_eq_abs, abs_mul, abs_sign]
  cases s <;> simp [Side.time]

section

variable [Fintype κ] (T : Train ι κ) {m : Mass ι}

/-! ### Domains -/

lemma units_mass (m : Mass ι) (i) (y : Y κ d) (e) :
    (T.units m i y e).mass = Y.joined (T.sep m) i i := rfl

lemma bind_eq (hm : m.Pos) (i) (y : Y κ d) (e) (v) :
    T.bind m i y e v = Y.kinetic (Y.joined (T.sep m) i) y +
      Y.red (T.sep m) i * ‖v‖ ^ 2 / 2 - e := by
  rw [bind, Y.kinetic_split (T.sep_pos hm)]

variable {i : Option κ} {y : Y κ d} {e : ℝ}

section
variable (hm : m.Pos) (he : e < Y.kinetic (Y.joined (T.sep m) i) y)
include hm he

lemma units_pos : (T.units m i y e).Pos := by
  have h := Y.joined_pos (T.sep_pos hm) i i
  refine ⟨h, Real.sqrt_pos_of_pos ?_⟩
  est [he, h]

lemma units_energy :
    (T.units m i y e).energy = 2 * (Y.kinetic (Y.joined (T.sep m) i) y - e) := by
  have h := Y.joined_pos (T.sep_pos hm) i i
  simp only [Triple.Scale.energy, Triple.Scale.mass, Triple.Scale.speed, units]
  est [he, h]

lemma speedCoeff_pos : 0 < T.speedCoeff m i y e :=
  div_pos (Real.sqrt_pos_of_pos (Y.red_pos (T.sep_pos hm) i)) (T.units_pos hm he).vel

lemma speed_pos {v : V d} (hv : v ≠ 0) : 0 < T.speed m i y e v :=
  mul_pos (T.speedCoeff_pos hm he) (norm_pos_iff.mpr hv)

lemma bind_pos (v) : 0 < T.bind m i y e v := by
  rw [T.bind_eq hm]
  est [he, Y.red_pos (T.sep_pos hm) i]

lemma circ_pos (v) : 0 < T.circ m i y e v := by
  rw [circ, Kepler.action]
  est [T.k_pos hm, T.bind_pos hm he v]

end

/-! ### Scaling -/

variable (m i y e)

lemma units_of_kinetic {y' : Y κ d}
    (h : Y.kinetic (Y.joined (T.sep m) i) y = Y.kinetic (Y.joined (T.sep m) i) y') :
    T.units m i y e = T.units m i y' e := by simp only [units, h]

lemma units_scale {b : ℝ} (hb : 0 < b) (a : ℝ) :
    T.units m i (Y.scale a b y) (b ^ 2 * e) =
      ((T.units m i y e).mass, b * (T.units m i y e).speed) := by
  refine Prod.ext rfl ?_
  simp only [units, Triple.Scale.speed, Y.kinetic_scale]
  rw [← mul_sub, mul_left_comm 2 (b ^ 2), mul_div_assoc,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]

lemma action_rescale (k e : ℝ) {b : ℝ} (hb : 0 < b) :
    Kepler.action k (b ^ 2 * e) = b⁻¹ * Kepler.action k e := by
  unfold Kepler.action
  rw [mul_left_comm (-2) (b ^ 2), Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le,
    div_mul_eq_div_mul_one_div, div_eq_mul_inv k b, mul_comm k, mul_assoc, ← mul_div_assoc,
    mul_one]

end

section

variable [Fintype κ] (T : Train ι κ) {m : Mass ι} (hm : m.Pos)
include hm

lemma bind_scale (i) (a b) (y : Y κ d) (e) (v) :
    T.bind m i (Y.scale a b y) (b ^ 2 * e) (b • v) = b ^ 2 * T.bind m i y e v := by
  unfold bind
  rw [mul_sub, ← Y.kinetic_scale _ a, Y.scale_split (T.sep_pos hm), smul_zero]

lemma circ_scale (i) (a) {b} (hb : 0 < b) (y : Y κ d) (e) (v) :
    T.circ m i (Y.scale a b y) (b ^ 2 * e) (b • v) = b⁻¹ * T.circ m i y e v := by
  rw [circ, T.bind_scale hm, ← mul_neg, action_rescale _ _ hb, circ]

end

section

variable {p : ℕ} (T : Train ι (Fin p)) (l : Leg p) {m : Mass ι} {g : Gain} {t : ℝ}

lemma circ_transfer (hm : m.Pos) (ht : 0 < t) (y : Y (Fin p) d) (e) :
    T.circ m l.dst (l.transfer (T.sep m) t y) e (l.endV t y) =
    T.circ m l.src y e (l.splitV (T.sep m) t y) := by
  unfold circ bind
  rw [← l.arrive_eq_split (T.sep_pos hm) ht, Leg.kinetic_arrive]
  rfl

lemma circ_step (hm : m.Pos) (hg : g.Pos) (ht : 0 < t) (y : Y (Fin p) d) :
    T.circ m l.dst (l.step (T.sep m) g t y) 0 (g.2⁻¹ • l.endV t y) =
    g.2 * T.circ m l.src y 0 (l.splitV (T.sep m) t y) := by
  have h := T.circ_scale hm l.dst g.1⁻¹ (inv_pos.mpr hg.2)
    (l.transfer (T.sep m) t y) 0 (l.endV t y)
  rw [mul_zero, inv_inv, T.circ_transfer l hm ht] at h
  exact h

end

/-! ### Regularity -/

open NC
set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

@[nc] lemma ncAt_ray (i : Option κ) {sgn : E → ℝ} {v : E → V d}
    (hs : NCAt sgn x) (hv : NCAt v x) (hne : v x ≠ 0) :
    NCAt (fun z => ray i (sgn z) (v z)) x := by
  unfold ray unitDir
  nc [norm_ne_zero_iff.mpr hne, ncConst_sign i]

-- Composition rules for `Triple.Scale` used in these coordinate changes.
section

variable {U : E → Triple.Scale}

@[nc] lemma ncAt_vel (h : NCAt U x) (hp : (U x).Pos) :
    NCAt (fun z => (U z).vel) x :=
  (Triple.Scale.ncAt_vel hp).comp h

@[nc] lemma ncAt_action (h : NCAt U x) (hp : (U x).Pos) :
    NCAt (fun z => (U z).action) x :=
  (Triple.Scale.ncAt_action hp).comp h

end

section

variable [Fintype ι] [Fintype κ] (T : Train ι κ)
  {m : E → Mass ι} {y : E → Y κ d} {e : E → ℝ}
  (hm : NCAt m x) (hy : NCAt y x) (he : NCAt e x) (hp : (m x).Pos)

include hm hy he hp

@[nc] lemma ncAt_bind (i : Option κ) {v : E → V d} (hv : NCAt v x) :
    NCAt (fun z => T.bind (m z) i (y z) (e z) (v z)) x := by
  unfold bind
  nc [T.sep_pos hp]

variable {i : Option κ} (hb : e x < Y.kinetic (Y.joined (T.sep (m x)) i) (y x))
include hb

@[nc] lemma ncAt_circ {v : E → V d} (hv : NCAt v x) :
    NCAt (fun z => T.circ (m z) i (y z) (e z) (v z)) x := by
  unfold circ Kepler.action
  nc <;> est [T.bind_pos hp hb (v x)]

@[nc] lemma ncAt_units :
    NCAt (fun z => T.units (m z) i (y z) (e z)) x := by
  have hj := Y.joined_pos (T.sep_pos hp) i
  unfold units
  nc [(hj i).ne']
  est [hj i, hb]

@[nc] lemma ncAt_speedCoeff :
    NCAt (fun z => T.speedCoeff (m z) i (y z) (e z)) x := by
  unfold speedCoeff
  have h := T.units_pos hp hb
  nc [T.sep_pos hp, (Y.red_pos (T.sep_pos hp) i).ne', h.vel.ne']

@[nc] lemma ncAt_speed {v : E → V d} (hv : NCAt v x) (hne : v x ≠ 0) :
    NCAt (fun z => T.speed (m z) i (y z) (e z) (v z)) x := by
  unfold speed
  nc

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Train

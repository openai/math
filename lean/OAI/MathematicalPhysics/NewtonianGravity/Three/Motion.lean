module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Point
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lift
import OAI.MathematicalPhysics.NewtonianGravity.Three.Fields

/-! # Physical bottom tick: lift and motion in normalized coordinates -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Two Final

variable {D : Dim}

/-- Enlargement of isolated inputs with exterior data at a given scale. -/
def args (b : NBScale D) (x : D.NPhase) : D.Args :=
  (b.inputs x.1, b.base x.1, x.2)

/-- Augment the full lift with the unchanged inputs. -/
def push (i : D.Idx) (m : Arr D.d) (g : Prim D.d) (a : D.Args) : D.Args :=
  (a.1, fullLift i m g a)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF

/-!
## Yaw and propagation in normalized coordinates

Wrapper for clock and yaw (`Dim.Inputs.advance`) through the packing
map of §CF.1. All clocks are in triple units; this file includes
the factors of λ in the propagation velocity. On a valid curve, the
updated point decodes exactly to ordinary advancement, keeps the
parameters (energy in particular), and has a simple velocity formula.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale
open scoped OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

variable {D : Dim}

/-- Advance with clock T, yaw Y, in normalized coordinates. -/
def advance (s : NBScale D) (p : D.NB) (T Y : ℝ) : D.NB :=
  s.pack (s.par p) ((s.inputs p).advance s.idx (s.base p) T Y)

/-- Validity conditions collected for advancement. -/
structure AdvanceOK (s : NBScale D) (p : D.NB) (T : ℝ) : Prop where
  pos : s.Pos
  good : s.Good p
  valid : (s.inputs p).AdvanceOK s.idx (s.base p) T

theorem lam_advance (s : NBScale D) (p : D.NB) (T Y : ℝ) :
    s.lam (s.advance p T Y) = s.lam p := rfl

variable {s : NBScale D} {p : D.NB} {T : ℝ}

theorem Good.alpha_raw (g : s.Good p) :
    (s.inputs p).α s.idx (s.base p) = s.raw p.alpha :=
  congrArg Prod.fst g.cf_inputs

theorem Good.advance_zero (g : s.Good p) (hp : s.Pos) : s.advance p 0 0 = p := by
  rw [advance, Dim.Inputs.advance_zero]
  exact g.pack_base hp

namespace AdvanceOK

variable (h : s.AdvanceOK p T) (Y : ℝ)
include h

theorem good_advance : s.Good (s.advance p T Y) :=
  h.pos.good_pack (h.valid.good_advance Y)

theorem par_advance : s.par (s.advance p T Y) = s.par p :=
  h.pos.par_pack (h.valid.good_advance Y)

theorem inputs_advance : s.inputs (s.advance p T Y) = s.inputs p :=
  congrArg s.phys (h.par_advance Y)

theorem base_advance : s.base (s.advance p T Y) =
    (s.inputs p).advance s.idx (s.base p) T Y :=
  h.pos.base_pack (h.valid.good_advance Y)

theorem alpha_advance : (s.advance p T Y).alpha = p.alpha := by
  change s.offset ((s.inputs p).α s.idx ((s.inputs p).advance s.idx (s.base p) T Y)) = _
  rw [h.valid.α_advance, h.good.alpha_raw, h.pos.offset_raw]

end AdvanceOK

/-! ## Velocity identification -/

private theorem vec_decompose (θ : D.Inputs) (i : D.Idx) (b : D.Base) (T Y : ℝ) :
    θ.advanceVec i b T Y =
      Y • ((0, (2 : ℝ)⁻¹ • Spinor.halfTurnGen b.2) : D.Base) +
      (θ.lam * T * θ.time i b.1) • ((θ.exterior i).vec b.1, 0) := by
  rw [Dim.Inputs.advanceVec, Prod.smul_mk_zero, Prod.smul_mk Y, smul_zero, smul_smul,
    div_eq_mul_inv, mul_right_comm θ.lam T]
  exact Prod.ext (zero_add _).symm (add_zero _).symm

private theorem pack_velocity (g : s.Good p) (hp : s.Pos) (T Y : ℝ) :
    fderiv ℝ (s.pack (s.par p)) (s.base p)
      ((s.inputs p).advanceVec s.idx (s.base p) T Y) =
      Y • p.yawField + (s.lam p * T) • s.propField p := by
  have ht : (s.inputs p).time s.idx (s.base p).1 = s.time p := by
    rw [Dim.Inputs.time, g.c_inputs]
    rfl
  rw [vec_decompose, map_add, map_smul, ← g.pack_yawField hp, ht, map_smul,
    propField, smul_smul]
  rfl

theorem AdvanceOK.hasDerivAt {t : ℝ} {T Y : ℝ → ℝ} {T' Y' : ℝ}
    (h : s.AdvanceOK p (T t)) (hT : HasDerivAt T T' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun x => s.advance p (T x) (Y x))
      (Y' • (s.advance p (T t) (Y t)).yawField +
        (s.lam p * T') • s.propField (s.advance p (T t) (Y t))) t := by
  have e := pack_velocity (h.good_advance (Y t)) h.pos T' Y'
  rw [h.par_advance, h.base_advance, h.inputs_advance, lam_advance] at e
  rw [← e]
  have hc := h.valid.hasDerivAt hT hY
  have hg : (s.phys (s.par p)).Good s.idx _ := h.valid.good_advance (Y t)
  exact (analytic_pack hg).differentiableAt.hasFDerivAt.comp_hasDerivAt t hc

end OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale

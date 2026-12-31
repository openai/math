module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Estimate synthesis: power bounds and dominance

Usage: `est`, e.g. to synthesize the exponent of a `K.Bd` goal.
The rules do not do semantic reasoning, e.g.
will not use `K.Mag` hypotheses, cancel products, or use `Bd` to infer `Dom`.
For that, see the dedicated dominance tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est

set_option autoImplicit false
public section

attribute [estimate x -b] Scale.Bd Scale.Lo
attribute [estimate x -y] Gauge.Dom
attribute [est_weaken] Scale.Bd.mono Scale.Lo.mono Gauge.Dom.trans

attribute [est]
  Scale.Bd.add_max Scale.Bd.sub_max Scale.Bd.mul Scale.Bd.smul
  Scale.Bd.neg Scale.Bd.norm Scale.Bd.pow Scale.Bd.sum Scale.Bd.div Scale.Lo.inv
  Scale.Lo.neg Scale.Lo.norm Scale.Lo.mul Scale.Bd.inv Scale.Lo.pow
attribute [est low] Scale.const_bd

attribute [est]
  Gauge.Dom.add_max Gauge.Dom.sub_max Gauge.Dom.mul Gauge.Dom.smul
  Gauge.Dom.neg Gauge.Dom.norm Gauge.Dom.abs_left Gauge.Dom.pow Gauge.Dom.sum
attribute [est low] Gauge.Dom.const
attribute [est 2] Gauge.Dom.refl
attribute [est 1] Gauge.Dom.self_norm

variable {K : Scale} {G : Gauge} {a b : ℝ}

@[est] theorem bd_K : K.Bd 1 K.val := K.val_mag.bd
@[est] theorem lo_K : K.Lo 1 K.val := K.val_mag.lo

@[est] theorem bd_pow_K : K.Bd a (K.val ^ a) := (K.pow_mag a).bd
@[est] theorem lo_pow_K : K.Lo a (K.val ^ a) := (K.pow_mag a).lo

@[est low] theorem lo_const {E : Type*} [NormedAddCommGroup E] (x : E) (hx : x ≠ 0) :
    K.Lo 0 x := (K.const_mag hx).lo

@[est] theorem bd_abs {x : ℋ ℝ} (h : K.Bd a x) : K.Bd a |x| := h.norm
@[est] theorem lo_abs {x : ℋ ℝ} (h : K.Lo a x) : K.Lo a |x| := h.norm

@[est] theorem lo_div {E : ℋ (Type*)} [∀ [Cur], NormedDivisionRing E]
    {x y : ℋ E} (hx : K.Lo a x) (hy : K.Bd b y) (hn : Ev (y ≠ 0)) :
    K.Lo (a - b) (x / y) := by
  rw [sub_eq_add_neg]
  exact (hx.mul (hy.inv hn)).congr (Ev.all (div_eq_mul_inv ..).symm)

@[est] theorem dom_zero {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] :
    G.Dom (0 : ℋ E) 0 := .zero

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est

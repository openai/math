module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Act
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid

/-!
# Digits and installation in a portable system

Consequences of `Portable.Correct` rendering the digit model
and the physical installation in state and register terms
(H1.4, H1.5).

Grouping at the prime. `sector = v` selects coefficient
embedding via `Meters.branchEmb`. See `SectorAPI`
(`prob_sector`, `isLocallyConstant_sector`, `p_sector`, etc.).
Thus over regular bases and with the sector results,
every evaluation has a sector on every field, and
each sector is read on a clopen piece of its prescribed weight.

`here` = actual point in integrated geometry at the prime; thus also
a description (after evaluating) on any clopen piece.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
open EN Arith Meters ProbabilityTheory Digit
open scoped NNReal

variable {B : Base} [HaveSun] [Full B.R] {T : PlaceTower}
    (P : Portable B T) (w : PosReal)

/-- Digit family, as integrated states at the prime. -/
def model (p) := Physical.model (P.act w p)
def modelAt {p} (ω : (B.prime p).Eval) := Physical.model (P.atEval w ω)

/-- Installed flag in the generic cone of the register. -/
def installation (r : Reading) : B.R.generic (P.row w r.lab) := (P.run w).shot r

/-- State of the installed flag, at the prime, for duration h. -/
def here (p) (r : Reading) (t : ℝ≥0) : State (P.states w p).loc r.lab :=
  (P.act w p).shot r t
def hereAt {p} (ω : (B.prime p).Eval) (r : Reading) (t : ℝ≥0) :
    State ((P.states w p).fiber ω) r.lab :=
  (P.states w p).eval ω (P.here w p r t)


/-- H1.4 model. Supplemental consequences. -/
structure Digits (p : Nat.Primes) : Prop where
  model : (P.model w p).Valid w
  modelAt (ω : (B.prime p).Eval) : (P.modelAt w ω).Valid w
  regular (D U) : (P.states w p).reg ((P.model w p).read D U)
  eval (D U) (ω : (B.prime p).Eval) :
    (P.states w p).eval ω ((P.model w p).read D U) = (P.modelAt w ω).read D U

/-- H1.5 installation.

Here the catalyst is phrased by the distance identity
`IsReading`, equivalent to the given heat ray
(and specifying it with its length). For its heating
and uniqueness consequences see `Meters.PhysicalModel.ActiveHeat`.
Also `Reading.exists_match`, existence of testing data.
-/
structure Installed [EvalRank] (r : Reading) : Prop where
  law : displacement 0 (P.installation w r) =
    gaussianReal 0 (w * r.width).toNNReal
  /-- Budget for every choice. See also `Reading.budget_disk` and `Meters.Narrow`. -/
  cost (b) : (∃ c ∈ r.budget, c ≤ b) →
    B.R.rowCost (P.installation w r) ≤ (w * b : ℝ)
  coarse (d) : r.Moment d →
    B.R.rowCost (P.installation w r) ≤ (w * (r.nu * favg d + 100 / r.a) : ℝ)
  regular (p t) : (P.states w p).reg (P.here w p r t)
  length (p t) : lon (P.here w p r t) = w * (t * r.width)
  evalLength (p) (ω : (B.prime p).Eval) (t) : lon (P.hereAt w ω r t) = w * (t * r.width)
  specializes (p) (t : ℝ≥0) :
    (B.prime p).canSun (dilate t (P.installation w r)) =
      (P.states w p).rep (P.here w p r t)
  evalSpecializes (p) (ω : (B.prime p).Eval) (t : ℝ≥0) :
    ω.canSun (dilate t (P.installation w r)) =
      (P.states w p).image ω (P.hereAt w ω r t)
  catalyst (p) (ω : (B.prime p).Eval) (t : ℝ≥0)
      {n} (s : r.F ≤ T.K n) (v : AbovePrime (T.K n) p) :
    0 < t → B.sector p ω (T.K n) = v.1 →
    (P.modelAt w ω).IsReading r (branchEmb T s v) t (P.hereAt w ω r t)

namespace Correct
variable {P} (h : P.Correct) (w : PosReal) [EvalRank]
include h

theorem digits [Digit.API] (p : Nat.Primes) : P.Digits w p where
  model := Physical.valid (h.act_good ..) w.prop (h.loc_rate w p)
  modelAt ω := Physical.valid (h.atEval_good ..) w.prop (h.fiber_rate w ω)
  regular D U := h.reg_sample w p ⟨D,U⟩
  eval _ _ _ := rfl

omit [EvalRank] in
theorem cost (r : Reading) (b : ℝ) (hb : ∃ c ∈ r.budget, c ≤ b) :
    B.R.rowCost (P.installation w r) ≤ (w * b : ℝ) := by
  obtain ⟨c,hc,cb⟩ := hb
  exact ((h.fired w).height r c hc).trans
    (EReal.coe_le_coe (mul_le_mul_of_nonneg_left cb w.prop.le))

theorem installed [Meters.Narrow] (r : Reading) : P.Installed w r where
  law := by
    unfold installation
    rw [(h.fired w).shotGaussian, h.shot_sq w r]
    rfl
  cost := h.cost w r
  coarse d hd := h.cost w r _ (Meters.Narrow.coarse r d hd)
  regular p t := h.reg_shot w p r t
  length p t := ((h.act_good w p).shot r t).2.1
  evalLength _ ω t := ((h.atEval_good w ω).shot r t).2.1
  specializes p t := (h.rep_shot w p r t).symm
  evalSpecializes _ ω t := h.specialize_shot w ω r t
  catalyst _ ω _ _ s v ht hv :=
    Physical.isReading r ht s v (h.atEval_goodAt w ω hv) (h.fiber_rate w ω)

end Correct
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable

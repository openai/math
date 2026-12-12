module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitBoundary
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Turn
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Monodromy around a collision

Uses/adapts Metric.Turn (NearbyMark shift proofs incl parts of code
here; also credit chain there, Puiseux.Skies).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
open scoped unitInterval

variable {b : NearbyMark B}

namespace SlitMarking
variable (a : SlitMarking D b)
variable {x y : (LimitFiber D).Mark} {τ : ℂ}

variable {n : Type} [DecidableEq n] [Fintype n] (V : ArithmeticSystem 2 G.U n)

def lap : GL n ℚ := V.shift _ _ (a.rotate (hot D b (LimitFiber D).zero))

lemma turn_shift (h : InLogDomain D b x τ) : V.shift _ _ (a.rotate h) = a.lap V := by
  let f : C(canopy D b,G.U.Mark) := ⟨_,a.cont.domRestrict⟩
  let g : C(canopy D b,G.U.Mark) := ⟨_, a.cont.comp_continuous
    (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.add continuous_const))
    (fun p => InLogDomain.rotate p.prop)⟩
  exact V.shift_eq f g (fun p => a.rotate p.prop)
    ⟨(x,τ),h⟩ ⟨(_, _),hot D b _⟩

private lemma shift_congr {H : Hall} (W : ArithmeticSystem 2 H n)
    {s s' t t' : H.Mark} (e : s = s') (d : t = t') (u v) :
    W.shift s t u = W.shift s' t' v := by subst s' t'; rfl

private lemma shift_same {H : Hall} (W : ArithmeticSystem 2 H n) {s t : H.Mark}
    (e : s = t) (u) : W.shift s t u = 1 := by subst t; exact W.shift_rfl _

lemma lap_top (V : ArithmeticSystem 2 G.H n) :
    a.lap (V.pull (pilot G).lift) = 1 :=
  shift_same V (a.flow_rotate (hot D b (LimitFiber D).zero)) _

lemma lap_bottom (W : ArithmeticSystem 2 B.U n) :
    a.lap (W.pull (pilot G).openBase) = turn b W := by
  have h := hot D b (LimitFiber D).zero
  have e := b.turn_shift W 1 _ _ h.radius
  rw [zpow_one] at e
  refine Eq.trans ?_ e
  rw [lap,W.pull_shift]
  exact shift_congr W (a.base h) ((a.base h.rotate).trans
    (by rw [brow,Int.cast_one])) _ _

variable [Tangent.Current]

lemma equal_shift (e : (LimitFiber D).loc x = (LimitFiber D).loc y) (h : InLogDomain D b x τ) :
    V.shift _ _ (a.same e h) = (a.funnel.pull V).shift x y e := by
  let S := {τ | InLogDomain D b x τ}
  have : PathConnectedSpace S := (draft D b).connected x
  let f : C(S,G.U.Mark) := ⟨_,a.cont.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun z => show InLogDomain D b x z.val from z.prop)⟩
  let g : C(S,G.U.Mark) := ⟨_,a.cont.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun z => InLogDomain.like z.prop e)⟩
  refine (V.shift_eq f g (fun z => a.same e z.prop) ⟨_,h⟩ ⟨_,hot D b x⟩).trans ?_
  rw [Tangent.PathPullback.pull_shift]
  refine shift_congr V rfl ?_ _ _
  exact congrArg (a.seat y) (high_eq b e)

lemma lap_commutes (e : (LimitFiber D).loc x = (LimitFiber D).loc y) :
    Commute ((a.funnel.pull V).shift x y e) (a.lap V) := by
  have h := hot D b x
  have h1 := V.shift_trans _ _ _ (a.rotate h) (a.same e h.rotate)
  have h2 := V.shift_trans _ _ _ (a.same e h) (a.rotate (h.like e))
  have eq := h1.symm.trans h2
  rwa [a.turn_shift V h,a.turn_shift V (h.like e),
    a.equal_shift V e h.rotate,a.equal_shift V e h] at eq

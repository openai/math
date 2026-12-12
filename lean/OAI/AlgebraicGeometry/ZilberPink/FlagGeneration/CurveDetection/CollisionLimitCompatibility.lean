module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitBoundary
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MarkingPaths

/-!
# Transport compatibility
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Tangent

private lemma loc_up [Current] {R W : Type} [CommRing R] [CommRing W]
    (E : Edge R W) {x y u v a b} (h : E.Runs a x u) (k : E.Runs b y v)
    {x' y' u' v' : E.A →+* ℂ}
    (ix : x.comp E.base = x') (iy : y.comp E.base = y')
    (iu : u.comp E.loc = u') (iv : v.comp E.loc = v')
    (p : Path x' u') (q : Path y' v')
    (ep : ∀ i, p i = a.point i) (eq : ∀ i, q i = b.point i)
    (r : Route x y) :
    send E.loc iu iv (E.up h k r) =
      (sail p).symm.trans ((send E.base ix iy r).trans (sail q)) := by
  subst x' y' u' v'
  rw [show p = h.path from Path.ext (funext ep), show q = k.path from Path.ext (funext eq)]
  exact E.loc_up ..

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

private def hop (h : InLogDomain D b x τ) :
    Route (G.H.eval (a.face.lift x)) (G.H.eval (a.flow x τ)) :=
  sail (((a.through h).map G.H.loc.continuous).map (forget G.H).continuous)

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma tr_hop (V : ArithmeticSystem 2 G.H n) (h : InLogDomain D b x τ) :
    V.tr _ _ (a.hop h) = 1 := by
  refine (congrArg (V.tr _ _) (sail_forget G.H ((a.through h).map G.H.loc.continuous))).trans ?_
  exact V.tr_sail _ _ (.mk (a.through h))

variable [Current] {τ' : ℂ}

private lemma via_hop (h : InLogDomain D b x τ) (k : InLogDomain D b y τ') (r) :
    (pilot G).lift.sendLift _ _ (a.coast.edge.up (a.runs h) (a.runs k) r) =
      (a.hop h).symm.trans ((a.face.sendLift _ _ r).trans (a.hop k)) :=
  loc_up _ (a.runs h) (a.runs k)
    (a.face.eval_lift x).symm (a.face.eval_lift y).symm
    ((pilot G).lift.eval_lift _).symm ((pilot G).lift.eval_lift _).symm
    _ _ (a.map_through h) (a.map_through k) r

lemma through_tr (V : ArithmeticSystem 2 G.H n)
    (h : InLogDomain D b x τ) (k : InLogDomain D b y τ') (r) :
    (V.pull (pilot G).lift).tr _ _ (a.coast.edge.up (a.runs h) (a.runs k) r) =
      (V.pull a.face).tr x y r := by
  erw [V.pull_tr,a.via_hop,V.tr_trans _ (a.face.lift x),V.tr_symm,
    V.tr_trans _ (a.face.lift y),a.tr_hop V h,a.tr_hop V k,inv_one,one_mul,mul_one]
  rfl

open NearbyMark

private lemma fare_bird (W : ArithmeticSystem 2 B.U n)
    {x y : B.D.Mark} (h : ‖Puiseux.q τ‖ ≤ 2*b.rad x) (k : ‖Puiseux.q τ'‖ ≤ 2*b.rad y) (r) :
    fare W (b.bird _ _ h) (b.bird _ _ k) r = (b.funnel.pull W).tr x y r := by
  let p := b.bird _ _ h
  let q := b.bird _ _ k
  have t := fare_trans W (b.nest x) p q (.refl _) r
  change _ = _ * fly W (b.nest x) (b.bird _ _ h) at t
  rw [Site.FPath.refl_trans, b.fly_bird, mul_one] at t
  change fare W p q _ = _
  rw [← t, fare_split W _ (b.nest y) q]
  unfold q
  rw [b.fly_bird,one_mul]
  rfl

omit [Current] in
private lemma tr_pull_to {T H : Hall} (V : ArithmeticSystem 2 H n) (f : Pass T H)
    {x y : T.Mark} {x' y' : H.Mark} (ex : f.lift x = x') (ey : f.lift y = y') (r) :
    (V.pull f).tr x y r =
      V.tr x' y' (send f.ψ
        (show (T.eval x).comp f.ψ = H.eval x' from ex ▸ (f.eval_lift x).symm)
        (show (T.eval y).comp f.ψ = H.eval y' from ey ▸ (f.eval_lift y).symm) r) := by
  subst x' y'; rfl

lemma via_base (W : ArithmeticSystem 2 B.U n)
    (h : InLogDomain D b x τ) (k : InLogDomain D b y τ') (r) :
    (W.pull (pilot G).openBase).tr _ _ (a.coast.edge.up (a.runs h) (a.runs k) r) =
      ((b.funnel.pull W).pull (proj D)).tr x y r := by
  refine (tr_pull_to W _ (a.base h) (a.base k) _).trans
    (Eq.trans ?_ (fare_bird W h.radius k.radius ((proj D).sendLift x y r)))
  refine congrArg (W.tr _ _) ?_
  exact a.square.send_up (a.runs h) (a.runs k) (b.runs _ _ h.radius) (b.runs _ _ k.radius)
    ((proj D).eval_lift x).symm ((proj D).eval_lift y).symm _ _
    (a.sends h) (a.sends k) r

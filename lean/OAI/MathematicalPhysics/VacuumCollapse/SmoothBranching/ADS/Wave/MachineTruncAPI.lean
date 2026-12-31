module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIFieldDefs

/-!
# Truncation of station interactions

Interface for separation estimates in the reflecting proof (ADS, station mechanics).
We compare the actual station-gradient operator to its models, and establish
properties of the models.

* With `Gtr true`: small error at the scale needed e.g. for stress.
* With `Gtr false`: coarser error.
* With `Gopt`: much smaller error if the cell is particularly narrow.

Integer labels, many sites, K-valued estimates. We also need occupancy
continuation to satellite-divided variables. For comparison we impose
the `Cabin` size bounds.

Relation to ADS:
* See the first-moment truncation lemma, and also the calculation
  at primary resolution (synthesis of the angular field, command variation).
  In `Gopt` the zeroth-order partner terms with their distant averages
  still intact are precisely optical fields. In `Gtr` they too have
  been expanded.
* We retain versions of the through-first-order errors with
  fractional losses in the exponents; enough that at ordinary
  scales we still gain by a substantial power after dividing by
  the cell scale (and at primary resolution when using `Gopt`).
* We expose the formulas at the level of gradients. Rigid tests
  use these along with Ward identities; for differentiated estimates
  one also has the arc calculus (e.g. price inheritance for coefficients)
  applied to whole expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## Setting -/

namespace Boat

/-- Suitable for model evaluation at occupation `lam`, either as at
an ordinary input or on a divided input. -/
def Truncated (v : Boat) (lam : Dose) : Prop :=
  v.Cabin ∧ ∃ plate ext p,
    (v.Port plate ext p ∧ lam = 1) ∨
    (v.Deck plate ext p ∧ lam ∈ occPool)

variable {v : Boat} {lam : Dose} {plate : Tray} {ext : Bool} {p : ℝ}

theorem Port.truncated (h : v.Port plate ext p) (hc : v.Cabin) : v.Truncated 1 :=
  ⟨hc, _, _, _, .inl ⟨h, rfl⟩⟩

theorem Deck.truncated (h : v.Deck plate ext p) (hc : v.Cabin) (hl : lam ∈ occPool) :
    v.Truncated lam :=
  ⟨hc, _, _, _, .inr ⟨h, hl⟩⟩

end Boat

section
variable [Through]

namespace Trunc

/-! ## Exchange fields -/

/-- Laws of the angular through fields. -/
structure Shares : Prop where
  good (τ u v : K) {p : ℝ} (hp : 0 < p) {Z : Trio} (hz : Z.Good p) :
    (Z.share τ u v).Good p
  tangent (τ u v : K) {p : ℝ} (hp : 0 < p) {Z : Trio} (hz : Z.Good p) :
    (Z.share τ u v).Tangent
  price {τ u v : K} {p : ℝ} (hp : 0 < p) {Z : Trio} (hz : Z.Good p)
      {a : ℝ} (hu : Price 0 (u / K.sin τ)) (hv : Price 0 (v / K.sin τ)) (hτ : K.sin τ ≠ 0)
      (pz : Price a Z) :
    Price (a - 1000 * p) (Z.share τ u v)
  zero (τ u v : K) : Trio.share τ u v 0 = 0
  add (τ u v : K) {p : ℝ} (hp : 0 < p) {Y Z : Trio} (hy : Y.Good p) (hz : Z.Good p) :
    (Y + Z).share τ u v = Y.share τ u v + Z.share τ u v
  smul (τ u v a : K) {p : ℝ} (hp : 0 < p) {Z : Trio} (hz : Z.Good p) :
    (a • Z).share τ u v = a • Z.share τ u v
  pair (τ u v : K) {p : ℝ} (hp : 0 < p) {Y Z : Trio} (hy : Y.Good p) (hz : Z.Good p) :
    Y.pair (Z.share τ u v) = Z.pair (Y.share (-τ) v u)
  act (τ u v : K) (r : KS3) {p : ℝ} (hp : 0 < p) {Z : Trio} (hz : Z.Good p) :
    (Z.act r).share τ u v = (Z.share τ u v).act r
  turn (τ u v : K) (a : Fin 3 → K) {p : ℝ} (hp : 0 < p) {Z : Trio} (hz : Z.Good p) :
    (Z.rTurn a).share τ u v = (Z.share τ u v).rTurn a
  joint {P R : Type} [Reps P R] {U : Set P} {τ u v : P → K} {Z : P → Trio}
      {p : ℝ} (hp : 0 < p)
      (hz : ∀ t ∈ U, (Z t).Good p) (hτ : ∀ t ∈ U, K.sin (τ t) ≠ 0)
      (lt : LiftsOn τ U) (lu : LiftsOn u U) (lv : LiftsOn v U) (lz : Trio.Joint Z U) :
    Trio.Joint (fun t => (Z t).share (τ t) (u t) (v t)) U
  arc {τ u v : K → K} {Z : K → Trio} {p a : ℝ} (hp : 0 < p)
      (hz : ∀ t ∈ delta, (Z t).Good p) (pz : ∀ t ∈ delta, Price a (Z t))
      (hτ : K.sin (τ 0) ≠ 0)
      (pt : ∀ t ∈ delta, Price (10 * p) ((τ t - τ 0) / K.sin (τ 0)))
      (aτ : Arc τ) (au : Arc u) (av : Arc v) (az : Arc Z) :
    Arc (fun t => (Z t).share (τ t) (u t) (v t))

/-! ## Model properties -/

/-- Estimates at an admissible input in the cabin regime. -/
structure Point (v : Boat) (lam : Dose) : Prop where
  share_good (full : Bool) (i j : Site) : (v.share full lam i j).Good 1.1
  sum_good (full : Bool) (i : Site) : (v.sumField full lam i).Good 1.1
  share_joint (full : Bool) (i : Site) : Trio.Joint (v.share full lam i) Set.univ
  sum_joint (full : Bool) : Trio.Joint (v.sumField full lam) Set.univ
  share_price (full : Bool) : Price (-5 * Jj) (v.share full lam)
  sum_price (full : Bool) : Price (-6 * Jj) (v.sumField full lam)
  tr_price (full : Bool) : Price (-(c 124 : ℝ)) (v.Gtr full lam)
  share_sub : Price (0.9 * Vv) (v.share true lam - v.share false lam)
  sum_sub : Price (0.9 * Vv) (v.sumField true lam - v.sumField false lam)
  tr_sub : Price (0.9 * Vv) (v.Gtr true lam - v.Gtr false lam)

  shine_good (i j : Site) : (v.shine lam i j).Good 100
  opt_good (i : Site) : (v.optField lam i).Good 100
  shine_joint (i : Site) : Trio.Joint (v.shine lam i) Set.univ
  opt_joint : Trio.Joint (v.optField lam) Set.univ
  opt_price : Price (-6 * Jj) (v.optField lam)
  shine_sub (full : Bool) : Price (0.9 * Vv) (v.shine lam - v.share full lam)
  shine_sub_first (full : Bool) (i j : Site) {V : ℝ} (pj : Price V (v.grid.u j)) :
    Price (V - 10^50 * Jj) ((v.shine lam i j).first - (v.share full lam i j).first)
  opt_sub (full : Bool) : Price (0.9 * Vv) (v.optField lam - v.sumField full lam)
  gopt_sub (full : Bool) : Price (0.9 * Vv) (v.Gopt lam - v.Gtr full lam)

  tr_zero (full : Bool) (i : Site) (h : v.x i = 0) : v.Gtr full lam i = 0
  gopt_zero (i : Site) (h : v.x i = 0) : v.Gopt lam i = 0

/-- Joint liftability conclusions in families. -/
structure Joint {P R : Type} [Reps P R] (v : P → Boat) (lam : P → Dose)
    (U : Set P) : Prop where
  sum (full : Bool) : Trio.Joint (fun t : P × Site => (v t.1).sumField full (lam t.1) t.2)
    {t | t.1 ∈ U}
  tr (full : Bool) : Bank.Joint (fun t => (v t).Gtr full (lam t)) U
  share (full : Bool) :
    Trio.Joint (fun t : P × Site × Site => (v t.1).share full (lam t.1) t.2.1 t.2.2)
      {t | t.1 ∈ U}

/-- Along arcs with controlled gap motions. -/
structure Motion (v : K → Boat) (lam : K → Dose) : Prop where
  share (full : Bool) : Arc (fun t => (v t).share full (lam t))
  sum (full : Bool) : Arc (fun t => (v t).sumField full (lam t))
  tr (full : Bool) : Arc (fun t => (v t).Gtr full (lam t))

/-- Equivariance and vacancy, for the explicit model. -/
structure Symmetry (v : Boat) (lam : Dose) (v' : Boat) (lam' : Dose) : Prop where
  act (full : Bool) (r : KS3) (φ : Phase)
      (hx : v'.x = v.x.act r φ) (hl : lam' = lam) (hg : v'.grid = v.grid)
      (hd : v'.speed.d0 = v.speed.d0)
      (hΩ : v'.speed.Ω = KS3.rotate r *ᵥ v.speed.Ω)
      (hν : v'.speed.ν = v.speed.ν) :
    v'.Gtr full lam' = (v.Gtr full lam).act r φ
  phase (full : Bool) (φ : Phase)
      (hx : v'.x = v.x.phase φ) (hl : lam' = lam) (hg : v'.grid = v.grid)
      (hs : v'.speed = v.speed) :
    v'.Gtr full lam' = (v.Gtr full lam).phase φ
  reindex (full : Bool) (e : Site ≃ Site) (he : Lifts e) (he' : Lifts e.symm)
      (hd : v'.speed.d0 = v.speed.d0) (hΩ : v'.speed.Ω = v.speed.Ω)
      (hx : ∀ i, v'.x i = v.x (e i))
      (h : ∀ i, v'.x i ≠ 0 →
        v'.grid.q i = v.grid.q (e i) ∧ v'.grid.u i = v.grid.u (e i) ∧
        v'.speed.ν i = v.speed.ν (e i) ∧ lam' i = lam (e i)) :
    ∀ i, v'.Gtr full lam' i = v.Gtr full lam (e i)
  ghost (full : Bool)
      (hd : v'.speed.d0 = v.speed.d0) (hΩ : v'.speed.Ω = v.speed.Ω)
      (hx : v'.x = v.x)
      (h : ∀ i, v'.x i ≠ 0 →
        v'.grid.q i = v.grid.q i ∧ v'.grid.u i = v.grid.u i ∧
        v'.speed.ν i = v.speed.ν i ∧ lam' i = lam i) :
    v'.Gtr full lam' = v.Gtr full lam

/-- Divided models are holomorphic in the occupation and yield raw models
on reinflation; also width retention of the moment model. -/
structure Graded (v : Boat) (plate : Tray) (ext : Bool) (p : ℝ) : Prop where
  sum (full : Bool) {lam : Dose} (hl : lam ∈ occPool) (hs : plate.Stays p lam) (i : Site) :
    (v.sumField full lam i).Good p
  tr (full : Bool) {lam : Dose} (hl : lam ∈ occPool) (hs : plate.Stays p lam) :
    Bank.Fits plate ext p (v.Gtr full lam)

  hol_sum (full : Bool) : Hol (v.sumField full) occPool
  hol_opt : Hol v.optField occPool
  hol_tr (full : Bool) : Hol (v.Gtr full) occPool
  hol_gopt : Hol v.Gopt occPool

  inflate_sum (full : Bool) {z : Dose} (hz : z ∈ ampPool) :
    (v.inflate z).sumField full 1 = v.sumField full (z ^ 2)
  inflate_opt {z : Dose} (hz : z ∈ ampPool) :
    (v.inflate z).optField 1 = v.optField (z ^ 2)
  inflate_tr (full : Bool) {z : Dose} (hz : z ∈ ampPool) :
    (v.inflate z).Gtr full 1 = (v.Gtr full (z ^ 2)).inflate z
  inflate_gopt {z : Dose} (hz : z ∈ ampPool) :
    (v.inflate z).Gopt 1 = (v.Gopt (z ^ 2)).inflate z

/-- Width retention (raw). -/
structure Raw (v : Boat) (plate : Tray) (ext : Bool) (p : ℝ) : Prop where
  sum (full : Bool) (i : Site) : (v.sumField full 1 i).Good p
  tr (full : Bool) : Bank.Tight plate ext p (v.Gtr full 1)

/-- Error estimates. -/
structure Compared (v : Boat) (lam : Dose) (G : Bank) : Prop where
  tr : Price (1.1 * Vv) (G - v.Gtr true lam)
  coarse : Price (0.9 * Vv) (G - v.Gtr false lam)
  opt (i : Site) {U : ℝ} (hu : Price U (v.grid.u i)) :
    Price (U + 0.1 * Vv) (G i - v.Gopt lam i)

/-! ## Summation formulas -/

open Pack

/-- Commuting through operators through charge sums. -/
structure Exchange : Prop where
  time (τ lam : K) {X : Sheaf} (hx : X.Plain) (n : KS2) :
    Through.totalTime τ (budρ lam X) n =
      ∫ᶻ w, lam ^ satDeg w * (crossTime τ (X w) (X w) n).re ∂gridZ
  impact (τ lam : K) {X : Sheaf} (hx : X.Plain) (n : KS2) (j : Fin 3) :
    KS2.grad (Through.impact τ (budρ lam X)) n j =
      ∫ᶻ w, lam ^ satDeg w * (crossImpact τ (X w) (X w) n j).re ∂gridZ

end Trunc

end

variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [Through]

/-- Station truncation and comparison estimates. -/
class TruncTheory : Prop where
  shares : Trunc.Shares
  exchange : Trunc.Exchange
  point {v : Boat} {lam : Dose} (h : v.Truncated lam) :
    Trunc.Point v lam
  joint {P R : Type} [Reps P R] {U : Set P} {v : P → Boat} {lam : P → Dose}
      (h : ∀ t ∈ U, (v t).Truncated (lam t))
      (lv : Boat.Joint v U) (ll : LiftsOn (Function.uncurry lam) {t | t.1 ∈ U}) :
    Trunc.Joint v lam U
  motion {v : K → Boat} {lam : K → Dose}
      (h : ∀ t ∈ delta, (v t).Truncated (lam t))
      (av : Boat.Move v) (al : Arc lam) :
    Trunc.Motion v lam
  symmetry {v v' : Boat} {lam lam' : Dose}
      (h : v.Truncated lam) (h' : v'.Truncated lam') :
    Trunc.Symmetry v lam v' lam'
  raw {v : Boat} {plate : Tray} {ext : Bool} {p : ℝ}
      (h : v.Port plate ext p) (hc : v.Cabin) :
    Trunc.Raw v plate ext p
  graded {v : Boat} {plate : Tray} {ext : Bool} {p : ℝ}
      (h : v.Deck plate ext p) (hc : v.Cabin) :
    Trunc.Graded v plate ext p
  comparison {v : Boat} {d : Helm} {plate : Tray} {ext : Bool} {p : ℝ}
      (h : v.Admit d plate ext p) (hc : v.Cabin) :
    Trunc.Compared v 1 (v.G d)
  divided {v : Boat} {d : Helm} {plate : Tray} {ext : Bool} {p : ℝ} {lam : Dose}
      (h : v.Divide d plate ext p) (hc : v.Cabin) (hl : lam ∈ occPool) :
    Trunc.Compared v lam (v.divG d lam)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

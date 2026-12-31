module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Deck
public import OAI.NumberTheory.Langlands.BlochKato.SR.Crown
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Two ultralimits: arena and sky

Endpoints will be constructed in a sky: a second limit of arenas at
anchors tending to infinity, passing to a closed core of points of finite
degrees. In particular the J stake gauges can be tested before this second
limit in order to get quantitative information.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R}

/-- Squared speed per word-coordinate. -/
def speed (n : ℕ) : ℝ := 1 / ((n:ℝ)^2)

/-- Hidden-register heat mass. -/
def mass (n m : ℕ) : ℝ := 2 + (m:ℝ)/n

/-- Slope allowance at origins. -/
def bound (n m : ℕ) : ℝ := mass n m + 1


namespace Screen

open Probability.Langlands

variable (T : Screen B S)

abbrev nil : T.R := Rack.nil _

/-- Properties of a screen used as basic context. -/
structure Running : Prop where
  pat : Calibrated T.pattern T.U T.k (speed n) T.E T.pick T.loom
  positive i : 0 < T.k i
  rate i : (T.E i).X.rate (.ofFinite (B.D.W (T.k i))) = speed n
  split i : Split (T.E i).X
  sound o i : (T.view o i).Sound
  rel o i : (T.view o i).rel.Law (TimeGroup.kappa _) ∧ (T.view o i).rel.Prismatic
  axis o i b p : p ∈ B.C.good →
    ((T.view o i).axis b p).Law (phaseMeasure ..) ∧ ((T.view o i).axis b p).Prismatic
  ray o i p r : p ∈ B.C.good → 0 < r →
    ((T.view o i).ray p r).Law (legMeasure ..) ∧ ((T.view o i).ray p r).Prismatic
  rich : T.U.CI
  colors : B.d ≤ T.top
  d_pos : 0 < T.d
  price_pos : 0 < T.price
  ζ_nonneg : 0 ≤ T.ζ

variable (i : T.I) {a b c : T.R}

/-- Concatenation on marker coordinates. -/
def pack (j : Join a b c) :
    Gate ((T.reg i a).lab.prod (markers B (T.k i) b).lab) (T.reg i c).lab :=
  (Gate.assoc (T.Y i).lab (markers B (T.k i) a).lab _).trans
    ((Gate.refl _).prod
      ((Cal.Strip.sew (B.D.W (T.k i)) ..).trans (Cal.Strip.reindex _ j.equiv)))

@[simp] theorem unpack (j : Join a b c) (y) :
    (T.pack i j).symm y = ((y.1,y.2 ∘ j.left),y.2 ∘ j.right) := rfl

/-- Split insertion at words. -/
def ins (j : Join a b c) (y : T.W i a) (P : Cov.Point b.ι) : T.W i c :=
  push (T.pack i j) (y ⊗ₑ T.chart i b P)

end Screen


namespace Venue

variable (A : Venue T)

/-- Requirements on an anchor for observations. -/
structure Good : Prop extends T.Running where
  good : A.p ∈ B.C.good
  splits i : B.Y.Splits B.τ A.p 1 (A.pair i)
  pivot i : (A.pair i).Pivot
  prime : A.s.P = logPrime A.p
  temp : A.s.d = T.d

/-- Normalized stake gauge, not centered. -/
def stakeJ (o : Bool) (i : T.I) (y : T.W i a) (r : ℝ) : ℝ :=
  A.axis o i (A.stake o a i) (T.meter i y ⟨o, .central _, 1, r⟩) / A.s.d

end Venue

namespace Arena

variable (A : Arena T)

def heat : A.g.Heat := ⟨A.warm⟩

/-- Normalized stake gauge, centered. -/
def J (o : Bool) (x : A.g.X a) (r : ℝ) : ℝ :=
  limUnder T.U.f fun i =>
    A.stakeJ o i (A.rep i x) r - A.stakeJ o i (A.rep i (A.g.o a)) 0

/-- Stake heat gain. -/
def gain (o : Bool) (x : A.g.X a) (r s : ℝ) : ℝ :=
  s - r + A.J o x s - A.J o x r

/-- Leak at radius r (used where differentiable). -/
def leak (o : Bool) (x : A.g.X a) (r : ℝ) : ℝ := deriv (fun s => s + A.J o x s) r

/-- Basic arena properties. -/
structure Stable : Prop extends A.toVenue.Good where
  law : A.g.Law
  capped : A.g.Capped (bound n m)
  hot : A.heat.Law (mass n m)
  slots : A.g.n = (n:ℝ)^2
  dist_rep {a : T.R} (x y : A.g.X a) :
    Tendsto (fun i => dist (A.rep i x) (A.rep i y)) T.U.f (𝓝 (dist x y))
  ins {a b c : T.R} (j : Join a b c) (x : A.g.X a) (P) :
    A.Sees (A.g.ins j x P) fun i => T.ins i j (A.rep i x) P
  warm {a : T.R} (x : A.g.X a) (t) :
    A.Sees (A.warm a x t) fun i => EN.warm (A.rep i x) t
  stakeJ {a : T.R} (o) (x y : A.g.X a) (r s) :
    Tendsto (fun i => A.stakeJ o i (A.rep i x) r - A.stakeJ o i (A.rep i y) s)
      T.U.f (𝓝 (A.J o x r - A.J o y s))
  lip {a : T.R} (o) (x y : A.g.X a) (r s) :
    |A.J o x r - A.J o y s| ≤ Real.sqrt (dist x y ^ 2 + (r-s)^2)
  heat {a : T.R} (o) (x : A.g.X a) (t) : x ∈ ((A.G o).d a).h.dom → 0 ≤ t →
    ∑ j ∈ Finset.range (A.s.K+1),
      stakeW A.s.C j * A.gain o x (5*j) (5*j + t) ≤
      ((A.G o).d a).h (A.warm a x t) - ((A.G o).d a).h x

end Arena


/-- Second limit, anchors indexed by nats. -/
structure Sky (T : Screen B S) where
  U : UFrame ℕ
  A : ℕ → Arena T
  Z : Crown U (fun p => (A p).g)
  heat : Z.g.Heat
  C : ℝ

namespace Sky

variable (Y : Sky T)

abbrev g := Y.Z.g

abbrev G (o : Bool) := Y.Z.g.orient o

/-- Flat ultrafilter for both limits. -/
abbrev V := Y.U.prod T.U

/-- Wordwise representatives. -/
def rep (h : ℕ × T.I) (x : Y.g.X a) : T.W h.2 a :=
  (Y.A h.1).rep h.2 (Y.Z.rep a x h.1)

structure Stable : Prop where
  rich : Y.U.CI
  arena p : (Y.A p).Stable
  crown : Y.Z.Valid (bound n m)
  warm : Y.Z.Warm (fun p => (Y.A p).heat) Y.heat
  hot : Y.heat.Law (mass n m)
  K : Tendsto (fun p => (Y.A p).s.K) Y.U.f atTop
  P : Tendsto (fun p => (Y.A p).s.P) Y.U.f atTop
  w p : (Y.A p).s.C = Y.C

end Sky

end OAI.NumberTheory.Langlands.BlochKato.SR

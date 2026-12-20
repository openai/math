module
public import OAI.NumberTheory.HeckeWeil.Flats.Spec

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- Euclidean sites. -/
abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A Euclidean flat of wire distances. -/
def Flat (k : ℕ) := ∃ p : Price ℚ (Space k), p.d = dist

/-- Signed directions. -/
abbrev Axis (k : ℕ) := Bool × Fin k

/-- Finite palette in Euclidean space (`mark`), with pairwise distance caps.
Compare `Frame.Pair`, two nearby copies of the palette among sites in any price system,
obeying the caps. We're interested in bounding the hop (wire distance between centers) for
such pairs. -/
structure Frame (k : ℕ) where
  /-- Catalyst radius. -/
  M : ℕ
  /-- Diagonal reference length. -/
  L : ℕ
  /-- Catalyst weight. -/
  h : ℕ
  /-- Chain size. -/
  m : ℕ
  M_pos : 0 < M
  L_pos : 0 < L
  h_pos : 0 < h
  m_pos : 0 < m
  le : L ≤ M

  Site : Type
  [finite : Finite Site]
  center : Site
  diode : Axis k → Site
  plus : Fin k → Site
  minus : Fin k → Site

  mark : Site → Space k
  mark_center : mark center = 0
  mark_plus (i) : mark (plus i) = EuclideanSpace.single i (M : ℝ)
  mark_minus (i) : mark (minus i) = EuclideanSpace.single i (-(M : ℝ))

  cap : Site → Site → ℚ
  cap_pos (a b) : 0 < cap a b
  cap_mark (a b) : dist (mark a) (mark b) ≤ (cap a b : ℝ)
  cap_cost (i) : cap (plus i) (minus i) = 2 * M

  splice : ℚ
  splice_pos : 0 < splice

namespace Frame

attribute [instance] finite

variable {k : ℕ} (f : Frame k)

/-- Site map from palette. -/
abbrev Row (S : Type) := f.Site → S

variable {S : Type} (p : Price ℚ S)

/-- Row respects all wire distance caps. -/
def Fits (r : f.Row S) : Prop :=
  ∀ a b, p.d (r a) (r b) ≤ f.cap a b

/-- Pointwise cap between rows. -/
def Joins (r s : f.Row S) (cost : ℝ) : Prop :=
  ∀ a, p.d (r a) (s a) ≤ cost

/-- Frame edge: a pair of fitting rows with unit pointwise cap. -/
structure Pair (r s : f.Row S) : Prop where
  source : f.Fits p r
  target : f.Fits p s
  link : f.Joins p r s 1

/-- Cycle of `m` edges with splice allowance between them (unit allowance when wrapping). -/
structure Chain (r s : Fin f.m → f.Row S) : Prop where
  pair (i) : f.Pair p (r i) (s i)
  step (i j : Fin f.m) : i.val + 1 = j.val → f.Joins p (s i) (r j) f.splice
  closing (i j : Fin f.m) :
    i.val = 0 → j.val + 1 = f.m → f.Joins p (r i) (s j) 1

/-- Sum of wire distances between catalyst antipodes. -/
def catalyst (r : f.Row S) : ℝ :=
  ∑ i, p.d (r (f.plus i)) (r (f.minus i))

/-- Nominal catalyst sum per row (`k` lengths of `2M`). -/
def credit : ℝ := k * (2 * (f.M : ℝ))

/-- Diagonal measurement: center of first row to a diode in the second. -/
def probe (r s : f.Row S) (a : Axis k) : ℝ :=
  p.d (r f.center) (s (f.diode a))

/-- Bills: catalyst costs here are unweighted; `credit` per row, `catalyst`
for actual price on one row. -/
structure Valid (η : ℝ) : Prop where
  /-- Measuring a hop by probes and deficits. The bound says: the hop is bounded by `k` times the
  probe excess over nominal `L` in some direction, plus `h` times the catalyst deficit for the
  two rows, plus `η`. -/
  edge {S : Type} (p : Price ℚ S) (r s : f.Row S) :
    f.Pair p r s →
    ∃ a : Axis k,
      p.d (r f.center) (s f.center) + f.h * (f.catalyst p r + f.catalyst p s) ≤
        f.h * (2 * f.credit) - k * (f.L : ℝ) + k * f.probe p r s a + η
  /-- Controlling probes in any one direction along a chain of `m` hops, consecutive hops linked
  with splice allowance, chain ends within unit. In the bound it's the *average* of those `m`
  probes (times `k`) that balances against the *total* deficit. -/
  chain {S : Type} (p : Price ℚ S) (r s : Fin f.m → f.Row S) :
    f.Chain p r s → ∀ a : Axis k,
      (k : ℝ) / f.m * (∑ i, f.probe p (r i) (s i) a)
      + f.h * ∑ i, (f.catalyst p (r i) + f.catalyst p (s i)) ≤
        f.h * (f.m * (2 * f.credit)) + k * (f.L : ℝ) + η

end Frame

/-- In positive dimension: finite frame existence if the next dimension has no flat. -/
class FrameAPI : Prop where
  orientation (k : ℕ) : 1 ≤ k → ¬Flat (k + 1) →
    ∀ η : ℝ, 0 < η → ∃ f : Frame k, f.Valid η

end OAI.NumberTheory.HeckeWeil.Flats.Euc

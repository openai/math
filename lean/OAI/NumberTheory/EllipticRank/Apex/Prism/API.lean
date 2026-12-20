module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Chart
public import OAI.NumberTheory.RankCircuits.Momentum.Defs
public import OAI.NumberTheory.EllipticRank.Apex.Shape
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cert

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

/-- Common laser profile. `q` is slack, `h` bin width, `δ` y-share,
`w` weight of X in bin selection (`w = 0` means the rigid variant). -/
structure Tint where
  q : ℝ
  h : ℝ
  δ : ℝ
  w : ℝ

structure Tint.Good (T : Tint) : Prop where
  h_pos : 0 < T.h
  h_le : T.h ≤ T.q
  δ_pos : 0 < T.δ
  δ_le : T.δ ≤ T.q
  q_le : T.q ≤ 1 / 10^6
  w_nonneg : 0 ≤ T.w
  rig : T.w = 0 → T.δ ≤ T.q * T.h

/-- Momentum window, group tag and two-level scores. -/
structure Spot (ι γ : Type) where
  D : Set (Mom ι)
  tag : γ
  s : Mom ι → ℝ
  t : Mom ι → ℝ

open OAI.NumberTheory.RankCircuits.Momentum OAI.NumberTheory.RankCircuits.Spectrum

structure Spot.Good {γ : Type} (X : Spot ι γ) : Prop where
  compact : IsCompact X.D
  cell : IsCell (mom ι ⁻¹' interior X.D)
  cs : Continuous X.s
  ct : Continuous X.t

def Spot.Offers {γ : Type} (X : Spot ι γ) (r : ℝ) : Prop :=
  ENNReal.ofReal r < Λ (Space ι) (mom ι ⁻¹' interior X.D)

/-- Single rectangular component of a score degeneration, before binning.
`χ` for binning (see `Trace`). -/
structure Facet (G : Grouping A) where
  c : Chunk
  r : c.Slot → ℝ
  χ : Face ι
  x : c.Col → c.Lane → Spot ι G.X
  y : c.Row → c.Col → Spot ι G.Y
  z : c.Row → c.Lane → Spot ι G.Z

namespace Facet

variable (G : Grouping A)

structure GoodX (T : Tint) (χ : Face ι) (r : ℝ) (X : Spot ι G.X) : Prop extends X.Good where
  money : X.Offers r
  cover : ∀ p ∈ X.D, G.CoverX X.tag p
  shell : ∀ p ∈ X.D, |p none - 1| ≤ 2*T.q
  aim : 0 < T.w → ∀ p ∈ X.D, |χ p - T.w| ≤ T.w * T.h/2
  rig : T.w = 0 → ∀ p ∈ X.D, |p none - 1| ≤ T.h/2

structure GoodY (T : Tint) (χ : Face ι) (r : ℝ) (Y : Spot ι G.Y) : Prop extends Y.Good where
  money : Y.Offers r
  cover : ∀ p ∈ Y.D, G.CoverY Y.tag p
  shell : ∀ p ∈ Y.D, |p none - T.δ| ≤ T.q*T.δ
  aim : ∀ p ∈ Y.D, |χ p - 1| ≤ T.h/2

structure GoodZ (T : Tint) (Z : Spot ι G.Z) : Prop extends Z.Good where
  cover : Z.D ⊆ interior {p | G.CoverZ Z.tag p}
  shell : ∀ p ∈ Z.D, |p none - 1| ≤ 2*T.q
  rig : T.w = 0 → ∀ p ∈ Z.D, |p none - (1+T.δ)| ≤ T.h/2

variable {G} (F : Facet G)

/-- In particular all matching sums land, with scores adding. -/
structure Good (T : Tint) : Prop where
  wet : F.c.Wet F.r T.q
  gx : ∀ i j, GoodX G T F.χ (F.r (F.c.x i j)) (F.x i j)
  gy : ∀ r i, GoodY G T F.χ (F.r (F.c.y r i)) (F.y r i)
  gz : ∀ r j, GoodZ G T (F.z r j)
  edge : ∀ r i j, G.E (F.x i j).tag (F.y r i).tag (F.z r j).tag
  exact_match : ∀ r i j, ∀ p ∈ (F.x i j).D, ∀ q ∈ (F.y r i).D,
    p+q ∈ (F.z r j).D ∧
    (F.x i j).s p + (F.y r i).s q = (F.z r j).s (p+q) ∧
    (F.x i j).t p + (F.y r i).t q = (F.z r j).t (p+q)

def fuel : ℝ := ∑ i, ∑ j, F.r (F.c.x i j)

end Facet

/-- Assembly for `Light` (see `Prism.Valid`). -/
structure Prism (A : Problem ι) where
  G : Grouping A
  T : Tint
  K : Type
  [finite : Finite K]
  F : K → Facet G

attribute [instance] Prism.finite

/-- Across facets: compatibility of the `χ`, and strict lex score gap on
off-match sums (even at window boundaries). Claim may use nearly `log 2 / h`
(anticipating bin count) times total X rates. -/
structure Prism.Valid (P : Prism A) (claim : ℝ) : Prop where
  tint : P.T.Good
  range : A.Range ((1-P.T.q)*P.T.δ) ((1+P.T.q)*P.T.δ)
  grouping : P.G.Valid
  facet : ∀ k, (P.F k).Good P.T
  chi : ∀ a b c i j r i' r' j',
    P.G.E ((P.F a).x i j).tag ((P.F b).y r i').tag ((P.F c).z r' j').tag →
    (P.F a).χ = (P.F c).χ ∧ (P.F b).χ = (P.F c).χ
  select : ∀ a b c i j r i' r' j',
    let X := (P.F a).x i j
    let Y := (P.F b).y r i'
    let Z := (P.F c).z r' j'
    P.G.E X.tag Y.tag Z.tag →
    ∀ p ∈ X.D, ∀ q ∈ Y.D, p + q ∈ Z.D →
      X.s p + Y.s q ≤ Z.s (p+q) →
      X.s p + Y.s q = Z.s (p+q) ∧
       (X.t p + Y.t q ≤ Z.t (p+q) →
         a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j')
  payoff : claim * P.T.h ≤
    (1 - 1000*P.T.q) * Real.log 2 * ∑ᶠ k, (P.F k).fuel

def Light (A : Problem ι) (claim : ℝ) := ∃ P : Prism A, P.Valid claim

end OAI.NumberTheory.EllipticRank.Apex

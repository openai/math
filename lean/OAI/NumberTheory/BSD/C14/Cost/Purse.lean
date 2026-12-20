module

public import OAI.NumberTheory.BSD.C14.Register.Bank
public import OAI.NumberTheory.ShaFiniteness.Direct.Mix

/-!
# Abstract lift cost on a bank

The cost on a cut, `weigh`, extends by layers to a cost on flags, `cost`.
Sector decompositions allow us to apply gates in different sectors before
taking that cost (`turn`).

The properties we need are collected in `Sound`. In particular, there
is an important restricted convexity: for sectors on a separate register Z,
`turn` is convex on flags of the form
`F + sX` for `F` neutral on S, `s ≥ 0` and `X` indicating a fixed cut
on an independent register T (not necessarily a neutral cut, nor
assuming its sum with F is neutral). We must allow the gates to couple S and T.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14

open HeckeWeil.AR ShaFiniteness

universe u

/-- Unit decomposition into blocks. -/
def blocksUnit (L : Type*) [RankLat L] : Blocks L Unit where
  block _ := ⊤
  cover := by simp
  mass := by simp

variable {σ : Type u}

/-- Data for an abstract lift cost on a bank. -/
structure Purse (B : Bank σ) where
  weigh : B.L → ℝ
  /-- Direct block decomposition on which convexity applies.
  Further require all blocks supported on Z; use `Sector`. -/
  valid {ι : Type} [Fintype ι] (Z : Finset (Addr σ)) (b : Blocks B.L ι) : Prop

namespace Purse

variable {B : Bank σ} (p : Purse B) {ι : Type} [Fintype ι]

/-- Admissible sectors supported on Z. -/
structure Sector (Z : Finset (Addr σ)) (b : Blocks B.L ι) : Prop where
  here : ∀ i, B.Here Z (b.block i)
  valid : p.valid Z b

/-- Layer extension of cost to flags. -/
def cost (x : B.X) : ℝ := spread p.weigh x

/-- Charge a flag after the shifts specified per sector. -/
def turn (b : Blocks B.L ι) (g : ι → Gate) (x : B.X) : ℝ :=
  p.cost (b.mix (fun i => B.act (g i) x))

/-- Desired properties of an abstract lift cost. -/
structure Sound : Prop where
  weigh_nonneg (X : B.L) : 0 ≤ p.weigh X
  weigh_lip (X Y : B.L) : |p.weigh X - p.weigh Y| ≤ dist X Y
  weigh_neutral {X : B.L} (hX : X ∈ B.neutral) : p.weigh X = 0
  weigh_rename (r : Rename σ) (X : B.L) : p.weigh (B.rename r X) = p.weigh X
  weigh_gate (g : Gate) (X : B.L) : p.weigh (B.gate g X) = p.weigh X
  sector_blocksUnit : p.Sector ∅ (blocksUnit B.L)
  turn_add {ι : Type} [Fintype ι] {Z S T} {w : Finset ℕ} {b : Blocks B.L ι} {g : ι → Gate}
      {X : B.L} {x y : B.X} {s t : ℝ}
      (hb : p.Sector Z b) (hg : ∀ i, (g i).On w) (hw : Disjoint Z (bits w))
      (hzs : Disjoint Z S) (hzt : Disjoint Z T) (hst : Disjoint S T) (hX : B.Here T X)
      (hx : B.On S x) (nx : B.Neutral x) (hy : B.On S y) (ny : B.Neutral y)
      (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p.turn b g (cadd (cadd x y) (dil (s + t) (indic X))) ≤
      p.turn b g (cadd x (dil s (indic X))) + p.turn b g (cadd y (dil t (indic X)))

end Purse
end OAI.NumberTheory.BSD.C14

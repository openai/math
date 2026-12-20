module

public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Denominator
public import OAI.NumberTheory.RankCircuits.Rectangle.Pages
public import OAI.NumberTheory.RankCircuits.Pas.Board.Mask

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

/-!
The matrix inputs:
* A decoding pair with triangular block factorization.
* A spin with bandwidth law on the decoder/encoder.
* Variants of the spin allowed by vertical conjugation (see `Pivot`).

All lane masks in the interface may be taken indexed by the index line
via `select`, even if each index block carries an additional internal
decomposition.
-/

abbrev Line (L : NSA.Obj.{0}) := L ⟶ᵢ fixed ℕ

abbrev Button := fixed (ℕ → Bool)

@[internal] def select {L : NSA.Obj.{0}} (index : Line L) (b : Button) : Pas.Swatch L :=
  ★(b ∘ index)

@[internal] def _root_.OAI.NumberTheory.RankCircuits.Square.Params.squareInt
    (z : Params) (A : zMat z.L) : z.intSquare := ★(A)

@[internal] abbrev _root_.OAI.NumberTheory.RankCircuits.Square.Params.front (z : Params) (A : zMat z.L) :=
  z.fromInt (z.squareInt A)

/-- Inputs for a shield test. -/
structure Deck {plain : Bool} (z : Plates plain) [HIdx z.L] where
  s : Slot
  live : z.Live s
  p : HPrime
  has : z.Has p

  -- Rank profile labels
  index : Line z.L

  -- Encoding/decoding matrices
  E : zMat z.L
  F : zMat z.L
  w : ℕˢ
  positive : 0 < w
  charge : z.fare p (Plates.hdigit p w) ≺ₐ[z.sharp.v] 1
  undo : F * E = (w : ℤˢ) • (1 : zMat z.L)

  -- Triangular factorization
  U : zMat z.L
  N : zMat z.L
  B : zMat z.L
  factor : E * U = N
  inverse : N * B = (w : ℤˢ) • (1 : zMat z.L)
  upper : ★(∀ i j, U i j ≠ 0 → index i ≤ index j)
  lower : ★(∀ i j, N i j ≠ 0 → index j ≤ index i)

  -- Spin
  J : NSA.Obj.{0}
  f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K
  label : z.L ⟶ᵢ J
  k : z.L ⟶ᵢ fixed ℤ
  tensor : ∀ j, z.k.TensorUnit p (f j)

  -- Bandwidth
  order (l r : Button) (d : ℕˢ) :
    (∀ i j, select index l i = std true → select index r j = std true →
      d ≤ index i - index j) →
    z.HasOrder (z.squareInt (zMask (select index l) * F))
      (z.squareInt (E * zMask (select index r))) label k d

section
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

namespace Deck

abbrev spin := z.spin t.f t.label t.k

abbrev Sep := z.Y t.s t.p .sep
abbrev Can := z.Y t.s t.p .canon

/-- Branch action (in particular for a pivot). -/
abbrev br (g : z.branch) : t.Sep ⟶ₕ t.Sep := z.brY t.s t.p .sep .sep g

/-- Vertical action. -/
abbrev vert (M : z.mat) : t.Sep ⟶ₕ t.Sep := z.verY t.s t.p .sep .sep M

abbrev encode := t.vert (z.front t.E)
abbrev decode := t.vert (z.front t.F)
abbrev mask (b : Button) := t.vert (z.front (zMask (select t.index b)))

abbrev C : t.Can ⟶ₕ t.Sep := z.changeY t.s t.p .canon .sep

/-- Conditions for applying test to a pivoted gate. -/
structure Pivot (g : z.branch) (M : z.mat) : Prop where
  flies : z.FliesB t.s t.p .sep .sep g
  integral : z.k.IntegralAt t.p M
  cross : g * z.vert M = z.vert M * t.spin
  bij : (t.vert M).Bijective
  encode : z.front t.E * M = M * z.front t.E
  mask (b : Button) :
    let m := z.front (zMask (select t.index b))
    m * M = M * m

/-- Comparing two sep spaces via bounds in terms of sep restriction tails.
This does not require that sep restriction is itself surjective. -/
structure Sleeve (lo hi : Line z.L) (V W : t.Sep.Sub) : Prop where
  slope (i j) : lo i ≤ hi j + (t.index i - t.index j)
  bound (i) : lo i ≤ t.s.m z.n

  high (b : Button) (a : ℕˢ) (h : ∀ i, select t.index b i = std true → a ≤ hi i) :
    (t.mask b).image W ≤ z.tailY t.s t.p .sep a

  low (b : Button) (a : ℕˢ) (h : ∀ i, select t.index b i = std true → lo i ≤ a) :
    ∃ T : t.Sep.Sub, T ≤ z.tailY t.s t.p .sep a ∧
      T.Free z.B (z.unit * z.G.res t.s.mu - z.unit * z.G.res (z.notch t.s a).mu) ∧
      (t.mask b).image T ≤ V

end Deck
end

/-- Wear comparison API. -/
def Wear {plain : Bool} (z : Plates plain) : Prop :=
  ∀ [HIdx z.L] (t : Deck z) (g : z.branch) (M : z.mat),
    t.Pivot g M →
    ∀ (lo hi : Line z.L) (V W : t.Sep.Sub),
      t.Sleeve lo hi V W →
      ((t.br g).image (t.encode.image W)).leak t.C.range ≤
        (t.encode.image V).leak t.C.range

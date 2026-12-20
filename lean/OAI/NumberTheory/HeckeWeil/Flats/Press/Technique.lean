module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stencil
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Fee
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Mesh

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

section

variable {g : Shape} {k : ℕ} {D : Type} [Fintype D]

/-- Upper bound for demand price when supplies respect caps. -/
def Quote (l : Layout g k D) (w : Request k D) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ p : Price ℚ g.S,
    (∀ a, p.d (g.market.endpt a false) (g.market.endpt a true) ≤ g.market.cost a) →
    (∑ i, ∑ d, w i d * p.d (l.body i) (l.exit i d)) ≤ x

/-- Fee estimates expected from stamp; `A` is structural constant, `B` the (possibly huge)
fixed tax per box. -/
structure Fair (A B : ℕ) (l : Layout g k D) (w : Request k D)
    (t : Fee g) : Prop where
  width : (∑ a, t.width a) ≤ A * mass w
  cost (x) : Quote l w x →
    (∑ a, t.width a * (g.market.cost a : ℝ)) ≤
      x + (g.market.ε : ℝ) * mass w + (A : ℝ) * t.counter + B

end

/-- Shape and local rule specifying a pattern. -/
structure Move (k : ℕ) (D D' : Type) where
  shape : Shape
  stencil : Stencil shape k D D'

/-- Produces a valid pattern; controls potential under mixer hypothesis on current fabric,
fee estimates for transactions and `Outcome` bounds for the new fabric. -/
structure Sound {k : ℕ} {D D' : Type} [Fintype D] [Fintype D']
    (const : Market → ℕ) (before after : Weight) (factor : ℝ)
    (move : Move k D D') : Prop where
  valid {B Y : Type} [Fintype B] [Fintype Y] [AddCommGroup Y]
    (f : Fabric D B (Y × Vec k)) : f.Good →
      (move.stencil.pattern f).Valid f.graph
  bound : ∃ C : ℕ, ∀ (B Y : Type) [Fintype B] [Fintype Y] [AddCommGroup Y]
    (f : Fabric D B (Y × Vec k)) (fee : Box move.shape B Y → Fee move.shape)
    (f' : Fabric D' (CellBase move.shape B) Y) (tax : ℕ), f.Good → f.Mixed →
      let p := move.stencil.pattern f
      (∀ b, Fair (const move.shape.market) tax (p.layout b.1) (p.ask f b) (fee b)) →
      p.Outcome f fee f' →
      f'.potential after ≤ factor * f.potential before +
        C * (∑ b, ((fee b).counter : ℝ)) +
        C * (tax + 1 : ℝ) * Fintype.card (B × (Y × Vec k))

/-- Phase index `i` runs from 0 to `last`. -/
def ratio {last : ℕ} (i : Fin (last + 1)) : ℝ := if i.val = last then 1 / 4 else 1

/-- Phase successor (wrapping). -/
def nextPhase {last : ℕ} (i : Fin (last + 1)) : Fin (last + 1) :=
  if h : i.val = last then 0 else ⟨i.val + 1, by omega⟩

/-- Packing dimension `k` and fixed cycle of moves, returning to same direction set with
factor `1/4` (up to additive errors). -/
structure Strategy (const : Market → ℕ) where
  k : ℕ
  last : ℕ
  D : Fin (last + 1) → Alphabet
  size : 6 ≤ Fintype.card (D 0).ty
  weight : Fin (last + 1) → Weight
  move (i) : Move k (D i) (D (nextPhase i))
  sound (i) : Sound const (weight i) (weight (nextPhase i)) (ratio i) (move i)

/-- Geometric contraction strategy available under dimension failure. -/
class Technique : Prop where
  exists_strategy {n : ℕ} (npos : 0 < n) (fail : ¬ Euc.Flat n) (const : Market → ℕ) :
    Nonempty (Strategy const)

end OAI.NumberTheory.HeckeWeil.Flats.Press

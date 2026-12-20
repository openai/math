module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Net
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Fraction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

universe u v
open Set MeasureTheory

namespace Net

variable {Λ L : Type*} [Lattice L] [InfSet L]

/-- Masked-box lengths given by μ with scale k. -/
structure MaskMass (n : Net Λ L) (B : Box) (rank : L → ℝ)
    (w : L) (μ : Measure (ℝ × ℝ)) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  dom : μ.restrict B.cell.half ≤ volume
  box ⦃b : Box⦄ : b ≤ B →
    rank n.hi - rank (n.box b ⊔ w) = k * μ.real b.cell.half

/-- Allocating a grid: finite label set per axis at a fixed slot depth.
`ν * ∑ d i` bounds the physical price of the vertical depths at a chosen label tuple. -/
structure Budget (sh : Shape) (B : Box) (p : Pairing Λ) (t : Test)
    (U : ℕ → Finset Λ) (d : ℕ → ℝ) : Prop where
  nonneg : ∀ i ∈ t.s, 0 ≤ d i
  cover : ∀ i ∈ t.s, ∀ v ∈ B.cc,
    sh.a i + sh.c (p.j i) / Real.exp v ≤ (U i).card * d i
  small : ∀ i ∈ t.s, ∀ v ∈ B.cc,
    Real.exp v * ∑ j ∈ t.s, d j ≤ sh.cap p i v / 4
  bound : ∀ i ∈ t.s, ∀ x ∈ B.cell.closed,
    t.price.surplus x + Real.exp x.1 * ∑ j ∈ t.s, d j ≤ sh.cap p i x.1 / 2

/-- Discounted test on the grid. -/
def Allocated (B : Box) (t : Test)
    (U : ℕ → Finset Λ) (d : ℕ → ℝ) (r : Grant Λ) : Prop :=
  r.Valid B t.s ∧
  (∀ i ∈ t.s, r.g i ∈ U i) ∧ (∀ i ∈ t.s, r.y i = d i) ∧
  ∀ x ∈ r.b.cell.closed,
    ∑ i ∈ t.s, r.z i ≤ t.price.surplus x + Real.exp x.1 * ∑ i ∈ t.s, d i

/-- Replacement error drops total slot depth by at least D. -/
def Drops (s : Finset ℕ) (y : ℕ → ℝ) (D : ℝ) (d : ℕ → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ d i) ∧ (∀ i ∈ s, d i ≤ y i) ∧ D ≤ ∑ i ∈ s, (y i - d i)

/-- Vertical rectangle alone. -/
def vertical (n : Net Λ L) (b : Box) (s : Finset ℕ) (g : ℕ → Λ) (d : ℕ → ℝ) : L :=
  fjoin (n.box b) s fun i => n.y i (g i) (d i)

/-- Cut for the replacement error. -/
def drop (n : Net Λ L) (s : Finset ℕ) (r : Grant Λ) (D : ℝ) : L :=
  sInf (insert n.hi (n.vertical r.b s r.g '' {d | Drops s r.y D d}))

/-- Multi-pair conclusions. -/
structure Paired (n : Net Λ L) (B : Box) (sh : Shape) (rank : L → ℝ) (m : ℝ)
    (p : Pairing Λ) : Prop where
  /-- Rank by box measure. -/
  event_rank ⦃e : Event⦄ : e.Valid B p.s →
    rank n.hi - rank (n.event B p e) = m * B.cell.integral (e.frac (sh.cap p))
  /-- Rank on invariant masks, including masks in a net extended by spectators. -/
  mask ⦃s⦄ : s ⊆ p.s → ∀ ⦃e : Event⦄, e.Valid B s →
    ∀ ⦃w⦄, n.Invariant B sh p s w → ∀ ⦃μ k⦄, n.MaskMass B rank w μ k →
      rank n.hi - rank (n.event B p e ⊔ w) =
        k * ∫ x in B.cell.half, e.frac (sh.cap p) x ∂μ
  /-- Simultaneous rectangle generation using all pairs in s. -/
  generation ⦃s⦄ : s ⊆ p.s → ∀ ⦃e : Event⦄, e.Valid B s →
    ∀ ⦃U : ℕ → Set Λ⦄, (∀ i ∈ s, (U i).Infinite) →
      n.event B p e = n.span p s (fun r =>
        e.Generator B s r ∧ ∀ i ∈ s, r.g i ∈ U i)
  subdivision ⦃t : Test⦄ : t.Valid B p.s →
    ∀ ⦃U d⦄, Budget sh B p t U d →
      n.span p t.s (Allocated B t U d) ≤ n.cone B p t
  replacement ⦃t : Test⦄ : t.Valid B p.s →
    (∀ i ∈ t.s, ∀ x ∈ B.cell.closed, t.price.surplus x ≤ sh.cap p i x.1 / 4) →
    ∀ ⦃r : Grant Λ⦄, r.Valid B t.s → (∀ i ∈ t.s, r.y i ≤ sh.a i / 4) →
      ∀ ⦃D D' : ℝ⦄, 0 < D → D < D' →
        (∀ x ∈ r.b.cell.closed,
          (∑ i ∈ t.s, r.z i) + Real.exp x.1 * D' ≤ t.price.surplus x) →
          n.cone B p t ⊓ n.drop t.s r D ≤ n.rect p t.s r

end Net

/-- Service for the paired cut theorem. Universe order: labels, lattice. -/
class PairedThm : Prop where
  paired {Λ : Type u} {L : Type v} [Infinite Λ] [Lattice L] [IsModularLattice L]
      [InfSet L] [SupSet L] {n : Net Λ L} {B sh rank m p} :
    n.Law B sh rank m p → n.Paired B sh rank m p

theorem Net.Law.paired {Λ : Type u} {L : Type v} [PairedThm.{u,v}]
    [Infinite Λ] [Lattice L] [IsModularLattice L] [InfSet L] [SupSet L]
    {n : Net Λ L} {B sh rank m p} (h : n.Law B sh rank m p) :
    n.Paired B sh rank m p :=
  PairedThm.paired h

end OAI.NumberTheory.BSD.RADCOM.Cones

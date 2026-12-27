module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Call


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Topology
namespace BSD.H.Restrict
open SharedCat P2 P2.Score P2.Primary

structure Plate (u : Ultrafilter ℕ) where
  I : Type
  n : I → ℕ
  v : Ultrafilter I
  tendsto : Tendsto n ↑v ↑u

/-- The cut, length multiplier, and duration zoom at one index. -/
structure Lens (Y : Type) where
  C : Y
  w : ℝ
  w_pos : 0 < w
  Δ : ℝ
  Δ_pos : 0 < Δ

namespace Lens

variable {Y : Type} (R : Lens Y)
  [CompleteLattice Y]

def zoom (g : Score Y) : Score Y := g.scale R.Δ⁻¹

abbrev Piece := Iic R.C

variable [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

/-- Restricted and zoomed score. -/
def sample (g : Score Y) : Score R.Piece := (R.zoom g).restrict R.C

def rank : ℝ := R.w * size R.C

/-- Lower-tail second moment. -/
def loss (g : Score Y) (a : ℝ) : ℝ :=
  R.w * ∫ x, (max (a-x) 0)^2 ∂(R.sample g).law

/-- Cross trace: contribution of first flag up through the threshold
and second flag beyond. -/
def cross (g g' : Score Y) (a t b : ℝ) : ℝ :=
  R.w * ((((R.sample g ⊔ const a) ⊓ const t).trace) +
    (((R.sample g' ⊔ const t) ⊓ const b).shift (-t)).trace)

def reading (g : Score Y) (a b t : ℝ) : ℝ :=
  R.w * (((R.sample g ⊔ const a) ⊓ const b).call t)

end Lens

variable {u : Ultrafilter ℕ}

structure Microscope (Y : ℕ → Type) (p : Plate u) where
  row : ∀ i, Lens (Y (p.n i))

/-- A transport. Here `S` has emitter orientation; `tr` itself
uses primal convention. -/
structure Relay (X : ℕ → Type) [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
    [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)] (u : Ultrafilter ℕ) where
  S : Type
  [lat : CompleteLattice S]
  [met : MetricSpace S]
  [len : LengthLattice S]
  [complete : CompleteSpace S]
  tr : Transport u (fun n => (X n)ᵒᵈ) Sᵒᵈ

attribute [instance] Relay.lat Relay.met Relay.len Relay.complete

variable {p : Plate u} {Y : ℕ → Type} (M : Microscope Y p)
  [∀ n, CompleteLattice (Y n)]

abbrev Microscope.Piece (i) := (M.row i).Piece

/-- Cost bound, after zooming and weighting. -/
def Microscope.CostLE (h : ∀ n, Y n → WithTop ℝ)
    (x : ∀ i, M.Piece i) (B : ℝ) : Prop :=
  ∃ r : p.I → ℝ,
    (∀ i, h (p.n i) (x i) ≤ ((r i * (M.row i).Δ : ℝ) : WithTop ℝ)) ∧
    ∀ d, B < d → ∀ᶠ i in p.v, (M.row i).w * r i < d

variable [∀ n, MetricSpace (Y n)] [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]

/-- Microscopy hypotheses, at primary rank `W`. The primary lattice
has this rank everywhere in the application. `G` lifts arbitrary
scores (bounded will be the only relevant ones); `h` is secondary
cut height, before rescaling. -/
structure Microscope.Sharp (W : ℝ)
    (G : ∀ n, Score (X n) → Score (Y n))
    (h : ∀ n, Y n → WithTop ℝ) : Prop where
  rank : Tendsto (fun i => (M.row i).rank) ↑p.v (𝓝 W)
  cost : M.CostLE h ⊤ 0

  loss : ∀ (f : ∀ n, Score (X n)) (a b : ℝ), a ≤ b →
    (∀ n, const a ≤ f n ∧ f n ≤ const b) →
    Tendsto (fun i => (M.row i).loss (G _ (f (p.n i))) a) ↑p.v (𝓝 0)
  cross : ∀ (f g : ∀ n, Score (X n)) (a t b : ℝ), a ≤ t → t ≤ b →
    (∀ n, const a ≤ f n ∧ f n ≤ const b) →
    (∀ n, const a ≤ g n ∧ g n ≤ const b) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in p.v,
      (M.row i).cross (G _ (f (p.n i))) (G _ (g (p.n i))) a t b ≤
        (f (p.n i) ⊔ g (p.n i)).trace + ε

/-- Call transfer from readings on clipped samples. -/
def Relay.Sees (R : Relay X u) (G : ∀ n, Score (X n) → Score (Y n)) : Prop :=
  ∀ (f : ∀ n, Score (X n)) (a b : ℝ), a ≤ b →
    (∀ n, const a ≤ f n ∧ f n ≤ const b) →
    ∀ t, Tendsto (fun i => (M.row i).reading (G _ (f (p.n i))) a b t) ↑p.v
      (𝓝 ((R.tr.send fun n => (f n).op).op.call t))

end BSD.H.Restrict

end OAI.NumberTheory.BirchSwinnertonDyer

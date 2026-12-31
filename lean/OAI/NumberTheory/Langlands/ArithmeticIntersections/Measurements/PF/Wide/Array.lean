module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Data
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.Quantile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market

/-!
# Arrays of sensors

For the full sensor pricing theorem. A group of sensors here shares an
alphabet, the symbol, and various geometry; one can take singleton groups.
The number field can also be different per group (use finite Galois fields).

Use a single letter score per group (equivalently, sum the letter scores).
Thus there is a single letter subgradient per group. If using multiple sets
of letter scores, of course, subgradients in those scores agree within a group
(the price is constant along equal-and-opposite score perturbations).

See `clusterCost` for the grouped and `plainCost` for the ungrouped charge,
equations measurements:P:exp and P:charge.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Meters
open scoped BigOperators

structure Cluster (N L : Type) where
  I : Type
  J : Type
  W : Type
  X : Type
  [fI : Fintype I]
  [fJ : Fintype J]
  [fW : Fintype W]
  [fX : Fintype X]
  [nJ : Nonempty J]
  [nW : Nonempty W]
  [nX : Nonempty X]
  F : GField
  m : Model I J W
  y : I → X → F
  apt : Apt N
  symbol : L → X
  /-- vertical center -/
  c : ℝ
  /-- letter score -/
  s : X → ℝ

attribute [instance] Cluster.fI Cluster.fJ Cluster.fW Cluster.fX
  Cluster.nJ Cluster.nW Cluster.nX

variable {N L : Type}

namespace Cluster

variable (r : Cluster N L)

structure Valid : Prop where
  model : r.m.Valid
  integral : ∀ i x, IsIntegral ℤ (r.y i x)

/-- Added letter scores and profile intercepts. -/
abbrev Param := (r.X → ℝ) × (r.I → ℝ)

def pair (d x : r.Param) :=
  (∑ i, d.1 i * x.1 i) + ∑ j, d.2 j * x.2 j

structure Weights (d : r.Param) : Prop where
  nonneg : ∀ i, 0 ≤ d.1 i
  sum : ∑ i, d.1 i = 1
  sensitivity : ∀ j, d.2 j ∈ Set.Icc 0 (r.m.exposure j)

structure Move where
  γ : Nat.Primes → ℝ
  c : Nat.Primes → ℝ
  s : Nat.Primes → r.X → ℝ

structure Balanced (E : Finset Nat.Primes) (v : r.Move) : Prop where
  nonneg : ∀ p ∈ E, 0 ≤ v.γ p
  scale : ∑ p ∈ E, v.γ p = E.card
  center : ∑ p ∈ E, v.c p = E.card * r.c
  score : ∀ i, ∑ p ∈ E, v.s p i = E.card * r.s i

abbrev Claim := Disk r.I r.X r.F

/-- Grouped charge. -/
def clusterCost (d : r.Param) (o : r.Claim) : ℝ :=
  ∑ i, (o.G i +
    favg (fun σ => d.2 i * o.D i σ + r.m.A i * Psi.quantile d.1 (o.Y i σ)))

abbrev Logs := r.I → (r.F →+* ℂ) → ℝ

def tailRMS (π : r.X → ℝ) (D : r.Logs) (i : r.I) (σ : r.F →+* ℂ) :=
  Real.sqrt (∑ x, π x * Real.log (max 1 (‖σ (r.y i x)‖ * Real.exp (-D i σ))) ^ 2)

/-- Ungrouped charge (works even with groups). -/
def plainCost (d : r.Param) (active : r.I → Finset r.J) (D : r.Logs) : ℝ :=
  ∑ i, (d.2 i * favg (D i) +
    2 * r.m.A i * (Real.log (5 + 2 * (active i).card) + favg (r.tailRMS d.1 D i)))

/-- Allowed costs. For grouped costs recall the tariff criterion for the
leakage charge in the disk data. -/
inductive Pays (E : Finset Nat.Primes) (v : r.Move) (d : r.Param) : ℝ → Prop where
  | disk (o : r.Claim) : o.Valid r.m r.y E v.γ → Pays E v d (r.clusterCost d o)
  | via (o : r.Claim) (T : r.Logs) : o.Valid r.m r.y E v.γ →
      (∀ i σ, Psi.Bid d.1 (o.Y i σ) (T i σ)) →
      Pays E v d (∑ i, (o.G i + d.2 i * favg (o.D i) + r.m.A i * favg (T i)))
  | plain {active} : r.m.Live active → ∀ D, Pays E v d (r.plainCost d active D)

end Cluster

variable [VerticalSystem] [Nontrivial N] [Finite L]

/-- Centered sensor group, at scale `t`, with added profile intercepts `v`. -/
def listen (B : Samples N) {I J W : Type}
    (a : Apt N) (y : I → L → AlgClosure ℚ) (m : Model I J W) (t : ℝ) (v : I → ℝ) :
    B.Pack L :=
  fun p i => (sense (B.loc p i) a (fun j l => B.emb p i (y j l))
    (fun z => t • m.w z) (fun j q => t * m.f j q + v j)).val

namespace Cluster

variable (r : Cluster N L) (B : Samples N)

def readAt (t c : ℝ) (s : r.X → ℝ) (v : r.I → ℝ) :=
  B.pull r.symbol (B.vert c (listen B r.apt (includeY r.F r.y) r.m t v * B.score 0 id s))

def grow (t : ℝ) := r.readAt B t (t * r.c) (t • r.s) 0

def support (x : r.Param) := r.readAt B 1 r.c (r.s + x.1) x.2

def measure (v : r.Move) : B.Pack L :=
  B.mix fun p => r.readAt B (v.γ p) (v.c p) (v.s p) 0

end Cluster

structure Batch (N L : Type) where
  G : Type
  [finite : Fintype G]
  r : G → Cluster N L

attribute [instance] Batch.finite

namespace Batch

variable (b : Batch N L) (B : Samples N)

abbrev Valid := ∀ g, (b.r g).Valid
abbrev Param := ∀ g, (b.r g).Param
abbrev Moves := ∀ g, (b.r g).Move

def pair (d x : b.Param) := ∑ g, (b.r g).pair (d g) (x g)

abbrev Balanced (E) (v : b.Moves) := ∀ g, (b.r g).Balanced E (v g)

abbrev Pays (E) (v : b.Moves) (d : b.Param) (c : b.G → ℝ) :=
  ∀ g, (b.r g).Pays E (v g) (d g) (c g)

/-- With background, growing. -/
def grow (bg : ℝ → B.Pack L) (t : ℝ) := bg t * ∏ g, (b.r g).grow B t

/-- With background, support (with score and intercept adjustments). -/
def support (bg : B.Pack L) (x : b.Param) := bg * ∏ g, (b.r g).support B (x g)

/-- With background, measured. -/
def measure (bg : B.Pack L) (v : b.Moves) := bg * ∏ g, (b.r g).measure B (v g)

def price (bg : B.Pack L) (x : b.Param) := B.price (b.support B bg x)

open scoped Topology

/-- Local support by a plane at zero perturbation. -/
def Subgrad (bg : B.Pack L) (d : b.Param) : Prop :=
  ∀ᶠ x in 𝓝 (0 : b.Param), b.price B bg 0 + b.pair d x ≤ b.price B bg x

end Batch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

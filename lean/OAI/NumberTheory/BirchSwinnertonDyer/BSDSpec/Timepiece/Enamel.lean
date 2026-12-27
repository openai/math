module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Caliber
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The inertia tower of F_p((ε−1))

Common to the primitive seam recovery and the recognition theorem. We use the actual
Galois group of Q_p throughout and take some primitive compatible system of roots of unity.
To go with this extra layer of structure (the inertia tower), `Cyclotomic` also asks that we prove background field-of-norms facts
about this setting.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece

open Topology

/-- The cyclotomic scale, in valuation units. -/
def depth (p : Nat.Primes) : ℝ := (p : ℕ) / ((p : ℕ) - (1 : ℝ))

/-- Elements of Weil degree k: inducing the p^k power on residue. -/
def Degree {p : Nat.Primes} (g : Gamma p) (k : ℤ) : Prop :=
  ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 →
    ‖g x ^ ((p : ℕ)^(-k).toNat) - x ^ ((p : ℕ)^k.toNat)‖ < 1

/-- The Weil group, ε, F = F_p((ε-1)), L the separable closure inside the tilt,
and J the inertia fixing F. -/
structure Enamel (p : Nat.Primes) extends Caliber p where
  W : Type
  [group : Group W]
  [top : TopologicalSpace W]
  [tgroup : IsTopologicalGroup W]
  [t2 : T2Space W]
  gal : W →ₜ* Gamma p
  degree : W →ₜ* Multiplicative ℤ
  embedding : IsEmbedding fun g => (gal g, (degree g).toAdd)
  range (σ k) : Degree σ k ↔ ∃ g, gal g = σ ∧ (degree g).toAdd = k
  epsilon : T
  primitive (n : ℕ) : IsPrimitiveRoot (coord n epsilon) ((p : ℕ)^n)
  F : Subfield T
  base : F = (Subfield.closure {epsilon}).topologicalClosure
  L : Subfield T
  sep (x) : x ∈ L ↔ IsSeparable F x
  J : Subgroup W
  inertia (g) : g ∈ J ↔ degree g = 1 ∧ gal g • epsilon = epsilon
  [normal : J.Normal]
  [compact : CompactSpace J]
  layer : OpenSubgroup J → Subfield T
  mem (H x) : x ∈ layer H ↔ x ∈ L ∧ ∀ g : J, g ∈ H → gal g • x = x

namespace Enamel

attribute [instance] group top tgroup t2 normal compact

variable {p : Nat.Primes} (E : Enamel p)

/-- Open subgroups of J index the inertia tower contravariantly. -/
abbrev Level := OpenSubgroup E.J

def k (g : E.W) : ℤ := (E.degree g).toAdd

/-- Degree-scaled action. For nonpositive Weil degree k, acts on the separable
closure L as gal followed by (−k)-fold Frobenius. -/
def twist (g : E.W) (x : E.T) : E.T :=
  ((frobeniusEquiv E.T p) ^ (-E.k g)) (E.gal g • x)

/-- The positive generator for the valuation on L_H. -/
def h (H : E.Level) : ℝ := depth p / H.toSubgroup.index

/-- Normalized layer valuation n. -/
def Order (H : E.Level) (n : ℤ) (x : E.T) : Prop :=
  E.v x = ↑(E.h H * n)

/-- Lower break: any parameter can be used. Intended for σ normalizing K and not in K;
in a step K is the smaller subgroup. -/
def Lower (K : E.Level) (σ : E.J) (b : ℕ) : Prop :=
  ∃ t ∈ E.layer K, E.Order K 1 t ∧ E.Order K (b+1) (E.gal σ • t - t)

/-- Cyclic step of prime degree, K normal in H. -/
structure Step (H K : E.Level) : Prop where
  le : K ≤ H
  normal : (K.toSubgroup.subgroupOf H.toSubgroup).Normal
  prime : (K.toSubgroup.relIndex H.toSubgroup).Prime

structure Cyclotomic : Prop where
  depth : E.v (E.epsilon - 1) = ↑(Timepiece.depth p)
  dense : Dense (E.L : Set E.T)
  stable (g : Gamma p) {x} : x ∈ E.F → g • x ∈ E.F
  sepStable (g : Gamma p) {x} : x ∈ E.L → g • x ∈ E.L
  fixes (g : Gamma p) : g • E.epsilon = E.epsilon ↔ ∀ x ∈ E.F, g • x = x
  galois (f : E.L →+* E.L) (hf : ∀ x : E.L, (x : E.T) ∈ E.F → f x = x) :
    ∃! g : Gamma p, ∀ x : E.L, g • (x : E.T) = f x
  smooth {x} (hx : x ∈ E.L) :
    ∀ᶠ g : Gamma p in 𝓝 1, g • E.epsilon = E.epsilon → g • x = x
  /-- Residue compatibility via sharp. -/
  residue {x y : E.T} : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    (‖E.coord 0 x - E.coord 0 y‖ < 1 ↔ ‖x-y‖ < 1)
  /-- Valuations on L_H^× are exactly h_H ℤ. -/
  parameter (H) : ∃ t ∈ E.layer H, E.Order H 1 t
  discrete (H) : ∀ x ∈ E.layer H, x ≠ 0 → ∃ n, E.Order H n x

end Enamel
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece

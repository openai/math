module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ComponentGauge

/-!
# Frame interface

A shutter selecting
the active slot (one distinguished label in the construction). For any
vector of sector durations, a compatible clear piece of tape. To formulate
compatibility, we ask for invariance under endomorphisms preserving all
stable slot cuts; this lets us later assemble the pieces blockwise in
monomials.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L}

abbrev Yard.bolt (Y : Yard B L) := Y.tape 1

structure Shirt (Y : Yard B L) (G : Type) where
  ray : SectorRay B G
  split : Set Nat.Primes
  curtain (I w) : Shutter (Y.bolt.S I w).gen
  fare : ℝ → ℝ

namespace Shirt

open scoped Ac
variable [Coherent B.R] (s : Shirt Y G)

abbrev active (I w) := (s.curtain I w).lit

abbrev g (_s : Shirt Y G) : ℝ := Nat.card G

def mass (I : Box L) := I.mass / s.g

abbrev output (I w) := (Y.bolt.evG I w).push (s.active I w)

structure Clean (v : G → ℝ) (N : ℝ)
    (H : (w : ℝ) → (Y.bolt.T w).Cut) : Prop where
  rank {w} : N ≤ w → rk (H w) = N
  clear {w} : N ≤ w → (Y.bolt.T w).Clear (H w)
  rad {p} : p ∈ s.split → ∀ {u w}, N ≤ u → u ≤ w →
    (Y.bolt.radTG p u w).push (H w) = H u
  invariant {w} : N ≤ w → ∀ e : Mor (Y.bolt.T w).obj (Y.bolt.T w).obj,
    (∀ I, ∀ A : (Y.bolt.S I w).Cut, (∀ i, (Y.axis 1 I w i).Stable A) →
      ((Y.bolt.T w).map _ e).Sends ((Y.bolt.evG I w).push A) ((Y.bolt.evG I w).push A)) →
    ((Y.bolt.T w).map _ e).Sends (H w) (H w)
  transverse {w} (t : Finset (Box L)) :
    (t : Set (Box L)).PairwiseDisjoint (fun I => I.band.region) →
    N + ∑ I ∈ t, s.mass I ≤ w →
    rk (H w ⊔ t.sup (fun I => s.output I w)) = N + ∑ I ∈ t, s.mass I
  deposit {w} (I : Box L) (i) : N ≤ w → ∀ {a b : ℝ}, a ≤ b →
    b - a ≤ I.band.lower * (v i - I.age * logPrime s.ray.r) →
    ((s.ray.v i).reduce a b |>.map (Y.bolt.ev I w)).push
      ((s.ray.v i).canSpec.sp a b _ (s.active I w)) ≤
    (s.ray.v i).canSpec.sp a b _ (H w)

variable [Fintype G]

structure Valid : Prop where
  ray : s.ray.Good
  away {p} : p ∈ s.split → p ≠ s.ray.r
  rank (I w) : rk (s.active I w) = s.mass I
  rational (I w) : (Y.bolt.S I w).Rational (s.active I w)
  external (I w i) : (Y.axis 1 I w i).External (s.curtain I w)
  res {I K} (w) : K ≤ I →
    (Y.bolt.resG I K w).Sends (s.active K w) (s.active I w)
  res_dim {I K} (w) : K ≤ I →
    (Y.bolt.resG I K w).Sends (s.curtain K w).dim (s.curtain I w).dim
  radial (p I) {u w} : u ≤ w →
    (Y.bolt.radSG p I u w).Sends (s.active I w) (s.active I u)
  crossing {p j I K a b} (w) : p ∈ s.split → Cross p j I K a b →
    (Y.bolt.cross p I K w a b).Sends
      (B.P.sp p a b _ (s.active K w)) (B.P.sp p a b _ (s.active I w))
  price (I) {w} : 0 ≤ w →
    -((Y.bolt.S I w).d (s.active I w)).toReal ≤
      s.mass I * I.band.upper * (w + s.fare I.band.len * I.age)
  clearance {v : G → ℝ} {N} : 0 ≤ v → (∑ i, v i) = s.g * N → ∃ H, s.Clean v N H

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Exp

/-!
# Geometric tags

* Archimedean period matrix via loop velocities.
* Tie a Fontaine-period column and an exponential cocycle
  also to a Lie vector, via local division points.

For semiabelian inputs. K in the tests: an embedded finite extension of ℚp.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra

open Abelian Ports Samples

variable {V : Profile} {j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ} {Y : Points ℚ}

/-- Archimedean periods in the Lie basis. -/
def ArchTag (b : Betti V j Y) {n : ℕ} (e : Y.LieBasis n) (P : Matrix (Fin n) V.ι ℂ) : Prop :=
  ∀ i : V.ι, Velocity ℂ (Y.over ℂ) (b.path (Pi.single i 1))
    (Y.lincomb e.b (algebraMap ℚ ℂ) (P.col i))

open Filter Topology

variable {p : Nat.Primes}

/-- Logarithm of y, tested as first-order limit of iterated multiplication
by p (so y will be in the subgroup where those multiples tend to zero).
As with `Velocity`, use an affine probe and test coordinate functions. -/
def Shrinks (p : Nat.Primes) {K : Type} [Field K] [TopologicalSpace K]
    (G : Points K) (y : G.rational) (x : G.Jet) : Prop :=
  G.Tangent x ∧
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (w : G.pts S)
    (e : ℕ → S →ₐ[K] K) (v : S →ₐ[K] DualNumber K),
    (∀ s, Tendsto
      (fun n => (e n s - (v s).fst) / (p.val : K)^n)
      atTop (𝓝 (v s).snd)) ∧
    (∀ᶠ n in atTop, G.map (e n).toRingHom (e n).comp_algebraMap w = p.val ^ n • y) ∧
    G.map v.toRingHom v.comp_algebraMap w = x

/-- Betti matches: a vector c in Tate coordinates describes level-n
torsion points via loop fractions; here those points must be `t n`. -/
def ReadsTate (b : Betti V j Y) (a : Atlas)
    (c : V.ι → ℤ_[p]) (t : ℕ → Y.pts (AlgebraicClosure ℚ_[p])) : Prop :=
  ∀ n, ∃ z : Y.geom,
    Y.map (a.prolong p).toRingHom (Subsingleton.elim _ _) z = t n ∧
    ∀ w : V.ι → ℤ, (∀ i, PadicInt.toZModPow n (c i) = w i) →
      b.path w ((p.val : ℝ)^n)⁻¹ = toComplex j Y z

/-- The exponential of s·d over K matches Kummer on s·x:
after scaling further by N, take a point with the corresponding logarithm,
a compatible division sequence, and a lift `r` in the fundamental exact
sequence whose coboundary matches. -/
def Abroad (b : Betti V j Y) (a : Atlas) (B : Fontaine p (a.zeta p)) (x : Y.Jet)
    (d : V.ι → B.D) {K : Type} [Field K] [TopologicalSpace K] [CharZero K]
    (ι : K →+* PadicAlgCl p) (s : K) : Prop :=
  ∃ (N : ℕ) (y : Y.pts K) (t : ℕ → Y.pts (AlgebraicClosure ℚ_[p])) (r : V.ι → B.D),
    0 < N ∧
    Shrinks p (Y.over K) y (Y.extend (algebraMap ℚ K) (N * s) x) ∧
    t 0 = Y.map ι (Subsingleton.elim _ _) y ∧
    (∀ n, p.val • t (n+1) = t n) ∧
    (∀ i, r i ∈ B.cris ∧ B.φ (r i) = r i ∧ r i + B.ι (ι (N * s)) * d i ∈ B.plus) ∧
    ∀ g : localGal p, (∀ h, g (ι h) = ι h) →
      ∃ c : V.ι → ℤ_[p],
        (diagonal a V B g r - r = fun i => B.scalar (c i)) ∧
        ReadsTate b a c (fun n => Y.map g.toAlgHom.toRingHom (Subsingleton.elim _ _) (t n) - t n)

/-- The exponential column (d,u) goes with the tangent vector x.
Test via Kummer over all finite extensions.

Use with j the archimedean embedding of a. -/
def KummerTag (b : Betti V j Y) (a : Atlas) (B : Fontaine p (a.zeta p)) (x : Y.Jet)
    (d : V.ι → B.D) (u : localGal p → V.ι → ℚ_[p]) : Prop :=
  ExpColumn a V B d u ∧
  (∀ i, B.t * d i ∈ B.plus) ∧
  Y.Tangent x ∧
  ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K →
    ∀ s : K, Abroad b a B x d (algebraMap K _) s

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra

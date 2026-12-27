module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Exp
public import Mathlib.Topology.ContinuousMap.Algebra


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury

open Abelian CategoryTheory

/-! ## Bounded lifts -/

/-- Evaluate a plot (a point over a ring of continuous functions). -/
def readPlot (X : Points ℚ) (p : Nat.Primes) {Z : Type} [TopologicalSpace Z]
    (x : X.pt ((algebraMap ℚ_[p] C(Z, ℚ_[p])).comp (algebraMap ℚ ℚ_[p]))) (z : Z) :
    X.pts ℚ_[p] :=
  X.map (ContinuousMap.evalAlgHom ℚ_[p] ℚ_[p] z).toRingHom (by rfl) x

/-- Topology on local points, tested via affine probes. -/
@[instance_reducible]
def pointTopology (X : Points ℚ) (p : Nat.Primes) : TopologicalSpace (X.pts ℚ_[p]) where
  IsOpen U := ∀ (Z : Type) [TopologicalSpace Z] (x), IsOpen (readPlot X p (Z := Z) x ⁻¹' U)
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter _ _ h k := fun _ _ x => (h _ x).inter (k _ x)
  isOpen_sUnion s h := fun _ _ x => by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun u hu => h u hu _ x

/-- Maximal compact surjectivity; also global lifts bounded everywhere finite. -/
def CompactLifts {X A : Points ℚ} (π : X ⟶ A) : Prop :=
  ∃ B : ∀ p : Nat.Primes, AddSubgroup (X.pts ℚ_[p]),
    (∀ p, letI := pointTopology X p
          IsGreatest {H : AddSubgroup (X.pts ℚ_[p]) | IsCompact (H : Set (X.pts ℚ_[p]))} (B p)) ∧
    (∀ p : Nat.Primes, ∀ x : A.pts ℚ_[p], ∃ y ∈ B p, π.app _ y = x) ∧
    (∀ x : A.pts ℚ, ∃ y, π.app _ y = x ∧ ∀ p : Nat.Primes, X.map (algebraMap ℚ ℚ_[p]) rfl y ∈ B p)

/-- Bounded everywhere finite. -/
def Bounded (X : Points ℚ) (x : X.rational) : Prop :=
  ∀ p : Nat.Primes,
    letI := pointTopology X p
    ∃ H : AddSubgroup (X.pts ℚ_[p]), IsCompact (H : Set (X.pts ℚ_[p])) ∧
      X.map (algebraMap ℚ ℚ_[p]) rfl x ∈ H

/-! ## Frame -/

variable {A Y : Points ℚ} {V : Profile} {j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}

/-- The sequence is an extension for the dual points m•Q. -/
def Linked (D : Dual A) (Q : Fin A.rank → D.D) (m : ℕ)
    (ι : torus ℚ (Fin A.rank) ⟶ Y) (π : Y ⟶ A) : Prop :=
  ∃ model hinj hex hsurj,
    let E : Extension A (Fin A.rank) := ⟨Y, model, ι, π, hinj, hex, hsurj⟩
    ∀ i, E.Push (Pi.single i 1) (D.ext (m • Q i))

/-- Kummer reading of a path: z integral; for every level the path
fraction is algebraic, and z(g) at that level is the Galois difference,
read in the given Betti coordinates via loop fractions. -/
def Kummer (b : Betti V j Y) (path : ℝ →+ Y.pts ℂ) (p : Nat.Primes)
    (z : Galois ℚ → V.ι → ℚ_[p]) : Prop :=
  ∃ u : Galois ℚ → V.ι → ℤ_[p], (∀ g i, z g i = u g i) ∧
    ∀ n : ℕ, ∃ x : Y.geom, path ((p.val : ℝ)^n)⁻¹ = toComplex j Y x ∧
      ∀ (g : Galois ℚ) (w : V.ι → ℤ),
        (∀ i, PadicInt.toZModPow n (u g i) = w i) →
        b.path w ((p.val : ℝ)^n)⁻¹ = toComplex j Y (Y.act g x - x)

/-- Number of real components, via the index of doubles. -/
def realIndex (A : Points ℚ) : ℕ :=
  (nsmulAddMonoidHom (α := A.pts ℝ) 2).range.index

def latticePlus (V : Profile) : Submodule ℤ (V.ι → ℤ) :=
  LinearMap.ker (V.conj.mulVecLin - LinearMap.id)

abbrev Ids (X : Arithmetic A) := Fin X.d ⊕ Fin A.rank

/-- Row operation exhibiting the height block with its normalization.
Each new row is the corresponding torus row plus a linear combination
of base rows. -/
def HeightBlock (X : Arithmetic A) (m : ℕ) (P : Matrix (Ids X) (Ids X) ℝ) : Prop :=
  ∃ R : Matrix (Fin A.rank) (Ids X) ℝ,
    (∀ i k, R i (.inr k) = if i = k then 1 else 0) ∧
    (∀ i k, (R * P) i (.inl k) = 0) ∧
    ∀ i k, (R * P) i (.inr k) = -(2 * (m : ℝ)) * X.Z.height (X.Z.P k) (X.Z.Q i)

/-- Period calculation with Bloch markings. X contains
the input arithmetic data for A (MW bases P,Q; Néron Lie basis;
height, local volume data). V and b give the Betti coordinates for Y.
-/
structure Frame (X : Arithmetic A) (b : Betti V j Y)
    (ι : torus ℚ (Fin A.rank) ⟶ Y) (π : Y ⟶ A) where
  -- Bloch extension and lifts
  m : ℕ
  multiplier : 0 < m ∧ Even m
  linked : Linked X.dual X.Z.Q m ι π
  compact : CompactLifts π
  lift : Fin A.rank → Y.rational
  lifts (i) : π.app _ (lift i) = X.Z.P i ∧ Bounded Y (lift i)

  -- Lie basis: lift Néron basis; then d-log basis of torus
  neron (p : Nat.Primes) : ∃ L : FinData X.b ℚ_[p] (integers ℚ_[p]), L.M = 1
  lie : Ids X → Y.Jet
  tangent (i) : Y.Tangent (lie i)
  lie_base (i) : π.app _ (lie (.inl i)) = X.b.b i
  lie_torus (i) : ∃ x : (torus ℚ (Fin A.rank)).Jet,
    (∀ k, (x k).toMul.val = ⟨1, if i = k then 1 else 0⟩) ∧ ι.app _ x = lie (.inr i)

  -- real paths: loop marks (plus basis) and point marks
  path : Ids X → ℝ →+ Y.pts ℂ
  real (i t) : conjugate Y (path i t) = path i t
  loops : ∃ v : Module.Basis (Fin X.d) ℤ (latticePlus V),
    ∀ i, path (.inl i) = b.path (v i)
  points (i) : path (.inr i) 1 = Y.map (algebraMap ℚ ℂ) rfl (2 • lift i)

  -- the two readings
  z (p : Nat.Primes) (i : Ids X) : Galois ℚ → V.ι → ℚ_[p]
  kummer (p i) : Kummer b (path i) p (z p i)
  per : Matrix (Ids X) (Ids X) ℝ
  logs (k) : Velocity ℂ (Y.over ℂ) (path k)
    (∑ i, Y.extend (algebraMap ℚ ℂ) (per i k) (lie i))

  -- period formula
  heights : HeightBlock X m per
  components : realIndex Y = 2 ^ A.rank * realIndex A
  det_ne : per.det ≠ 0
  det : |per.det| = X.Y.period / realIndex A * (2 * (m : ℝ)) ^ A.rank * X.Z.regulator

/-! ## de Rham information -/

open Samples

/-- de Rham: square matrix of independent invariant columns.
At most n columns need poles, and at most simple poles. -/
def Low (a : Atlas) (V : Profile) (p : Nat.Primes) (n : ℕ) : Prop :=
  ∃ (B : Fontaine p (a.zeta p)) (d : Matrix V.ι V.ι B.D),
    d.det ≠ 0 ∧
    (∀ i g, diagonal a V B g (d.col i) = d.col i) ∧
    (∀ i k, B.t * d i k ∈ B.plus) ∧
    ∃ S : Finset V.ι, S.card ≤ n ∧ ∀ k ∉ S, ∀ i, d i k ∈ B.plus

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury

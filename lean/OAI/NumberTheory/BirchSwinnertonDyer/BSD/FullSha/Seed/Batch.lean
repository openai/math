module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram

/-!
# Local switching problem and output
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed

/-- A homogeneous system to cut a finite set on X. -/
structure Batch (X : Surface) (d : ℕ) where
  f : Fin X.g → Poly X.I
  hom i : (f i).IsHomogeneous d

variable {X : Surface} {d : ℕ}

def Batch.roots (b : Batch X d) : Set X.Pt :=
  {x | ∀ i, (b.f i).eval (X.coords x) = 0}

def Batch.Regular (b : Batch X d) (P : Projection X) : Prop :=
  ∀ ⦃x⦄, x ∈ b.roots → ∀ ⦃z⦄, X.Coords x z → (P.π 0).eval z ≠ 0

variable {p : Nat.Primes}

/-- A bounded pair together with control of differences ("Lip").
In use, 0 < t ≤ 1, R ≥ 0. -/
structure PairBound (u : Above p) (t R : ℝ) (a b : Qbar) : Prop where
  left : u.abs a ≤ R
  right : u.abs b ≤ R
  sub : u.abs (a-b) ≤ R*t

/-- High functional vanishing on the marked tube. -/
def TubeZero (u : Above p) (x : X.Pt) (k : ℕ) (f : Poly X.I) : Prop :=
  ∀ y y', X.Close u (p : ℝ)⁻¹ x y → X.Close u (p : ℝ)⁻¹ x y' →
  ∀ z z', X.Normal u y z → X.Normal u y' z' →
  ∀ t, 0 < t → t ≤ 1 → (∀ i, u.abs (z i-z' i) ≤ (p : ℝ)⁻¹*t) →
    PairBound u t ((p : ℝ)⁻¹ ^ k) (f.eval z) (f.eval z')

/-- Degree-d correction space spans, with integral house bound H. -/
def Full (F : Level) {m : ℕ} (x : Fin m → Above p → X.Pt)
    (d k : ℕ) (H : ℝ) : Prop :=
  MvPolynomial.homogeneousSubmodule X.I Qbar d ≤
    Submodule.span Qbar {f : Poly X.I | f.IsHomogeneous d ∧
      Based F.toIntermediateField f ∧ Small H f ∧
      ∀ i u, TubeZero u (x i u) k f}

/-- Inputs to local switching construction. -/
structure Tests (F : Level) {m : ℕ} (x : Fin m → Above p → X.Pt)
    (d k : ℕ) (H : ℝ) (P : Projection X) (q : Nat.Primes) : Prop where
  over : X.K ≤ F
  qm : q ≠ p
  good : X.Good p
  tubes : Tubes X p
  proj : P.Good q
  unram (u : Above q) : u.inertia ≤ Gal F
  kp : 0 < k
  klt : k < p.val
  ample : (m+1) * (k+1) ≤ d
  lower : (d:ℝ) + Real.log p + Real.log q +
    Real.log (Module.finrank ℚ F) + F.logRootDisc + 1 ≤ H
  separate (u : Above p) {i j} (hne : i ≠ j) ⦃r : ℝ⦄ :
    r < 1 → ¬ X.Close u r (x i u) (x j u)
  equivariant (σ : Gal X.K) : σ.val ∈ Gal F →
    ∀ i u, x i (σ.val • u) = X.act σ (x i u)
  full : Full F x d k H

/-- Local switching conclusions. -/
structure Harvest (F : Level) {m : ℕ} (x : Fin m → Above p → X.Pt)
    (b : Batch X d) (k : ℕ) (H : ℝ) (P : Projection X) : Prop where
  based i : Based F.toIntermediateField (b.f i)
  small i : Small H (b.f i)
  regular : b.Regular P
  orbit {T : Set X.Pt} : T ⊆ b.roots → T.Finite → T.Nonempty →
    (∀ σ : Gal X.K, σ.val ∈ Gal F → ∀ y ∈ T, X.act σ y ∈ T) →
    d ^ X.g ≤ T.ncard
  rich : b.roots.Finite → ∀ i (u : Above p),
    k ^ X.g ≤ Set.ncard {y ∈ b.roots | X.Close u (p : ℝ)⁻¹ (x i u) y}

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

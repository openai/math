module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good

/-!
# Point counts

On the neutral component of the special fibre of a Néron model,
for residue-field extensions of all positive degrees.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points

variable {K : Type} [Field K]

open IsLocalRing Filter AlgebraicGeometry

/-- Points with support in the connected component of zero.
Connected component taken on the scheme over the ground field. -/
def Model.neutralPoints {G : Points K} (m : G.Model)
    (k : Type) [Field k] [Algebra K k] : Set (G.pts k) :=
  let support (x : G.pts k) := (m.equiv _ x).left (closedPoint _)
  {x | support x ∈ connectedComponent (support 0)}

variable [NumberField K] (A : Points K)

def HasCount (v : FinitePrime K) (j n : ℕ) : Prop :=
  ∃ (L : FiniteLocal v) (N : Neron (integers L.F) (A.over L.F))
    (m : N.special.Model) (k : Type) (_ : Field k)
    (_ : Algebra (ResidueField (integers L.F)) k),
      Nat.card k = q v ^ j ∧ n = Nat.card (m.neutralPoints k)

/-- For j positive (ordinary count at j = 1). -/
def count (v : FinitePrime K) (j : ℕ) : ℕ :=
  Classical.epsilon (A.HasCount v j)

def normalized (v : FinitePrime K) (j : ℕ) : ℝ :=
  A.count v j / (q v : ℝ) ^ (j * A.dim)

/-- Local shape of the inverse Euler factors. -/
structure CountShape : Prop where
  dimH1 (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (H : H1 A ℓ) :
    Module.finrank ℂ H.V = 2 * A.dim
  coeff (v) : (A.euler v).coeff 0 = 1
  degree (v) : (A.euler v).natDegree ≤ 2 * A.dim
  rational (v) : ∃ P : Polynomial ℚ, A.euler v = P.map (algebraMap ℚ ℂ)
  root (v) : ∀ z ∈ (A.euler v).reverse.roots,
    IsIntegral ℤ z ∧ (‖z‖ = Real.sqrt (q v) ∨ ‖z‖ = 1)
  good_iff (v) : A.Good v ↔ (A.euler v).natDegree = 2 * A.dim
  pure (v) : A.Good v → (A.euler v).natDegree = 2 * A.dim ∧
    ∀ z ∈ (A.euler v).reverse.roots, ‖z‖ = Real.sqrt (q v)

/-- Well-definedness, positivity (thus finiteness), and
local factor formula using reciprocal roots. -/
structure Counted : Prop where
  shape : A.CountShape
  residueCard (v : FinitePrime K) (L : FiniteLocal v) :
    Nat.card (ResidueField (integers L.F)) = q v
  extension (v : FinitePrime K) (L : FiniteLocal v) {j : ℕ} (hj : 0 < j) :
    ∃ (k : Type) (_ : Field k) (_ : Algebra (ResidueField (integers L.F)) k),
      Nat.card k = q v ^ j
  count_eq (v) {j : ℕ} (hj : 0 < j) (n : ℕ) : A.HasCount v j n ↔ n = A.count v j
  count_pos (v) {j : ℕ} (hj : 0 < j) : 0 < A.count v j
  formula (v) {j : ℕ} (hj : 0 < j) :
    (A.normalized v j : ℂ) =
      ((A.euler v).reverse.roots.map fun a : ℂ => 1 - (a / q v) ^ j).prod
  good : ∀ᶠ v in cofinite, A.Good v
  /-- Equally, count the points of any good special fibre (hypotheses as
  in `Good`). -/
  goodCount (v : FinitePrime K) (L : FiniteLocal v)
      (X : Points (integers L.F)) (m : X.Model) (hs : Smooth m.obj.hom)
      (hp : IsProper m.obj.hom) (hav : (X.bc (residue _)).IsAV)
      (η : (X.bc (algebraMap _ L.F)).Hom (A.over L.F))
      (hη : ∀ {S : Type} [CommRing S] (f : L.F →+* S), Function.Bijective (η.app f))
      {j : ℕ} (hj : 0 < j)
      (k : Type) [Field k] [Algebra (ResidueField (integers L.F)) k]
      (hk : Nat.card k = q v ^ j) :
    A.count v j = Nat.card ((X.bc (residue _)).pts k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points

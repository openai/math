module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Num
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles.Cycles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Pole

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric


set_option autoImplicit false

open Abelian Sato Cycles

variable {n : ℕ}

/-- Geometric cycle classes over ℂ or (if b) over the algebraic
numbers. Allow also products by powers of h. Use cohomological PD:
pairing with a complementary wedge gives the cycle's period (use
orientation of the marked torus, not necessarily complex orientation). -/
def geom (X : Patch n) (d : ℕ) (h : Coh n 2) (b : Bool) (j : ℕ) :
    Submodule ℚ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  Submodule.span ℚ {x |
    ∃ k i : ℕ, j = k + i ∧
    ∃ (y : Coh n (2 * i)) (C : Stencil n (2 * (d - i))),
      X.realizes b (d - i) C ∧
      (∀ J, y.val * (wedge J).val = C.periods J • (wedge (m := n) id).val) ∧
      x = h.val ^ k * y.val}

variable {K : Type} [Field K] [Algebra K ℂ] {A : Points K}
  {η : AlgebraicClosure K →ₐ[K] ℂ}
  (M : Mark A η) (v : View) (X : Patch M.n) (h : Coh M.n 2)

/-- Properties needed of an ample class. -/
def Lefschetz : Prop :=
  h.val ^ M.d ≠ 0 ∧ Hodge M h ∧ h ∈ (tateRep M v 1).ρ.invariants

def HC (j : ℕ) : Prop :=
  ∀ x : Coh M.n (2 * j), Hodge M x → x.val ∈ geom X M.d h false j

/-- ℂ-span of classes over K. -/
def arithmetic (j : ℕ) : Submodule ℂ (Coh M.n (2 * j)) :=
  norms (tateRep M v j) {x : Coh M.n (2 * j) | x.val ∈ geom X M.d h true j}

def radical (j : ℕ) : Submodule ℂ (Coh M.n (2 * j)) :=
  Submodule.span ℂ {x | x ∈ arithmetic M v X h j ∧
    ∀ y ∈ arithmetic M v X h (M.d - j), x.val * y.val = 0}

/-- Numerical rank, as rank of intersection pairing. -/
def numericRank (j : ℕ) : ℕ :=
  Module.finrank ℂ (arithmetic M v X h j) - Module.finrank ℂ (radical M v X h j)

def Claim [NumberField K] (F : Frame K) (j : ℕ) : Prop :=
  ∃ B : F.V → Multiset ℂ, ∀ v : View,
    (∀ w, v.ℓ ≠ F.p w → Schur.LocalRoots F w
      ((wedgeRep M v (2 * j)).pull (F.decomp w).subtype) (B w)) ∧
    Log.Valid F.q B j ∧
    Pole.HasPole F.q B j (tateRep M v j).invDim ∧
    ∀ X h, Lefschetz M v h →
      numericRank M v X h j ≤ (tateRep M v j).invDim ∧
      (HC M X h (min j (M.d - j)) →
        numericRank M v X h j = (tateRep M v j).invDim)

def Goal (F : Framing) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (A : Points K), A.IsAV →
    ∀ (η : AlgebraicClosure K →ₐ[K] ℂ) (M : Mark A η), ∀ j ≤ M.d, Claim M (F K) j

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric

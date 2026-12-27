module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Opening


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

open BSDSpec.Abelian

def obstructionValue : AddCircle (1 : ℚ) := ((-1/5 : ℚ) : AddCircle (1 : ℚ))

def obstructionCost (C : Completions ℚ) : PlaceIndex ℚ → AddCircle (1 : ℚ)
  | .inl v => if (C.finite v).p.val = 11 then obstructionValue else 0
  | .inr _ => 0

def Fits {K : Type} [Field K] (x y : ZMod 5 → K) (a : Fin 5 → K) : Prop :=
  a 3 = 1 ∧ ∀ i,
    a 0 + a 1 * x i + a 2 * y i + a 3 * (x i * x i) + a 4 * ((y i + 33)/(x i - 13)) = 0

/-- For any tuple of five distinct affine slots summing to y, with no
vanishing denominator, there are unique coefficients. And with suitable
frames, a₄ is the horizontal ratio (entry in the cyclic algebra). -/
def Entry (c : Case) (h : c.P.E (algebraMap ℚ ℚ)) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let f := algebraMap ℚ K
    let z := c.F.map f rfl c.y
    ∃ s : c.F.pts K → c.P.E f,
      (∀ u, c.P.pt (s u) = (u,z)) ∧
      (∀ (g : K →ₐ[ℚ] K) u, c.P.map g.toRingHom g.comp_algebraMap (s u) =
        s (forward c.F g u)) ∧
      ∀ (U : ZMod 5 → c.F.pts K), Function.Injective U → ∑ i, U i = z →
        ∀ x y : ZMod 5 → K, (∀ i, Coord c.M (U i) (x i) (y i)) → (∀ i, x i ≠ 13) →
          ∃ a, Fits x y a ∧ (∀ b, Fits x y b → b = a) ∧
          ∃ r : Kˣ, a 4 = r ∧
            (c.P.h f).sum z (fun i => s (U i)) = r • c.P.map f rfl h

/-- A rational frame realizing the coefficient, and for each system of
completions an obstruction with the cyclic formula of Hub: charges
−1/5 at 11, zero elsewhere, Cassels–Tate value −1/5.
In particular the locally soluble trace fiber has nonzero class. -/
def Obstruction (c : Case) : Prop :=
  ∃ h, Entry c h ∧
    ∀ C, c.hub.Window C c.P c.y c.y h (obstructionCost C) obstructionValue

def CaseObstruction : Prop :=
  ∃ c : Case, Obstruction c

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

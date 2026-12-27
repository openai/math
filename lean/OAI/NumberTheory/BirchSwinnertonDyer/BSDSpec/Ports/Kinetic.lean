module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test

/-!
# Kinetic stars

We single out analytic restrictions with an explicit Taylor formula
from *static* restrictions alone. Static means taking the coefficient
at zero. For a change of root, the formula uses a binary clock for the
time difference; its bits are projectors localized through restrictions
shrinking the spoke of the former root.

*At fixed objects and given static restrictions*, the whole analytic
functor is unique in our realization, despite bit choices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open CategoryTheory BSDSpec.Laurent

/-- Shrink just the window at `i`. -/
def Test.Shaves (a b : Test) (i : ℕ) : Prop :=
  a.face = b.face ∧ a.root = b.root ∧ b.wind i ≤ a.wind i ∧
    ∀ j, j ≠ i → b.wind j = a.wind j

/-- Closed interval for a binary prefix in ambient `[l,l+1]`. -/
def box (l : ℝ) {n : ℕ} (s : Fin n → Bool) : Set ℝ :=
  let x := l + ∑ i, if s i then (2 ^ (i.val + 1))⁻¹ else 0
  Set.Icc x (x + (2 ^ n)⁻¹)

/-- Cell projector (1st bit indexed 0). -/
def cell {R : Type*} [Ring R] (bit : ℕ → R) {n : ℕ} (s : Fin n → Bool) : R :=
  (List.ofFn (fun i => if s i then bit i.val else 1 - bit i.val)).prod

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} (D : Dock B)

/-- Neutral-delay propagation with bit cost growth 2^(n/16). -/
def BitEstimate {X : D.Obj} (bit : ℕ → End X) : Prop :=
  let d (i : D.ι X) : ℝ := D.depth X i
  ∃ K : ℝ, 0 < K ∧
    B.Weigh (ι := ℕ × D.ι X × D.ι X)
      (X := fun p => D.slot X p.2.1) (Y := fun p => D.slot X p.2.2)
      (fun p => lg p.1 + lg (d p.2.1) + lg (d p.2.2))
      (fun p => Real.log 2 / 16 * p.1 - max (d p.2.1 - d p.2.2) 0 / K)
      (fun p => D.entry (bit p.1).asHom p.2.2 p.2.1 0)

/-- Bit projector controls and clock operator formula. -/
structure Dial {X : D.Obj} (l : ℝ) (bit : ℕ → End X) (τ : End X) : Prop where
  static_bit (n) : D.coeff (bit n).asHom 0 = (bit n).asHom
  idem (n) : bit n * bit n = bit n
  commute (m n) : Commute (bit m) (bit n)
  cost : BitEstimate D bit

  static_time : D.coeff τ.asHom 0 = τ.asHom
  /-- τ = l + ∑ₙ 2^(-n-1) bitₙ, entrywise. -/
  hasSum (y x) :
    HasSum (fun n => ((2 ^ (n+1))⁻¹ : ℂ) • D.entry (bit n).asHom y x 0)
      (D.entry (τ - (l : ℂ) • 1).asHom y x 0)

/-- Clock computing the change-of-root factor on restriction from
`a` to `b`. Suppose `a.root ≠ b.root`. Clock on `b` for the
time at leaf `a.root` minus time at `b.root`. -/
structure Spins (F : Test ⥤ D.Obj) {a b : Test} (h : a ≤ b)
    (l : ℝ) (bit : ℕ → End (F.obj b)) (τ : End (F.obj b)) : Prop
    extends Dial D l bit τ where
  frame : ∀ t, 0 < b.wind a.root t → t ∈ Set.Ico l (l+1)
  through {n} (s : Fin n → Bool) {c} (g : b ≤ c) :
    b.Shaves c a.root →
    (∀ t ∈ box l s, c.wind a.root t = b.wind a.root t) →
      ∃ r, D.coeff (F.map (homOfLE g)) 0 ≫ r = (cell bit s).asHom
  kills {n} (s : Fin n → Bool) {c} (g : b ≤ c) :
    b.Shaves c a.root →
    (∀ t ∈ box l s, c.wind a.root t = 0) →
      (cell bit s).asHom ≫ D.coeff (F.map (homOfLE g)) 0 = 0

  /-- The arrow: static restriction followed by exp(−zτ). -/
  coeff (k) :
    D.coeff (F.map (homOfLE h)) k =
      D.coeff (F.map (homOfLE h)) 0 ≫
        (((-1)^k / k.factorial : ℂ) • (τ^k).asHom)

/-- Analytic twist computed by binary clocks on spokes. -/
structure Kinetic (F : Test ⥤ D.Obj) : Prop where
  fixed {a b : Test} (h : a ≤ b) : a.root = b.root →
    D.coeff (F.map (homOfLE h)) 0 = F.map (homOfLE h)
  moves {a b : Test} (h : a ≤ b) : a.root ≠ b.root →
    ∃ l bit τ, Spins D F h l bit τ

/-- At fixed objects, uniqueness from static restrictions. -/
def Kinetic.Uniqueness : Prop :=
  ∀ (F G : Test ⥤ D.Obj), Kinetic D F → Kinetic D G →
    ∀ e : F.obj = G.obj,
      (∀ {a b} (f : a ⟶ b), D.coeff (F.map f) 0 ≫ eqToHom (congrFun e b) =
        eqToHom (congrFun e a) ≫ D.coeff (G.map f) 0) →
        F = G

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

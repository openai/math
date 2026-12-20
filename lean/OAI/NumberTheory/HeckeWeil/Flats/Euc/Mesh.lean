module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Frame
public import Mathlib.Algebra.Order.BigOperators.Expect

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open scoped BigOperators

/-- Ports numbered below `N`; at most `d` reversible routes. -/
structure Mesh (N d : ℕ) where
  step : Fin d → Fin N → Fin N
  back (i) : Function.Involutive (step i)
  /-- Connected. -/
  walk (x) {P : Fin N → Prop} : P x → (∀ i y, P y → P (step i y)) → ∀ y, P y
  /-- If ports are placed with routes of wire length ≤ 1, some port has mean wire distance ≤ 3 to
  the ports. -/
  center (p : Price ℚ (Fin N)) :
    (∀ i x, p.d x (step i x) ≤ 1) →
    ∃ y, (𝔼 x, p.d y x) ≤ 3

/-- Under flat failure, arbitrarily large power-of-two meshes with arbitrarily small degree
exponent. -/
class MeshAPI : Prop where
  mesh (k : ℕ) (k0 : 0 < k) (fail : ¬Flat k) (r : ℕ) (r0 : 0 < r) (start : ℕ) :
    ∃ e ≥ start, ∃ d : ℕ, d ^ r ≤ 2 ^ e ∧ Nonempty (Mesh (2 ^ e) d)

end OAI.NumberTheory.HeckeWeil.Flats.Euc

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.BadOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Transfer

/-!
# Bad-level phenomena in the Galois action

API for Geo → Spectrum transfer.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Auto

variable {p q : Nat.Primes} {t : Packet p}


namespace H

/-- Nilpotent inertia action on Iwahori vectors. -/
theorem iw_nil (hne : q ≠ p) {x : H t} (hx : FixedAt q (iw q) x)
    {i j : Gq q} (hi : i ∈ Iq q) (hj : j ∈ Iq q) :
    loc q i • (loc q j • x - x) = loc q j • x - x := by
  exact Geo.Transfer.iw_nil hne hx hi hj

/-- Frobenius relation on Iwahori-new vectors. -/
theorem iw_new (hne : q ≠ p) {x : H t} (hx : NewAt q x) :
    fast q (Frob q • x + weyl q • x) = 0 := by
  exact Geo.Transfer.iw_new hne hx

/-- Mazur-style level lowering to old after two Frobenius factors,
tested after an auxiliary away SL-variation. -/
theorem mazur_diff (hne : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) {x : H t}
    (hx : FixedAt q (iw q) x) (he : loc q τ • x = x)
    {l : Nat.Primes} (hl : l ≠ q) {g : GL2 ℤ_[l]} (hg : g.det = 1) :
    ∃ y z, FixedAt q ⊤ y ∧ FixedAt q ⊤ z ∧
      y + weyl q • z = fast q (fast q (hereK l g • x - x)) := by
  exact Geo.Transfer.mazur_diff hne ht hx he hl hg

theorem diamond_sq (hne : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) {x : H t}
    (hx : FixedAt q (proIw q) x) :
    diamond (loc q τ) (delta q τ) (diamond (loc q τ) (delta q τ) x) = 0 := by
  exact Geo.Transfer.diamond_sq ht hne hx

/-- On super vectors: a tame sum relation and a mixed relation with a
nonsplit torus element. We allow a fixed integer-multiple loss. -/
theorem super_relations (t : Packet p) (hne : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) :
    ∃ n, Singer n ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ x : H t, Super q x →
      m • (∑ i ∈ Finset.range (q.val + 1), loc q τ ^ ((q.val - 1) * i) • x) = 0 ∧
      m • (∑ i ∈ Finset.range (q.val ^ 2 - 1), loc q τ ^ i • hereF q n ^ i • x) = 0 := by
  exact Geo.Transfer.super_relations ht hne t

end H
end Auto
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

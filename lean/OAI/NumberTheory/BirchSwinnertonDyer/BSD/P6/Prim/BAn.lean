module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.AAn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Thetas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Series

/-!
# Both Epstein zetas summed over torsion labels
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open Common
open Nat (Primes)

/-- Logarithmic derivatives and twisted critical value. -/
public theorem sum_dtheta [Palette] {d : ℕ} [NeZero d] (hd : gConductor ∣ d)
    (ν : (ZMod d)ˣ →* ℂ) {u : Gauss ℤ} (hu : Mild u)
    (a : Paint d) (ha : gCast _ u = a.val.val)
    (S : Finset Primes) (hS : ∀ q, q ∈ S ↔ q.val ∣ d)
    (loc : Primes → ℂ)
    (hl : ∀ q ∉ S, ∀ v : (ZMod d)ˣ, v.val = (q.val:_) → ν v = loc q) :
    Omega * (∑ b : Paint d, ν (gN b.val) * qbarComplex (dthetaQ u (badge b))) =
      -((gNorm u : ℂ) - gArch u * (ν (gN a.val))⁻¹) * d * refE.twS S loc := by
  exact Prism.sum_impl hd ν hu a ha S hS loc hl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

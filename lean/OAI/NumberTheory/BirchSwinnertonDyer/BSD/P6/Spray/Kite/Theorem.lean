module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Baseline
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Proof

/-!
# The cyclotomic cup at power weights

A comparison on the nose, for each kite separately.
In particular one can compare various prospective cocycles at a fixed
power weight against the **same** comparison element.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

open Sing

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {E : EC ℚ}

/-- Comparing rise edges with Galois discrepancy of Eisenstein cones.

Reductions of the entry `z` calculate, in particular, the **class** of
the pushed edge for the power specialization at `t+1`. Yet this actual
representative also works to certify the discrepancy for any Eisenstein
inputs as in `Ray`. The sign factor is explicit. -/
theorem Kite.power_comparison (k : Kite g) (φ : Pose s E) {t : ℕ} (ht : 0 < t) :
    ∃ z : GalAbs ℚ → Betti (E.pt here) ℤ_[p],
      (∀ j, ∃ y, (k.rise Vista.qq t j).Sends y ∧ ∀ σ,
        bCoeff _ (PadicInt.toZModPow j).toAddMonoidHom (z σ) =
          (φ.feedsLow 0 here).pour _ (y σ)) ∧
      ∀ a b, (family (s.D 0) t).Ray (bean (t+1) g.l.c (k.P 0)) a →
        (family (s.D 0) t).Ray (bean (t+1) g.r.c (s.Q 0)) b →
        (family (s.D 0) t).lantern.Lit (φ.feedsHigh t here) p a b
          (fun σ => bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom
            ((-1:ℤ)^(t*(t+1)/2+t) • z σ)) := by
  exact k.power_comparison_impl φ ht

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Shard.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Detection


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

open BSD.Common BSD.Plate Sing
open Esis Edge Garden Polar
open scoped BSD.Common.Analytic

attribute [local instance] kiteFact

variable {p : Nat.Primes} {s : Stair p} {g : Smoother s} {t : ℕ}

local notation "X₀" => vine (s.D 0) t
local notation "fam" => family (s.D 0) t
local notation "Zp" => ℤ_[p.val]
local notation "qalg" => algebraMap ℚ Qbar

theorem geometric_moment (r : Shard g) (a : (X₀).B here Zp) {A : (X₀).B here ℚ}
    (da : ((X₀).B here Zp).Deg (t+1 : ℕ) a)
    (sa : ∀ k, ((fam).turn k).B here Zp a = (Signed.sign k : ℤ) • a)
    (ga : ∀ σ, (cyc ℚ p σ).val ^ (t+1) • (X₀).gact qalg Zp σ a = a)
    (h : ∀ n, ∃ j, ∃ h : n ≤ j, ∃ d, r.Film j t here d ∧
      bCoeff _ (PadicInt.toZModPow n).toAddMonoidHom a =
        bCoeff _ (ZMod.castHom (pow_dvd_pow p.val h) _).toAddMonoidHom d)
    (hA : (fam).Ray (bean (t+1) g.c (r.P 0)) A) :
    bCoeff _ (algebraMap Zp ℚ_[p.val]).toAddMonoidHom a =
      bCoeff _ (algebraMap ℚ ℚ_[p.val]).toAddMonoidHom A := by
  exact geometric_moment_impl r a da sa ga h hA

theorem ray_zero {D c : ℕ} [Tall D] {P : Tile D} {a}
    (hc : c.Coprime 6) (hp : c • P ≠ 0) (ha : (family D 0).Ray (bean 1 c P) a) :
    a = -(unit c P).B here ℚ ((QP.gmMark here).winding ℚ) := by
  exact ray_zero_impl hc hp ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

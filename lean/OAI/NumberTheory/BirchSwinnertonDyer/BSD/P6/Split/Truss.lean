module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Consts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SouleDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupInvariant
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Branches
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Impl

/-!
Soulé cyclotomic-unit Euler systems with explicit reciprocity:
trivial and Gaussian characters.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

open Common Common.Hodge Brand Patch

/-- Universal Euler lift. -/
public theorem Z_euler {p : Nat.Primes} (d : Bool) (i : Branch p) :
    Nonempty (Euler (S p d) (rep p d) i (Z d i)) := by
  exact Soule.system d i

/-- Augmentation. -/
public theorem Z_constant {p : Nat.Primes} (hp : p.val ≠ 2) (i : Branch p) (g : Γ) :
    PowerSeries.constantCoeff (Z (tint i) i g ()) = z i g := by
  exact Soule.constant hp i g

/-- Archimedean evaluation, trivial character. -/
public theorem eval_archValue_false (t : ℕ) (ht : 2 ≤ t) (he : Even t) :
    ‖(archValue false t : ℝ)‖ =
      2 * ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) t‖ / (2*Real.pi)^t := by
  exact Soule.value_even t ht he

/-- Archimedean evaluation, Gaussian character. -/
public theorem eval_archValue_true (t : ℕ) (ht : 2 ≤ t) (ho : Odd t) :
    ‖(archValue true t : ℝ)‖ =
      2 * ‖DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) t‖ /
        (2*Real.pi)^t := by
  exact Soule.value_odd t ht ho

/-- Explicit reciprocity for the `-t` specialization of `Z`.
Given a period and a cocycle pairing in standard form,
evaluate the local Bloch–Kato exponential pairing. -/
public theorem truss (p : Nat.Primes) (d : Bool) (t : ℕ) (ht : 2 ≤ t)
    {V W : CRep ℚ_[p] (Gp p)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (P : CRep.Pair V W (tateQ ℚ_[p] p 1))
    (x : DR (base p) V) (y : W.Z1) (v : V)
    (hx : x.val = (ramp p d * BDR.t p ^ (-(t:ℤ))) • Periods.pure p V v)
    (hy : ∀ g, (P.map v (y g) : ℚ_[p]) = w p d t ((ratPlace p).loc g)) :
    tateQ.inv p (ratPlace p).prolong.toRingHom
      (P.cup (bkExp (base p) _ (Tangent.mk (base p) _ x)) (.mk y)) = (pValue p d t : ℚ_[p]) := by
  exact Soule.evaluation p d t ht P x y v hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

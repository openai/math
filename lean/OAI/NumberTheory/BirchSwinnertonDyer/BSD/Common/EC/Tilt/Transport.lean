module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CritBK

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt

open P6 Patch Brand _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {A E : EC ℚ} {τ σ : Branch p} (T : Tilt A E τ σ)
variable {y : A.cofShape → ℤ} {y' : E.cofShape → ℤ}
open scoped LocalNorm
open _root_.Matrix Matrix

private lemma read_sum {I : Type} [Fintype I]
    (α X X' k : ℂ) (c r r' : I → ℂ)
    (h : ∀ i, α * (X' * r' i) = k * (X * r i)) :
    α * (X' * ∑ i, c i * r' i) = k * (X * ∑ i, c i * r i) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_left_comm X',mul_left_comm α, h,mul_left_comm _ k,mul_left_comm X]

public lemma kato (L : T.Link y y') {S b z}
    (hz : A.Kato S τ y b z) :
    E.Kato S σ y' (L.k * b) (T.push z) := by
  have rel := T.rel hz.relative
  refine ⟨T.eligible hz.eligible,L.vane,
    mul_ne_zero (Int.cast_ne_zero.mpr L.ne.2) hz.ne,rel,?_⟩
  rw [crit_bk_iff rel.law rel.continuous (continuous_wind σ)]
  intro j f test
  have old := T.test test
  obtain ⟨K,triv,base⟩ := ((test.eventually_triv (continuous_wind σ)).and
    (old.eventually_triv (continuous_wind τ))).exists
  obtain ⟨I,_,c,t,pres⟩ := old.exists_presentation hz.relative.law hz.relative.continuous base
  obtain ⟨r,hr,eq⟩ := T.wire_transport L K (fun g => by
    have h := base g
    rw [pre_wind,triv,mul_one] at h
    exact_mod_cast h)
  refine ⟨K,triv,I,inferInstance,c,fun i => r (t i),?_,fun g => ?_⟩
  · intro g i
    change ∀ g i, f (T.f (z (K.res g) i)) = _ at pres
    simp only [push,P,hr,mulVec,dotProduct,castInt_apply,Function.comp_apply,map_sum,
      map_mul,map_intCast,pres,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm _ (c _)]
  have ne : (T.α ((ratPlace p).loc g) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr
    (((Group.isUnit _).map T.α).ne_zero)
  apply mul_left_cancel₀ ne
  rw [read_sum _ _ _ _ _ _ _ (fun u => eq (t u) j g),hz.crit.value old base pres g,
    T.tw,T.pre_wind,PadicInt.coe_mul,PadicInt.coe_intCast,map_mul,map_intCast]
  rcases T.alpha ((ratPlace p).loc g) with h|h <;> simp [h,mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt

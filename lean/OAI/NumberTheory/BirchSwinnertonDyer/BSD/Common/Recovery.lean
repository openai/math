module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactFin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS.BaselineImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS.Mu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTLocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTSecond

/-!
# Arithmetic lemmas for recovery via the comparison in degree two
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory CRep Function
variable {S : Finset Nat.Primes}

namespace muS
attribute [local instance 1101] Pi.module

lemma surjective_toCompactFin_one {n : ℕ} (hn : SupportedOn S n) (r : Ref ℚ) :
    Surjective ((muS ℚ n hn).toCompactFin r 1) := by
  let : NeZero n := ⟨hn.ne_zero⟩
  exact toCompactFin_surjective _ _ _ (surjective_locInfiniteH_one hn r) (injective_locH hn r (principalOut_rat S))

lemma baseline {n : ℕ} (hn : SupportedOn S n) (r : Ref ℚ) :
    Nat.card ((muS ℚ n hn).Hc r 1 ⧸ ((muS ℚ n hn).toCompactFin r 0).range) *
      Nat.card ((muS ℚ n hn).toCompactFin r 1).ker = n ^ S.card := by
  let : NeZero n := ⟨hn.ne_zero⟩
  exact ((muS ℚ n hn).card_toCompactFin r 0 (surjective_locInfiniteH_zero hn r)).trans (card_ker_infinite hn r)

end muS

namespace muRep
variable (K : Type) [Field K] (m n : ℕ) [NeZero n]

def power : muRep K (m*n) ⟶ muRep K n :=
  CRep.Hom.ofAdd {
    toFun x := mk (val x ^ m) (by rw [← pow_mul, pow_val])
    map_zero' := ext (by simp)
    map_add' := fun x y => ext (by simp [mul_pow])
  } (fun g x => ext (by simp)) continuous_of_discreteTopology

lemma val_power (x : muRep K (m*n)) : val (power K m n x) = val x ^ m := rfl

lemma strictSES_power [NeZero m] :
    StrictSES (inclusion K (dvd_mul_right m n)) (power K m n) := by
  apply StrictSES.of_discrete (inclusion_injective ..)
  · intro x
    constructor
    · intro h
      exact ⟨mk (val x) (by rw [← val_power,h,val_zero]), ext (by rw [val_inclusion,val_mk])⟩
    · rintro ⟨y,rfl⟩
      exact ext (by rw [val_power,val_inclusion,pow_val,val_zero])
  · intro x
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (val x) (NeZero.pos m)
    exact ⟨mk y (by rw [pow_mul,hy,pow_val]),ext (by rw [val_power,val_mk,hy])⟩
end muRep

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace muS
variable (K) {m n : ℕ} (h : SupportedOn S (m*n))

def power : muS K (m*n) h ⟶ muS K n (h.of_dvd (dvd_mul_left _ _)) :=
  letI : NeZero n := ⟨(h.of_dvd (dvd_mul_left _ _)).ne_zero⟩
  (muRep.power K m n).descend ..

lemma strictSES_power : StrictSES (inclusion K _ h (dvd_mul_right m n)) (power K h) :=
  letI : NeZero m := ⟨(h.of_dvd (dvd_mul_right _ _)).ne_zero⟩
  letI : NeZero n := ⟨(h.of_dvd (dvd_mul_left _ _)).ne_zero⟩
  have e := muRep.strictSES_power K m n
  ⟨e.injective,e.exact,e.inducing,e.split⟩

lemma killedBy (hn : SupportedOn S n) : KilledBy n (muS K n hn) :=
  muRep.killedBy K n

end muS

namespace CRep

lemma detected_two (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M]
    (r : Ref K) {n : ℕ} (hn : SupportedOn S n) (k : KilledBy n M) (x : M.Hc r 2) (hx : x ≠ 0) :
    ∃ (X : CRep ℤ (GalS K S)), Finite X ∧ DiscreteTopology X ∧ KilledBy n X ∧
      ∃ (f : muS K n hn ⟶ X) (g : X ⟶ M) (e : StrictSES f g), e.δc r 2 x ≠ 0 := by
  exact SecondDuality.detected M r hn k x hx

lemma detected_outside (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M]
    (r : Ref K) {n : ℕ} (hn : SupportedOn S n) (k : KilledBy n M)
    (v : SPlace K S) (x : M.Hc r 2) (hx : x ∉ Set.range (M.toCompactAt r v 1)) :
    ∃ (X : CRep ℤ (GalS K S)), Finite X ∧ DiscreteTopology X ∧ KilledBy n X ∧
      ∃ (f : muS K n hn ⟶ X) (g : X ⟶ M) (e : StrictSES f g),
        e.δc r 2 x ≠ 0 ∧ ∃ s, s ≫ g.loc r v = 𝟙 _ := by
  exact detected_outside_impl M r hn k v x hx

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

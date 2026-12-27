module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseDNoeth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Unit

/-!
# Twisting
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

open Modular.Auto

variable {X : Land} {A B : Box X} (p : Nat.Primes)

theorem StratLisse.tensor (a : A.StratLisse) (b : B.StratLisse) : (A ⊙[p] B).StratLisse :=
  a.imp₂ b fun _ _ x y => x.tensor p y

theorem adic_constant (X : Land) {T : Type} [AddCommGroup T] (h : Cofin p T) :
    Adic p (constant X T) :=
  ⟨fun _ => Cofin.cohom h, (lives_constant ..).lisse.strat⟩

theorem adic_U (X : Land) : Adic p (U p X) :=
  adic_constant p X cofin_pmod

variable {p} (v : X.Inv p) (k : ℤ)

theorem adic_Tate : Adic p (Tate v k) :=
  ⟨unit_cofin p, (lisse_Tate ..).strat⟩

theorem lisse_twist_iff (a : Primary p A) :
    Lisse (twist v k A) ↔ Lisse A := by
  have := isIso_detwist v k a
  exact ⟨fun h => (lisse_iso (detwist ..)).mp ((lisse_Tate ..).tensor p h),
    fun h => (lisse_Tate ..).tensor p h⟩

theorem strat_twist_iff (a : Primary p A) :
    StratLisse (twist v k A) ↔ StratLisse A := by
  have := isIso_detwist v k a
  exact ⟨fun h => (strat_iso (detwist ..)).mp ((lisse_Tate ..).strat.tensor p h),
    fun h => (lisse_Tate ..).strat.tensor p h⟩

theorem adic_twist_iff (a : Primary p A) :
    Adic p (twist v k A) ↔ Adic p A := by
  have := isIso_leftUnitor a
  exact ⟨fun h => ⟨fun x =>
      (h.cofin x).of_surjective (bij_Hmap (leftUnitor p A) x).2,
      (strat_twist_iff v k a).mp h.strat⟩,
    fun h => ⟨fun x => (h.cofin x).of_injective (bij_Hmap (leftUnitor p A) x).1,
      (strat_twist_iff v k a).mpr h.strat⟩⟩

theorem dNoeth_twist_iff (a : Primary p A) :
    DNoeth (twist v k A) ↔ DNoeth A := by
  have := isIso_leftUnitor a
  rw [dNoeth_iff_finite (primary_twist v k A), dNoeth_iff_finite a, strat_twist_iff v k a]
  exact and_congr_left' (forall_congr' fun x =>
    Equiv.finite_iff (Equiv.ofBijective _ (bij_Hmap (leftUnitor p A) x)))

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer

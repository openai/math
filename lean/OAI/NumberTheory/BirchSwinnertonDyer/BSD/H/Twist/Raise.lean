module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Beta

/-!
# Changing the number field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField

namespace Twist

variable {K L M : Type} [Field K] [Field L] [Field M]
variable {R S : Type} [CommRing R] [CommRing S]


variable (f : K →+* L)

def raise (R : Type) [CommRing R] (f : K →+* L) : Twist R K →ₐ[R] Twist R L where
  __ := lift (algebraMap _ _) ((inc R).comp (RingOfIntegers.mapRingHom f))
  commutes' _ := lift_left ..

lemma raise_inc (x : 𝓞 K) :
    raise R f (inc R x) = inc _ (RingOfIntegers.mapRingHom f x) :=
  lift_inc (algebraMap R _) ((inc R).comp (RingOfIntegers.mapRingHom f)) x

lemma raise_id (x : Twist R K) : raise R (.id K) x = x := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => rw [map_smul, raise_inc]; rfl

lemma raise_comp (g : L →+* M) (x : Twist R K) :
    raise R (g.comp f) x = raise R g (raise R f x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x =>
    rw [map_smul, map_smul, map_smul, raise_inc, raise_inc, raise_inc]
    rfl


lemma raise_map (g : R →+* S) (x : Twist R K) :
    raise S f (map g x) = map g (raise R f x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => simp [map_smul', map_inc, raise_inc]

lemma raise_base [Algebra R S] (x : Twist R K) :
    raise S f (base S x) = base S (raise R f x) := raise_map ..

lemma raise_smul [Algebra R S] (r : R) (x : Twist S K) :
    raise S f (r • x) = r • raise S f x := by
  rw [← algebraMap_smul S, map_smul, algebraMap_smul]

lemma raise_left [Algebra R S] (r : R) :
    raise S f (algebraMap _ _ r) = algebraMap _ _ r := by
  rw [IsScalarTower.algebraMap_apply R S, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

lemma raise_mapLinear {T : Type} [CommRing T] [Algebra T R] [Algebra T S]
    (g : R →ₗ[T] S) (x : Twist R K) :
    raise S f (mapLinear g x) = mapLinear g (raise R f x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x =>
    rw [mapLinear_simple, map_smul, raise_inc, map_smul, raise_inc, mapLinear_simple]


variable {p : Nat.Primes} {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
variable (j : ℤ) (τ : L →+* CPlus p)

lemma raise_phi (x : Twist (Font p A) K) :
    raise _ f (phi j x) = phi j (raise _ f x) := raise_map f (Font.phi j).toRingHom x

lemma eval_raise (x : Twist (Font p A) K) :
    eval j τ (raise _ f x) = eval j (τ.comp f) x := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => rw [map_smul, raise_inc, eval_smul, eval_inc, eval_smul, eval_inc]; rfl

open Ink
variable [NumberField K] [NumberField L]

lemma beta_dvd_raise :
    beta j τ ∣ raise _ f (beta j (τ.comp f)) := by
  rw [beta_dvd, eval_raise, eval_beta]

variable [FontFrame p A] {j τ} {x : Twist (Font p A) K} {m : ℕ} {b : ℝ}

lemma Tag.raise (hx : Tag j (τ.comp f) m x) : Tag j τ m (raise _ f x) := by
  have hy := map_dvd (Twist.raise _ f) hx
  rw [map_pow, raise_base] at hy
  exact dvd_trans (pow_dvd_pow_of_dvd (map_dvd _ (beta_dvd_raise ..)) m) hy

lemma Tint.raise (hx : Tint j (τ.comp f) m b x) : Tint j τ m b (raise _ f x) := by
  obtain ⟨y,h⟩ := hx
  exact ⟨Twist.raise _ f y,by rw [← raise_smul, ← map_sub]; exact h.raise f⟩

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic.Flame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic.Wick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Count

/-!
# Picard matching implies degree-one cancellation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic

open CategoryTheory Limits AlgebraicGeometry
open BSDSpec.Abelian (Galois)
open BSDSpec.Tariff Match
open BSDSpec.Moon.Coh

variable {K : Type} [Field K] {X Y : Scheme.{0}}

open scoped BSDSpec.Abelian
open Moon Screen
open BSDSpec.Abelian.Etale (base)

structure Spiral (K : Type) [Field K] (ℓ : Nat.Primes) where
  z (n : ℕ) : (AlgebraicClosure K)ˣ
  prim (n : ℕ) : IsPrimitiveRoot (z n : AlgebraicClosure K) (ℓ.val^n)
  chain (n : ℕ) : z (n+1)^ℓ.val = z n
  t : Galois K → ℕ → ℕ
  turn (σ : Galois K) (n : ℕ) :
    (Units.map σ.toAlgHom.toRingHom.toMonoidHom (z n))^(t σ n) = z n

namespace Spiral

variable (K) (ℓ : Nat.Primes)

lemma exists_spiral [CharZero K] : Nonempty (Spiral K ℓ) := by
  let R (n : ℕ) := {x : AlgebraicClosure K // IsPrimitiveRoot x (ℓ.val^n)}
  have lift (n : ℕ) (x : R n) : ∃ y : R (n+1), y.val^ℓ.val = x.val := by
    cases n with
    | zero =>
      obtain ⟨y,hy⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) ℓ.val
      have hx : x.val = 1 := by simpa using x.property.pow_eq_one
      exact ⟨⟨y,by simpa⟩, hy.pow_eq_one.trans hx.symm⟩
    | succ n =>
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x.val ℓ.property.pos
      have ho : orderOf y = ℓ.val^(n+1+1) := by
        apply orderOf_eq_prime_pow
        · rw [pow_succ', pow_mul, hy]
          exact x.property.pow_ne_one_of_pos_of_lt (NeZero.ne _)
            (pow_lt_pow_right₀ ℓ.property.one_lt (Nat.lt_succ_self n))
        · rw [pow_succ', pow_mul, hy]
          exact x.property.pow_eq_one
      exact ⟨⟨y, ho ▸ IsPrimitiveRoot.orderOf y⟩, hy⟩
  choose succ hsucc using lift
  let a := Nat.rec (motive := R) ⟨1, by simp⟩ succ
  choose t _ ht using fun (σ : Galois K) (n : ℕ) =>
    ((a n).property.map_of_injective σ.injective).eq_pow_of_pow_eq_one (a n).property.pow_eq_one
  exact ⟨⟨fun n => ((a n).property.isUnit (NeZero.ne _)).unit, fun n => (a n).property,
    fun n => Units.ext (hsucc n (a n)), t, fun σ n => Units.ext (ht σ n)⟩⟩

end Spiral

variable (f : X ⟶ Spec (.of K))

lemma galois_iso (σ : Galois K) : IsIso (galois f σ) := by
  have : IsIso (CommRingCat.ofHom σ.toAlgHom.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr σ.bijective
  unfold galois
  infer_instance

variable [Countable (AlgebraicClosure K)] [IsProper f]

abbrev post := (spec (AlgebraicClosure K)).over (pullback.snd f (base K))

def mast : post f ⟶ spec (AlgebraicClosure K) :=
  Land.arrow (pullback.snd f (base K))

lemma mast_spec : (mast f).scm = pullback.snd f (base K) :=
  Land.arrow_scm _

def wheel (σ : Galois K) : Slide (post f) where
  f := Land.arrow (galois f σ)
  et := by
    have := galois_iso f σ
    unfold Et
    rw [Land.arrow_scm]
    infer_instance

lemma wheel_spec (σ : Galois K) : (wheel f σ).f.scm = galois f σ :=
  Land.arrow_scm _

lemma wheel_mast (σ : Galois K) :
    (wheel f σ).f ≫ mast f = mast f ≫ specMap σ.toAlgHom.toRingHom := by
  apply Land.arrow_ext
  rw [Land.comp_scm, Land.comp_scm, wheel_spec, mast_spec, specMap_scm]
  exact pullback.lift_snd ..

local instance : IsProper (mast f).scm := by rw [mast_spec]; infer_instance

variable [CharZero K] [IsIntegral (geo f)] {ℓ : Nat.Primes}

local instance : IsIntegral (post f).scm := ‹IsIntegral (geo f)›

def flame (s : Spiral K ℓ) : Flame f ℓ s.t where
  ray n := (wick (mast f) (s.prim n)).spark
  inj n := (wick (mast f) (s.prim n)).root_kummer.1
  image n := (wick (mast f) (s.prim n)).root_kummer.2
  lower n x :=
    (wick (mast f) (s.prim n)).spark_reduce (wick (mast f) (s.prim (n+1)))
      (pow_dvd_pow ℓ.val n.le_succ) ℓ.val (by
        dsimp only [wick]
        rw [← gas_pow, ← map_pow, s.chain]) x
  spin σ n x := by
    rw [← wheel_spec]
    exact (wick (mast f) (s.prim n)).spark_slide (wheel f σ) (s.t σ n) (by
      dsimp only [wick]
      rw [res_const, wheel_mast, twist_const, ← gas_pow, ← map_pow, s.turn]) x

variable {f}
variable {g : Y ⟶ Spec (.of K)} [IsProper g] [IsIntegral (geo g)]

open BSDSpec.Trace BSDSpec.Moon

/-- If the varieties are parallel (Picard matching), degree-one
representations coincide. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Parallel.transport (h : Parallel f g)
    [Algebra ℚ_[ℓ] ℂ] {V : Rho (Galois K)}
    (hv : Computes g 1 ℓ V) : Computes f 1 ℓ V := by
  obtain ⟨s⟩ := Spiral.exists_spiral K ℓ
  exact (flame f s).transport (flame g s) h hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic

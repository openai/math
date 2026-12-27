module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Farey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Swivel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Cardinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane

/-!
# Selections from cusp values

Farey pairing, minimum width (conductor), Fourier nonvanishing.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

public theorem Band.wide {E : EC ℚ} {R D : ℕ} [NeZero D] (b : Band E.conductor R D) : 4 ≤ D :=
  (by decide : 4 ≤ 5).trans ((five E).trans (Nat.le_of_dvd (NeZero.pos _) b.base))

variable {E : EC ℚ} {R : ℕ} [NeZero R]

omit [NeZero R] in
lemma Pin.per_stroke (c : Pin E) (a : ZMod R) :
    E.perZ (c.strokeVec a) = -c.purl (E.bob (a.val / R : ℚ)) :=
  c.shockVec_per _

lemma Pin.stroke_sign (c : Pin E) (a : ZMod R) :
    E.cof.conj *ᵥ c.strokeVec a = c.strokeVec (-a) := by
  apply E.perZ_injective
  rw [GS.perZ_cof_conj, c.per_stroke, c.per_stroke,
    E.bob_val (-(a.val : ℤ)) (-a) (by simp),
    Int.cast_neg, Int.cast_natCast, neg_div, E.bob_reflect,
    smul_neg, Pin.purl_apply, GS.smul_smul_lie, GS.smul_lieExtend]
  rfl

/-- The displacement vector Δ for a test character. -/
def Pin.splash (c : Pin E) (χ : DirichletCharacter ℂ R) : E.cofShape → ℂ :=
  ∑ a : (ZMod R)ˣ, χ a • ((Int.castRingHom ℂ) ∘ c.strokeVec a.val)

lemma conj_cast (x : E.cofShape → ℤ) :
    E.cof.conj.castInt ℂ *ᵥ ((Int.castRingHom ℂ) ∘ x) =
      Int.castRingHom ℂ ∘ (E.cof.conj *ᵥ x) :=
  funext fun i => ((Int.castRingHom ℂ).map_mulVec _ x i).symm

variable {χ : DirichletCharacter ℂ R}

lemma Pin.splash_sign (c : Pin E) :
    E.cof.conj.castInt ℂ *ᵥ c.splash χ = χ (-1) • c.splash χ := by
  rw [Pin.splash, mulVec_sum, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (-1)) _ _ fun a => ?_
  rw [show Equiv.mulLeft (-1) a = -1 * a from rfl, Units.val_mul, Units.val_neg, Units.val_one,
    mulVec_smul, conj_cast, c.stroke_sign, smul_smul, map_mul, neg_one_mul, neg_neg]

lemma Pin.splash_ne (c : Pin E) (hp : χ.IsPrimitive) (hn : E.hue χ⁻¹ 1 ≠ 0) :
    c.splash χ ≠ 0 := by
  have per (x) : E.per (Int.castRingHom ℂ ∘ x) = E.perZ x :=
    (E.emptyMotive.perZ_eq x).symm
  have g : gaussSum χ ZMod.stdAddChar ≠ 0 :=
    left_ne_zero_of_mul (show _ * _ ≠ 0 by rw [EC.gauss_swipe hp 1, map_one]; exact one_ne_zero)
  intro h
  have e := congrArg E.per h
  simp only [Pin.splash, map_sum, map_smul, map_zero, per, Pin.per_stroke,
    smul_neg] at e
  simp only [← map_smul, smul_eq_mul] at e
  rw [Finset.sum_neg_distrib, neg_eq_zero, ← map_sum, ← E.hue_one_gauss hp,
    Pin.purl_apply] at e
  have v : E.lieExtend ℂ c.v ≠ 0 := fun hz =>
    c.nonzero (E.lieExtend_injective ℂ (hz.trans (map_zero _).symm))
  exact smul_ne_zero (mul_ne_zero g hn) v e

/-- Nondegeneracy between opposite eigenlines. -/
lemma opposite {x y : E.cofShape → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    {a b : ℂ} (ha : E.cof.conj.castInt ℂ *ᵥ x = a • x) (hb : E.cof.conj.castInt ℂ *ᵥ y = b • y)
    (hne : a ≠ b) : E.brace x y ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let z := -(E.luff.castInt ℂ *ᵥ Pi.single i 1)
  have hz : E.brace x z = x i := by
    have hsq : E.luff.castInt ℂ * E.luff.castInt ℂ = -1 := by
      simpa using congrArg (Matrix.castInt ℂ) E.luff_mul_self
    unfold z
    rw [EC.brace, mulVec_neg, mulVec_mulVec, hsq, neg_mulVec, one_mulVec]
    simp
  have hxy := E.brace_triangle x z y
  rw [h, zero_smul, add_zero, hz] at hxy
  have e := congrArg ((E.cof.conj.castInt ℂ *ᵥ ·)) hxy
  rw [mulVec_smul, mulVec_smul, hb, ha, smul_comm, smul_comm (E.brace y z),
    ← hxy] at e
  exact hne (smul_left_injective ℂ (smul_ne_zero hi hy) e.symm)

lemma Comb.spray_ne (c : Comb E) (hp : χ.IsPrimitive) (hn : E.hue χ⁻¹ 1 ≠ 0)
    (hs : χ (-1) = c.η) :
    ∑ a : (ZMod R)ˣ, χ a * c.stroke a.val ≠ 0 := by
  let y := (Int.castRingHom ℂ) ∘ c.y
  have hy : y ≠ 0 := fun h => c.good <| funext fun i => by
    simpa [y] using congrFun h i
  have he : E.cof.conj.castInt ℂ *ᵥ y = (c.e : ℂ) • y := by
    unfold y
    rw [conj_cast, c.law]
    ext; simp
  have hs' : (c.e : ℂ) ≠ χ (-1) := by
    rw [hs, η]
    rcases sq_eq_one_iff.mp c.sign with e | e <;> rw [e] <;> norm_num
  have a := opposite hy (c.splash_ne hp hn) he c.toPin.splash_sign hs'
  refine ne_of_eq_of_ne ?_ a
  rw [EC.brace, Pin.splash, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← c.stroke_pair, ← E.brace_int, E.brace_cast, mulVec_smul, dotProduct_smul]
  rfl

/-- Fourier nonvanishing at all high primitive twists of the good parity. -/
public theorem Comb.flood {E : EC ℚ} (c : Comb E) (p : Primes) :
    ∀ᶠ j : ℕ in atTop,
      ∀ χ : DirichletCharacter ℂ (p.val ^ j), χ.IsPrimitive → χ (-1) = c.η →
        ∑ a : (ZMod (p.val ^ j))ˣ, χ a * c.stroke a.val ≠ 0 := by
  filter_upwards [E.rohrlich_prime p.val] with j hj χ hp hs
  exact c.spray_ne hp (hj _ ((DirichletCharacter.conductor_inv χ).trans hp)) hs

public theorem Comb.spray {E : EC ℚ} (c : Comb E) (p : Primes) :
    ∀ᶠ j : ℕ in atTop, ∃ a : ZMod (p.val ^ j), c.stroke a ≠ 0 := by
  filter_upwards [c.flood p, eventually_ge_atTop 3] with j hj hj'
  obtain ⟨χ, hp, hs⟩ := Rohrlich.exists_primitive p.val j hj' c.η (by exact_mod_cast c.η_sq)
  by_contra! h
  exact hj χ hp hs (by simp [h])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

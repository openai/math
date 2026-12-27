module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.Complex.Basic

/-!
# Quadratic algebra and labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Plate]

attribute [scoped simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one
  QuadraticAlgebra.re_ofNat QuadraticAlgebra.im_ofNat

-- Keep parameters opaque to simp on `gA` and `gB`.
def paramA {R : Type*} [CommRing R] : R := gA
def paramB {R : Type*} [CommRing R] : R := gB

abbrev Gauss (R : Type*) [CommRing R] := QuadraticAlgebra R paramA paramB
abbrev Gd (d : ℕ) := Gauss (ZMod d)
abbrev GLabel (d : ℕ) := (Gd d)ˣ

section general

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

scoped instance [Finite R] : Finite (Gauss R) :=
  .of_equiv _ (QuadraticAlgebra.equivProd ..).symm

scoped instance [Fintype R] : Fintype (Gauss R) :=
  .ofEquiv _ (QuadraticAlgebra.equivProd ..).symm

scoped instance [Countable R] : Countable (Gauss R) :=
  (QuadraticAlgebra.equivProd ..).injective.countable

theorem card_gauss : Nat.card (Gauss R) = Nat.card R ^ 2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd ..), Nat.card_prod, sq]

theorem card_Gd (d : ℕ) : Nat.card (Gd d) = d ^ 2 := by
  rw [card_gauss, Nat.card_zmod]

@[scoped simp high] theorem re_mul (x y : Gauss R) :
    (x * y).re = x.re * y.re + gA * x.im * y.im := rfl

@[scoped simp high] theorem im_mul (x y : Gauss R) :
    (x * y).im = x.re * y.im + x.im * y.re + gB * x.im * y.im := rfl

@[scoped simp high] theorem re_star (x : Gauss R) :
    (star x).re = x.re + gB * x.im := rfl

@[scoped simp high] theorem mk_mul_mk (a b c d : R) :
    (⟨a,b⟩ : Gauss R) * ⟨c,d⟩ =
      ⟨a * c + gA * b * d, a * d + b * c + gB * b * d⟩ := rfl

@[scoped simp high] theorem star_mk (a b : R) :
    star (⟨a,b⟩ : Gauss R) = ⟨a + gB * b, -b⟩ := rfl

theorem gN_formula (z : Gauss R) : z.norm = z.re ^ 2 + gB * z.re * z.im - gA * z.im ^ 2 := by
  simp [QuadraticAlgebra.norm_def, sq, mul_assoc]; rfl

theorem gN_in (z : Gauss R) :
    algebraMap R (Gauss R) z.norm = z * star z :=
  z.algebraMap_norm_eq_mul_star

def gN : (Gauss R)ˣ →* Rˣ := Units.map QuadraticAlgebra.norm

@[simp] theorem val_gN (u : (Gauss R)ˣ) : (gN u).val = u.val.norm := rfl

@[simp] theorem gN_neg (u : (Gauss R)ˣ) : gN (-u) = gN u :=
  Units.ext (QuadraticAlgebra.norm_neg _)

@[simp] theorem gN_star (u : (Gauss R)ˣ) : gN (star u) = gN u :=
  Units.ext (QuadraticAlgebra.norm_star _)

def gTrace : Gauss R →ₗ[R] R where
  toFun z := 2 * z.re + gB * z.im
  map_add' _ _ := by simp [mul_add]; abel
  map_smul' _ _ := by simp; ring

theorem gTrace_apply (z : Gauss R) : gTrace z = 2 * z.re + gB * z.im := rfl

@[simp] theorem gTrace_star (z : Gauss R) : gTrace (star z) = gTrace z := by simp [gTrace_apply]; ring

theorem gTrace_in (z : Gauss R) :
    algebraMap R (Gauss R) (gTrace z) = z + star z := by
  ext <;> simp [gTrace_apply, two_mul, add_assoc]

def gI : Gauss R := ⟨0, 1⟩

@[simp] theorem re_gI : (gI : Gauss R).re = 0 := rfl

@[simp] theorem im_gI : (gI : Gauss R).im = 1 := rfl

theorem star_gI : star (gI : Gauss R) = gB - (gI : Gauss R) := by ext <;> simp

theorem gI_sq : (gI : Gauss R) ^ 2 = gA + gB * (gI : Gauss R) := by ext <;> simp [sq]

theorem re_add_im_gI (z : Gauss R) : z.re • (1 : Gauss R) + z.im • gI = z := by
  ext <;> simp

variable (f : R →+* S)

def gMap : Gauss R →+* Gauss S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp] theorem re_gMap (z : Gauss R) : (gMap f z).re = f z.re := rfl

@[simp] theorem im_gMap (z : Gauss R) : (gMap f z).im = f z.im := rfl

@[simp] theorem gMap_star (z : Gauss R) : gMap f (star z) = star (gMap f z) := by
  ext <;> simp

@[simp] theorem gMap_gI : gMap f gI = gI := by ext <;> simp

@[simp] theorem gMap_smul (a : R) (z : Gauss R) : gMap f (a • z) = f a • gMap f z := by
  ext <;> simp

@[simp] theorem gMap_algebraMap (a : R) :
    gMap f (algebraMap R _ a) = algebraMap S _ (f a) := by ext <;> simp

@[simp] theorem norm_gMap (z : Gauss R) : (gMap f z).norm = f z.norm := by simp [gN_formula]

@[simp] theorem gTrace_gMap (z : Gauss R) : gTrace (gMap f z) = f (gTrace z) := by
  simp [gTrace_apply, map_ofNat]

theorem gMap_injective (hf : Function.Injective f) : Function.Injective (gMap f) :=
  fun _ _ h ↦ QuadraticAlgebra.ext (hf (congrArg QuadraticAlgebra.re h))
    (hf (congrArg QuadraticAlgebra.im h))

theorem gMap_surjective (hf : Function.Surjective f) : Function.Surjective (gMap f) := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  exact ⟨⟨x, y⟩, rfl⟩

def gUnits : (Gauss R)ˣ →* (Gauss S)ˣ := Units.map (gMap f).toMonoidHom

@[simp] theorem val_gUnits (u : (Gauss R)ˣ) : (gUnits f u).val = gMap f u.val := rfl

@[simp] theorem gUnits_neg (u : (Gauss R)ˣ) : gUnits f (-u) = -gUnits f u :=
  Units.ext (map_neg (gMap f) _)

@[simp] theorem gUnits_star (u : (Gauss R)ˣ) : gUnits f (star u) = star (gUnits f u) :=
  Units.ext (gMap_star f _)

@[simp] theorem gN_gUnits (u : (Gauss R)ˣ) :
    gN (gUnits f u) = Units.map f.toMonoidHom (gN u) := Units.ext (norm_gMap f _)

variable (R) in
def gCast : Gauss ℤ →+* Gauss R := gMap (Int.castRingHom R)

@[simp] theorem re_gCast (z : Gauss ℤ) : (gCast R z).re = z.re := rfl

@[simp] theorem im_gCast (z : Gauss ℤ) : (gCast R z).im = z.im := rfl

@[simp] theorem gCast_star (z : Gauss ℤ) : gCast R (star z) = star (gCast R z) := gMap_star ..

@[simp] theorem gCast_gI : gCast R gI = gI := gMap_gI _

@[simp] theorem norm_gCast (z : Gauss ℤ) : (gCast R z).norm = z.norm := norm_gMap ..

@[simp] theorem gMap_cast (z : Gauss ℤ) : gMap f (gCast R z) = gCast S z := by ext <;> simp
end general

def gEmbed : Gauss ℤ →+* Qa where
  toFun z := z.re + z.im * gQa
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp; ring
  map_mul' x y := by simp; linear_combination -x.im * y.im * sq_gQa

theorem gEmbed_apply (z : Gauss ℤ) : gEmbed z = z.re + z.im * gQa := rfl

@[simp] theorem gEmbed_gI : gEmbed gI = gQa := by simp [gEmbed_apply]

@[simp] theorem gEmbed_star (z : Gauss ℤ) : gEmbed (star z) = qbarConj (gEmbed z) := by
  simp [gEmbed_apply, conj_gQa]
  ring

theorem gEmbed_mem (z : Gauss ℤ) : gEmbed z ∈ gField := by
  rw [gEmbed_apply]
  exact add_mem (intCast_mem ..) (mul_mem (intCast_mem ..) gQa_mem)

theorem gEmbed_order (x : Qa) (hx : x ∈ gField) : IsIntegral ℤ x ↔ ∃ z, gEmbed z = x := by
  rw [Plate.order x hx]
  exact ⟨by rintro ⟨a,b,rfl⟩; exact ⟨⟨a,b⟩, rfl⟩,
         by rintro ⟨z,rfl⟩; exact ⟨z.re, z.im, rfl⟩⟩

def gArch : Gauss ℤ →+* ℂ := qbarComplex.toRingHom.comp gEmbed

@[simp] theorem qbarComplex_gEmbed (z : Gauss ℤ) : qbarComplex (gEmbed z) = gArch z := rfl

theorem gArch_apply (z : Gauss ℤ) : gArch z = z.re + z.im * gRoot := by
  rw [← qbarComplex_gEmbed, gEmbed_apply]; simp

@[simp] theorem re_gArch (z : Gauss ℤ) : (gArch z).re = z.re + z.im * gRoot.re := by
  simp [gArch_apply]

@[simp] theorem im_gArch (z : Gauss ℤ) : (gArch z).im = z.im * gRoot.im := by
  simp [gArch_apply]

@[simp] theorem gArch_star (z : Gauss ℤ) : gArch (star z) = (starRingEnd ℂ) (gArch z) := by
  rw [← qbarComplex_gEmbed, gEmbed_star]; simp

@[simp] theorem gArch_gI : gArch gI = gRoot := by simp [gArch_apply]

theorem gArch_injective : Function.Injective gArch := by
  intro x y h
  have h' : x.im = y.im := by
    simpa [mul_left_inj' gRoot_im_pos.ne'] using congrArg Complex.im h
  exact QuadraticAlgebra.ext (by simpa [h'] using congrArg Complex.re h) h'

theorem gEmbed_injective : Function.Injective gEmbed :=
  fun _ _ h => gArch_injective (congrArg qbarComplex h)

theorem norm_sq_gArch (z : Gauss ℤ) : ‖gArch z‖ ^ 2 = z.norm := by
  rw [← Complex.ofReal_inj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_intCast,
    ← Complex.mul_conj, ← gArch_star, ← map_mul, ← gN_in,
    eq_intCast (algebraMap ℤ (Gauss ℤ)), map_intCast]

scoped instance : IsDomain (Gauss ℤ) := gArch_injective.isDomain gArch

@[simp] theorem gArch_eq_zero {z : Gauss ℤ} : gArch z = 0 ↔ z = 0 :=
  map_eq_zero_iff _ gArch_injective

@[simp] theorem gArch_inj {x y : Gauss ℤ} : gArch x = gArch y ↔ x = y :=
  gArch_injective.eq_iff

def gNorm : Gauss ℤ →* ℕ where
  toFun z := z.norm.natAbs
  map_one' := by simp
  map_mul' _ _ := by simp [Int.natAbs_mul]

theorem cast_gNorm (z : Gauss ℤ) : (gNorm z : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (by exact_mod_cast norm_sq_gArch z ▸ sq_nonneg ‖gArch z‖)

theorem gNorm_formula (z : Gauss ℤ) : (gNorm z : ℤ) = z.re ^ 2 + gB * z.re * z.im - gA * z.im ^ 2 := by
  simp [cast_gNorm, gN_formula]

theorem norm_gCast_eq (R : Type*) [CommRing R] (z : Gauss ℤ) :
    (gCast R z).norm = gNorm z := by rw [norm_gCast, ← cast_gNorm, Int.cast_natCast]

theorem gNorm_arch (z : Gauss ℤ) : ‖gArch z‖ ^ 2 = gNorm z := by
  rw [norm_sq_gArch, ← cast_gNorm, Int.cast_natCast]

theorem gNorm_in (z : Gauss ℤ) : (gNorm z : Gauss ℤ) = z * star z := by
  rw [← gN_in, ← cast_gNorm, map_natCast]

@[simp] theorem gNorm_zero : gNorm 0 = 0 := by simp [gNorm]

@[simp] theorem gNorm_eq_zero {z : Gauss ℤ} : gNorm z = 0 ↔ z = 0 := by
  rw [← Nat.cast_inj (R := Gauss ℤ)]
  simp [gNorm_in]

@[simp] theorem gNorm_star (z : Gauss ℤ) : gNorm (star z) = gNorm z := by simp [gNorm]

@[simp] theorem gNorm_neg (z : Gauss ℤ) : gNorm (-z) = gNorm z := by simp [gNorm]

@[simp] theorem gNorm_natCast (n : ℕ) : gNorm n = n ^ 2 := by simp [gNorm, Int.natAbs_pow]

theorem isUnit_iff_gNorm (z : Gauss ℤ) : IsUnit z ↔ gNorm z = 1 := by
  refine ⟨fun h => Nat.isUnit_iff.mp (h.map gNorm), fun h => ?_⟩
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← cast_gNorm, h]
  simp

variable {d D : ℕ}

theorem gCast_mod_surjective (d : ℕ) : Function.Surjective (gCast (ZMod d)) :=
  gMap_surjective _ ZMod.intCast_surjective

@[simp] theorem d_in_Gd (d : ℕ) : (d : Gd d) = 0 := by ext <;> simp

theorem gCast_mod_eq_zero (z : Gauss ℤ) : gCast (ZMod d) z = 0 ↔ (d : Gauss ℤ) ∣ z := by
  refine ⟨?_, ?_⟩
  · simp only [QuadraticAlgebra.ext_iff, re_gCast, im_gCast, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨⟨x, y⟩, by ext <;> simp [hx, hy]⟩
  · rintro ⟨w, rfl⟩
    simp

theorem isUnit_gCast_mod_norm (z : Gauss ℤ) :
    IsUnit (gCast (ZMod d) z) ↔ Nat.Coprime (gNorm z) d := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, norm_gCast_eq, ZMod.isUnit_iff_coprime]

theorem isUnit_gCast_mod (z : Gauss ℤ) :
    IsUnit (gCast (ZMod d) z) ↔ IsCoprime z (d : Gauss ℤ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [isCoprime_zero_right] using h.map (gCast (ZMod d))⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨x, rfl⟩ := gCast_mod_surjective d b
  have : (d : Gauss ℤ) ∣ 1 - z * x := (gCast_mod_eq_zero _).mp (by simp [hb])
  obtain ⟨y, hy⟩ := this
  exact ⟨x, y, by linear_combination -hy⟩

theorem isCoprime_natCast (z : Gauss ℤ) (d : ℕ) :
    IsCoprime z (d : Gauss ℤ) ↔ Nat.Coprime (gNorm z) d := by
  rw [← isUnit_gCast_mod, isUnit_gCast_mod_norm]

omit [Plate] in
private theorem unitsSurj {R S : Type*} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  intro u
  obtain ⟨x, hx⟩ := hf u
  obtain ⟨k, l, hkl, he⟩ : ∃ k l : ℕ, k < l ∧ x ^ k = x ^ l := by
    obtain ⟨k, l, hkl, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ x ^ k)
    exact (lt_or_gt_of_ne hkl).elim (fun h ↦ ⟨_, _, h, he⟩) (fun h ↦ ⟨_, _, h, he.symm⟩)
  let n := l - k - 1
  rw [show l = k + (n + 1) by dsimp [n]; omega, pow_add] at he
  let y := x + (1 - x ^ (n + 1))
  have hy : IsCoprime y x := ⟨1, x ^ n - 1, by dsimp [y]; ring⟩
  have hdy : y ∣ x ^ (k + 1) := ⟨x ^ k, by dsimp [y]; linear_combination -he⟩
  refine ⟨(hy.pow_right.isUnit_of_dvd hdy).unit, Units.ext ?_⟩
  have he' := congrArg f he
  rw [map_mul, map_pow, map_pow, hx] at he'
  have : u.val ^ (n + 1) = 1 :=
    (u.isUnit.pow k).mul_right_inj.mp (by rw [mul_one]; exact he'.symm)
  change f y = _
  simp [y, hx, this]

section

variable (h : d ∣ D)

def gMod : Gd D →+* Gd d := gMap (ZMod.castHom h (ZMod d))

@[simp] theorem gMod_star (z : Gd D) : gMod h (star z) = star (gMod h z) :=
  gMap_star ..

@[simp] theorem gMod_gI : gMod h gI = gI := gMap_gI _

@[simp] theorem gMod_cast (z : Gauss ℤ) :
    gMod h (gCast _ z) = gCast _ z := gMap_cast ..

theorem gMod_surjective : Function.Surjective (gMod h) :=
  gMap_surjective _ (ZMod.ringHom_surjective _)

def dropLabel : GLabel D →* GLabel d :=
  Units.map (gMod h).toMonoidHom

@[simp] theorem val_dropLabel (z : GLabel D) : (dropLabel h z).val = gMod h z.val := rfl

@[simp] theorem dropLabel_neg (z : GLabel D) : dropLabel h (-z) = -dropLabel h z :=
  gUnits_neg ..

@[simp] theorem dropLabel_star (z : GLabel D) :
    dropLabel h (star z) = star (dropLabel h z) :=
  gUnits_star ..

theorem gN_dropLabel (z : GLabel D) :
    gN (dropLabel h z) = Units.map (ZMod.castHom h (ZMod d)).toMonoidHom (gN z) :=
  gN_gUnits ..

end

section

variable (p : Primes) (n : ℕ)

def gRed : Gauss ℤ_[p] →+* Gd (p.val ^ n) := gMap (PadicInt.toZModPow n)

@[simp] theorem gRed_star (z : Gauss ℤ_[p]) : gRed p n (star z) = star (gRed p n z) :=
  gMap_star ..

@[simp] theorem gRed_gI : gRed p n gI = gI := gMap_gI _

@[simp] theorem gRed_cast (z : Gauss ℤ) :
    gRed p n (gCast _ z) = gCast _ z := gMap_cast ..

theorem gRed_surjective : Function.Surjective (gRed p n) :=
  gMap_surjective _ (ZMod.ringHom_surjective _)

def redLabel : (Gauss ℤ_[p])ˣ →* GLabel (p.val ^ n) :=
  Units.map (gRed p n).toMonoidHom

@[simp] theorem val_redLabel (z : (Gauss ℤ_[p])ˣ) : (redLabel p n z).val = gRed p n z.val := rfl

@[simp] theorem redLabel_neg (z : (Gauss ℤ_[p])ˣ) : redLabel p n (-z) = -redLabel p n z :=
  gUnits_neg ..

@[simp] theorem redLabel_star (z : (Gauss ℤ_[p])ˣ) :
    redLabel p n (star z) = star (redLabel p n z) :=
  gUnits_star ..

theorem gN_redLabel (z : (Gauss ℤ_[p])ˣ) :
    gN (redLabel p n z) = Units.map (PadicInt.toZModPow n).toMonoidHom (gN z) :=
  gN_gUnits ..

end

section

variable (p : Primes)

def gRedOne : Gauss ℤ_[p] →+* Gd p := gMap (PadicInt.toZMod (p := p))

@[simp] theorem gRedOne_star (z : Gauss ℤ_[p]) : gRedOne p (star z) = star (gRedOne p z) :=
  gMap_star ..

@[simp] theorem gRedOne_gI : gRedOne p gI = gI := gMap_gI _

@[simp] theorem gRedOne_cast (z : Gauss ℤ) :
    gRedOne p (gCast _ z) = gCast _ z := gMap_cast ..

theorem gRedOne_surjective : Function.Surjective (gRedOne p) :=
  gMap_surjective _ (ZMod.ringHom_surjective _)

def redLabelOne : (Gauss ℤ_[p])ˣ →* GLabel p :=
  Units.map (gRedOne p).toMonoidHom

@[simp] theorem val_redLabelOne (z : (Gauss ℤ_[p])ˣ) : (redLabelOne p z).val = gRedOne p z.val :=
  rfl

@[simp] theorem redLabelOne_neg (z : (Gauss ℤ_[p])ˣ) : redLabelOne p (-z) = -redLabelOne p z :=
  gUnits_neg ..

@[simp] theorem redLabelOne_star (z : (Gauss ℤ_[p])ˣ) :
    redLabelOne p (star z) = star (redLabelOne p z) :=
  gUnits_star ..

theorem gN_redLabelOne (z : (Gauss ℤ_[p])ˣ) :
    gN (redLabelOne p z) = Units.map (PadicInt.toZMod (p := p)).toMonoidHom (gN z) :=
  gN_gUnits ..

end

theorem dropLabel_surjective (h : d ∣ D) [NeZero D] :
    Function.Surjective (dropLabel h) := unitsSurj _ (gMod_surjective _)

theorem isUnit_of_gMod (h : d ∣ D) (hs : ∀ q : Primes, q.val ∣ D → q.val ∣ d)
    (z : Gd D) : IsUnit (gMod h z) → IsUnit z := by
  obtain ⟨x, rfl⟩ := gCast_mod_surjective _ z
  rw [gMod_cast, isUnit_gCast_mod_norm, isUnit_gCast_mod_norm]
  intro hc
  refine Nat.coprime_of_dvd fun q hq ha hb ↦ ?_
  exact hq.ne_one ((hc.of_dvd ha (dvd_refl d)).eq_one_of_dvd (hs ⟨q, hq⟩ hb))

@[simp] theorem gMod_refl (z : Gd d) : gMod (dvd_refl _) z = z := by
  obtain ⟨x, rfl⟩ := gCast_mod_surjective _ z
  simp

@[simp] theorem dropLabel_refl (z : GLabel d) : dropLabel (dvd_refl _) z = z :=
  Units.ext (gMod_refl _)

@[simp] theorem gMod_trans {n : ℕ} (h : d ∣ D) (k : D ∣ n) (z : Gd n) :
    gMod h (gMod k z) = gMod (dvd_trans h k) z := by
  obtain ⟨x, rfl⟩ := gCast_mod_surjective _ z
  simp

@[simp] theorem dropLabel_trans {n : ℕ} (h : d ∣ D) (k : D ∣ n) (z : GLabel n) :
    dropLabel h (dropLabel k z) = dropLabel (dvd_trans h k) z :=
  Units.ext (gMod_trans ..)

variable (p : Primes)

theorem isUnit_gauss_padic_iff (z : Gauss ℤ_[p]) : IsUnit z ↔ IsUnit (gRedOne p z) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit,
    gRedOne, norm_gMap, ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, isUnit_iff_ne_zero]

theorem isUnit_gCast_padic (z : Gauss ℤ) :
    IsUnit (gCast ℤ_[p] z) ↔ IsCoprime z (p.val : Gauss ℤ) := by
  rw [isUnit_gauss_padic_iff, gRedOne_cast, isUnit_gCast_mod]

theorem redLabelOne_surjective : Function.Surjective (redLabelOne p) := by
  intro u
  obtain ⟨z, hz⟩ := gRedOne_surjective p u
  have hz' : IsUnit z := by rw [isUnit_gauss_padic_iff, hz]; exact u.isUnit
  exact ⟨hz'.unit, Units.ext hz⟩

omit [Plate] in
theorem padic_zmod_unique (n : ℕ) (f : ℤ_[p] →+* ZMod (p.val ^ n)) :
    f = PadicInt.toZModPow n := by
  ext x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n x)
  rw [← ha, ← map_intCast f, ← sub_eq_zero, ← map_sub]
  have hd : (p.val : ℤ_[p]) ^ n ∣ x - a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp [ha]
  have := map_dvd f hd
  rwa [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff] at this

omit [Plate] in
theorem padic_zmod_one_unique (f : ℤ_[p] →+* ZMod p) : f = PadicInt.toZMod := by
  have : Subsingleton (ℤ_[p] →+* ZMod (p.val ^ 1)) :=
    ⟨fun x y ↦ (padic_zmod_unique p 1 x).trans (padic_zmod_unique p 1 y).symm⟩
  rw [pow_one] at this
  exact this.allEq _ _

theorem gMod_red {m n : ℕ} (h : p.val ^ m ∣ p.val ^ n) (z : Gauss ℤ_[p]) :
    gMod h (gRed p n z) = gRed p m z :=
  congrArg (fun f ↦ gMap f z)
    (padic_zmod_unique p m ((ZMod.castHom h _).comp (PadicInt.toZModPow n)))

theorem gMod_red_one {n : ℕ} (h : p.val ∣ p.val ^ n) (z : Gauss ℤ_[p]) :
    gMod h (gRed p n z) = gRedOne p z :=
  congrArg (fun f ↦ gMap f z)
    (padic_zmod_one_unique p ((ZMod.castHom h _).comp (PadicInt.toZModPow n)))

theorem dropLabel_red {m n : ℕ} (h : p.val ^ m ∣ p.val ^ n) (z : (Gauss ℤ_[p])ˣ) :
    dropLabel h (redLabel p n z) = redLabel p m z := Units.ext (gMod_red ..)

theorem dropLabel_red_one {n : ℕ} (h : p.val ∣ p.val ^ n) (z : (Gauss ℤ_[p])ˣ) :
    dropLabel h (redLabel p n z) = redLabelOne p z := Units.ext (gMod_red_one ..)

theorem isUnit_gauss_padic_iff_pow {n : ℕ} (hn : n ≠ 0) (z : Gauss ℤ_[p]) :
    IsUnit z ↔ IsUnit (gRed p n z) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  rw [isUnit_gauss_padic_iff, ← gMod_red_one p (dvd_pow_self p.val hn)]
  exact h.map _

theorem redLabel_surjective (n : ℕ) : Function.Surjective (redLabel p n) := by
  intro u
  by_cases hn : n = 0
  · have : Subsingleton (GLabel (p.val ^ n)) := by rw [hn, pow_zero]; infer_instance
    exact ⟨1, Subsingleton.elim ..⟩
  obtain ⟨z, hz⟩ := gRed_surjective p n u
  have hz' : IsUnit z := by rw [isUnit_gauss_padic_iff_pow p hn, hz]; exact u.isUnit
  exact ⟨hz'.unit, Units.ext hz⟩

theorem gRed_ext {z w : Gauss ℤ_[p]} (h : ∀ n, gRed p n z = gRed p n w) : z = w :=
  QuadraticAlgebra.ext
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg QuadraticAlgebra.re (h n))
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg QuadraticAlgebra.im (h n))

theorem redLabel_ext {z w : (Gauss ℤ_[p])ˣ} (h : ∀ n, redLabel p n z = redLabel p n w) :
    z = w := Units.ext (gRed_ext p fun n => congrArg Units.val (h n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

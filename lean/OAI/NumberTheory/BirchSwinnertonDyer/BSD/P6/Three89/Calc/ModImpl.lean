module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Node
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Characters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.DyadCharge

/-!
# Conductors and coefficient twists
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common

namespace Calc

open Nat (Primes)
open Comparator.Elliptic

variable (d : ℤ) (p : Primes)

section coeff
open Polynomial BSDSpec.Elliptic

abbrev red := model d (ZMod p.val)
abbrev size := Nat.card (red d p).toAffine.Point

lemma poly :
    pointPolynomial (model d ℤ) p =
      ((C d).eulerPoly p).map (algebraMap ℤ ℂ) := by
  rw [EC.map_eulerPoly]
  exact point_inflate (W d) (C d).toAV (.refl _) p _ (map_model ..) (minimal d)

lemma good (h : (red d p).Δ ≠ 0) :
    (C d).degree p = 2 ∧ (C d).ap p = p.val + 1 - (size d p : ℤ) := by
  have e := poly d p
  unfold pointPolynomial WeierstrassCurve.baseChange at e
  rw [map_model] at e
  dsimp only at e
  rw [_root_.ite_eq_left h] at e
  have a := congrArg (·.coeff 1) e
  have b := congrArg (·.coeff 2) e
  simp only [coeff_map, EC.eulerPoly, coeff_add, coeff_sub, coeff_C_mul,
    coeff_one, coeff_X, coeff_X_pow] at a b
  simp at a b
  constructor
  · by_contra hn
    rw [EC.detCoeff, _root_.ite_eq_right hn, Int.cast_zero] at b
    exact (show (p.val : ℂ) ≠ 0 by exact_mod_cast p.prop.ne_zero) b
  rw [← neg_sub, neg_inj] at a
  exact_mod_cast a.symm

lemma bad (h : (red d p).Δ = 0) :
    (C d).degree p ≠ 2 ∧ (C d).ap p = p.val - (size d p : ℤ) := by
  have e := poly d p
  unfold pointPolynomial WeierstrassCurve.baseChange at e
  rw [map_model] at e
  dsimp only at e
  rw [_root_.ite_eq_right (not_not_intro h)] at e
  have a := congrArg (·.coeff 1) e
  have b := congrArg (·.coeff 2) e
  simp only [coeff_map, EC.eulerPoly, coeff_add, coeff_sub, coeff_C_mul,
    coeff_one, coeff_X, coeff_X_pow] at a b
  simp at a b
  constructor
  · intro hn
    simp [EC.detCoeff, hn] at b
    exact p.prop.ne_zero (by exact_mod_cast b.symm)
  rw [← neg_sub, neg_inj] at a
  exact_mod_cast a.symm
end coeff

lemma multiplicative (h : (red d p).Δ = 0) (hc : (red d p).c₄ ≠ 0) :
    (C d).degree p = 1 := by
  obtain ⟨f,g⟩ := bad d p h
  have a : (C d).ap p ≠ 0 := by
    rw [g]
    unfold size
    obtain ⟨x,y,s⟩ := Singular.exists_of_bad h
    have e := s.card_points
    rw [Nat.card_eq_fintype_card (α := ZMod p.val), ZMod.card] at e
    by_cases m : ∃ r, Singular.tangent (red d p) x r = 0
    · rw [s.card_multiplicative hc m] at e; omega
    · have : IsEmpty {r // Singular.tangent (red d p) x r = 0} := ⟨fun ⟨r,t⟩ => m ⟨r,t⟩⟩
      simp at e; omega
  have : (C d).degree p ≠ 0 := mt ((C d).ap_of_zero) a
  have := (C d).degree_le p
  omega

lemma prime : Nat.Prime 389 := by decide +kernel

lemma goodE (n : p.val ≠ 389) : (red 1 p).Δ ≠ 0 := by
  have : ¬ p.val ∣ 389 := mt (Nat.prime_dvd_prime_iff_eq p.prop prime).mp n
  simpa [red, Δ_model] using mt (ZMod.natCast_eq_zero_iff _ _).mp this

public lemma ap (n : p.val ≠ 389) :
    E.ap p = p.val + 1 - (Nat.card (model 1 (ZMod p.val)).toAffine.Point : ℤ) :=
  (good 1 p (goodE p n)).2

open WeierstrassCurve

lemma degree389 : E.degree ⟨389,prime⟩ = 1 := by
  apply multiplicative
  · norm_num [red, Δ_model]; decide
  · norm_num [red, model, c₄, b₂, b₄]; decide

public lemma degreeE : E.degree p = if p.val = 389 then 1 else 2 := by
  split_ifs with hp
  · rw [show p = ⟨389, prime⟩ from Subtype.ext hp]
    exact degree389
  · exact (good 1 p (goodE p hp)).1

lemma away (T : EC ℚ) (h : T.degree p = E.degree p) :
    (((389 : ℕ).factorization p) : ℝ) = T.conductorExp p := by
  rw [EC.conductorExp_eq, EC.swan_eq_zero, h, degreeE, prime.factorization]
  · split_ifs with hp
    · rw [hp,Finsupp.single_eq_same]
      norm_num
    · rw [Finsupp.single_eq_of_ne hp]
      norm_num
  · rw [h, degreeE]; split_ifs <;> decide

public lemma conductorE : E.conductor = 389 := by
  symm
  exact EC.HasConductor.eq ⟨prime.pos, fun p => away p _ rfl⟩

local notation "ι" => algebraMap ℚ (AlgebraicClosure ℚ)

open scoped CategoryTheory in
lemma result (a : ℕ) {n : ℕ} [NeZero n] (χ : DirichletCharacter ℤ n)
    (h : E.GeometricTwist (C d) χ) (hχ : χ.IsPrimitive)
    (hn : n = 2^a)
    (price : (C d).conductorExp ⟨2,Nat.prime_two⟩ = 2*a) :
    (E.GeomIsogenous (C d).toGS ∧ Nonempty ((E.bc ι).toGS ≅ ((C d).bc ι).toGS)) ∧
      E.Twist (C d) χ ∧ (C d).conductor = 389 * n^2 := by
  refine ⟨⟨h.geom, by obtain ⟨f,_⟩ := h; exact ⟨f⟩⟩, h.twist hχ (fun q hq => ?_), ?_⟩
  · have : q.val = 2 := (Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two).mp
      (q.prop.dvd_of_dvd_pow (hn ▸ hq))
    rw [degreeE, this]
    rfl
  symm
  refine EC.HasConductor.eq ⟨by rw [hn]; positivity, ?_⟩
  intro q
  rw [hn, ← pow_mul, Nat.factorization_mul prime.ne_zero (by positivity),
    Nat.prime_two.factorization_pow, Finsupp.add_apply]
  by_cases hq : q.val = 2
  · rw [prime.factorization, hq, Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
      show q = ⟨_,Nat.prime_two⟩ from Subtype.ext hq, price]
    push_cast; ring
  · rw [Finsupp.single_eq_of_ne hq, add_zero]
    have nd : ¬ q.val ∣ n := by
      rw [hn]
      exact fun dvd =>
        hq ((Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two).mp (q.prop.dvd_of_dvd_pow dvd))
    exact away q _ (h.away nd).1

open scoped CategoryTheory in
public lemma result₀ :
    (E.GeomIsogenous F0.toGS ∧ Nonempty ((E.bc ι).toGS ≅ (F0.bc ι).toGS)) ∧
      E.Twist F0 ZMod.χ₈' ∧ F0.conductor = 389 * 8^2 :=
  result _ 3 _ geometricTwist₀ primitive₀ rfl (by rw [charge₀]; norm_num)

open scoped CategoryTheory in
public lemma result₁ :
    (E.GeomIsogenous F1.toGS ∧ Nonempty ((E.bc ι).toGS ≅ (F1.bc ι).toGS)) ∧
      E.Twist F1 ZMod.χ₄ ∧ F1.conductor = 389 * 4^2 :=
  result _ 2 _ geometricTwist₁ primitive₁ rfl (by rw [charge₁]; norm_num)

public abbrev fiber := Nat.card (((C d).locAV (ratPlace p)).special.pts (LocalRes (ratPlace p).Completion))

public lemma fiber_eq (h : (model d (ZMod p.val)).Δ ≠ 0) :
    fiber d p = Nat.card (model d (ZMod p.val)).toAffine.Point := by
  change fiber d p = size d p
  obtain ⟨deg, eq⟩ := good d p h
  have ct : ((C d).locAV (ratPlace p)).localTamagawa = 1 := tamagawa d p
  have ev : ((C d).euler (ratPlace p)).eval 1 = fiber d p / (p.val : ℂ) := by
    rw [AV.euler_eval_one, EC.dim_eq_one, pow_one]
    unfold fiber
    rw [AV.card_special, ct, one_mul]
    rfl
  rw [EC.ap, _root_.ite_eq_left deg, ev] at eq
  have e : p.val * (fiber d p / (p.val : ℂ)).re = fiber d p := by
    have ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    rw [← Complex.ofReal_natCast p.val, Complex.div_ofReal_re, Complex.natCast_re]
    field_simp
  rw [e, Int.floor_natCast] at eq
  omega

def Cut (x : ZMod p.val) := (x * (x * (x - 4) - 32) - 16)

lemma count (h : (red (-4) p).Δ ≠ 0) :
    fiber (-4) p = (∑ x : ZMod p.val, Fintype.card {y // y*y = Cut p x}) + 1 := by
  rw [fiber_eq _ p h]
  change size (-4) p = _
  have : (red (-4) p).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
  have eq (x y) : (red (-4) p).toAffine.Equation x y ↔ y*y = Cut p x := by
    simp [Affine.equation_iff, red, model, toAffine]
    unfold Cut
    ring_nf
  unfold size
  let H := {t : ZMod p.val × ZMod p.val // t.2*t.2 = Cut p t.1}
  have e : (red (-4) p).toAffine.Point ≃ Option H :=
    (Affine.pointEquiv _).trans (Equiv.optionCongr ((Equiv.refl _).subtypeEquiv fun _ => eq _ _))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]
  have g : H ≃ (Σ x, {y // y*y = Cut p x}) :=
    ⟨fun ⟨(x,y),h⟩ => ⟨x,y,h⟩, fun ⟨x,y,h⟩ => ⟨(x,y),h⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr g, Fintype.card_sigma]

public lemma counts :
    fiber (-4) ⟨11,by decide⟩ = 8 ∧
    fiber (-4) ⟨23,by decide⟩ = 20 ∧
    fiber (-4) ⟨67,by decide⟩ = 63 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [count]
  all_goals first | rw [red, Δ_model]; decide | decide +kernel

public lemma size23 : Nat.card (model (-4) (ZMod (⟨23,by decide⟩ : Primes).val)).toAffine.Point = 20 :=
  (fiber_eq (-4) ⟨23,by decide⟩ (by rw [Δ_model]; decide)).symm.trans counts.2.1

end Calc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.FrobAPI

/-!
# The vertical range
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex
open PowerSeries Brand
open scoped PowerSeries.WithPiTopology
open Nat (Primes)


variable [Palette] (p : Primes)

private theorem reduced (h : Sound p) {z : Gd p} (hz : IsNilpotent z) : z = 0 := by
  let i := algebraMap (ZMod p) (Gd p)
  have f (x : ZMod p) (e : IsNilpotent (i x)) : x = 0 := by
    obtain ⟨n,en⟩ := e
    exact of_not_not (fun hx => pow_ne_zero n hx (i.injective (by simpa)))
  have k : IsNilpotent (i z.im * gDelta) := by
    rw [← Algebra.smul_def, smul_gDelta]
    exact (Commute.all _ _).isNilpotent_sub hz (hz.map (starRingEnd _))
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (delta_unit h)
  have ez : z.im = 0 := f _ (by simpa only [mul_assoc, hd, mul_one] using (Commute.all _ d).isNilpotent_mul_right k)
  have : z = i z.re := by ext <;> simp [i, ez]
  rw [this] at hz ⊢
  rw [f _ hz, map_zero]

theorem good (h : Sound p) : ¬ p.val ∣ order p := by
  have : CharP (Gd p) p.val := charP_of_injective_ringHom (algebraMap (ZMod p) _).injective _
  intro hd
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' _ hd
  have e : u ^ p.val = 1 := by simpa only [hu] using pow_orderOf_eq_one u
  have g : u = 1 := Units.ext (sub_eq_zero.mp (reduced p h
    ⟨p.val, by rw [sub_pow_char, ← Units.val_pow_eq_pow_val, e, Units.val_one, one_pow, sub_self]⟩))
  rw [g, orderOf_one] at hu
  exact p.prop.ne_one hu.symm

lemma good_unit (h : Sound p) : IsUnit (order p : ℤ_[p]) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    map_natCast, ZMod.natCast_eq_zero_iff]
  exact good p h

abbrev Free := Sound p ∧ p.val ≠ 2

namespace Free

variable {p} (hp : Free p)
include hp

lemma q0_eq : q0 p = p.val := by simp [q0, rad, hp.2]
lemma mult_eq : mult p = order p := by simp [mult, rad, hp.2]

lemma two : IsUnit (2 : ℤ_[p]) := unit_two p hp.2

lemma mult_unit : IsUnit (mult p : ℤ_[p]) := hp.mult_eq ▸ good_unit p hp.1

lemma scaled : (2 * mult p : ℤ_[p]) * amp p = 1 := by
  have h := hp.two.mul hp.mult_unit
  simp only [amp, h, ↓reduceIte]
  exact Ring.mul_inverse_cancel _ h

lemma twoO : IsUnit (2 : O p) := by
  simpa only [map_ofNat] using hp.two.map (algebraMap ℤ_[p] (O p))

lemma delta : IsUnit (gDelta : O p) := by
  rw [isUnit_gauss_padic_iff]
  rw [show gRedOne p gDelta = gDelta from gMap_gDelta _]
  exact delta_unit hp.1

lemma enter_of_red {u : (O p)ˣ} (hu : redLabelOne p u = 1) :
    ∃ z, enter p z = u := by
  apply enter_exists
  rw [hp.q0_eq]
  exact red_dvd p _ (by rw [map_sub, map_one, ← val_redLabelOne, hu]; simp)

lemma unique {u v : (O p)ˣ} (hr : redLabelOne p u = redLabelOne p v)
    (hi : digit p u = digit p v) : u = v := by
  obtain ⟨z,hz⟩ := hp.enter_of_red (u := u/v) (by simp [hr])
  have hm : IsUnit (mult p : O p) := by
    simpa only [map_natCast] using hp.mult_unit.map (algebraMap ℤ_[p] (O p))
  have e := digit_enter p z
  rw [hz, digit_div, hi, sub_self] at e
  have : z = 0 := hm.mul_right_inj.mp (by rw [mul_zero,e])
  exact div_eq_one.mp (hz ▸ (this ▸ enter_zero p))

lemma exists_tame (d : GLabel p) :
    ∃ u, redLabelOne p u = d ∧ digit p u = 0 := by
  have hm : IsUnit (mult p : O p) := by
    simpa only [map_natCast] using hp.mult_unit.map (algebraMap ℤ_[p] (O p))
  obtain ⟨u,rfl⟩ := redLabelOne_surjective p d
  obtain ⟨z,hz⟩ := hm.dvd (a := digit p u)
  exact ⟨u / enter p z, by simp [red_enter], by simp [digit_div, hz]⟩

def lift (hp : Free p) : GLabel p →* (O p)ˣ where
  toFun d := (hp.exists_tame d).choose
  map_one' := hp.unique ((hp.exists_tame _).choose_spec.1.trans (map_one _).symm)
    ((hp.exists_tame _).choose_spec.2.trans (digit_one ..).symm)
  map_mul' _ _ := hp.unique (by simp [(hp.exists_tame _).choose_spec.1])
    (by simp [digit_mul, (hp.exists_tame _).choose_spec.2])

@[simp] lemma red_lift (d) : redLabelOne p (hp.lift d) = d :=
  (hp.exists_tame _).choose_spec.1

@[simp] lemma digit_lift (d) : digit p (hp.lift d) = 0 :=
  (hp.exists_tame _).choose_spec.2

lemma injective : Function.Injective hp.lift :=
  Function.LeftInverse.injective hp.red_lift

lemma lift_order (d) : hp.lift d ^ order p = 1 := by
  rw [← map_pow, show d ^ order p = 1 from pow_card_eq_one', map_one]

@[simp] lemma lift_star (d) : hp.lift (star d) = star (hp.lift d) :=
  hp.unique (by simp)
    (by rw [digit_lift, digit_torsion p Nat.card_pos.ne' (by
      rw [← star_pow, hp.lift_order, star_one])])

@[simp] lemma sail_lift (d) : sail p (hp.lift d) = 1 :=
  sail_torsion p Nat.card_pos.ne' (hp.lift_order _)

lemma square_root {u : (O p)ˣ} (hu : redLabelOne p u = 1) :
    ∃ v, redLabelOne p v = 1 ∧ v * v = u := by
  obtain ⟨z,rfl⟩ := hp.enter_of_red hu
  obtain ⟨x,rfl⟩ := hp.twoO.dvd (a := z)
  exact ⟨enter p x, red_enter .., by rw [two_mul, enter_add]⟩

lemma half_sq {u : (O p)ˣ} (hu : redLabelOne p u = 1) :
    gUnits (glide p) (arc p (sailHalf p (u * u))) = u := by
  change enter p _ = _
  obtain ⟨z,rfl⟩ := hp.enter_of_red hu
  rw [sailHalf, digit_mul, digit_enter, ← two_mul, ← mul_assoc,
    Algebra.smul_def, ← mul_assoc]
  have e : (algebraMap ℤ_[p] (O p)) (amp p) * (2 * mult p) = 1 := by
    rw [mul_comm]
    simpa only [map_mul, map_ofNat, map_natCast, map_one] using congrArg (algebraMap ℤ_[p] (O p)) hp.scaled
  rw [e, one_mul]

lemma glide_sail (u) :
    gUnits (glide p) (sail p u) = u / hp.lift (redLabelOne p u) := by
  obtain ⟨v,hv,e⟩ := hp.square_root (u := u / hp.lift (redLabelOne p u)) (by simp)
  have r := congrArg (sail p) e
  rw [map_div, sail_lift, div_one] at r
  rw [← r, sail_apply, map_mul, hp.half_sq hv, gUnits_star, star_mul,
    hp.half_sq (by simp [hv]), star_star, e]

end Free

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex

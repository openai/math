module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Swivel
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Characters

/-!
# Character sums

Chinese remainder decomposition, Birch–Stevens with symmetry,
and pairing with the conductor-four twist.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Chromatic

open Common Complex Finset DirichletCharacter

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {f : ℚ → ℂ}

def slot (x : ZMod m) : ℚ := x.val / m

lemma tint_cast (h : Function.Periodic f 1) (n : ℤ) :
    f (slot (n : ZMod m)) = f (n / m) := by
  obtain ⟨k,e⟩ : (m:ℤ) ∣ ((n : ZMod m).val:ℤ) - n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; simp)
  have h' : (m:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [slot, show (((n : ZMod m).val:ℕ) : ℚ) / m = n / m + k • (1 : ℚ) by
    have := congrArg (Int.cast (R:=ℚ)) e
    push_cast at this
    rw [sub_eq_iff_eq_add.mp this,zsmul_eq_mul,add_div]
    field_simp
    ring]
  exact h.zsmul k _

lemma tint_neg (h : Function.Periodic f 1) (x : ZMod m) :
    f (slot (-x)) = f (-slot x) := by
  simpa [slot,neg_div] using tint_cast (m:=m) h (-x.val)

def brush (χ : DirichletCharacter ℂ m) (f : ℚ → ℂ) : ℂ :=
  ∑ x, χ x * f (slot x)

lemma brush_units (χ : DirichletCharacter ℂ m) (f : ℚ → ℂ) :
    brush χ f = ∑ u : (ZMod m)ˣ, χ u * f (slot u.val) :=
  (Fintype.sum_of_injective Units.val Units.val_injective _ _
    (fun a ha => by rw [MulChar.map_nonunit _ ha, zero_mul]) (fun _ => rfl)).symm

variable (E : EC ℚ)

lemma period_bob : Function.Periodic (fun x : ℚ => E.bob x) 1 := by
  intro x
  simpa using E.bob_period 1 x

abbrev g (χ : DirichletCharacter ℂ m) := gaussSum χ ZMod.stdAddChar

/-- Birch–Stevens, signed formula from the full one. -/
lemma brush_signed (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) :
    brush χ (fun x => E.bob x + χ (-1) * E.bob (-x:ℚ)) =
      2 * g χ * E.hue χ⁻¹ 1 := by
  have e : g χ * E.hue χ⁻¹ 1 = brush χ (fun x => E.bob x) :=
    (E.hue_one_gauss hp).trans (brush_units χ (fun x => E.bob x)).symm
  rw [mul_assoc,e,two_mul]
  simp only [brush,mul_add,sum_add_distrib, add_right_inj]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by
    rw [Equiv.neg_apply,tint_neg (period_bob E),← mul_assoc,← map_mul,mul_neg_one]

variable (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)

def join : DirichletCharacter ℂ (m*n) :=
  changeLevel (dvd_mul_right m n) χ * changeLevel (dvd_mul_left n m) ψ

lemma join_nat (a : ℕ) : join χ ψ a = χ a * ψ a := by
  by_cases h : IsUnit (a : ZMod (m*n))
  · rw [join,MulChar.mul_apply,← h.unit_spec,
      changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd,h.unit_spec,
      ZMod.cast_natCast,ZMod.cast_natCast] <;> simp
  · rw [MulChar.map_nonunit _ h]
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right, not_and_or] at h
    rcases h with h|h
    · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp h),zero_mul]
    · rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp h),mul_zero]

omit [NeZero m] in
private lemma separate {α β : DirichletCharacter ℂ m} (h : α.conductor.Coprime β.conductor) :
    α.conductor ∣ (α * β).conductor := by
  have e := conductor_mul_dvd_lcm_conductor (α * β) β⁻¹
  rw [mul_inv_cancel_right,conductor_inv] at e
  apply h.dvd_of_dvd_mul_right
  exact e.trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))

lemma join_primitive (h : m.Coprime n) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) :
    (join χ ψ).IsPrimitive := by
  let α := changeLevel (dvd_mul_right m n) χ
  let β := changeLevel (dvd_mul_left n m) ψ
  have a : α.conductor = m := (conductor_changeLevel ..).trans hχ
  have b : β.conductor = n := (conductor_changeLevel ..).trans hψ
  refine Nat.dvd_antisymm (conductor_dvd_level _) ?_
  have hc : α.conductor.Coprime β.conductor := by rwa [a,b]
  change m * n ∣ (α * β).conductor
  refine h.mul_dvd_of_dvd_of_dvd ((dvd_of_eq a.symm).trans (separate hc)) ?_
  rw [mul_comm α β]; exact (dvd_of_eq b.symm).trans (separate hc.symm)

private def tab (a : ZMod m) (b : ZMod n) : ℕ := n * a.val + m * b.val

private lemma tab_bijective (h : m.Coprime n) :
    Function.Bijective (fun p : ZMod m × ZMod n => (tab p.1 p.2 : ZMod (m*n))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
  intro a b e
  have x := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) e
  have y := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) e
  simp only [map_natCast] at x y
  simp [tab] at x y
  exact Prod.ext
    (((ZMod.isUnit_iff_coprime ..).mpr h.symm).mul_right_inj.mp x)
    (((ZMod.isUnit_iff_coprime ..).mpr h).mul_right_inj.mp y)

def turn (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) : ℂ := χ n * ψ m

omit [NeZero m] [NeZero n] in
lemma turn_ne (h : m.Coprime n) : turn χ ψ ≠ 0 :=
  mul_ne_zero (((ZMod.isUnit_iff_coprime ..).mpr h.symm).map χ).ne_zero
    (((ZMod.isUnit_iff_coprime ..).mpr h).map ψ).ne_zero

lemma brush_join (h : m.Coprime n) (hf : Function.Periodic f 1) :
    brush (join χ ψ) f =
      turn χ ψ * ∑ a, χ a * brush ψ (fun y => f (slot a + y)) := by
  rw [brush, ← (Equiv.ofBijective _ (tab_bijective h)).sum_comp,
    Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [brush,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have e : f (slot (tab a b : ZMod (m*n))) = f (slot a + slot b) := by
    have h := tint_cast (m:=m*n) hf (tab a b)
    rw [Int.cast_natCast,Int.cast_natCast] at h
    rw [h,tab,slot,slot]
    congr 1
    have hm : (m:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
    push_cast
    field_simp
  simp only [Equiv.ofBijective_apply,join_nat,e]
  simp [tab,turn]
  ring

open scoped Real
def lamp (x : ℚ) := exp (2*π*I*x)

lemma period_lamp : Function.Periodic lamp 1 := by
  intro x
  simp [lamp,mul_add,exp_add]

lemma lamp_add (x y) : lamp (x+y) = lamp x * lamp y := by simp [lamp,mul_add,exp_add]

lemma gauss : g χ = brush χ lamp := by
  refine sum_congr rfl fun x _ => ?_
  rw [slot,lamp]
  convert! congrArg (χ x * ·) (ZMod.stdAddChar_coe (N:=m) x.val) using 1
  · simp
  · push_cast; ring_nf

lemma gauss_join (h : m.Coprime n) :
    g (join χ ψ) = turn χ ψ * (g χ * g ψ) := by
  rw [gauss,gauss,gauss,brush_join _ _ h period_lamp]
  congr 1
  unfold brush
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by simp only [lamp_add]; ring

/-! ## Two small characters -/

def enamel (χ : DirichletCharacter ℤ m) : DirichletCharacter ℂ m :=
  χ.ringHomComp (Int.castRingHom ℂ)

-- As in P6 TwistMoment
lemma enamel_primitive {χ : DirichletCharacter ℤ m} (h : χ.IsPrimitive) :
    (enamel χ).IsPrimitive := by
  have hd := conductor_dvd_level (enamel χ)
  refine Nat.le_antisymm (Nat.le_of_dvd (NeZero.pos m) hd) ?_
  refine le_trans h.ge (Nat.sInf_le ((factorsThrough_iff_ker_unitsMap hd).mpr fun x hx => ?_))
  have e : ((χ x : ℤ) : ℂ) = 1 :=
    congrArg Units.val ((factorsThrough_iff_ker_unitsMap hd).mp
      (factorsThrough_conductor (enamel χ)) hx)
  rw [MonoidHom.mem_ker]
  exact Units.ext (show χ x = 1 by exact_mod_cast e)

omit [NeZero m] in
lemma enamel_inv (χ : DirichletCharacter ℤ m) : (enamel χ)⁻¹ = enamel χ := by
  ext u
  rw [MulChar.inv_apply_eq_inv]
  change Ring.inverse ((χ u):ℂ) = χ u
  rcases Int.isUnit_iff.mp (u.isUnit.map χ) with h|h <;> simp [h]

def garnet := enamel ZMod.χ₄

def lapis := enamel ZMod.χ₈'

lemma garnet_primitive : garnet.IsPrimitive := enamel_primitive P6.Three89.primitive₁

lemma lapis_primitive : lapis.IsPrimitive := enamel_primitive P6.Three89.primitive₀

lemma garnet_odd : garnet (-1) = -1 := show ((-1:ℤ):ℂ) = _ by simp
lemma lapis_odd : lapis (-1) = -1 := show ((-1:ℤ):ℂ) = _ by simp

lemma brush_garnet (hf : Function.Periodic f 1) :
    brush garnet f = f (1/4) - f (-(1/4)) := by
  rw [brush_units,show (univ:Finset (ZMod 4)ˣ) = {1,-1} by decide,sum_pair (by decide)]
  rw [Units.val_neg,Units.val_one,map_one,tint_neg hf,garnet_odd]
  rw [show slot (1:ZMod 4) = 1/4 from rfl]
  ring

lemma brush_lapis (hf : Function.Periodic f 1) :
    brush lapis f = f (1/8) - f (-(1/8)) + (f (3/8) - f (-(3/8))) := by
  let u : (ZMod 8)ˣ := ⟨3,3,rfl,rfl⟩
  rw [brush_units,show (univ:Finset (ZMod 8)ˣ) = {1,-1,u,-u} by decide +revert,
    sum_insert (by decide +revert),sum_insert (by decide +revert),sum_pair (by decide +revert)]
  have hp : lapis u = 1 := show ((1:ℤ):ℂ) = _ by simp
  have hn : lapis (-u.val) = -1 := show ((-1:ℤ):ℂ) = _ by simp
  simp only [Units.val_neg,Units.val_one,map_one,tint_neg hf,lapis_odd,hp,hn]
  rw [show slot (1:ZMod 8) = 1/8 from rfl, show slot u.val = 3/8 from rfl]
  ring

private lemma lamp_neg (x : ℚ) :
    lamp x - lamp (-x) = 2 * (Real.sin (2*π*x):ℂ) * I := by
  simp only [lamp]
  push_cast
  rw [mul_right_comm _ I, mul_right_comm _ I (-_), exp_mul_I, exp_mul_I,
    mul_neg, cos_neg,sin_neg]
  ring

lemma gauss_garnet : g garnet = 2 * I := by
  rw [gauss,brush_garnet period_lamp,lamp_neg]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [show 2*π*(1/4) = π/2 by ring,Real.sin_pi_div_two]
  simp

lemma gauss_lapis : g lapis = 2 * Real.sqrt 2 * I := by
  rw [gauss,brush_lapis period_lamp,lamp_neg,lamp_neg]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [show 2*π*(1/8) = π/4 by ring,show 2*π*(3/8) = π-π/4 by ring,
    Real.sin_pi_sub,Real.sin_pi_div_four]
  push_cast
  ring

def ink (x : ℚ) : ℂ := E.bob x - E.bob (-x:ℚ)

lemma period_ink : Function.Periodic (ink E) 1 := by
  intro x
  rw [ink,ink, neg_add]
  exact congrArg₂ (· - ·) (period_bob E x) ((period_bob E).neg (-x))

lemma ink_neg (x : ℚ) : ink E (-x) = -ink E x := by simp [ink]

lemma brush_ink (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (ho : χ (-1) = -1) :
    brush χ (ink E) = 2 * g χ * E.hue χ⁻¹ 1 := by
  rw [← brush_signed E χ hp,ho]
  simp only [neg_one_mul]
  rfl

lemma quarter (hc : Nat.Coprime 4 n) (he : ψ (-1) = 1) :
    brush (join garnet ψ) (ink E) =
      turn garnet ψ * (2 * brush ψ (fun y => ink E (1/4+y))) := by
  rw [brush_join _ _ hc (period_ink E)]
  congr 1
  let p x := brush ψ (fun y => ink E (x+y))
  have hp : Function.Periodic p 1 := by
    intro x
    simp only [p, add_right_comm _ (1:ℚ), period_ink E _]
  have hn x : p (-x) = -p x := by
    unfold p brush
    rw [← sum_neg_distrib]
    symm
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun a => ?_
    dsimp only
    have h : Function.Periodic (fun y => ink E (-x+y)) 1 :=
      fun _ => by dsimp only; rw [← add_assoc,period_ink]
    have e := tint_neg h a
    rw [Equiv.neg_apply,e, ← neg_add, ink_neg, ← neg_one_mul a, map_mul,he]
    ring
  change brush garnet p = 2 * p (1/4)
  rw [brush_garnet hp,hn]
  ring

omit [NeZero m] [NeZero n]

lemma join_neg :
    join χ ψ (-1) = χ (-1) * ψ (-1) := by
  rw [join,MulChar.mul_apply]
  have hu : IsUnit (-1 : ZMod (m*n)) := isUnit_one.neg
  rw [← hu.unit_spec,changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd,hu.unit_spec,
    ZMod.cast_neg (dvd_mul_right m n),ZMod.cast_neg (dvd_mul_left n m),
    ZMod.cast_one (dvd_mul_right m n),ZMod.cast_one (dvd_mul_left n m)]

lemma join_inv : (join χ ψ)⁻¹ = join χ⁻¹ ψ⁻¹ := by
  simp [join,mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Chromatic

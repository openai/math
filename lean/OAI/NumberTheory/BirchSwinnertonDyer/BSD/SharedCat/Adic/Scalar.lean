module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
open CategoryTheory Category Limits Preadditive Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]

variable [HasLimitsOfShape ℕᵒᵖ C]
variable (p : ℕ) [Fact p.Prime] {A B X : C}

omit [HasLimitsOfShape ℕᵒᵖ C] in
lemma mk_eq_smul (a b n : ℕ) (h : (a : ZMod n) = b) :
    a • mk n A = b • mk n A := by
  have hmod : a % n = b % n := (ZMod.natCast_eq_natCast_iff ..).mp h
  have hreduce (k : ℕ) : k • mk n A = (k % n) • mk n A := by
    calc
      _ = (k % n + k / n * n) • mk n A := by rw [mul_comm, Nat.mod_add_div]
      _ = _ := by rw [add_smul, mul_smul, nsmul_mk, smul_zero, add_zero]
  rw [hreduce a, hreduce b, hmod]

def act (h : Complete p A) (a : ℤ_[p]) : A ⟶ A :=
  h.lift (fun n ↦ (a.toZModPow n).val • mk (p ^ n) A) (by
    intro m n hmn
    rw [nsmul_comp, Red.mk_restrict]
    apply mk_eq_smul
    rw [ZMod.natCast_zmod_val, ← PadicInt.zmod_cast_comp_toZModPow m n hmn,
      RingHom.comp_apply]
    exact (map_natCast (ZMod.castHom (pow_dvd_pow p hmn) _) _).symm.trans
      (congrArg _ (ZMod.natCast_zmod_val _)))

@[reassoc] lemma act_mk (h : Complete p A) (a : ℤ_[p]) (n : ℕ) :
    act p h a ≫ mk (p ^ n) A = (a.toZModPow n).val • mk (p ^ n) A :=
  by simp [act]

lemma act_mk' (h : Complete p A) (a : ℤ_[p]) (n k : ℕ) (hk : a.toZModPow n = k) :
    act p h a ≫ mk (p ^ n) A = k • mk (p ^ n) A := by
  rw [act_mk]
  exact mk_eq_smul _ _ _ (by rw [ZMod.natCast_zmod_val, hk])

@[simp] lemma act_one (h : Complete p A) : act p h 1 = 𝟙 A :=
  h.hom_ext fun n ↦ by rw [act_mk' p h 1 n 1 (by simp), id_comp, one_smul]

@[simp] lemma act_zero (h : Complete p A) : act p h 0 = 0 :=
  h.hom_ext fun n ↦ by rw [act_mk' p h 0 n 0 (by simp), zero_comp, zero_smul]

lemma act_add (h : Complete p A) (a b : ℤ_[p]) :
    act p h (a + b) = act p h a + act p h b :=
  h.hom_ext fun n ↦ by
    rw [add_comp, act_mk p h a, act_mk p h b, ← add_smul]
    exact act_mk' _ _ _ _ _ (by simp)

lemma act_mul (h : Complete p A) (a b : ℤ_[p]) :
    act p h (a * b) = act p h b ≫ act p h a :=
  h.hom_ext fun n ↦ by
    rw [assoc, act_mk p h a, comp_nsmul, act_mk p h b, ← mul_smul]
    exact act_mk' _ _ _ _ _ (by simp)

def smul (h : Complete p A) : ℤ_[p] →+* End A where
  toFun := act p h
  map_one' := act_one p h
  map_zero' := act_zero p h
  map_add' := act_add p h
  map_mul' := act_mul p h

lemma smul_apply (h : Complete p A) (a : ℤ_[p]) : smul p h a = act p h a := rfl

@[reassoc]
lemma act_nat (h : Complete p A) (h' : Complete p B) (a : ℤ_[p]) (f : A ⟶ B) :
    act p h a ≫ f = f ≫ act p h' a :=
  h'.hom_ext fun n ↦ by
    rw [assoc, assoc, act_mk p h', comp_nsmul, ← Red.mk_map, act_mk_assoc, nsmul_comp]

omit [HasLimitsOfShape ℕᵒᵖ C] in
/-- Approximation property for any action. -/
lemma action_mk (f : ℤ_[p] →+* End A) (a : ℤ_[p]) (n : ℕ) :
    f a ≫ mk (p ^ n) A = (a.toZModPow n).val • mk (p ^ n) A := by
  set k := (a.toZModPow n).val
  have hk : ((p^n : ℕ) : ℤ_[p]) ∣ a - k := by
    rw [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  obtain ⟨b, hb⟩ := hk
  have ha := congrArg f (sub_eq_iff_eq_add.mp hb)
  rw [map_add, map_mul, map_natCast, map_natCast, ← nsmul_one, ← nsmul_one k] at ha
  change f a = (f b ≫ ((p ^ n) • 𝟙 A)) + k • 𝟙 A at ha
  rw [ha, add_comp, assoc, condition, comp_zero, zero_add, nsmul_comp, id_comp]

lemma action_unique (h : Separated p A) (f g : ℤ_[p] →+* End A) : f = g := by
  apply RingHom.ext fun a ↦ ?_
  exact h.hom_ext fun n ↦ (action_mk p f a n).trans (action_mk p g a n).symm

lemma act_natCast (h : Complete p A) (n : ℕ) :
    act p h n = n • 𝟙 A :=
  (map_natCast (smul p h) n).trans (nsmul_one _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic

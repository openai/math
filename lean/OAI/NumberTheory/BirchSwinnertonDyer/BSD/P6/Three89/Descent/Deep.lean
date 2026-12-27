module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.PID
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-! # The dyadic classes -/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
open Star.Two WithZero

section
variable {F : Type} [Field F] (v : Valuation F ℤᵐ⁰) (h : v 2 = exp (-3))
include h

private lemma deep {a : F} {n : ℤ} (odd : n % 2 = 1) (small : -6 < n)
    (ha : v (a - 1) = exp n) : sc a ≠ 0 := by
  rw [Ne,sc_eq_zero]
  rintro ⟨y,rfl⟩
  rw [show y*y-1 = (y-1)*((y-1)+2) by ring, map_mul] at ha
  rcases lt_or_ge (v 2) (v (y-1)) with ht | ht
  · rw [v.map_add_eq_of_lt_left ht, ← sq] at ha
    have := congrArg log ha
    rw [log_pow,log_exp,nsmul_eq_mul] at this
    omega
  have hh := mul_le_mul' ht ((v.map_add (y-1) 2).trans (max_le ht le_rfl))
  rw [ha,h,←exp_add,exp_le_exp] at hh
  omega

private lemma test {u b : F} (hu : v (u-1) = exp (-5)) (hb : v (b-1) = exp (-1)) :
    sc u ≠ 0 ∧ sc b ≠ 0 ∧ sc u ≠ sc b := by
  have p := deep v h (by decide) (by decide) hu
  have q := deep v h (by decide) (by decide) hb
  refine ⟨p,q,?_⟩
  rw [Ne, ← Sq.add_eq_zero, ← sc_mul (a := u) (b := b)
    (fun e => p (e ▸ sc_zero)) (fun e => q (e ▸ sc_zero))]
  have vb : v b = 1 := by
    rw [← sub_add_cancel b 1,v.map_add_eq_of_lt_right,map_one]
    rw [hb,map_one,← exp_zero,exp_lt_exp]
    decide
  apply deep v h (n := -1) (by decide) (by decide)
  rw [show u*b-1 = (u-1)*b+(b-1) by ring,v.map_add_eq_of_lt_right,hb]
  rw [map_mul,hu,vb,mul_one,hb,exp_lt_exp]; decide
end

open NumberField in
private lemma ram_eq {F : Type} [NontriviallyNormedField F] [LocalFld F] (j : K →+* F) :
    LocalFld.val F 2 = LocalFld.val F (j θ)^3 := by
  let i := j.comp (algebraMap (𝓞 K) K)
  have aux {x y : 𝓞 K} (d : x ∣ y) : LocalFld.val F (i y) ≤ LocalFld.val F (i x) := by
    obtain ⟨a,rfl⟩ := d
    rw [map_mul,map_mul]
    apply mul_le_of_le_one_right'
    apply (LocalFld.val_le_one F).mpr
    exact norm_le_one_of_integral_int (a.prop.map (j.toIntAlgHom))
  have e := le_antisymm (aux ram.dvd) (aux ram.symm.dvd)
  rwa [map_ofNat, map_pow, map_pow, show i gen = j θ by rw [← gen_val]; rfl] at e

lemma no_root (x : ℚ_[2]) : x^3 + 2*x^2 - 8*x + 2 ≠ 0 := by
  intro h
  obtain ⟨j,-⟩ := lift x h
  have v : LocalFld.val ℚ_[2] 2 = exp (-1) := by simpa using LocalFld.val_padic_p 2
  have := congrArg log (v.symm.trans (ram_eq j))
  rw [log_exp, log_pow, nsmul_eq_mul] at this
  omega

variable [Places K] (w : FPlace K)

theorem ideal_eq (hw : w.p.val = 2) : w.asIdeal = Ideal.span {gen} := by
  apply dyadic
  simpa using (w.natCast_mem 2).mpr (by rw [hw])

theorem dyad_test (hw : w.p.val = 2) :
    let t := algebraMap K w.Completion θ
    let pu := sc (1+2*t^2-4*t)
    let pb := sc (5+t)
    pu ≠ 0 ∧ pb ≠ 0 ∧ pu ≠ pb := by
  intro t
  let v := LocalFld.val w.Completion
  let q := w.toPrime
  have ht' := q.intValuation_singleton gen_ne (ideal_eq w hw)
  have ht : v t = exp (-1) := by
    rw [w.val_algebraMap,← gen_val]
    exact (q.valuation_of_algebraMap gen).trans ht'
  have h : v 2 = exp (-3) := by
    rw [ram_eq (algebraMap K w.Completion),ht,← exp_nsmul]
    rfl
  apply test v h
  · rw [show 1+2*t^2-4*t-1 = 2*t*(t-2) by ring,
      map_mul,map_mul, v.map_sub_eq_of_lt_left,ht,h]
    · rw [← exp_add, ← exp_add]; rfl
    · rw [ht,h,exp_lt_exp]; decide
  · rw [show 5+t-1 = 2*2+t by ring,v.map_add_eq_of_lt_right,ht]
    rw [map_mul,h,ht,← exp_add,exp_lt_exp]; decide

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent

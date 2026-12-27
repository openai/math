module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadVp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.Common.EC

open BSD.P6.TwistMoment
open Nat (Primes)

variable {d : ℕ+} {E T : EC ℚ}

/-! ## Conductor -/

private lemma tame_char (ho : Odd d.val) (χ : DirichletCharacter ℤ d) (q : Primes)
    {r : ℝ} (hr : 0 < r) {g} (hg : g ∈ (ratPlace q).absUpper r) :
    χ.geo g = 1 := by
  obtain ⟨σ,hσ,rfl⟩ := hg
  by_cases hd : q.val ∣ d.val
  swap
  · exact χ.geo_inertia (ratPlace q) hd ⟨_,localUpper_le_inertia _ _ hσ,rfl⟩
  let ℓ : Primes := ⟨2,Nat.prime_two⟩
  let v := ratPlace q
  have hl : (ℓ.val : LocalRes v.Completion) ≠ 0 := by
    have := v.charP_localRes
    rw [Ne,CharP.cast_eq_zero_iff _ v.p]
    exact q.prop.coprime_iff_not_dvd.mp ((Nat.coprime_two_left.mpr ho).symm.of_dvd_left hd)
  obtain ⟨m,hm,h⟩ := exists_pow_wild hl (localUpper_le_wild _ hr hσ)
    ((χ.geo_open_ker.preimage v.loc.continuous).mem_nhds (by simp))
  change χ.geo (v.loc (σ^m)) = 1 at h
  change χ.geo (v.loc σ) = 1
  rcases Int.isUnit_iff.mp ((Group.isUnit (v.loc σ)).map χ.geo) with h'|h'
  · exact h'
  rw [Padic.norm_natCast_eq_one_iff] at hm
  rw [map_pow,map_pow,h',(Nat.coprime_two_left.mp hm).neg_one_pow] at h
  contradiction

open MeasureTheory in
private lemma tame_swan (ho : Odd d.val) {χ : DirichletCharacter ℤ d}
    (h : E.GeometricTwist T χ) (q : Primes) :
    T.swan q = E.swan q := by
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  obtain ⟨p,hp⟩ := exists_ne q
  have hr' : -1 < r := by linarith
  rw [codim_eq _ hp hr',codim_eq _ hp hr',sub_right_inj,Nat.cast_inj]
  obtain ⟨e,he⟩ := h.module p
  -- As in the `invar` lemma in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/EC/Wild/Wild.lean`.
  symm
  refine (e.ofSubmodules _ _ ?_).finrank_eq
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv,e.symm_apply_apply,mem_inertiaSpace,mem_inertiaSpace]
  exact forall_congr' fun g => forall_congr' fun hg => by
    rw [he,tame_char ho χ q hr hg,Int.cast_one,one_smul,e.injective.eq_iff]

private lemma level_local (ho : Odd d.val) (hs : Squarefree d.val)
    (h : E.GeometricTwist T (nchi d)) (q : Primes) (hq : q.val ∣ d.val → E.degree q = 2) :
    T.conductor.factorization q.val =
      E.conductor.factorization q.val + 2 * d.val.factorization q.val := by
  rw [← Nat.cast_inj (R:=ℝ),Nat.cast_add,factorization_conductor,factorization_conductor,
    conductorExp_eq,conductorExp_eq,tame_swan ho h q]
  by_cases hd : q.val ∣ d.val
  · rw [h.ram (nchi_primitive ho hs) hd (hq hd),hq hd,
      Nat.factorization_eq_one_of_squarefree hs q.prop hd]
    push_cast
    ring
  rw [(h.away hd).1,Nat.factorization_eq_zero_of_not_dvd hd]
  simp

private lemma level (ho : Odd d.val) (hs : Squarefree d.val)
    (h : E.GeometricTwist T (nchi d))
    (good : ∀ q : Primes, q.val ∣ d.val → E.degree q = 2) :
    T.conductor = E.conductor * d.val^2 := by
  have hE := E.conductor_pos.ne'
  have hd := pow_ne_zero 2 d.pos.ne'
  refine Nat.eq_of_factorization_eq T.conductor_pos.ne' (mul_ne_zero hE hd) fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hE hd,Nat.factorization_pow]
    exact level_local ho hs h ⟨p,hp⟩ (good _)
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## Fricke -/

open BSD.Modular Auto
open scoped ModularForm UpperHalfPlane MatrixGroups
local notation "𝟚" => (2:ℤ)
local notation "Space" => ℍ → ℂ

private def shift (a : ZMod d) : GQ :=
  GQ.upper ((a.val : ℚ)/d)

private def fr (E : EC ℚ) : GQ :=
  GQ.of 0 (-1) E.conductor 0 (by simpa using E.conductor_pos)

private lemma slash_fr (E : EC ℚ) :
    E.form ∣[𝟚] fr E = (-(E.rootNumber : ℂ)) • E.form := by
  funext z
  have hm : (↑((fr E).real • z) : ℂ) = -1/(E.conductor*z) := by
    simp [GQ.moeb,fr]
  have hd : (E.conductor : ℂ) ≠ 0 := by exact_mod_cast E.conductor_pos.ne'
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  rw [GQ.slash_apply,E.fricke _ _ hm]
  simp [fr,GQ.det_eq]
  field_simp

private lemma matrix_step {a b : ZMod d}
    (h : T.conductor = E.conductor * d.val^2)
    (hab : a * E.conductor * b = -1) :
    ∃ c, ∃ γ ∈ CongruenceSubgroup.Gamma0 E.conductor,
      shift a * fr T = GQ.scalar c * GQ.int γ * fr E * shift b := by
  obtain ⟨x,hx⟩ : (d : ℤ) ∣ 1 + a.val * E.conductor * b.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp [hab]
  have hd : (d.val : ℚ) ≠ 0 := by positivity
  refine ⟨Units.mk0 _ hd, ⟨!![x, a.val; E.conductor * b.val, d.val], ?_⟩, ?_, ?_⟩
  · simp at hx ⊢; linear_combination -hx
  · simp [CongruenceSubgroup.Gamma0_mem]
  have e : 1 + (a.val : ℚ) * E.conductor * b.val = d * x := by exact_mod_cast hx
  simp at e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,shift,fr,h] <;> field_simp
  · linear_combination -e
  · ring

private def summand (E : EC ℚ) (a : ZMod d) : Space :=
  zchi d a • (E.form ∣[𝟚] shift a)

private lemma step {a b : ZMod d} (ha : IsUnit a)
    (h : T.conductor = E.conductor * d.val^2)
    (hab : a * E.conductor * b = -1) :
    (fr T).slashLinear 𝟚 (summand E a) =
      (-(E.rootNumber : ℂ) * zchi d (-E.conductor)) • summand E b := by
  obtain ⟨c,γ,m,e⟩ := matrix_step h hab
  have z : zchi d a = zchi d (-E.conductor) * zchi d b := by
    have : zchi d a * zchi d (-E.conductor) * zchi d b = 1 := by
      rw [← map_mul,← map_mul,mul_neg,neg_mul,hab,neg_neg,map_one]
    linear_combination - zchi d a * this + zchi d (-E.conductor) * zchi d b * zchi_sq_one ha
  rw [summand,summand,map_smul,GQ.slashLinear_apply,← SlashAction.slash_mul,e,
    SlashAction.slash_mul,SlashAction.slash_mul,SlashAction.slash_mul,
    GQ.slash_scalar,sub_self,zpow_zero,one_smul,GQ.slash_int,E.cusp_form.invariant γ m,
    slash_fr,GQ.smul_slash,z,smul_smul,smul_smul]
  congr 1
  ring

private def band (d : ℕ+) (E : EC ℚ) : Space :=
  ∑ a : ZMod d, summand E a

private lemma permute (h : T.conductor = E.conductor * d.val^2)
    (hc : d.val.Coprime E.conductor) :
    (fr T).slashLinear 𝟚 (band d E) =
      (-(E.rootNumber : ℂ) * zchi d (-E.conductor)) • band d E := by
  have eq : ∑ a : (ZMod d)ˣ, summand E (a : ZMod d) = band d E := by
    refine Finset.sum_of_injOn _ Units.val_injective.injOn
      (fun _ _ => Finset.mem_univ _) (fun a _ ha => ?_) (fun _ _ => rfl)
    rw [summand,MulChar.map_nonunit _ (fun hu => ha ⟨hu.unit,Finset.mem_univ _,rfl⟩),zero_smul]
  rw [← eq,map_sum,Finset.smul_sum]
  have hn : IsUnit (E.conductor : ZMod d) := (ZMod.isUnit_iff_coprime ..).mpr hc.symm
  let n := hn.unit
  let e := (Equiv.mulRight (-n)).trans (Equiv.inv _)
  refine Fintype.sum_equiv e _ _ (fun a => step a.isUnit h ?_)
  change a.val * n.val * _ = _
  rw [← Units.val_mul,← Units.val_mul]
  change (a*n*(a*(-n))⁻¹).val = _
  simp

private lemma summand_q (E : EC ℚ) (a : ZMod d) :
    QSeries 1 (summand E a)
      (fun n => (zchi d a * eMod d (n*a)) * E.an n) := by
  rw [summand,shift,GQ.slash_upper]
  convert (E.qSeries_form.shift _).smul _ using 1
  funext n
  have e := eCast d (n*a.val)
  push_cast at e
  rw [ZMod.natCast_zmod_val] at e
  rw [e,Pi.smul_apply,smul_eq_mul,Function.Periodic.qParam,← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma gauss_band (ho : Odd d.val) (hs : Squarefree d.val)
    (htw : E.Twist T (nchi d)) :
    ∃ c : ℂ, c ≠ 0 ∧ band d E = c • T.form := by
  let c : ℂ := (phase d * Complex.exp (-ht d / 2)) * d
  have hd : (d.val : ℂ) ≠ 0 := by simp
  refine ⟨c, mul_ne_zero (mul_ne_zero (phase_ne _) (Complex.exp_ne_zero _)) hd, ?_⟩
  symm
  apply (T.qSeries_form.smul c).ext
  unfold band
  convert QSeries.sum (fun a _ => summand_q E a) using 1
  funext n
  rw [Pi.smul_apply,smul_eq_mul,htw.an,Int.cast_mul,← zchi_apply,Finset.sum_apply,
    ← Finset.sum_mul]
  have eq := gauss ho hs (n : ZMod d)
  rw [tf,div_eq_iff hd] at eq
  rw [eq]
  unfold c
  ring

/-- Odd squarefree quadratic twist, coprime to conductor. -/
public theorem GeometricTwist.tame_sign
    (h : E.GeometricTwist T (nchi d)) (ho : Odd d.val) (hs : Squarefree d.val)
    (hc : d.val.Coprime E.conductor) :
    E.Twist T (nchi d) ∧
      T.conductor = E.conductor * d.val^2 ∧
      T.rootNumber = E.rootNumber * nchi d (-E.conductor) := by
  have good (q : Primes) (hq : q.val ∣ d.val) : E.degree q = 2 :=
    (E.degree_two q).mpr (q.prop.coprime_iff_not_dvd.mp (hc.of_dvd_left hq))
  have ht := h.twist (nchi_primitive ho hs) good
  have hl := level ho hs h good
  refine ⟨ht,hl,?_⟩
  obtain ⟨c,hc',band_c⟩ := gauss_band ho hs ht
  have e := permute hl hc
  rw [band_c,map_smul,GQ.slashLinear_apply,slash_fr,smul_comm _ c,smul_right_inj hc'] at e
  have q := T.qSeries_form.smul (-(T.rootNumber : ℂ))
  rw [e] at q
  have a := congrFun (q.unique (T.qSeries_form.smul _) zero_lt_one) 1
  simp [zchi_apply] at a
  exact_mod_cast a

end BSD.Common.EC

end

@[expose] public noncomputable section

namespace BSD.P6.TwistMoment

-- Discriminant lemmas (from earlier Attach and Prescribe).
open BSD.Common
open scoped Complex

/-! ## Quadratic splitting -/

variable {n : ℕ+}

/-- Signed fundamental discriminant for odd squarefree n > 1. -/
def disc (n : ℕ+) : ℤ := shade n * n

attribute [local instance high] AlgebraicClosure.instAlgebra

local notation "K" => AlgebraicClosure ℚ

private lemma power (x : ZMod n) (k : ℕ) :
    eMod n x ^ k = eMod n (k*x) := by rw [eMod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]; rfl

private lemma lifts (i : K →+* ℂ) (x : ZMod n) :
    ∃ z : K, i z = eMod n x ∧ z ^ n.val = 1 := by
  have hx : eMod n x ^ n.val = 1 := by simp [power]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n.val
  obtain ⟨k, -, he⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one hx
  refine ⟨ζ^k, by rw [map_pow, he], i.injective ?_⟩
  rw [map_pow, map_pow, he, hx, map_one]

private lemma square_tf (ho : Odd n.val) (hs : Squarefree n.val) :
    (tf n (zchi n) 1 * n)^2 = disc n := by
  have hp : (phase n)^2 = shade n := by
    rcases shade_pm ho with e|e <;> simp [phase, e]
  rw [gauss ho hs, map_one, one_mul, mul_pow, mul_pow, hp, disc]
  push_cast
  rw [sq (cexp _), ← Complex.exp_add, add_halves, Complex.exp_neg, cexp_ht]
  have hn : (n : ℂ) ≠ 0 := by simp
  field_simp

/-- Since n is odd squarefree, the primitive character cuts out
exactly adjoining the square root of the discriminant. -/
lemma sqrt_disc (ho : Odd n.val) (hs : Squarefree n.val) :
    ∃ z : K, z^2 = disc n ∧
      ∀ g : Gal(K/ℚ), g z = nchi n (cycMod ℚ n g) * z := by
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  choose f hf hf' using lifts (n := n) i
  let z : K := ∑ x, nchi n x * f x
  have hn : (n : ℂ) ≠ 0 := by simp
  have iz : i z = tf n (zchi n) 1 * n := by
    rw [tf, div_mul_cancel₀ _ hn]
    simp only [z, map_sum, map_mul, map_intCast, hf, one_mul, zchi_apply]
  refine ⟨z, i.injective ?_, fun g => i.injective ?_⟩
  · rw [map_pow, iz, map_intCast, square_tf ho hs]
  · have ef (x) : i (g (f x)) = eMod n ((cycMod ℚ n g).val * x) := by
      rw [cycMod_spec g (hf' x), map_pow, hf, power, ZMod.natCast_zmod_val]
    have ez : i (g z) = tf n (zchi n) (cycMod ℚ n g) * n := by
      rw [tf, div_mul_cancel₀ _ hn]
      simp only [z, map_sum, map_mul, map_intCast, ef, zchi_apply]
    rw [ez, map_mul, map_intCast, iz, gauss ho hs, gauss ho hs, map_one, one_mul, zchi_apply, mul_assoc]

lemma disc_size (ho : Odd n.val) : (disc n).natAbs = n := by
  rcases shade_pm ho with e|e <;> simp [disc, e]

end BSD.P6.TwistMoment

namespace BSD.Common.EC

open CategoryTheory
open BSD.P6.TwistMoment

local notation "Ω" => AlgebraicClosure ℚ

open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Geometric quadratic twisting rule (intended for d ≠ 0). -/
def DiscTwist (E T : EC ℚ) (d : ℤ) : Prop :=
  ∃ i : E.toGS.bc (algebraMap ℚ Ω) ≅ T.toGS.bc (algebraMap ℚ Ω),
    ∀ (z : Ω), z^2 = d → ∀ (g : GalAbs ℚ) x,
      g • twistPoints i x =
        (if g z = z then 1 else -1 : ℤ) • twistPoints i (g • x)

variable {n : ℕ+}

lemma geo_sq (g : GalAbs ℚ) :
    (nchi n).geo g = nchi n (cycMod ℚ n g) := by
  let x := cycMod ℚ n g
  change nchi n (↑x⁻¹) = nchi n x
  have h : nchi n (↑x⁻¹) * nchi n x = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rcases Int.isUnit_iff.mp (x.isUnit.map (nchi n)) with e|e <;>
    rw [e] at h ⊢ <;> linarith

theorem discTwist_iff (ho : Odd n.val) (hs : Squarefree n.val) (E T : EC ℚ) :
    E.DiscTwist T (disc n) ↔ E.GeometricTwist T (nchi n) := by
  obtain ⟨r, hr, hm⟩ := sqrt_disc ho hs
  have sign (z : Ω) (hz : z^2 = disc n) (g : GalAbs ℚ) :
      (nchi n).geo g = if g z = z then 1 else -1 := by
    have hn : z ≠ 0 := by
      have hd : disc n ≠ 0 := Int.natAbs_pos.mp (by rw [disc_size ho]; exact n.pos)
      exact fun e => hd (by exact_mod_cast show (disc n : Ω) = 0 by rw [← hz, e]; simp)
    have eq : g z = (nchi n).geo g * z := by
      rw [geo_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hr.symm) with hf|hf
      · rw [hf, hm]
      · rw [hf, map_neg, hm, mul_neg]
    rw [eq, mul_eq_right₀ hn]
    rcases Int.isUnit_iff.mp ((Group.isUnit g).map (nchi n).geo) with h|h <;> norm_num [h]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, fun g x => by rw [sign r hr]; exact h r hr g x⟩
  · rintro ⟨i, h⟩
    exact ⟨i, fun z hz g x => by rw [← sign z hz]; exact h g x⟩

end BSD.Common.EC

end
end OAI.NumberTheory.BirchSwinnertonDyer

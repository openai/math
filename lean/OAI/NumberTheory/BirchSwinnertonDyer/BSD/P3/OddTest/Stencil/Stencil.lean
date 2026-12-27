module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Etching.Etching
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ULog
import Mathlib.NumberTheory.Padics.Hensel


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Stencil
open Common

variable {p q : Nat.Primes}

/-! ## Principal units -/

abbrev r (q : Nat.Primes) := ‖(q.val : ℚ_[q])‖

lemma small : r q < 1 := Padic.norm_p_lt_one

def Principal (x : ℚ_[q]) : Prop := ‖x-1‖ ≤ r q

namespace Principal

variable {x y : ℚ_[q]}

lemma one : Principal (1 : ℚ_[q]) := by simp [Principal]

lemma norm (h : Principal x) : ‖x‖ = 1 := by
  have hh : ‖x + -1‖ < ‖(-1 : ℚ_[q])‖ := by
    simpa [sub_eq_add_neg] using lt_of_le_of_lt h small
  simpa using Padic.norm_eq_of_norm_add_lt_right hh

lemma ne (h : Principal x) : x ≠ 0 := norm_pos_iff.mp (h.norm.symm ▸ zero_lt_one)

lemma mul (h : Principal x) (k : Principal y) : Principal (x*y) := by
  unfold Principal
  rw [show x*y - 1 = x*(y-1) + (x-1) by ring]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ h)
  rwa [norm_mul,h.norm, one_mul]


lemma pow (h : Principal x) (n : ℕ) : Principal (x^n) := by
  induction n with
  | zero => simpa using (one (q := q))
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma inv (h : Principal x) : Principal x⁻¹ := by
  unfold Principal
  rw [← one_div, div_sub_one h.ne, norm_div, h.norm, div_one, norm_sub_rev]
  exact h

open PadicInt

lemma residue (z : ℤ_[q]) : toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker,ker_toZMod,maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,norm_lt_one_iff_dvd]

lemma fermat (h : ‖x‖ = 1) : Principal (x^(q.val-1)) := by
  let a : ℤ_[q] := ⟨x,h.le⟩
  have hz : toZMod a ≠ 0 := fun e => (residue a).mp e |>.ne h
  obtain ⟨z,e⟩ := (norm_lt_one_iff_dvd (a^(q.val-1)-1)).mp
    ((residue _).mp (by rw [map_sub,map_pow,map_one,ZMod.pow_card_sub_one_eq_one hz, sub_self]))
  have ee : x^(q.val-1)-1 = q.val * (z : ℚ_[q]) := by
    simpa using congrArg ((↑) : ℤ_[q] → ℚ_[q]) e
  rw [Principal,ee,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.property


lemma logUnit (h : Principal x) : IsLogUnit x :=
  isLogUnit_of_near (lt_of_le_of_lt h small)

variable (odd : 2 < q.val)
include odd

lemma log_norm (h : Principal x) : ‖ulog q x‖ = ‖x-1‖ :=
  ulog_norm q (lt_of_le_of_lt h (by
    rw [r,Padic.norm_p,one_div]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast odd)))

lemma inject (h : Principal x) (k : Principal y) (e : ulog q x = ulog q y) :
    x = y := by
  rw [← div_eq_one_iff_eq k.ne, div_eq_mul_inv, ← sub_eq_zero, ← norm_eq_zero,
    ← (h.mul k.inv).log_norm odd, ulog_mul q h.logUnit k.inv.logUnit,
    ulog_inv q k.logUnit (mul_inv_cancel₀ k.ne), e]
  simp

omit odd in
private lemma fills (z : ℤ_[q]) :
    ∃ y, Principal y ∧ ulog q y = (z : ℚ_[q]) * ulog q (1+(q.val : ℚ_[q])) := by
  have c : IsCompact {x : ℚ_[q] | Principal x} := by
    simpa [Metric.closedBall, dist_eq_norm, Principal] using
      (isCompact_closedBall (1 : ℚ_[q]) (r q))
  refine denseRange_natCast.induction_on z ?_ ?_
  · exact ((c.image_of_continuousOn (f := ulog q)
        (fun _ h => ((logUnit h).continuousAt_ulog q).continuousWithinAt)).isClosed.preimage
        (continuous_subtype_val.mul continuous_const))
  · intro n
    have h : Principal (1+(q.val : ℚ_[q])) := by simp [Principal,r]
    exact ⟨_,h.pow n, by rw [ulog_pow q h.logUnit,nsmul_eq_mul,coe_natCast]⟩


/-- The q-adic logarithm identifies principal units with qZq, q odd. -/
lemma surject (z : ℚ_[q]) (hz : ‖z‖ ≤ r q) :
    ∃ y, Principal y ∧ ulog q y = z := by
  let a := ulog q (1+(q.val : ℚ_[q]))
  have h : Principal (1+(q.val : ℚ_[q])) := by simp [Principal,r]
  have an : ‖a‖ = r q := by simpa using h.log_norm odd
  have az : 0 < ‖a‖ := by rw [an, r,Padic.norm_p]; positivity
  obtain ⟨y,hy,e⟩ := fills (⟨z/a, by rw [norm_div,div_le_one az,an]; exact hz⟩ : ℤ_[q])
  exact ⟨y,hy,e.trans (div_mul_cancel₀ z (norm_pos_iff.mp az))⟩


lemma generate (h : Principal x) (k : Principal y) (u : ℕ)
    (ok : ‖(q.val : ℚ_[q])‖ ^ u ≤ ‖ulog q y‖) (n : ℕ) :
    ∃ (m : ℕ) (z : ℚ_[q]), z ≠ 0 ∧ x^(q.val^u) = y^m * z^(q.val^n) := by
  let a := (q.val : ℚ_[q]) ^ u * ulog q x
  let b := ulog q y
  have nb : ‖b‖ ≤ r q := (k.log_norm odd).trans_le k
  have pos : 0 < ‖b‖ := lt_of_lt_of_le (by rw [Padic.norm_p]; positivity) ok
  let c : ℤ_[q] := ⟨a / b, by
    rw [norm_div,div_le_one pos]
    refine le_trans ?_ ok
    rw [show ‖a‖ = _ from norm_mul .., norm_pow]
    exact mul_le_of_le_one_right (by positivity) (((h.log_norm odd).trans_le h).trans small.le)⟩
  let m := c.appr n
  obtain ⟨d,ed⟩ : ∃ d : ℤ_[q], c = m + q.val ^ n * d := by
    obtain ⟨d,ed⟩ := Ideal.mem_span_singleton.mp (c.appr_spec n)
    exact ⟨d, (sub_eq_iff_eq_add'.mp ed)⟩
  have eq : a / b = m + (q.val : ℚ_[q]) ^ n * (d : ℚ_[q]) := by
    simpa using congrArg ((↑) : ℤ_[q] → ℚ_[q]) ed
  rw [div_eq_iff (norm_pos_iff.mp pos)] at eq
  obtain ⟨z,hz,l⟩ := surject odd ((d : ℚ_[q]) * b)
    (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) d.property).trans nb)
  refine ⟨m,z,hz.ne, inject odd (h.pow _) ((k.pow _).mul (hz.pow _)) ?_⟩
  rw [ulog_mul q (k.pow _).logUnit (hz.pow _).logUnit, ulog_pow q h.logUnit,
      ulog_pow q k.logUnit, ulog_pow q hz.logUnit,l]
  simp only [nsmul_eq_mul,Nat.cast_pow]
  convert eq using 1
  unfold b
  ring


open Filter

lemma two : ∃ l : ℕ, l ≠ 0 ∧ ∀ (n : ℕ) (x : ℚ_[q]), ‖x‖ = 1 →
    ∃ (m : ℕ) (z : ℚ_[q]), z ≠ 0 ∧ x^l = 2^m * z^(q.val^n) := by
  let k := q.val - 1
  have kn : k ≠ 0 := by unfold k; omega
  let y : ℚ_[q] := 2^k
  have v : ‖(2 : ℚ_[q])‖ = 1 := by
    simpa using Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes q.property Nat.prime_two).mpr odd.ne')
  have h : Principal y := fermat v
  have ne : y ≠ 1 := by
    unfold y
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) kn).ne'
  have nn : 0 < ‖ulog q y‖ := by rwa [h.log_norm odd,norm_pos_iff,sub_ne_zero]
  obtain ⟨u,hu⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) (small (q := q))).eventually (ge_mem_nhds nn)).exists
  refine ⟨k*q.val^u,mul_ne_zero kn (pow_ne_zero _ q.property.ne_zero),?_⟩
  intro n x hx
  obtain ⟨m,z,nz,e⟩ := generate odd (fermat hx) h u hu n
  exact ⟨k*m,z,nz, by rw [pow_mul,pow_mul]; exact e⟩


omit odd

open Polynomial in
/-- Away from p, a principal unit admits the requisite roots. -/
lemma away (hne : q ≠ p) (n : ℕ) (h : Principal x) :
    ∃ z : ℚ_[q], z ≠ 0 ∧ x = z^(p.val^n) := by
  let a : ℤ_[q] := ⟨x,h.norm.le⟩
  let f := C a - X ^ (p.val^n)
  have step : ‖aeval (1 : ℤ_[q]) f‖ < ‖aeval (1 : ℤ_[q]) (derivative f)‖^2 := by
    have c := PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes q.property p.property).mpr (fun e => hne (Subtype.ext e)))
    simpa [f,derivative_X_pow,norm_pow,c] using
      (show ‖a - 1‖ < 1 from lt_of_le_of_lt h small)
  obtain ⟨z,hz,-⟩ := hensels_lemma step
  have eq : x = (z : ℚ_[q])^(p.val^n) := by
    have : a = z^(p.val^n) := by simpa [f,sub_eq_zero] using hz
    simpa using congrArg ((↑) : ℤ_[q] → ℚ_[q]) this
  exact ⟨z, fun k => h.ne (eq.trans (by rw [k,zero_pow (pow_ne_zero _ p.property.ne_zero)])),eq⟩

end Principal


lemma price (odd : 2 < p.val) (q : Nat.Primes) :
    ∃ l : ℕ, l ≠ 0 ∧ ∀ (n : ℕ) (x : ℚ_[q]), x ≠ 0 →
      ∃ (v : ℤ) (m : ℕ) (z : ℚ_[q]), z ≠ 0 ∧
        x^l = 2^m * z^(p.val^n) * (q.val : ℚ_[q]) ^ v := by
  obtain ⟨l,ne,unit⟩ : ∃ l : ℕ, l ≠ 0 ∧ ∀ (n : ℕ) (x : ℚ_[q]), ‖x‖ = 1 →
      ∃ (m : ℕ) (z : ℚ_[q]), z ≠ 0 ∧ x^l = 2^m * z^(p.val^n) := by
    rcases eq_or_ne q p with rfl|hne
    · exact Principal.two odd
    refine ⟨q.val-1,Nat.sub_ne_zero_of_lt q.property.one_lt,fun n x hx => ?_⟩
    obtain ⟨z,nz,e⟩ := Principal.away hne n (Principal.fermat hx)
    exact ⟨0,z,nz, by rw [pow_zero,one_mul]; exact e⟩
  refine ⟨l,ne,fun n x hx => ?_⟩
  let w := (q.val : ℚ_[q]) ^ x.valuation
  have hw : w ≠ 0 := zpow_ne_zero _ (by exact_mod_cast q.property.ne_zero)
  obtain ⟨m,z,nz,e⟩ := unit n (x/w) (by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw),
      Padic.norm_eq_zpow_neg_valuation hx, norm_zpow, Padic.norm_p, zpow_neg, inv_zpow])
  rw [div_pow, div_eq_iff (pow_ne_zero l hw)] at e
  exact ⟨x.valuation*l,m,z,nz, by rw [zpow_mul,zpow_natCast]; exact e⟩

private lemma pay {G : Type*} [AddCommGroup G] (D : AddSubgroup G) {x : G}
    {l n u : ℕ} (hl : l ≠ 0) (le : l ≤ u)
    (kill : l • x ∈ D) (free : p.val ^ n • x ∈ D) :
    p.val ^ u • x ∈ D := by
  let m := p.val ^ n
  have gcd : Nat.gcd l m • x ∈ D := by
    rw [← natCast_zsmul x, Nat.gcd_eq_gcd_ab, add_smul,
      mul_comm (l : ℤ), mul_comm (m : ℤ), mul_smul,mul_smul,
      natCast_zsmul,natCast_zsmul]
    exact D.add_mem (D.zsmul_mem kill _) (D.zsmul_mem free _)
  obtain ⟨k,_,ek⟩ := (Nat.dvd_prime_pow p.property).mp (Nat.gcd_dvd_right l m)
  have admits := Nat.le_of_dvd (Nat.pos_of_ne_zero hl) (Nat.gcd_dvd_left l m)
  rw [ek] at admits gcd
  obtain ⟨d,ed⟩ := pow_dvd_pow p.val
    (show k ≤ u from (Nat.lt_pow_self p.property.one_lt).le.trans (admits.trans le))
  rw [ed,mul_comm,mul_smul]
  exact D.nsmul_mem gcd _


/-! ## Mark exactly the primes in S -/

variable (S : Finset Nat.Primes)

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩
abbrev shape := Shape.fin S.card
abbrev label (i : shape S) : Nat.Primes := (S.equivFin.symm i).val

def point (i : shape S) : ℚˣ :=
  Units.mk0 ((label S i).val : ℚ) (by exact_mod_cast (label S i).property.ne_zero)

def motive : OneMotive (GS.Gm ℚ) (shape S) :=
  .ofUnits (point S)

lemma good : Etching.Good (motive S) S := by
  intro v hv i
  change ‖algebraMap ℚ v.Completion (Nat.cast (label S i).val)‖ = 1
  rw [map_natCast]
  exact norm_prime_one v (fun h => hv (h.symm ▸ (S.equivFin.symm i).property))

def plan := Etching.mark (motive S)

def stamp (hp : p ∈ S) (n : ℕ) : (plan S).Stamp p n (Etching.paper n hp) :=
  Etching.stamp n (motive S) hp (good S)

lemma unit (q : Nat.Primes) {v : Nat.Primes} (h : v ∈ S) :
    ∃ i, (Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom (point S i)).val =
      (v.val : ℚ_[q]) := by
  refine ⟨S.equivFin ⟨v,h⟩,?_⟩
  change algebraMap ℚ ℚ_[q] (Nat.cast (label S _).val) = _
  rw [map_natCast,label,Equiv.symm_apply_apply]

/-- A fixed power suffices, uniformly through all exponents. -/
theorem effaces (ht : two ∈ S) (hp : p ∈ S) (odd : 2 < p.val) :
    ∃ u : ℕ, ∀ n, (stamp S hp n).Effaces (p.val^u) := by
  choose l ne gen using price odd
  refine ⟨S.sup l, fun n => Etching.effaces p n (motive S) hp (good S) ?_⟩
  suffices ∀ q ∈ S, Etching.Covers (point S) ℚ_[q] (p.val^n) (p.val^(S.sup l)) from this
  intro q hq D free marked x
  refine pay D (ne q) (Finset.le_sup hq) ?_ (free x)
  obtain ⟨v,m,z,nz,e⟩ := gen q n _ x.toMul.ne_zero
  obtain ⟨i,hi⟩ := unit S q ht
  obtain ⟨j,hj⟩ := unit S q hq
  let y := Additive.ofMul (Units.mk0 z nz)
  refine Eq.mpr (congrArg (· ∈ D) ?_) (D.add_mem (D.add_mem
    (D.nsmul_mem (marked i) m) (free y)) (D.zsmul_mem (marked j) v))
  apply Additive.toMul.injective
  apply Units.ext
  simp only [toMul_add, toMul_nsmul, toMul_zsmul, toMul_ofMul, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, hi, hj,Nat.cast_ofNat]
  exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Stencil

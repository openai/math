module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bernoulli cakes

The p-adic interpolation calculation in the geometric moment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

open Finset
variable {D L N : ℕ}

/-- Normalized Bernoulli polynomial. -/
def crumb (t D : ℕ) (x : ℚ) : ℚ :=
  D^(t+1) * (Polynomial.bernoulli (t+2)).eval (x / D) / (t+2)

/-- Bernoulli polynomial with scalar smoothing of weight t. -/
def cake (t c : ℕ) (v : ZMod D) : ℚ :=
  c^2 * crumb t D v.val - ((c:ℚ)^t)⁻¹ * crumb t D (c • v).val

lemma crumb_add [NeZero D] (t) (x : ℚ) :
    crumb t D (x + D) - crumb t D x = x^(t+1) := by
  have h : (D:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [crumb, crumb, add_div, div_self h, add_comm _ (1:ℚ),
    Polynomial.bernoulli_eval_one_add]
  rw [← sub_div, ← mul_sub, add_sub_cancel_left, div_pow,
    show t+2-1 = t+1 by omega]
  push_cast
  field_simp

open Polynomial in
private def crumbPoly (t D : ℕ) : Polynomial ℚ :=
  C ((D:ℚ)^(t+1)) *
    (Polynomial.bernoulli (t+2)).comp (X * C ((D:ℚ)⁻¹)) *
    C ((t+2:ℚ)⁻¹)

private lemma crumbPoly_eval (t D : ℕ) (x : ℚ) :
    (crumbPoly t D).eval x = crumb t D x := by
  simp [crumbPoly, crumb, Polynomial.eval_comp, div_eq_mul_inv, -Polynomial.X_mul_C]

section Distribution
variable [NeZero D] [NeZero L]

open Polynomial in
private lemma crumble (e : L = D*N) (t : ℕ) :
    ∃ q : ℚ, (∑ j ∈ range N, (crumbPoly t L).comp (X + C ((D:ℚ)*j))) - crumbPoly t D = C q := by
  let f (x : ℚ) := ∑ j ∈ range N, crumb t L (x + D*j)
  let P : Polynomial ℚ :=
    (∑ j ∈ range N, (crumbPoly t L).comp (X + C ((D:ℚ)*j))) - crumbPoly t D
  have he (x : ℚ) : P.eval x = f x - crumb t D x := by
    simp [P, f, eval_finsetSum, eval_comp, crumbPoly_eval]
  have hf (x : ℚ) : f (x+D) - f x = x^(t+1) := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    trans crumb t L (x + D*N) - crumb t L (x + D*(0:ℕ))
    · simpa [add_mul,mul_add, add_assoc, add_comm, add_left_comm] using
        Finset.sum_range_sub (fun j => crumb t L (x + D*j)) N
    · rw [← Nat.cast_mul, ← e]; simpa using crumb_add (D:=L) t x
  have hp (j : ℕ) : P.eval ((D:ℚ)*j) = P.eval 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih, he, he, Nat.cast_succ, mul_add, mul_one]
      linarith [hf (D*j), crumb_add (D:=D) t (D*j)]
  have hD : (D:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hc : P = C (P.eval 0) := by
    apply eq_of_infinite_eval_eq
    have h : Function.Injective (fun j : ℕ => (D:ℚ)*j) :=
      fun _ _ z => Nat.cast_injective (mul_left_cancel₀ hD z)
    refine (Set.infinite_range_of_injective h).mono ?_
    rintro _ ⟨j,rfl⟩
    simp [hp]
  exact ⟨_,hc⟩

open Polynomial in
private lemma crumb_deriv (t : ℕ) (x : ℚ) :
    (derivative (crumbPoly (t+1) D)).eval x = (t+2) * crumb t D x := by
  rw [crumbPoly,derivative_mul,derivative_mul,derivative_comp,derivative_mul,
    derivative_bernoulli]
  simp only [derivative_C,derivative_X,mul_zero,zero_mul,zero_add,add_zero,one_mul,
    eval_mul,eval_comp,eval_C,eval_X,eval_natCast]
  rw [crumb,show t+1+2-1=t+2 by omega,div_eq_mul_inv (a:=x)]
  push_cast
  have hD : (D:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne D
  field_simp
  ring

open Polynomial in
private lemma crumb_spread (e : L = D*N) (t : ℕ) (x : ℚ) :
    ∑ j ∈ range N, crumb t L (x + D*j) = crumb t D x := by
  obtain ⟨q,h⟩ := crumble e (t+1)
  have h' := congrArg (eval x) (congrArg derivative h)
  rw [map_sub,map_sum,eval_sub,eval_finsetSum] at h'
  simp only [derivative_comp,map_add,derivative_C,derivative_X,add_zero,one_mul,
    eval_comp,eval_add,eval_X,eval_C,crumb_deriv,← mul_sum,eval_zero,sub_eq_zero] at h'
  exact mul_left_cancel₀ (by positivity) h'

/-- The set of lifts. -/
abbrev Tray (d : D ∣ L) (v : ZMod D) :=
  {w : ZMod L // ZMod.castHom d (ZMod D) w = v}

omit [NeZero L] in
private lemma enter_val (e : L = D*N) (v : ZMod D) (j : Fin N) :
    ((↑(v.val + D*j.val : ℕ)):ZMod L).val = v.val + D*j.val := by
  apply ZMod.val_cast_of_lt
  calc _ < D + D*j.val := by gcongr; exact ZMod.val_lt v
       _ = D * (j.val + 1) := by ring
       _ ≤ D*N := Nat.mul_le_mul_left D j.isLt
       _ = L := e.symm

private def enter (e : L = D*N) (d : D ∣ L) (v : ZMod D) :
    Fin N ≃ Tray d v where
  toFun j := ⟨↑(v.val + D*j.val : ℕ), by rw [map_natCast]; simp⟩
  invFun w := ⟨w.val.val / D, Nat.div_lt_of_lt_mul (e ▸ ZMod.val_lt w.val)⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    rw [enter_val e, Nat.add_mul_div_left _ _ (NeZero.pos D),
        Nat.div_eq_of_lt (ZMod.val_lt v), zero_add]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    have h : v.val = w.val.val % D := by
      rw [← ZMod.val_natCast, ← map_natCast (ZMod.castHom d (ZMod D)),
          ZMod.natCast_zmod_val, w.property]
    rw [h, Nat.mod_add_div, ZMod.natCast_zmod_val]

lemma card_tray (e : L = D*N) (d : D ∣ L) (v : ZMod D) :
    Fintype.card (Tray d v) = N :=
  (Fintype.card_congr (enter e d v).symm).trans (Fintype.card_fin _)

/-- Shift a tray by an offset upstairs. -/
def slide (d : D ∣ L) {v v' : ZMod D} (b : ZMod L)
    (h : v + ZMod.castHom d (ZMod D) b = v') :
    Tray d v ≃ Tray d v' where
  toFun w := ⟨w.val + b, by rw [map_add,w.property,h]⟩
  invFun w := ⟨w.val - b, by rw [map_sub,w.property]; exact sub_eq_iff_eq_add.mpr h.symm⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right ..)
  right_inv _ := Subtype.ext (sub_add_cancel ..)

private lemma tray_spread (e : L = D*N) (d : D ∣ L) (t : ℕ) (v : ZMod D) :
    ∑ w : Tray d v, crumb t L w.val.val = crumb t D v.val := by
  rw [← (enter e d v).sum_comp, ← crumb_spread e, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [enter]
  rw [enter_val e]
  push_cast
  rfl

/-- Distribution on refining the level. -/
theorem tray_cake (e : L = D*N) (d : D ∣ L) (t c : ℕ)
    (hc : c.Coprime L) (v : ZMod D) :
    ∑ w : Tray d v, cake t c w.val = cake t c v := by
  let σ : Tray d v ≃ Tray d (c • v) := Equiv.ofBijective
    (fun w => ⟨c • w.val,by rw [map_nsmul,w.property]⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Subtype.ext
          (((ZMod.isUnit_iff_coprime ..).mpr hc).mul_left_cancel
            (by simpa only [nsmul_eq_mul] using congrArg Subtype.val h)),
        by rw [card_tray e,card_tray e]⟩)
  simp only [cake,sum_sub_distrib,← mul_sum,tray_spread e]
  rw [← tray_spread e d t (c • v),← σ.sum_comp]
  rfl

end Distribution

/-! The moment congruences. We will compute the constant term in the
cake, and show higher terms vanish; by using finite differences we
even get equality modulo the level (rather than the level divided by
some fixed denominator). -/

private def error (t L v : ℕ) (k : ℚ) :=
  crumb t L (v + L*k) - crumb t L v - k*(v:ℚ)^(t+1)

private lemma error_nat [NeZero L] (t v k : ℕ) :
    ∃ z : ℤ, error t L v k = L*(z:ℚ) := by
  induction k with
  | zero => exact ⟨0, by simp [error]⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨b,hb⟩ := sub_dvd_pow_sub_pow ((v:ℤ)+L*k) v (t+1)
    rw [add_sub_cancel_left] at hb
    have h := congrArg (Int.cast (R:=ℚ)) hb
    refine ⟨z + k*b, ?_⟩
    unfold error at hz ⊢
    push_cast at h ⊢
    rw [mul_add (L:ℚ), mul_one, ← add_assoc]
    linear_combination hz + crumb_add (D:=L) t (v+L*k) + h

variable {p : ℕ} [Fact p.Prime]

open Polynomial in
private lemma error_norm [NeZero L] (t v : ℕ) (k : ℚ)
    (hk : ‖(k:ℚ_[p])‖ ≤ 1) :
    ‖(error t L v k : ℚ_[p])‖ ≤ ‖(L:ℚ_[p])‖ := by
  let P : Polynomial ℚ :=
    (crumbPoly t L).comp (C (v:ℚ) + C (L:ℚ) * X) - C (crumb t L v) - X * C ((v:ℚ)^(t+1))
  let Q := P.map (Rat.castHom ℚ_[p])
  have h (y : ℚ) : Q.eval (y:ℚ_[p]) = (error t L v y : ℚ_[p]) := by
    change eval (Rat.castHom ℚ_[p] y) (_root_.Polynomial.map _ _) = _
    rw [eval_map, eval₂_at_apply]
    simp [P,error,eval_comp,crumbPoly_eval]
  have hall (a : ℤ_[p]) : ‖Q.eval (a:ℚ_[p])‖ ≤ ‖(L:ℚ_[p])‖ := by
    refine PadicInt.denseRange_natCast.induction_on a
      (isClosed_le (Q.continuous.comp ?_).norm continuous_const) (fun n => ?_)
    · fun_prop
    · obtain ⟨z,hz⟩ := error_nat (L:=L) t v n
      rw [PadicInt.coe_natCast, ← Rat.cast_natCast,h,hz,Rat.cast_mul,norm_mul,
        Rat.cast_intCast,Rat.cast_natCast]
      exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  rw [← h]
  exact hall ⟨_,hk⟩

/-- Floor of c times the component coordinate. -/
def carry (c : ℕ) (v : ZMod L) : ℕ := c * v.val / L

lemma carry_spec [NeZero L] (c : ℕ) (v : ZMod L) :
    c * v.val = (c • v).val + L * carry c v := by
  rw [show c • v = ((c * v.val : ℕ) : ZMod L) by simp [nsmul_eq_mul],ZMod.val_natCast]
  exact (Nat.mod_add_div ..).symm

private lemma crumbs_scaled (t c : ℕ) [NeZero L] (hc : c ≠ 0) (v : ZMod L) :
    ((c:ℚ)^t)⁻¹ * crumb t L (c • v).val =
      ∑ j ∈ range c, (c:ℚ) * crumb t L (v.val + L*((j - carry c v : ℚ) / c)) := by
  have : NeZero c := ⟨hc⟩
  rw [← crumb_spread (N:=c) rfl,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [crumb,crumb,Nat.cast_mul]
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have z : ((c • v).val + (L:ℚ)*j) / (L*c) = (v.val + (L:ℚ)*((j - carry c v : ℚ) / c)) / L := by
    rw [mul_comm (L:ℚ) (c:ℚ),← div_div]
    congr 1
    have h := congrArg (Nat.cast (R:=ℚ)) (carry_spec c v)
    push_cast at h
    field_simp
    linarith
  rw [z,mul_pow,pow_succ (c:ℚ)]
  field_simp

private def icicle (c : ℕ) (v : ZMod L) : ℚ :=
  c * carry c v + ((c:ℚ)-c^2)/2

private lemma cake_constant [NeZero L] (t c : ℕ) (hc : p.Coprime c) (v : ZMod L) :
    ‖((cake t c v - (v.val:ℚ)^(t+1) * icicle c v : ℚ) : ℚ_[p])‖ ≤ ‖(L:ℚ_[p])‖ := by
  have hu := Padic.norm_natCast_eq_one_iff.mpr hc
  have hn : c ≠ 0 := by rintro rfl; simp at hu
  have hsum := congrArg (Nat.cast (R:=ℚ)) (sum_range_id_mul_two c)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sum] at hsum
  push_cast at hsum
  let k (j : ℕ) := (j - carry c v : ℚ) / c
  have hk : ∑ j ∈ range c, (c:ℚ) * k j = -icicle c v := by
    simp [k,mul_div_cancel₀,hn,sum_sub_distrib,icicle]
    linarith
  have e : cake t c v - (v.val:ℚ)^(t+1) * icicle c v =
      -∑ j ∈ range c, (c:ℚ) * error t L v.val (k j) := by
    rw [cake,crumbs_scaled t c hn]
    simp only [error,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,hk,sum_const,
      card_range,nsmul_eq_mul,k]
    ring
  rw [e,Rat.cast_neg,norm_neg,Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [Rat.cast_mul,Rat.cast_natCast,norm_mul,hu,one_mul]
  apply error_norm
  simp only [k,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,norm_div,hu,div_one]
  simpa using Padic.norm_int_le_one (p:=p) ((j:ℤ)-carry c v)

theorem cake_error [NeZero L] (t c : ℕ) (hc : p.Coprime c) (v : ZMod L) :
    ‖((cake t c v - (v.val:ℚ)^t * cake 0 c v : ℚ) : ℚ_[p])‖ ≤ ‖(L:ℚ_[p])‖ := by
  have he : cake t c v - (v.val:ℚ)^t * cake 0 c v =
      (cake t c v - (v.val:ℚ)^(t+1) * icicle c v) +
      -((v.val:ℚ)^t * (cake 0 c v - (v.val:ℚ)^(0+1) * icicle c v)) := by ring
  rw [he,Rat.cast_add]
  refine (Padic.nonarchimedean ..).trans (max_le (cake_constant _ _ hc _) ?_)
  rw [Rat.cast_neg,norm_neg,Rat.cast_mul,norm_mul,Rat.cast_pow,Rat.cast_natCast]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (cake_constant _ _ hc _)
  simpa using Padic.norm_int_le_one (p:=p) ((v.val:ℤ)^t)

/-- A finite-level evaluation `z` gives `q` modulo `p^j`. -/
def Savor (p : ℕ) [Fact p.Prime] (j : ℕ) (q : ℚ) (z : ZMod (p^j)) : Prop :=
  ∃ k : ℤ, z = k ∧ ‖(k : ℚ_[p]) - q‖ ≤ ‖(p : ℚ_[p])‖^j

theorem savor_of_winding [NeZero L] [NeZero D] (j t : ℕ)
    (e : L = D * p^j) (d : D ∣ L) (v : ZMod D) (c : ℕ)
    (hc : p.Coprime c) (hcL : c.Coprime L)
    (z : ZMod (p^j))
    (h : ∃ k : ℤ, z = k ∧
      (k:ℚ) = -∑ w : Tray d v, (w.val.val:ℚ)^t * cake 0 c w.val) :
    Savor p j (-cake t c v) z := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨k,hk,?_⟩
  rw [← Rat.cast_intCast, ← Rat.cast_sub, h, neg_sub_neg,
      ← tray_cake e d t c hcL v, ← sum_sub_distrib, Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg (norm_nonneg _) _) fun w _ => ?_
  refine (cake_error t c hc _).trans ?_
  rw [e, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  apply mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
  simpa using Padic.norm_int_le_one (p:=p) D

theorem savor_detect (x : ℤ_[p]) (q : ℚ)
    (h : ∀ n : ℕ, ∃ j, ∃ hj : n ≤ j, ∃ z, Savor p j q z ∧
      PadicInt.toZModPow n x = ZMod.castHom (pow_dvd_pow p hj) (ZMod (p^n)) z) :
    (x:ℚ_[p]) = q := by
  suffices ‖(x:ℚ_[p]) - q‖ ≤ 0 by simpa [sub_eq_zero] using this
  apply ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p:=p)))
  intro n
  obtain ⟨j,hj,z,⟨k,rfl,hk⟩,hx⟩ := h n
  rw [← sub_add_sub_cancel (x:ℚ_[p]) k q]
  refine (Padic.nonarchimedean ..).trans (max_le ?_ (hk.trans
    (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le hj)))
  rw [← PadicInt.coe_intCast, ← PadicInt.coe_sub, ← PadicInt.norm_def, Padic.norm_p,
      inv_pow, ← zpow_natCast, ← zpow_neg, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero,
      hx, map_intCast, map_intCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

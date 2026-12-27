module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Tinsel.Tinsel
import Mathlib.FieldTheory.KummerExtension

/-!
# A theta product calculation on a complex torus

We compute the product of stencil ratios, including the constant
(normalization) exactly, to recover a scalar theta formula.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece

open Finset BSD.Modular GF Tinsel Ell.Tate UpperHalfPlane

/-- Tate product (with scalar). -/
@[expose] public def tinsel (c : ℕ) (q x : ℂ) :=
  q^((c^2-1)/12) * fan q x^(c^2) / (-(x^c))^((c-1)/2) / fan q (x^c)

variable {c : ℕ} [NeZero c]

section
variable {q ζ : ℂ}

open Polynomial in
private lemma veil_cycle (h : IsPrimitiveRoot ζ c) (hq : ‖q‖ < 1) (x : ℂ) :
    ∏ b : Fin c, veil q (x * ζ^b.val) = veil (q^c) (x^c) := by
  apply HasProd.unique _ (veil_prod (by simpa using pow_lt_one₀ (norm_nonneg _) hq (NeZero.ne c)) _)

  refine (hasProd_prod (fun b (_ : b ∈ (univ : Finset (Fin c))) =>
    veil_prod hq (x * ζ^b.val))).congr_fun ?_
  intro i
  have t := congrArg (eval 1) (X_pow_sub_C_eq_prod h (NeZero.pos _)
    (rfl : (q^i*x)^c = (q^i*x)^c))
  simpa [eval_prod, mul_pow, pow_right_comm q i c, ← Fin.prod_univ_eq_prod_range,mul_assoc,mul_comm,mul_left_comm] using t

private lemma veil_walk (hq : ‖q‖ < 1) (x : ℂ) :
    ∏ a : Fin c, veil (q^c) (q^a.val*x) = veil q x := by
  refine (hasProd_fintype _).unique ?_
  let E := (Equiv.prodComm _ _).trans (Nat.divModEquiv c).symm
  refine (E.hasProd_iff.mpr (veil_prod hq x)).prod_fiberwise fun a => ?_
  refine (veil_prod (show ‖q^c‖ < 1 by simpa using pow_lt_one₀ (norm_nonneg _) hq (NeZero.ne c))
    (q^a.val*x)).congr_fun fun n => ?_
  simp [E,pow_add,pow_mul,mul_assoc,pow_right_comm q n c]

private lemma fan_cycle (h : IsPrimitiveRoot ζ c) (hq : ‖q‖ < 1) (x : ℂ) :
    ∏ b : Fin c, fan q (x * ζ^b.val) = fan (q^c) (x^c) := by
  unfold fan
  rw [prod_mul_distrib, veil_cycle h hq]
  simp_rw [mul_inv,← inv_pow,← mul_assoc q]
  rw [veil_cycle h.inv hq,mul_pow]

private lemma fan_walk (hq : ‖q‖ < 1) (nq : q ≠ 0) (x : ℂ) :
    ∏ a : Fin c, fan (q^c) (q^a.val*x) = fan q x := by
  unfold fan
  rw [prod_mul_distrib, veil_walk hq]
  congr 1
  refine Eq.trans ?_ (veil_walk (c := c) hq (q*x⁻¹))
  refine Fintype.prod_equiv Fin.revPerm _ _ fun a => ?_
  congr 1
  simp_rw [mul_inv,← mul_assoc]
  congr 1
  field_simp
  rw [← pow_add, ← pow_succ]
  simp; congr 1; omega

end

variable (τ : ℍ)
local notation "e" => Ell.Tate.v

private def spool (k : ℕ) (w : ℂ) :=
  ∏ h : Mark c, silk τ (w + k * Ell.loc h τ)

private lemma spool_row {k} (hk : k.Coprime c) (w : ℂ) :
    spool (c := c) τ k w =
      ∏ a : Fin c, fan (q τ^c) (q τ^(k*a.val) * e w ^ c) := by
  let E : Fin c × Fin c ≃ Mark c :=
    { toFun := fun (a,b) => ![(a.val : ZMod c),(b.val : ZMod c)]
      invFun := fun h => (⟨_, ZMod.val_lt (h 0)⟩,⟨_, ZMod.val_lt (h 1)⟩)
      left_inv := fun (a,b) => by simp [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]
      right_inv := fun h => by ext i; fin_cases i <;> simp }
  rw [spool,← E.prod_comp,Fintype.prod_prod_type]
  refine prod_congr rfl fun a _ => ?_
  let x := qp c τ ^ (k*a.val) * e w
  have qpow : qp c τ ^ c = q τ := by
    rw [qp,Function.Periodic.qParam, ← Complex.exp_nat_mul, q, Ell.Tate.v,rho]
    congr 1; push_cast; field_simp [NeZero.ne (c : ℂ)]
  rw [show q τ^(k*a.val) * e w ^ c = x^c by
      rw [← qpow,pow_right_comm _ c, ← mul_pow],
    ← fan_cycle ((qp_primitive c).pow_of_coprime _ hk) (qnorm τ)]
  refine prod_congr rfl fun b _ => ?_
  rw [silk]
  congr 1
  simp only [Ell.Tate.v,Ell.loc,x,E,rho,qp,Function.Periodic.qParam,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  simp [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]
  ring

private def res (k : ℕ) (a : Fin c) : Fin c :=
  ⟨k*a.val % c, Nat.mod_lt _ (NeZero.pos _)⟩
private def carry (k : ℕ) (a : Fin c) := k*a.val / c

private lemma divrem (k : ℕ) (a : Fin c) :
    c * carry k a + (res k a).val = k*a.val :=
  (Nat.div_add_mod _ _)

private def rot {k : ℕ} (hk : k.Coprime c) : Fin c ≃ Fin c :=
  Equiv.ofBijective (res k) <| Finite.injective_iff_bijective.mp fun a b h =>
    Fin.ext <| (Nat.ModEq.cancel_left_of_coprime hk.symm (congrArg Fin.val h)).eq_of_lt_of_lt
      a.isLt b.isLt

private def shift (k : ℕ) (a : Fin c) :=
  (res k a).val * carry k a + c * (carry k a).choose 2

variable (c) in
private def S (k : ℕ) := ∑ a : Fin c, carry k a

variable (c) in
private def E (k : ℕ) := ∑ a : Fin c, shift k a

private lemma spool_eval {k} (hk : k.Coprime c) (w : ℂ) :
    spool (c := c) τ k w =
      fan (q τ) (e w ^ c) / ((-(e w ^ c)) ^ S c k * q τ ^ E c k) := by
  have nq : q τ ≠ 0 := v_ne _
  rw [spool_row τ hk,← fan_walk (c := c) (qnorm τ) nq,← (rot hk).prod_comp
        (fun a => fan (q τ^c) (q τ^a.val * e w ^ c)),
      S,E, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [← divrem, pow_add,pow_mul,mul_assoc,
    fan_translate (by simpa using pow_lt_one₀ (norm_nonneg _) (qnorm τ) (NeZero.ne c))
      (pow_ne_zero _ nq) (by simp [nq,v_ne])]
  rw [shift,pow_add,pow_mul,pow_mul,← mul_neg,mul_pow]
  change _ / _ = fan _ (q τ^(res k a).val * _) / _
  ring

private lemma moments (n : ℕ) :
    (∑ i ∈ range n, (i : ℚ)) = (n-1)*n/2 ∧
    (∑ i ∈ range n, (i : ℚ)^2) = (2*n-1)*(n-1)*n/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih.1,ih.2]
    push_cast
    constructor <;> ring

private lemma S_eq {k} (hk : k.Coprime c) :
    (S c k : ℚ) = ((k:ℚ)-1)*(c-1)/2 := by
  have t (a : Fin c) :
      (c:ℚ) * carry k a = k*(a.val : ℚ) - ((rot hk a).val : ℚ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast divrem k a
  apply mul_left_cancel₀ (NeZero.ne (c:ℚ))
  rw [S,Nat.cast_sum,mul_sum]
  simp_rw [t]
  rw [sum_sub_distrib, (rot hk).sum_comp (fun a => (a.val : ℚ)),
      ← mul_sum,Fin.sum_univ_eq_sum_range (fun i => (i:ℚ)) c,(moments _).1]
  ring

private lemma E_eq {k} (hk : k.Coprime c) :
    (E c k : ℚ) = (((k:ℚ)^2-1)*(2*c-1)*(c-1)/6 - c * ((k-1)*(c-1)/2))/2 := by
  have t (a : Fin c) :
      2 * (c:ℚ) * shift k a =
        k^2 * (a.val:ℚ)^2 - ((rot hk a).val:ℚ)^2 - c^2 * carry k a := by
    change _ = _ - ((res k a).val:ℚ)^2 - _
    rw [← mul_pow, ← Nat.cast_mul,← divrem,shift]
    push_cast
    rw [Nat.cast_choose_two]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℚ) ≠ 0) (NeZero.ne (c:ℚ)))
  rw [E,Nat.cast_sum,mul_sum]
  simp_rw [t]
  rw [sum_sub_distrib,sum_sub_distrib, (rot hk).sum_comp (fun a => (a.val:ℚ)^2),
      ← mul_sum, ← mul_sum,← Nat.cast_sum, ← S, S_eq hk,
      Fin.sum_univ_eq_sum_range (fun i => (i:ℚ)^2) c, (moments _).2]
  ring

private lemma carries (hc : c.Coprime 6) :
    S c 1 = 0 ∧ E c 1 = 0 ∧
    3 * S c 2 = (c-1)/2 + S c 3 ∧
    E c 3 = (c^2-1)/12 + 3 * E c 2 := by
  have h1 := Nat.coprime_one_left c
  have h2 : Nat.Coprime 2 c := hc.symm.of_dvd_left (by decide)
  have h3 : Nat.Coprime 3 c := hc.symm.of_dvd_left (by decide)
  have hS : 2*(3*S c 2)+1 = c + 2*S c 3 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast; rw [S_eq h2,S_eq h3];push_cast; ring
  have hE : 12 * E c 3 + 1 = c^2 + 12*(3*E c 2) := by
    apply Nat.cast_injective (R := ℚ)
    push_cast; rw [E_eq h3,E_eq h2];push_cast; ring
  have : 0 < c^2 := pow_pos (NeZero.pos _) _
  have := NeZero.pos c
  refine ⟨?_,?_,by omega,by omega⟩
  · simpa using S_eq h1
  · simpa using E_eq h1

private lemma prod_eval (hc : c.Coprime 6) (w : ℂ) (hw : c*w ∉ Ell.lattice τ) :
    silk τ w^(c^2) * spool (c := c) τ 2 w^3 /
      (spool (c := c) τ 1 w^3 * spool (c := c) τ 3 w)
      = tinsel c (q τ) (e w) := by
  obtain ⟨s1,d1,s2,d3⟩ := carries hc
  have nx : e w ≠ 0 := v_ne w
  have nq : q τ ≠ 0 := v_ne _
  have nf : fan (q τ) (e w ^ c) ≠ 0 := by
    rw [Ell.Tate.v, ← Complex.exp_nat_mul,mul_left_comm]
    exact silk_ne τ hw
  rw [spool_eval τ (Nat.coprime_one_left c),
    spool_eval τ (k := 2) (hc.symm.of_dvd_left (by decide)),
    spool_eval τ (k := 3) (hc.symm.of_dvd_left (by decide)),
    s1,d1,d3,tinsel,silk,div_pow,mul_pow,← pow_mul, mul_comm (S c 2), s2,pow_add,
    pow_add,pow_mul',pow_zero,pow_zero,mul_one,div_one]
  field_simp

private lemma loc_kill (h : Mark c) :
    c * Ell.loc h τ ∈ Ell.lattice τ := by
  rw [Ell.loc,mul_div_cancel₀ _ (NeZero.ne _)]
  exact Ell.mem_lattice.mpr ⟨(h 0).val,(h 1).val, by push_cast;ring⟩

private lemma avoid (h : Mark c) {w : ℂ} (hw : c*w ∉ Ell.lattice τ) (k : ℕ) :
    w + k * Ell.loc h τ ∉ Ell.lattice τ := by
  intro ha
  have h' := sub_mem (nsmul_mem ha c) (nsmul_mem (loc_kill τ h) k)
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_add,mul_left_comm _ (k:ℂ),add_sub_cancel_right] at h'
  contradiction

private def slot (h : Mark c) (w : ℂ) :=
  silk τ w * silk τ (w+2*Ell.loc h τ) ^ 3 /
    (silk τ (w+Ell.loc h τ) ^ 3 * silk τ (w+3*Ell.loc h τ))

private lemma cut (h : Mark c) (hh : h ≠ 0) {w : ℂ} (hw : c*w ∉ Ell.lattice τ) :
    (Ell.x τ (w+Ell.loc h τ) - Ell.x τ (Ell.loc h τ)) /
    (Ell.x τ (w+2*Ell.loc h τ) - Ell.x τ (Ell.loc h τ)) = slot τ h w := by
  have h0 : Ell.loc h τ ∉ Ell.lattice τ := mt Ell.loc_mem.mp hh
  have h1 := avoid τ h hw 1
  have h2 := avoid τ h hw 2
  norm_num at h1 h2
  rw [clasp τ h0 h1,clasp τ h0 h2]

  set t := Ell.loc h τ
  rw [mul_div_mul_left _ _ (div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (v_ne _)) (pow_ne_zero _ (veil_ne (ok_q τ))))
      (pow_ne_zero _ (silk_ne τ h0))),
    add_sub_cancel_right,
    show w+t+t = w+2*t by ring,
    show w+2*t-t = w+t by ring,
    show w+2*t+t = w+3*t by ring,
    slot,div_div_div_eq]
  unfold t; ring

public lemma stencil_tinsel (hc : c.Coprime 6) (w : ℂ) (hw : c*w ∉ Ell.lattice τ) :
    (∏ h : Mark c with h ≠ 0,
      (Ell.x τ (w+Ell.loc h τ) - Ell.x τ (Ell.loc h τ)) /
      (Ell.x τ (w+2*Ell.loc h τ) - Ell.x τ (Ell.loc h τ))) =
    tinsel c (q τ) (e w) := by
  rw [prod_filter]
  have hw0 : w ∉ Ell.lattice τ := by simpa using avoid τ 0 hw 0
  trans ∏ h : Mark c, slot τ h w
  · refine prod_congr rfl fun h _ => ?_
    by_cases hh : h = 0
    · subst h; simp [slot,Ell.loc]
      field_simp [silk_ne τ hw0]
    · exact (_root_.ite_eq_left hh).trans (cut τ h hh hw)
  rw [← prod_eval τ hc w hw]
  simp [slot, prod_div_distrib, prod_mul_distrib, prod_pow, spool,Mark]

public lemma deriv_tinsel (w : ℂ) (hw : c*w ∉ Ell.lattice τ) :
    HasDerivAt (fun u => tinsel c (q τ) (e u))
      (tinsel c (q τ) (e w) *
        (rho * (c^2 * lfan (q τ) (e w) - c * lfan (q τ) (e w^c) -
          c * (((c-1)/2 : ℕ) : ℂ)))) w := by
  have hw0 : w ∉ Ell.lattice τ := by simpa using avoid τ 0 hw 0
  have eq (z : ℂ) : e z ^ c = e (c*z) := by
    rw [Ell.Tate.v,← Complex.exp_nat_mul,mul_left_comm]; rfl
  have g (z) : tinsel c (q τ) (e z) =
      q τ ^ ((c^2-1)/12) * silk τ z^(c^2) / (-e (c*z))^((c-1)/2) / silk τ (c*z) := by
    rw [tinsel,eq]; rfl
  simp_rw [g,eq]
  have d := (hasDerivAt_id' w).const_mul (c : ℂ)
  have dy := (silk_deriv τ hw).comp w d
  have pow {f : ℂ → ℂ} {x} (h : HasDerivAt f (f w * x) w) (n : ℕ) :
      HasDerivAt (f^n) (f w^n * (n*x)) w := by
    convert! h.pow n using 1
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one]; ring
  have dz : HasDerivAt (fun z : ℂ => -e (c*z)) (-e (c*w) * (c*rho)) w := by
    convert! ((deriv_v _).comp w d).neg using 1
    ring
  have divide {f g : ℂ → ℂ} {x y} (h : HasDerivAt f (f w*x) w)
      (k : HasDerivAt g (g w*y) w) (n : g w ≠ 0) :
      HasDerivAt (f/g) ((f/g) w * (x-y)) w := by
    convert! h.div k n using 1
    rw [Pi.div_apply]
    field_simp
  have h := (pow (silk_deriv τ hw0) (c^2)).const_mul ((q τ) ^ ((c^2-1)/12))
  rw [← mul_assoc] at h
  rw [mul_assoc (silk τ _)] at dy
  convert! divide (divide h (pow dz ((c-1)/2))
      (pow_ne_zero _ (neg_ne_zero.mpr (v_ne _)))) dy (silk_ne τ hw) using 1
  dsimp
  congr 1
  push_cast
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece

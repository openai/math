module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Root.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq.Parity
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Two-descent pairs for star curves and support criteria

This API specializes `Star.Two` to rational star curves. Coordinates
of a Kummer image are classes of `x`, `x-d`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Descent

open Common Common.Cubic
open Two

variable (d : ℕ)

def r : Root (W d) :=
  ⟨0, by simp [rhs, coeff0]⟩

def s : Root (W d) :=
  ⟨d, by simp [rhs, coeff0, coeff1, coeff2]; ring⟩

@[simp] theorem r_a : (r d).a = 0 := rfl
@[simp] theorem s_a : (s d).a = d := rfl

variable [NeZero d]

theorem distinct : (r d).a ≠ (s d).a := (dne d ℚ).symm

section

variable (K : Type) [Field K] [Algebra ℚ K] [CharZero K]

def pair : (E d).pts K →+ Sq K × Sq K :=
  ((r d).map (algebraMap ℚ K)).pair ((s d).map (algebraMap ℚ K))

def im : AddSubgroup (Sq K × Sq K) := (pair d K).range

theorem mem_im (ξ) : ξ ∈ im d K ↔ ∃ P, pair d K P = ξ := Iff.rfl

theorem pair_mem_im (P) : pair d K P ∈ im d K := ⟨_,rfl⟩

theorem pair_eq_zero (P) : pair d K P = 0 ↔ ∃ Q, 2 • Q = P :=
  Root.pair_eq_zero _ _ ((algebraMap ℚ K).injective.ne (distinct d)) _

theorem pair_ne (P : (E d).pts K) (h : y P ≠ 0) :
    pair d K P = (sc (x P), sc (x P - d)) := by
  have h' : 2 • P ≠ 0 := by rwa [Ne,two_nsmul,dup_zero_E]
  erw [pair, Root.pair_off _ _ h']
  simp

theorem pair_D :
    pair d K (D d K) = (sc (-1 : K), sc (-(d:K))) := by
  erw [pair, Root.pair_apply,
    Root.eval_of_x_eq _ (D_ne d K) (by simp),
    Root.eval_of_x_ne _ (D_ne d K) (by simp; exact (dne d K).symm)]
  congr 1
  · simpa [Root.d,rhs',coeff1] using
      sc_mul_of_isSquare (-1 : K) (pow_ne_zero _ (dne d K)) (IsSquare.sq _)
  · simp

theorem pair_Dplus :
    pair d K (Dplus d K) = (sc (d:K), sc (2:K)) := by
  erw [pair, Root.pair_apply,
    Root.eval_of_x_ne _ (Dplus_ne d K) (by simp; exact NeZero.ne d),
    Root.eval_of_x_eq _ (Dplus_ne d K) (by simp)]
  congr 1
  · simp
  · convert sc_mul_of_isSquare (2:K) (pow_ne_zero _ (dne d K)) (IsSquare.sq _) using 2
    simp [Root.d,rhs',coeff1,coeff2]
    ring

end

private theorem image_congr {V U : WeierstrassCurve ℚ} [V.IsElliptic] [U.IsElliptic]
    {a b : Root V} {a' b' : Root U} (he : V = U) (ha : a.a = a'.a) (hb : b.a = b'.a) :
    a.image b = a'.image b' := by
  subst U
  rw [Root.ext ha, Root.ext hb]

theorem im_Q : im d ℚ = (r d).image (s d) := by
  change ((r d).map (algebraMap ℚ ℚ)).image ((s d).map (algebraMap ℚ ℚ)) = _
  apply image_congr <;> simp

def sel : AddSubgroup (Sq ℚ × Sq ℚ) := (r d).sel (s d)

theorem mem_sel (ξ) :
    ξ ∈ sel d ↔
      (∀ p : Nat.Primes, Sq.pairMap (algebraMap ℚ ℚ_[p]) ξ ∈ im d ℚ_[p]) ∧
      Sq.pairMap (algebraMap ℚ ℝ) ξ ∈ im d ℝ :=
  Root.mem_sel_rat (r d) (s d) ξ

theorem im_le_sel : im d ℚ ≤ sel d := by rw [im_Q]; exact Root.image_le_sel ..

theorem pair_mem_sel (P) : pair d ℚ P ∈ sel d := im_le_sel d (pair_mem_im d ℚ P)

instance : Finite (sel d) := Root.finite_sel (r d) (s d) (distinct d)

theorem card_im : Nat.card (im d ℚ) = 2 ^ (E d).rank * 4 := by
  rw [im_Q]; exact Root.card_image _ _ (distinct d)

theorem card_im_padic (p : Nat.Primes) :
    Nat.card (im d ℚ_[p]) = if p.val = 2 then 8 else 4 :=
  Root.card_image_padic p
    ((r d).map (algebraMap ℚ ℚ_[p]))
    ((s d).map (algebraMap ℚ ℚ_[p]))
    ((algebraMap ℚ ℚ_[p]).injective.ne (distinct d))

theorem card_sel :
    Nat.card (sel d) = Nat.card (im d ℚ) * Nat.card (ntors (E d).Sha 2) := by
  rw [im_Q]; exact Root.card_sel _ _ (distinct d)

def toSha : sel d →+ ntors (E d).Sha 2 := Root.toSha _ _ (distinct d)

theorem toSha_surjective : Function.Surjective (toSha d) :=
  Root.toSha_surjective _ _ (distinct d)

theorem toSha_eq_zero (ξ) : toSha d ξ = 0 ↔ ξ.val ∈ im d ℚ := by
  rw [im_Q]; exact Root.toSha_eq_zero _ _ (distinct d) ξ

theorem im_eq_sel_iff :
    im d ℚ = sel d ↔ ∀ c : (E d).Sha, 2 • c = 0 → c = 0 := by
  rw [im_Q]; exact Root.image_eq_sel_iff _ _ (distinct d)

theorem tight (n : ℕ) (hs : Nat.card (sel d) ≤ 2^n * 4) (hn : n ≤ (E d).rank) :
    (E d).rank = n ∧ ∀ c : (E d).Sha, 2 • c = 0 → c = 0 :=
  Root.tight _ _ (distinct d) n hs hn

theorem witness (K : Type) [NontriviallyNormedField K] [Algebra ℚ K]
    [CharZero K] [CompleteSpace K] {ξ} (h : ξ ∈ im d K) :
    ∃ u v : K, u*(u-d)*(u+d) = v^2 ∧ v ≠ 0 ∧ ξ = (sc u, sc (u-d)) := by
  obtain ⟨P,hP,rfl⟩ := Root.exists_off ((r d).map (algebraMap ℚ K)) ((s d).map _) h
  change 2 • (P : (E d).pts K) ≠ 0 at hP
  rw [Ne, two_nsmul, dup_zero_E] at hP
  exact ⟨_,_,(eqnE_fact P).symm,hP,pair_ne d K P hP⟩

section

open WithZero

variable (p : Nat.Primes)

abbrev parity : Sq ℚ_[p] →+ ZMod 2 := Sq.parity Padic.mulValuation

theorem parity_sc (x : ℚ_[p]) : parity p (sc x) = ↑x.valuation := by
  rcases eq_or_ne x 0 with rfl|h
  · simp
  simp [parity, Sq.parity_sc, h, CharTwo.neg_eq]

theorem parity_nat (a : ℕ) :
    parity p (sc (a : ℚ_[p])) = ↑(padicValNat p a) := by rw [parity_sc]; simp

theorem parity_int (a : ℤ) :
    parity p (sc (a : ℚ_[p])) = ↑(padicValNat p a.natAbs) := by
  rw [parity_sc,Padic.valuation_intCast]
  simp [padicValInt]

private theorem unit (a : ℕ) (h : ¬ p.val ∣ a) :
    Padic.mulValuation (a : ℚ_[p]) = 1 := by
  have ha : a ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  simp [ha,padicValNat.eq_zero_of_not_dvd h]

private theorem v_one (x : ℚ_[p]) : Padic.mulValuation x = 1 ↔ ‖x‖ = 1 := by
  rcases eq_or_ne x 0 with rfl|h
  · simp
  rw [Padic.norm_eq_zpow_log_mulValuation h, ← zpow_zero (p.val:ℝ),
    (zpow_right_strictMono₀ (by exact_mod_cast p.2.one_lt : 1 < (p.val:ℝ))).injective.eq_iff]
  constructor
  · intro he; rw [he, log_one]
  · intro he
    rw [← exp_log ((map_ne_zero Padic.mulValuation).mpr h), he, exp_zero]

private theorem surj : Function.Surjective (Padic.mulValuation (p := p.val)) := by
  intro z
  rcases eq_or_ne z 0 with rfl|hz
  · exact ⟨0, map_zero _⟩
  refine ⟨(p.val:ℚ_[p]) ^ (-log z), ?_⟩
  simp [p.2.ne_zero,exp_log hz]

theorem parity_zero_iff (z) :
    parity p z = 0 ↔ ∃ x : ℚ_[p], ‖x‖ = 1 ∧ sc x = z := by
  rw [parity, Sq.parity_eq_zero _ (surj p)]
  simp only [v_one]

theorem im_parity1 (hp : ¬ p.val ∣ d) {ξ} (h : ξ ∈ im d ℚ_[p]) :
    parity p ξ.1 = 0 := by
  obtain ⟨u,v,e,hv,rfl⟩ := witness d _ h
  have vz := unit p d hp
  exact Sq.parity_triple (y := u-d) (z := u+d) _
    (e.symm ▸ IsSquare.sq _) (by rw [e]; exact pow_ne_zero _ hv)
    (by rw [sub_sub_cancel, vz])
    (by rw [sub_add_cancel_left, Valuation.map_neg, vz])

theorem im_parity2 (hp : ¬ p.val ∣ 2*d) {ξ} (h : ξ ∈ im d ℚ_[p]) :
    parity p ξ.2 = 0 := by
  obtain ⟨u,v,e,hv,rfl⟩ := witness d _ h
  have vd := unit p d fun hd => hp (dvd_mul_of_dvd_right hd _)
  rw [mul_comm u] at e
  refine Sq.parity_triple (y := u) (z := u+d) _
    (e.symm ▸ IsSquare.sq _) (by rw [e]; exact pow_ne_zero _ hv) ?_ ?_
  · rw [sub_sub_cancel_left, Valuation.map_neg, vd]
  · rw [show u-d-(u+d) = -↑(2*d) by push_cast; ring, Valuation.map_neg]
    exact unit p _ hp

end

theorem squarefree (z : Sq ℚ) :
    ∃ a : ℤ, z = sc (a : ℚ) ∧ Squarefree a := by
  obtain ⟨x,hx,rfl⟩ := z.exists_rep
  let b : ℤ := x.num * x.den
  have e : (b : ℚ) = x * x.den^2 := by
    rw [sq, ← mul_assoc, x.mul_den_eq_num]
    simp [b]
  have hn : (x.den:ℚ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast x.den_ne_zero)
  have hb' : (b : ℚ) ≠ 0 := e.symm ▸ mul_ne_zero hx hn
  have hb : b ≠ 0 := by exact_mod_cast hb'
  obtain ⟨n,m,emn,hm⟩ := exists_sq_mul_squarefree b.natAbs
  let a := b.sign * (m : ℤ)
  have e0 : a * n^2 = b := by
    simpa only [a,mul_assoc,mul_comm (m:ℤ), ← Nat.cast_pow,
      ← Nat.cast_mul, emn] using b.sign_mul_natAbs
  have e1 : (a:ℚ) * n^2 = b := by exact_mod_cast e0
  refine ⟨a,?_,Int.squarefree_natAbs.mp ?_⟩
  · rw [← sc_mul_of_isSquare x hn (IsSquare.sq _), ← e, ← e1]
    exact sc_mul_of_isSquare _ (right_ne_zero_of_mul (e1.symm ▸ hb')) (IsSquare.sq _)
  · simpa only [a, Int.natAbs_mul, Int.natAbs_sign, _root_.ite_eq_right hb, Int.natAbs_natCast,one_mul]

/-- Support from local parity. -/
theorem supported (z : Sq ℚ) (n : ℕ)
    (h : ∀ p : Nat.Primes, ¬ p.val ∣ n →
      parity p (Sq.map (algebraMap ℚ ℚ_[p]) z) = 0) :
    ∃ a : ℤ, z = sc (a : ℚ) ∧ Squarefree a ∧ a ∣ (n:ℤ) := by
  obtain ⟨a,rfl,ha⟩ := squarefree z
  refine ⟨a,rfl,ha,?_⟩
  by_cases hz : n = 0
  · simp [hz]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  have ha' := Int.squarefree_natAbs.mpr ha
  rw [← Nat.prod_primeFactors_of_squarefree ha']
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ?_)
    (Nat.prod_primeFactors_dvd n)
  intro p hp
  obtain ⟨hp,hpa,-⟩ := Nat.mem_primeFactors.mp hp
  apply hp.mem_primeFactors _ hz
  by_contra hpn
  specialize h ⟨p,hp⟩ hpn
  rw [Sq.map_sc,map_intCast,parity_int, ← Nat.factorization_def _ hp,
    Nat.factorization_eq_one_of_squarefree ha' hp hpa, Nat.cast_one] at h
  exact one_ne_zero h

theorem support1 {ξ} (h : ξ ∈ sel d) :
    ∃ a : ℤ, ξ.1 = sc (a:ℚ) ∧ Squarefree a ∧ a ∣ (d:ℤ) :=
  supported _ d fun p hp => im_parity1 d p hp (((mem_sel d _).mp h).1 p)

theorem support2 {ξ} (h : ξ ∈ sel d) :
    ∃ a : ℤ, ξ.2 = sc (a:ℚ) ∧ Squarefree a ∧ a ∣ (2*d:ℤ) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    supported ξ.2 (2*d) (fun p hp => im_parity2 d p hp (((mem_sel d _).mp h).1 p))

open Polynomial in
theorem sc_close {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (h : ‖x-y‖ < ‖(2:ℚ_[p])‖^2 * ‖x‖) : sc x = sc y := by
  have ht : ‖(2:ℚ_[p])‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by
    simpa using Padic.norm_int_le_one (p:=p) 2)
  have hl : ‖x-y‖ < ‖x‖ :=
    h.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht)
  have hx := (norm_nonneg _).trans_lt hl
  have nx := norm_pos_iff.mp hx
  have ny : y ≠ 0 := by rintro rfl; simp at hl
  have h' : ‖1-y/x‖ < ‖(2:ℚ_[p])‖^2 := by
    rw [one_sub_div nx, norm_div]; exact (div_lt_iff₀ hx).mpr h
  let a : ℤ_[p] := ⟨y/x, by
    have := Padic.nonarchimedean 1 (-(1-y/x))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_one, norm_neg] at this
    exact this.trans (max_le le_rfl (h'.le.trans ht))⟩
  obtain ⟨z,hz,-⟩ := hensels_lemma (a := (1 : ℤ_[p])) (F := X^2-C a) (by
    simp
    rw [PadicInt.norm_def,PadicInt.norm_def]
    push_cast
    rw [one_add_one_eq_two]
    exact h')
  rw [eq_comm, ← Sq.add_eq_zero, ← sc_div ny nx, sc_eq_zero]
  refine ⟨(z:ℚ_[p]), ?_⟩
  have e : z*z = a := by simpa [sq,sub_eq_zero] using hz
  change (a:ℚ_[p]) = _
  rw [← e]
  rfl

theorem sc_close_odd {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2)
    {x y : ℚ_[p]} (h : ‖x-y‖ < ‖x‖) : sc x = sc y := by
  have ht : ‖(2:ℚ_[p])‖ = 1 := by
    rw [← Nat.cast_ofNat, Padic.norm_natCast_eq_one_iff, hp.1.coprime_iff_not_dvd,
      Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two]
    exact h2
  apply sc_close
  simpa [ht]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Descent

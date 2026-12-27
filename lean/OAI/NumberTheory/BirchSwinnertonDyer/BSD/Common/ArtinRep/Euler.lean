module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.SeedConductor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.EulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries

/-!
# Euler coefficients in degree two

Integral, polynomial growth, twist recurrence, Dirichlet series.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

open Modular Module Polynomial

variable (A : ArtinRep ℚ) (p : Nat.Primes)

@[expose] def τ := A.euler.tr (ratPlace p) 1
@[expose] def δ := (A.τ p ^ 2 - A.euler.tr (ratPlace p) 2) / 2

open scoped ComplexConjugate


lemma deg : (A.euler (ratPlace p)).natDegree = A.fixedDim (ratPlace p) := by
  rw [euler,frobPoly_eq, LinearMap.charpoly_natDegree]
  rfl

lemma unram_poly (h : ¬ p.val ∣ A.N) :
    A.euler (ratPlace p) = (A.ρ (Frob p)).charpoly :=
  frobPoly_unramified _ _ _ ((A.not_dvd_N p).mp h)

lemma τ_unram (h : ¬ p.val ∣ A.N) : A.τ p = A.character (Frob p) := by
  rw [τ,Euler.tr_eq_trace (A.unram_poly p h),pow_one]
  rfl

/-- As `euler_root`, also recording integrality. -/
private lemma root_spec {x : ℂ} (hx : x ∈ (A.euler (ratPlace p)).roots) :
    ‖x‖ = 1 ∧ IsIntegral ℤ x := by
  refine ⟨A.euler_root _ hx,?_⟩
  let := A.finite_image
  let n := Nat.card A.Image
  have e : frobOp false A.ρ (ratPlace p) ^ n = 1 := by
    rw [frobOp, ← map_pow]
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change A.faithful (((Frob p : Gℚ) ^ n : Gℚ) : A.Image) y = y
    rw [QuotientGroup.mk_pow, pow_card_eq_one', map_one]; rfl
  rw [euler,frobPoly_eq] at hx
  have hr : x ^ n ∈ (frobOp false A.ρ (ratPlace p) ^ n).charpoly.roots := by
    rw [roots_charpoly_pow]
    exact Multiset.mem_map.mpr ⟨_,hx,rfl⟩
  rw [e,LinearMap.charpoly_one] at hr
  have hz := Polynomial.isRoot_of_mem_roots hr
  rw [Polynomial.IsRoot.def,eval_pow,eval_sub,eval_X,eval_one] at hz
  apply IsIntegral.of_pow (show 0 < n from Nat.card_pos)
  rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)]
  exact isIntegral_one

lemma poly_split (hd : A.dim = 2) :
    IsIntegral ℤ (A.τ p) ∧ IsIntegral ℤ (A.δ p) ∧ ‖A.τ p‖ ≤ 2 ∧ ‖A.δ p‖ ≤ 1 ∧
      (A.euler (ratPlace p)).reverse = 1 - C (A.τ p) * X + C (A.δ p) * X ^ 2 ∧
      (A.δ p ≠ 0 → A.δ p * conj (A.τ p) = A.τ p) := by
  let P := A.euler (ratPlace p)
  have s := IsAlgClosed.splits P
  have c : P.roots.card ≤ 2 := by
    rw [← s.natDegree_eq_card_roots]
    exact (A.euler_degree _).trans hd.le
  have e := s.eq_prod_roots_of_monic (A.euler_good.monic _)
  rcases (show P.roots.card = 0 ∨ P.roots.card = 1 ∨ P.roots.card = 2 by omega)
    with h|h|h <;> unfold P at *
  · have r := Multiset.card_eq_zero.mp h
    rw [r] at e
    unfold δ τ Euler.tr
    rw [r,e]
    simp [isIntegral_zero]
    simpa using (reverse_C (1 : ℂ))
  · obtain ⟨x,r⟩ := Multiset.card_eq_one.mp h
    obtain ⟨nx,ix⟩ := A.root_spec p (x:=x) (by simp [r])
    have t : A.τ p = x := by simp [τ,Euler.tr,r]
    have d : A.δ p = 0 := by simp [δ,t,Euler.tr,r]
    rw [r] at e
    rw [t,d,e]
    norm_num [ix,nx,isIntegral_zero,Euler.reverse_X_sub_C]
  · obtain ⟨x,y,r⟩ := Multiset.card_eq_two.mp h
    obtain ⟨nx,ix⟩ := A.root_spec p (x:=x) (by simp [r])
    obtain ⟨ny,iy⟩ := A.root_spec p (x:=y) (by simp [r])
    have t : A.τ p = x+y := by simp [τ,Euler.tr,r]
    have d : A.δ p = x*y := by simp [δ,t,Euler.tr,r]; ring
    rw [r] at e
    rw [t,d,e]
    refine ⟨ix.add iy,ix.mul iy,(norm_add_le ..).trans (by linarith),by simp [nx,ny],?_,?_⟩
    · simp [reverse_mul_of_domain,Euler.reverse_X_sub_C]
      ring
    · intro _
      have e₁ : x * conj x = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,nx]; simp
      have e₂ : y * conj y = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ny]; simp
      rw [map_add]
      linear_combination y * e₁ + x * e₂


lemma δ_unram (hd : A.dim = 2) (h : ¬ p.val ∣ A.N) :
    A.δ p = LinearMap.det (A.ρ (Frob p)) := by
  rw [LinearMap.det_eq_sign_charpoly_coeff, show finrank ℂ A = 2 from hd]
  have t := congrArg (fun P => P.coeff 2) (A.poly_split p hd).2.2.2.2.1
  rw [A.unram_poly p h,coeff_reverse, LinearMap.charpoly_natDegree,
    show finrank ℂ A = 2 from hd] at t
  simpa [coeff_C_mul, coeff_X, coeff_one, revAt] using t.symm

private def recu : ℕ → ℂ
  | 0 => 1
  | 1 => A.τ p
  | k+2 => A.τ p * recu (k+1) - A.δ p * recu k

private def recNat (n k : ℕ) : ℂ :=
  if h : n.Prime then A.recu ⟨_,h⟩ k else 1

/-- Degree-two Euler coefficients. -/
def a (n : ℕ) : ℂ := if n = 0 then 0 else n.factorization.prod A.recNat

@[simp] lemma a_zero : A.a 0 = 0 := by simp [a]
@[simp] lemma a_one : A.a 1 = 1 := by simp [a]

lemma a_mul {m n : ℕ} (h : m.Coprime n) : A.a (m*n) = A.a m * A.a n := by
  by_cases u : m = 0; · simp [u]
  by_cases v : n = 0; · simp [v]
  simp [a,u,v,Nat.factorization_mul u v,Finsupp.prod_add_index_of_disjoint
    (show Disjoint m.factorization.support n.factorization.support from h.disjoint_primeFactors)]


private lemma a_pow (k : ℕ) : A.a (p.val ^ k) = A.recu p k := by
  simp [a,p.prop.ne_zero,Nat.factorization_pow,p.prop.factorization,Finsupp.smul_single]
  rw [Finsupp.prod_single_index]
  · rw [recNat,_root_.dite_eq_left p.prop]; rfl
  · rw [recNat,_root_.dite_eq_left p.prop,recu]

lemma a_prime : A.a p = A.τ p := by simpa [recu] using A.a_pow p 1

lemma a_pow_rec (k : ℕ) :
    A.a (p.val ^ (k+2)) = A.τ p * A.a (p.val ^ (k+1)) - A.δ p * A.a (p.val ^ k) := by
  rw [a_pow,a_pow,a_pow,recu]

lemma a_rec (n : ℕ) :
    A.a (p*n) = A.τ p * A.a n - A.δ p * if p.val ∣ n then A.a (n/p) else 0 := by
  split
  · next hn =>
    obtain ⟨m,rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ p.prop.pos]
    rcases eq_or_ne m 0 with rfl|hne
    · simp
    obtain ⟨k,r,hr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne _ p.prop.ne_one
    have e t := A.a_mul ((p.prop.coprime_iff_not_dvd.mpr hr).pow_left t)
    rw [← mul_assoc p.val (_^k), ← pow_succ', ← mul_assoc,← pow_succ',
      e,e,e,a_pow_rec]
    ring
  · next hn =>
    rw [a_mul _ (p.prop.coprime_iff_not_dvd.mpr hn),a_prime,mul_zero,sub_zero]


lemma prime_induction {P : ℕ → Prop}
    (h0 : P 0) (h1 : P 1) (hp : ∀ (p : Nat.Primes) (n : ℕ), P n → P (n / p) → P (p*n)) (n : ℕ) :
    P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · rwa [z]
    by_cases u : n = 1
    · rwa [u]
    obtain ⟨p,pp,m,rfl⟩ := Nat.exists_prime_and_dvd u
    have hm : m < p*m := by
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt (Nat.pos_of_ne_zero (right_ne_zero_of_mul z))
    exact hp ⟨p,pp⟩ _ (ih _ hm) (ih _ ((Nat.div_le_self ..).trans_lt hm))

lemma norm_a (hd : A.dim = 2) (n : ℕ) : ‖A.a n‖ ≤ (n : ℝ) ^ 2 := by
  induction n using prime_induction with
  | h0 => simp
  | h1 => simp
  | hp p n i j =>
    rw [a_rec,Nat.cast_mul,mul_pow]
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul]
    obtain ⟨-,-,ht,hδ,-⟩ := A.poly_split p hd
    apply le_trans (b:=2 * (n:ℝ)^2 + 1 * (n:ℝ)^2)
    · gcongr
      split
      · exact j.trans (by gcongr; exact Nat.div_le_self ..)
      · simp
    · have : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
      rw [← add_mul]; gcongr; nlinarith


lemma integral_a (hd : A.dim = 2) (n : ℕ) : IsIntegral ℤ (A.a n) := by
  induction n using prime_induction with
  | h0 => rw [a_zero]; exact isIntegral_zero
  | h1 => rw [a_one]; exact isIntegral_one
  | hp p n i j =>
    obtain ⟨ht,hd,-⟩ := A.poly_split p hd
    rw [a_rec]
    exact (ht.mul i).sub (hd.mul (by split; exact j; exact isIntegral_zero))

private lemma tr_char (n : ℕ) :
    A.euler.tr (ratPlace p) n =
      (inertiaRep A.ρ (ratPlace p).inertia).character ((ratPlace p).frob false ^ n) := by
  rw [Euler.tr_eq_trace (show A.euler _ = _ from frobPoly_eq ..),frobOp, ← map_pow]
  rfl

lemma a_mem (K : Subfield ℂ) (h : ∀ g, A.character g ∈ K) (n : ℕ) :
    A.a n ∈ K := by
  induction n using prime_induction with
  | h0 => simp
  | h1 => simp
  | hp p n i j =>
    have ht r : A.euler.tr (ratPlace p) r ∈ K := by
      let v := ratPlace p
      obtain ⟨Q,_,s,hs⟩ := trace_sample (fun _ : Unit => A) _ (v.frob false ^ r)
      rw [A.tr_char, hs (), Fintype.expect_eq_sum_div_card]
      exact K.div_mem (K.sum_mem (fun _ _ => h _)) (by simp)
    rw [a_rec]
    exact K.sub_mem (K.mul_mem (ht 1) i) (K.mul_mem
      (K.div_mem (K.sub_mem (K.pow_mem (ht 1) _) (ht 2)) (by simp))
      (by split; exact j; exact K.zero_mem))


private lemma tr_zero (h : A.fixedDim (ratPlace p) = 0) (n) :
    A.euler.tr (ratPlace p) n = 0 := by
  have c := (IsAlgClosed.splits (A.euler (ratPlace p))).natDegree_eq_card_roots
  rw [deg,h] at c
  simp [Euler.tr,Multiset.card_eq_zero.mp c.symm]

lemma a_vanish (h : A.fixedDim (ratPlace p) = 0) (n : ℕ) : A.a (p*n) = 0 := by
  simp [a_rec,δ,τ,A.tr_zero p h]

variable (q : Nat.Primes) (χ : DirichletCharacter ℂ q)

private lemma tr_tw_ne (hp : p ≠ q) (n : ℕ) :
    (A.tw q χ).euler.tr (ratPlace p) n = χ p.val ^ n * A.euler.tr (ratPlace p) n := by
  rw [tr_char,tr_char]
  obtain ⟨Q,_,s,hs⟩ := trace_sample (fun b : Bool => if b then A.tw q χ else A) _
    ((ratPlace p).frob false ^ n)
  have t := hs true
  have f := hs false
  rw [_root_.ite_eq_left rfl] at t
  rw [_root_.ite_eq_right (show false ≠ true by decide)] at f
  rw [t,f,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [A.character_tw,map_mul,gal_inertia q χ hp (s x).2,mul_one,
    SubgroupClass.coe_pow,map_pow,FPlace.frob_false, ← Frob_eq,gal_frob q χ hp]


lemma a_tw (hq : ¬ q.val ∣ A.N) (hc : χ ≠ 1) (n : ℕ) :
    (A.tw q χ).a n = χ n * A.a n := by
  induction n using prime_induction with
  | h0 => simp
  | h1 => simp
  | hp p n i j =>
    by_cases hp : p = q
    · subst p
      rw [a_vanish _ _ (A.fixedDim_tw q χ hq hc)]
      simp [MulChar.map_zero χ]
    have t : (A.tw q χ).τ p = χ p.val * A.τ p := by simp [τ,A.tr_tw_ne p q χ hp]
    have d : (A.tw q χ).δ p = χ p.val ^ 2 * A.δ p := by
      rw [δ,t,A.tr_tw_ne p q χ hp,δ]; ring
    rw [a_rec,a_rec,i,j,t,d,Nat.cast_mul,map_mul]
    split
    · next h =>
      have e : χ n = χ p.val * χ (n/p:ℕ) := by
        rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' h]
      rw [e]; ring
    · ring


private lemma recip {f : ℕ → ℂ} {x y : ℂ} (hf : Summable f)
    (h0 : f 0 = 1) (h1 : f 1 = x) (h : ∀ n, f (n+2) = x * f (n+1) - y * f n) :
    ∑' n, f n = (1 - x + y)⁻¹ := by
  have hf' := (summable_nat_add_iff 1).mpr hf
  have e := hf.tsum_eq_zero_add
  have d : ∑' n, f (n+1) = x + (x * ∑' n, f (n+1) - y * ∑' n, f n) := by
    conv_lhs => rw [hf'.tsum_eq_zero_add]
    simp_rw [show ∀ n, f (n+1+1) = _ from h]
    rw [(hf'.mul_left _).tsum_sub (hf.mul_left _),tsum_mul_left,tsum_mul_left,h1]
  rw [h0] at e
  exact eq_inv_of_mul_eq_one_left (by linear_combination (1-x)*e + d)


lemma series (hd : A.dim = 2) {s : ℂ} (hs : 3 < s.re) :
    HasSum (fun n => A.a n * (n:ℂ)^(-s)) (A.euler.L s) := by
  let f (n : ℕ) := A.a n * (n:ℂ)^(-s)
  have hf : Summable f := by
    refine (Real.summable_nat_rpow.mpr (show 2 + -s.re < -1 by linarith)).of_norm_bounded
      (fun n => ?_)
    dsimp [f]
    rcases eq_or_ne n 0 with rfl|hn
    · simp; positivity
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.neg_re,Real.rpow_add (by positivity),Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (A.norm_a hd _) (by positivity)
  have hm {m n : ℕ} (h : m.Coprime n) : f (m*n) = f m * f n := by
    simp [f,A.a_mul h,Complex.natCast_mul_natCast_cpow]
    ring
  apply hf.hasSum_iff.mpr
  rw [← EulerProduct.eulerProduct_tprod (by simp [f]) hm hf.norm (by simp [f])]
  refine tprod_congr fun p => ?_
  change _ = ((A.euler (ratPlace p)).reverse.eval ((p.val:ℂ)^(-s)))⁻¹
  rw [(A.poly_split p hd).2.2.2.2.1]
  simp only [eval_add,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C]
  refine recip (hf.comp_injective (pow_right_strictMono₀ p.prop.one_lt).injective)
    (by simp [f]) (by simp [f,a_prime]) (fun k => ?_)
  dsimp only [Function.comp_apply,f]
  rw [A.a_pow_rec]
  rw [pow_succ p.val (k+1),Nat.cast_mul,Complex.natCast_mul_natCast_cpow,
    pow_succ p.val k,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

module

public import OAI.NumberTheory.Beal.TwoCubes.Data
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import OAI.NumberTheory.Beal.Cyclic.LocalRoot
import OAI.NumberTheory.Beal.Numerics

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra
open Cyclic Cyclic.Fiber Real

variable {K : Type*} [Field K]

private lemma root (f : Eisenstein →+* K) : Shape.hex.Root (f ω) := by
  simp [Shape.Root, Shape.e, ← map_pow, omega_sq]

private lemma switch (f g : Eisenstein →+* K) (ne : g ω ≠ f ω) (z : Eisenstein) :
    g z = f (star z) := by
  have e := ((root f).cases (root g)).resolve_left ne
  rw [expand g z, expand f (star z), e]
  simp [Shape.e]
  ring

private lemma options (f g : Eisenstein →+* K) :
    g = f ∨ ∀ z, g z = f (star z) := by
  by_cases eq : g ω = f ω
  · exact .inl (RingHom.ext fun z => by rw [expand g z, expand f z, eq])
  · exact .inr (switch f g eq)

namespace Solution

variable (S : Solution)

private def num (i : Bool) : Eisenstein := bif i then S.X else S.Z

private lemma star_num (i : Bool) : star (S.num i) = (-1)^S.e * S.num (!i) := by
  rcases S.case_e with e|e <;> cases i <;> simp [num, Z, e]

private lemma star_Y : star S.Y = (-1)^S.e * S.Y := by
  rw [Y, star_add, add_comm, mul_add]
  exact congrArg₂ _ (S.star_num false) (S.star_num true)

private lemma complement (i : Bool) : S.num i - S.Y = -S.num (!i) := by
  cases i <;> simp [num, Y]

private lemma numerator [CharZero K] (f : Eisenstein →+* K) (i : Bool) : f (S.num i) ≠ 0 := by
  have ne : f S.X * f S.Z ≠ 0 := by
    rw [← map_mul, S.prod, map_intCast]
    exact_mod_cast (mul_ne_zero (pow_ne_zero _ (by decide : (-1:ℤ) ≠ 0))
      (pow_ne_zero _ S.q_pos.ne'))
  cases i
  · exact right_ne_zero_of_mul ne
  · exact left_ne_zero_of_mul ne

private lemma family (f : Eisenstein →+* Qbar) :
    four.Family (fun i => f (S.num i)) (fun _ => f S.Y) := by
  refine ⟨S.numerator f, fun i => ?_, fun i => ?_, nofun, ?_⟩
  · suffices f (sqrtm3^S.e) * f S.Y ≠ 0 from right_ne_zero_of_mul this
    rw [← map_mul, S.equation]
    simp [map_ofNat,S.ne]
  · rw [Ne, ← sub_eq_zero, ← map_sub, S.complement, map_neg, neg_eq_zero]
    exact S.numerator f _
  · intro σ i
    rw [map_div₀, ← RingHom.comp_apply, ← RingHom.comp_apply]
    rcases options f (σ.comp f) with eq|sw
    · exact ⟨i,by rw [eq]⟩
    · refine ⟨!i,?_⟩
      rw [sw, sw, S.star_num, S.star_Y, map_mul, map_mul,
        mul_div_mul_left _ _ (by simp)]

/-- Common log magnitude of both marked terms. -/
private def height : ℝ := S.n * log S.α.norm / 2

private def overhead : ℝ := log (1 + √2)

private lemma arch_bound (f : Eisenstein →+* ℂ) (i : Bool) :
    four.arch (f (S.num i)) (f S.Y) ≤ overhead + S.height / 2 := by
  let x := ‖f S.X‖
  have xp : 0 < x := norm_pos_iff.mpr (S.numerator f true)
  have eq : ‖f S.Z‖ = x := by
    have sw := switch f ((starRingEnd ℂ).comp f) (root f).conj_ne S.X
    simp [Z, ← sw, x]
  have mag : ‖f (S.num i)‖ = x := by cases i; exact eq; rfl
  have prod : x * x = (S.α.norm : ℝ)^S.n := calc
    _ = ‖f S.X‖ * ‖f S.Z‖ := by rw [eq]
    _ = _ := by
      rw [← norm_mul, ← map_mul, S.prod, map_intCast]
      push_cast
      have qp : 0 ≤ (S.α.norm : ℝ) := by exact_mod_cast S.q_pos.le
      simp [abs_of_nonneg qp]
  have hx : S.height = log x := by
    rw [height, ← log_pow, ← prod, log_mul xp.ne' xp.ne']
    ring
  rw [arch, mag, show 2 / four.d = 1/2 from by norm_num [d_four], ← sqrt_eq_rpow,
    ← sqrt_eq_rpow, overhead, hx, ← log_sqrt xp.le, ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [add_mul, one_mul, ← sqrt_mul (by norm_num)]
  gcongr
  rw [Y, map_add, two_mul]
  exact (norm_add_le ..).trans_eq (by rw [eq])

section finite

open Shape

variable {p : ℕ} [Fact p.Prime] {a b : Eisenstein} {x y : ℝ}
  {f : Eisenstein →+* PadicAlgCl p}

private lemma basic (f : Eisenstein →+* PadicAlgCl p) (a : Eisenstein) :
    JBound (f a) 0 (-hex.vd p) := by
  have int (z : ℤ) : JBound (z : PadicAlgCl p) 0 (-hex.vd p) :=
    (JBound.intCast z).mono le_rfl (neg_nonpos.mpr (hex.vd_nonneg p))
  rw [expand f a]
  exact (int a.re).add (by simpa using (int a.im).mul (root f).jet.bound)

private lemma cop (c : IsCoprime a b)
    (ha : VExact p (f a) x) (hb : VExact p (f b) y) : min x y = 0 := by
  obtain ⟨u,v,eq⟩ := c
  have le := ((basic f u).val.mul ha.bound).add_min ((basic f v).val.mul hb.bound)
  rw [zero_add, zero_add, ← map_mul, ← map_mul, ← map_add, eq, map_one] at le
  exact le_antisymm (VExact.one.bound_iff.mp le) (le_min
    (ha.bound_iff.mp (basic f a).val)
    (hb.bound_iff.mp (basic f b).val))

private lemma unit_pays (ha : VExact p (f a) 0) :
    four.Pays (f a) 0 (hex.vd p) := by
  have jet := (basic f a).exact ha
  exact ⟨le_rfl, jet.mono (by linarith only [hex.vd_le p]), by simpa using jet⟩

private lemma pays (jet : JExact (f a) x (x-1)) (ok : x = 0 ∨ 1 ≤ hex.vd p + x/4) :
    four.Pays (f a) x (hex.vd p) := by
  rcases ok with rfl | le
  · exact unit_pays jet.val
  · refine ⟨jet.val.bound_iff.mp (basic f a).val, jet, jet.mono ?_⟩
    rw [d_four]
    gcongr

private lemma pays_split (c : IsCoprime a b) {v : ℝ}
    (prod : JExact (f a * f b) v (v-1)) (big : v = 0 ∨ 5 ≤ v)
    (ha : VExact p (f a) x) (hb : VExact p (f b) y) :
    four.Pays (f a) x (hex.vd p) ∧ (x = 0 ∨ 5 ≤ x) := by
  have min0 := cop c ha hb
  rcases le_total x y with le|le
  · obtain rfl := (min_eq_left le).symm.trans min0
    exact ⟨unit_pays ha, .inl rfl⟩
  obtain rfl := (min_eq_right le).symm.trans min0
  obtain rfl : v = x := by simpa using prod.val.unique (ha.mul hb)
  have jet := prod.div_loss (unit_pays hb).one
  rw [mul_div_cancel_right₀ _ hb.ne, sub_zero] at jet
  refine ⟨pays jet (big.imp_right ?_), big⟩
  intro ge; linarith only [ge, hex.vd_nonneg p]

private lemma order_big {k : ℕ} : (S.n : ℝ) * k = 0 ∨ 5 ≤ (S.n : ℝ) * k := by
  by_cases h : k = 0
  · simp [h]
  · right; exact_mod_cast S.five.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))

omit [Fact p.Prime] in
private lemma paid {k : ℕ}
    (hx : x = (S.e * (S.n-1) : ℕ) * (2 * hex.vd p) +
      (S.n : ℝ) * k - S.e * hex.vd p) :
    x = 0 ∨ 1 ≤ hex.vd p + x/4 := by
  have sn : (4:ℝ) ≤ (S.n-1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt S.five
  by_cases z : S.e = 0 ∨ hex.vd p = 0
  · have eq : x = (S.n : ℝ) * k := by rcases z with e|e <;> simp [hx, e]
    rw [eq]
    exact (S.order_big (k := k)).imp_right fun ge => by
      linarith only [ge, hex.vd_nonneg p]
  push Not at z
  have e := S.case_e.resolve_left z.1
  have vd : hex.vd p = 1/2 := by
    have ne := z.2
    simp only [Shape.vd, wild] at ne ⊢
    split <;> simp_all only [ite_false, zero_div, ne_eq, not_true_eq_false]
  right
  rw [hx, e, vd, one_mul, Nat.cast_one]
  linarith only [sn, show 0 ≤ (S.n : ℝ) * k from by positivity]

private lemma pays_Y (f : Eisenstein →+* PadicAlgCl p) :
    ∃ y, four.Pays (f S.Y) y (hex.vd p) := by
  have rho : JExact (f sqrtm3) (hex.vd p) (hex.vd p - 1) := by
    rw [show f sqrtm3 = hex.det (f ω) by
      rw [show sqrtm3 = ω + (ω + 1) from by decide]
      simp [det, vel, Shape.e]]
    exact (root f).jet_det
  have three := (rho.pow_loss 2).neg
  rw [← map_pow, sqrtm3_sq, map_neg, neg_neg, Nat.cast_ofNat] at three
  have d := rho.pow_loss S.e
  rw [← map_pow] at d
  have sjet := JExact.intCast (p := p) S.ne
  rw [← map_intCast f] at sjet
  have jet := ((three.pow_loss (S.e*(S.n-1))).mul_loss (sjet.pow_loss S.n)).neg.div_loss d
  rw [← map_pow, ← map_pow, ← map_mul, ← map_neg, ← S.equation, map_mul,
    mul_div_cancel_left₀ _ d.val.ne] at jet
  exact ⟨_, pays jet (S.paid rfl)⟩

private lemma finite_bound (f : Eisenstein →+* PadicAlgCl p) (j : ℝ) :
    ∃ u : Bool → ℝ,
      (∀ i, four.Input 5 j (f (S.num i)) (f S.Y) (u i)) ∧
      2 * (j * ((S.n : ℝ) * padicValInt p S.α.norm / 2) - hex.vd p) ≤ ∑ i, u i := by
  choose v hv using fun i => VExact.exists (p := p) (S.numerator f i)
  let w := (S.n : ℝ) * padicValInt p S.α.norm
  have prod : JExact (f S.X * f S.Z) w (w-1) := by
    have pos := (JExact.intCast (p := p) S.q_pos.ne').pow_loss S.n
    rw [← map_mul, S.prod, map_intCast]
    rcases S.case_e with e|e
    · simpa [e] using pos
    · simpa [e] using pos.neg
  have both (i : Bool) :
      four.Pays (f (S.num i)) (v i) (hex.vd p) ∧ (v i = 0 ∨ 5 ≤ v i) := by
    cases i
    · rw [mul_comm] at prod
      exact pays_split S.cop_XZ.symm prod S.order_big (hv false) (hv true)
    · exact pays_split S.cop_XZ prod S.order_big (hv true) (hv false)
  obtain ⟨y,pay⟩ := S.pays_Y f
  refine ⟨fun i => j * v (!i) - hex.vd p, ?_, ?_⟩
  · intro i
    refine .mk (both i).1 pay (cop ?_ (hv i) pay.one.val) ?_ (both (!i)).2
      (hex.vd_nonneg p) le_rfl
    · cases i
      · simpa [num,Y] using S.cop_XZ.symm.add_mul_left_right 1
      · rw [Y, add_comm]; simpa [num] using S.cop_XZ.add_mul_left_right 1
    · rw [← map_sub, S.complement, map_neg]
      exact (both (!i)).1.one.neg
  · have eq := prod.val.unique ((hv true).mul (hv false))
    unfold w at eq
    rw [Fintype.sum_bool, eq, Bool.not_true, Bool.not_false]
    exact le_of_eq (by ring)

end finite

open Shape

private lemma prime_sum (j : ℝ) :
    HasPrimeSum (fun p => j * ((S.n : ℝ) * padicValInt p.val S.α.norm / 2) - hex.vd p.val)
      (j * S.height - log 3 / 2) := by
  have qsum := HasPrimeSum.factorization S.α.norm.natAbs
  have eq : (S.α.norm.natAbs : ℝ) = S.α.norm := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg S.q_pos.le]
  rw [eq] at qsum
  refine ((((qsum.const_mul S.n).div_const 2).const_mul j).sub
      (HasPrimeSum.three.div_const 2)).congr ?_
  intro p
  rw [Nat.factorization_def _ p.property]
  rfl

private lemma valid : four.Valid 5 0.56758 := by
  constructor <;> simp [unitGain, Fiber.q, minM, Fiber.s, score, weightLog, same, cap] <;>
    beal_num

private lemma enough :
    overhead + four.expense 2 + log 3 / 2 ≤ 0.06758 * (177 * log 2 / 2) := by
  simp [overhead, expense, Fiber.s, delta, Shape.e, d_four, budget, Fiber.q, totalLoss]
  beal_num

private lemma small_height (global : Global Shape.Local) :
    S.height ≤ 177 * log 2 / 2 := by
  by_contra! ge
  have big : 9 ≤ overhead + S.height / 2 := by
    have : 9 ≤ overhead + (177 * log 2 / 2) / 2 := by unfold overhead; beal_num
    linarith only [ge, this]
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  simp [Root, Shape.e] at hw
  obtain ⟨f,-⟩ := lift_omega hw
  have h := bound global valid (S.family f) (S.prime_sum _) big
    (fun σ i => S.arch_bound (σ.comp f) i)
    (fun p σ => by
      rw [Fintype.card_bool, Nat.cast_ofNat]
      exact S.finite_bound (σ.comp f) _)
  rw [Fintype.card_bool] at h
  linarith only [h, ge, enough]

/-- Applying the degree-four cyclic inequality to the Eisenstein equation. -/
public theorem bound_norm (global : Global Shape.Local) :
    S.α.norm ^ S.n ≤ 2 ^ 177 := by
  have h := S.small_height global
  unfold height at h
  have qp : (0:ℝ) < S.α.norm := by exact_mod_cast S.q_pos
  have le : (S.α.norm : ℝ) ^ S.n ≤ 2 ^ 177 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    linarith only [h]
  exact_mod_cast le

end Solution
end OAI.NumberTheory.Beal.TwoCubes

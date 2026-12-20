module

public import OAI.NumberTheory.EllipticRank.Star.Clone.Money
public import OAI.NumberTheory.EllipticRank.Star.Twist.Match
public import OAI.NumberTheory.RankCircuits.Modular.Criterion

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Clone

open OAI.NumberTheory.RankCircuits.Modular Mid
open Twist Capacity
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S : Type} {C : Cut S}

variable [Fintype S] [Nonempty S] {a b : S} {p : MPrice S}
variable {I : Type} [Fintype I] [Nonempty I] {f : I → S}

omit [Fintype S] [Nonempty S] in
private lemma doubleCost (n : ℕ) :
    p.price.val (.wire a b (Bits n ⊕ Bits n)) (wire _ _) =
      ↑(((n+1) * p.d a b) * Real.log 2) := by
  rw [p.price.val_wire]
  have e : Nat.card (Bits n ⊕ Bits n) = 2^(n+1) := by
    simp [Nat.card_eq_fintype_card,Bits,pow_succ]; ring
  rw [e, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact congrArg _ (show p.d a b * _ = _ by ring)

private lemma compare (n : ℕ) (A B : Token S)
    (h : ∀ q : MPrice S, (n+1) * q.d a b ≤ bits B q - bits A q) :
    Comparison (A.lay.prod (Layout.wire a b (Bits n ⊕ Bits n))) (tmul A.tensor (wire _ _)) B.lay B.tensor := by
  refine comparison_iff.mpr ?_
  intro W r hr
  let q : MPrice S := ⟨W,r,hr.preserves⟩
  change q.price.val _ _ ≤ q.price.val _ _
  rw [q.price.val_tmul, bits_val, bits_val, doubleCost, ← WithBot.coe_add,
    WithBot.coe_le_coe, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h q]) (Real.log_pos one_lt_two).le

/-- Capacity on collapsed tips purchases strict violation of any receipt
not charging more than the capacity line. -/
lemma pay {D : ℝ} {N : ℕ} (ha : a ∉ C.right) (hb : b ∉ C.left) (collapse : p.d a b = 0)
    (cover : C.wall ⊆ Set.range f)
    (hit : Hit p.price f a D N) :
    ∃ n ≥ N, ∀ g ∈ mint C, g p ≤ 2 * n * D → ∃ q : MPrice S, g q < (n+1) * q.d a b := by
  obtain ⟨m,n,hn,w,whole,price⟩ := hit
  refine ⟨n,hn,?_⟩
  rintro g ⟨B,A,⟨⟨G,hG⟩,wB,u⟩,⟨⟨F,hF⟩,wA,-⟩,eq⟩ bound
  rw [eq] at bound
  by_contra! contra
  simp_rw [eq] at contra
  let := Fintype.ofFinite A.label
  let := Fintype.ofFinite B.label
  have bad := p.respects (match_cv ha hb f cover (compare n A B contra) F G hF hG wA wB u w whole)
  rw [p.price.val_shared, ← WithBot.coe_add] at price
  have nz : cv I w ≠ 0 := fun hz => (bot_le.trans_lt price).ne' (p.price.val_eq_bot.mpr hz)
  rw [p.price.val_eq_real _ nz, WithBot.coe_lt_coe] at price
  have move :
      p.price.real (cvLay f a _ _) (cv I w) -
        p.price.real (cvLay f b _ _) (cv I w) ≤ 0 := by
    refine (le_of_abs_le (p.price.move_leg _ (cv I w) a b)).trans ?_
    change p.d a b * _ ≤ 0
    rw [collapse, zero_mul]
  simp only [p.price.val_tmul, bits_val, p.price.val_shared, p.price.val_eq_real _ nz,
    ← WithBot.coe_add, WithBot.coe_le_coe] at bad
  linarith only [price,bad,move, mul_le_mul_of_nonneg_right bound (Real.log_pos one_lt_two).le]

/-- Finitary clone: keep page distances up to ε and saturate the
triangle inequality across the tips up to ε. -/
theorem approx {v : S} (ha : a ∉ C.right) (hb : b ∉ C.left)
    (collapse : p.d a b = 0) (cover : C.wall ⊆ Set.range f)
    (hv : v ∈ C.wall) (hp : p.d v C.root = 1)
    (da : p.d a C.root = 1) (db : p.d b C.root = 1)
    {ε : ℝ} (hε : 0 < ε) (hit : ∀ N, Hit p.price f a (1-ε/4) N) :
    ∃ q : MPrice S, (∀ x y, Together C x y → |q.d x y - p.d x y| ≤ ε) ∧
      q.d a C.root + q.d b C.root - q.d a b ≤ ε := by
  obtain ⟨K,payroll⟩ := penalty hv hp
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(K+3)/ε)
  obtain ⟨n,hn,cross⟩ := pay ha hb collapse cover (hit N)
  have margin : 2*(K+3) < n * ε := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hn))
  obtain ⟨g,hg,k,pen⟩ := payroll (n+1)
  let m := ⌊((n+1)*ε)⌋₊
  have lo : (n+1)*ε < m + (1:ℝ) := Nat.lt_floor_add_one _
  have hi : (m:ℝ) ≤ (n+1)*ε := Nat.floor_le (by positivity)
  have claim := cross _ ((mint C).sub_mem ((mint C).add_mem hg ((mint C).add_mem
    ((together_root C a).money (n+1)) ((together_root C b).money (n+1))))
    ((together_root C v).money m))
  simp only [Pi.sub_apply,Pi.add_apply,Nat.cast_add,Nat.cast_one,hp,da,db] at claim
  obtain ⟨r,bad⟩ := claim (by linarith only [margin,hε,lo,k])
  let d := r.d v C.root
  have d0 : 0 ≤ d := r.d_nonneg ..
  have Npos : (0:ℝ) < n+1 := by positivity
  have triangle : r.d a b ≤ r.d a C.root + r.d b C.root := by
    rw [r.d_comm b]; exact r.d_triangle ..
  have gn := (abs_nonneg _).trans (pen r _ _ (together_root C a))
  have gz : g r < (n+1)*(ε*d) := by
    dsimp [d]
    linear_combination bad + (n+1 : ℝ) * triangle + (r.d v C.root) * hi
  have dp := pos_of_mul_pos_right (pos_of_mul_pos_right (gn.trans_lt gz) Npos.le) hε.le
  refine ⟨r.scale d⁻¹ (by positivity), fun x y h => ?_, ?_⟩
  · have g0 := (pen r x y h).trans gz.le
    rw [Nat.cast_add,Nat.cast_one,abs_mul,abs_of_pos Npos, mul_le_mul_iff_right₀ Npos] at g0
    rw [MPrice.scale_d,mul_comm,← div_eq_mul_inv, div_sub' dp.ne', abs_div,abs_of_pos dp,
      div_le_iff₀ dp, mul_comm d]
    exact g0
  · rw [MPrice.scale_d,MPrice.scale_d,MPrice.scale_d,←mul_add,←mul_sub,inv_mul_le_iff₀ dp]
    apply (mul_le_mul_iff_right₀ Npos).mp
    dsimp [d]
    linear_combination bad + gn + (r.d v C.root) * hi

end Clone
end OAI.NumberTheory.EllipticRank.Star

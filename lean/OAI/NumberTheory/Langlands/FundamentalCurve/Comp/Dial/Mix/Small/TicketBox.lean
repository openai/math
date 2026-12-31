module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Numeral

/-! The numerical constraints at a box. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Mix
open ArithmeticIntersections Arith FundamentalCurve.Toric
variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} {σ : Shirt Y G}
  {p q : Nat.Primes} {s : Spin} (m : Mix σ p q s)


structure Small (m : Mix σ p q s) (C : ℝ) : Prop where
  pos : 0 < C
  bound : C ≤ 1/(100*D s)

namespace Small
variable {C : ℝ} {m} (k : m.Small C)

def box : Box L where
  band := ⟨Real.log (1/C),Real.log (1/C)+m.l,lt_add_of_pos_right _ m.lp, by simpa using m.length⟩
  age := C*m.y
  pos := mul_pos k.pos m.yp

lemma len : k.box.band.len = m.l := by simp [box,FBand.len]

lemma lo : k.box.band.lower = 1/C := Real.exp_log (one_div_pos.mpr k.pos)

lemma hi : k.box.band.upper = (1/C)*m.E := by
  rw [←k.lo]; exact Real.exp_add ..

lemma mass : σ.mass k.box = C/s.massInv := by
  rw [Shirt.mass,Box.mass,k.len]
  change C*(σ.g/m.l/s.u^20)*m.l/σ.g = C/s.u^20
  field_simp [m.lp.ne',m.g.ne']

include k
lemma span : k.box.band.upper ≤ 3*k.box.band.lower := by
  rw [k.lo,k.hi,mul_comm]
  exact mul_le_mul_of_nonneg_right m.e3 (by have := k.pos; positivity)

lemma little : C*(100*D s) ≤ 1 :=
  (le_div_iff₀ (mul_pos (by norm_num) m.dp)).mp k.bound

lemma next : D s ≤ k.box.band.lower := by
  rw [k.lo,le_div_iff₀ k.pos]; linarith [k.little]

lemma low_age : k.box.band.lower*k.box.age = m.y := by
  rw [k.lo]
  change (1/C)*(C*m.y) = _
  field_simp [k.pos.ne']

lemma high_age : k.box.band.upper*k.box.age = m.E*m.y := by
  rw [k.hi,mul_comm _ m.E,mul_assoc,←k.lo,k.low_age]

lemma ticket {mesh} (b : mesh ≤ C) :
    σ.quote k.box s.d s.A (x s) 3 mesh ≤ s.u^4 := by
  rw [Shirt.quote,k.len,k.low_age,mul_add,←mul_assoc,k.high_age]
  have l : k.box.band.upper*mesh ≤ 3 := calc
    _ ≤ k.box.band.upper*C := mul_le_mul_of_nonneg_left b k.box.band.upper_pos.le
    _ = m.E := by rw [k.hi]; field_simp [k.pos.ne']
    _ ≤ _ := m.e3
  calc
    _ ≤ 1*s.u + 3 + s.u*(s.u^2) := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left m.high'.2.2.2.2.2.1 (mul_pos m.ep m.yp).le |>.trans
        (mul_le_mul_of_nonneg_right (m.ease.trans (by linarith [m.x1])) m.up.le)) l)
      ((mul_le_mul_of_nonneg_left m.hank m.g.le).trans
        (mul_le_mul_of_nonneg_right m.high'.2.1 (sq_nonneg _)))
    _ ≤ _ := by
      nlinarith only [m.big,le_self_pow₀ m.one (by decide : 3 ≠ 0)]

lemma rows : ∃ r : Rows k.box, ∀ i, (r.box i).band.upper - (r.box i).band.lower ≤ 1 := by
  obtain ⟨f,law,h⟩ := FBand.exists_partition_small (L:=L) k.box.band.lt.le
    (m.lp.trans_le m.length) (one_div_pos.mpr k.box.band.upper_pos)
  refine ⟨⟨f,law⟩,fun i => ?_⟩
  let t := i.val
  have b := law.hi i.property
  have l : t.len ≤ 1/k.box.band.upper := h _ i.property
  change t.upper - t.lower ≤ 1
  have x : t.lower = Real.exp (-t.len)*t.upper := by
    unfold FBand.upper FBand.lower FBand.len
    rw [←Real.exp_add]
    congr 1; ring
  calc
    _ ≤ t.len*t.upper := by
      linarith only [x,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t.len)) t.upper_pos.le]
    _ ≤ t.len*k.box.band.upper := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (sub_nonneg.mpr t.lt.le)
    _ ≤ _ := (le_div_iff₀ k.box.band.upper_pos).mp l

lemma rent {K : Box L} (a : K ≤ k.box) :
    K.band.lower * C ≤ 3 ∧ K.band.upper * C ≤ 3 ∧ 1 ≤ K.band.lower*C := by
  have u : K.band.upper*C ≤ 3 := calc
    _ ≤ k.box.band.upper*C := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr a.1.2) k.pos.le
    _ = m.E := by rw [k.hi]; field_simp [k.pos.ne']
    _ ≤ _ := m.e3
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr K.band.lt.le) k.pos.le).trans u,u,
    (div_le_iff₀ k.pos).mp (k.lo.ge.trans (Real.exp_le_exp.mpr a.1.1))⟩

lemma age {K : Box L} (a : K ≤ k.box) {z} (b : z ≤ s.u) :
    K.age*z ≤ C := calc
  _ ≤ s.u * k.box.age := by rw [mul_comm]; exact mul_le_mul b a.2 K.pos.le m.up.le
  _ = C*(m.y*s.u) := by rw [mul_comm]; exact mul_assoc ..
  _ ≤ C := mul_le_of_le_one_right k.pos.le (by
    apply le_trans (mul_le_mul_of_nonneg_right m.yp19 m.up.le)
    rw [one_div,inv_mul_le_iff₀ (pow_pos m.up _),mul_one]
    exact le_self_pow₀ m.one (by decide))

lemma safe {K : Box L} (a : K ≤ k.box) :
    s.T ≤ K.lowerDepth p (C*(2*s.T)) := by
  have l : 1 ≤ s.T := one_le_pow₀ m.one
  calc
    _ ≤ (K.band.lower*C)*s.T := le_mul_of_one_le_left (zero_le_one.trans l) (k.rent a).2.2
    _ ≤ _ := by
      rw [mul_assoc,mul_comm,Box.lowerDepth]
      apply mul_le_mul_of_nonneg_right (le_max_of_le_left _) K.band.lower_pos.le
      linarith [k.age a m.high'.2.2.2.1, mul_le_mul_of_nonneg_left l k.pos.le]

lemma pay {K : Box L} (a : K ≤ k.box) {step} (small : step ≤ C)
    (thin : K.band.upper-K.band.lower ≤ 1) :
    K.upperDepth q (1/D s) - K.lowerDepth q (1/D s) +
      K.band.lower*(σ.mass k.box+step+K.age*logPrime p) ≤ 30 := by
  have mass : σ.mass k.box ≤ C := k.mass.le.trans (div_le_self k.pos.le (one_le_pow₀ m.one))

  have z := k.age a m.high'.2.2.2.2.1
  calc
    _ ≤ (1/D s+C)*K.band.upper - (1/D s-C)*K.band.lower +
        K.band.lower*(C+C+C) := add_le_add (sub_le_sub
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl z) K.band.upper_pos.le)
      (mul_le_mul_of_nonneg_right ((sub_le_sub le_rfl z).trans (le_max_left _ 0)) K.band.lower_pos.le))
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add mass small) (k.age a m.high'.2.2.2.1))
        K.band.lower_pos.le)
    _ ≤ 30 := by
      linarith only [mul_le_mul thin (div_le_self zero_le_one m.den)
        (one_div_pos.mpr m.dp).le zero_le_one,(k.rent a).1,(k.rent a).2.1]

lemma total {K : Box L} (a : K ≤ k.box) {n : ℕ} (l : 4/(n:ℝ) ≤ C) :
    K.band.lower*(C*s.u^4+1/s.u^8*(4*(C*s.u^11)) +
      1/D s*(4*D s*C+4/n)) + 30 ≤ 200*s.u^4 := by
  have b : 1/s.u^8*(4*(C*s.u^11)) ≤ C*s.u^4 := by
    have := m.up
    have := k.pos
    field_simp
    linarith [m.big]
  have e : 1/D s*(4*D s*C+4/n) ≤ 5*C := by
    rw [one_div, inv_mul_le_iff₀ m.dp]
    linarith [mul_le_mul_of_nonneg_right m.den k.pos.le]

  calc
    _ ≤ K.band.lower * (C*s.u^4+C*s.u^4+5*C)+30 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl b) e)
        K.band.lower_pos.le) le_rfl
    _ ≤ _ := by
      linarith only [(k.rent a).1, mul_le_mul_of_nonneg_right (k.rent a).1 (pow_pos m.up 4).le,
        m.pow (n:=4) (by decide)]

lemma width :
    (1+2*(s.A:ℝ)*C)^s.d ≤ 1+4*D s*C := by
  have x : 0 ≤ 2*D s*C := by have := m.dp; have := k.pos; positivity
  have y : 2*D s*C ≤ 1/4 := by linarith [k.little]
  calc
    _ ≤ Real.exp (2*s.A*C)^s.d := pow_le_pow_left₀ (by
      have := k.pos; have := zero_lt_two.trans_le m.ok.A; positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) _
    _ = Real.exp (2*D s*C) := by rw [←Real.exp_nat_mul]; unfold D; congr 1; ring
    _ ≤ _ := by
      have h := Real.add_one_le_exp (-(2*D s*C))
      apply le_of_mul_le_mul_right _ (Real.exp_pos (-(2*D s*C)))
      rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
      apply le_trans _ (mul_le_mul_of_nonneg_left h (by linarith))
      nlinarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Mix.Small

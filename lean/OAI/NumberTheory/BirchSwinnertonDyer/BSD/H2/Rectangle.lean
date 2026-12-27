module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Indicators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Envelope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Convex


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory _root_.Filter Filter Topology

namespace BSD.H2
open CAT Raw

variable {P : Places} {G : Rig} {A B : G}

namespace Raw

variable {X : Raw G}

/-- Distance to an independent copy of a point. -/
def rdisp (z : X.pt A) :=
  dist (z ⊗ₛ 0) (0 ⊗ₛ z)

theorem rdisp_nonneg (z : X.pt A) : 0 ≤ rdisp z := dist_nonneg

variable [X.Geo]

theorem rdisp_eq (z : X.pt A) :
    rdisp z ^ 2 = 2 * dist 0 z ^ 2 - 2 * cross 0 z 0 z := by
  rw [rdisp,dist_ten_sq,cross_flip_left,dist_comm z]
  ring

theorem rdisp_ten (z : X.pt A) (w : X.pt B) :
    rdisp (z ⊗ₛ w) ^ 2 = rdisp z ^ 2 + rdisp w ^ 2 := by
  rw [rdisp_eq,rdisp_eq,rdisp_eq,norm_ten_sq,← X.ten_zero_zero A B,
    cross_ten_left,cross_ten_right,cross_ten_right,cross_comm 0 w 0 z]
  ring

end Raw

namespace System

abbrev Refs (S : System P G) (A : G) := ∀ v, (S.loc v).pt A

variable (S : System P G) (v : P) (T : Finset P)

/-- Centered local charge (centering in both slots is automatic).
References need not themselves be centered in any sense. -/
@[expose] def cJ (x : S.gen.pt A) (z : (S.loc v).pt A) : ℝ :=
  (S.solar A v).J x z - vol x * vol z

theorem cJ_double (x : S.gen.pt A) (z : (S.loc v).pt A) :
    S.cJ v x z =
      (S.solar (A ⊗ A) v).J (x ⊗ₛ 0) (z ⊗ₛ 0) -
      (S.solar (A ⊗ A) v).J (x ⊗ₛ 0) (0 ⊗ₛ z) := by
  simp [cJ,J_ten]

theorem cJ_lip (x y : S.gen.pt A) (z : (S.loc v).pt A) :
    |S.cJ v x z - S.cJ v y z| ≤ dist x y * rdisp z := by
  rw [cJ_double,cJ_double]
  exact ((S.solar _ v).J_mixed ..).trans_eq (by rw [Device.dist_ten_right,rdisp])

@[simp] theorem cJ_act (e : A ≅ B) (x : S.gen.pt A) (z : (S.loc v).pt A) :
    S.cJ v (e ◃ x) (e ◃ z) = S.cJ v x z := by simp [cJ]

@[simp] theorem cJ_ten (x : S.gen.pt A) (y : S.gen.pt B)
    (z : (S.loc v).pt A) (w : (S.loc v).pt B) :
    S.cJ v (x ⊗ₛ y) (z ⊗ₛ w) = S.cJ v x z + S.cJ v y w := by
  rw [cJ,cJ,cJ,J_ten,vol_ten,vol_ten]
  ring

@[simp] theorem cJ_shift (a : ℝ) (x : S.gen.pt A) (z : (S.loc v).pt A) :
    S.cJ v (shift a x) z = S.cJ v x z := by
  rw [cJ,cJ,Solar.J_shift_left,vol_shift,mass_eq]
  ring

theorem cJ_scale {a : ℝ} (ha : 0 ≤ a) (x : S.gen.pt A) (z : (S.loc v).pt A) :
    S.cJ v (scale a x) z = a * S.cJ v x z := by
  rw [cJ,cJ,Solar.J_scale _ ha,vol_scale ha]
  ring

variable {S}

@[expose] def job (x : S.gen.pt A) (z : S.Refs A) : ℝ :=
  ∑ v ∈ T, P.weight v * S.cJ v x (z v)

@[expose] def joint (z : S.Refs A) (w : S.Refs B) : S.Refs (A ⊗ B) :=
  fun v => z v ⊗ₛ w v

@[simp] theorem job_act (e : A ≅ B) (x : S.gen.pt A) (z : S.Refs A) :
    job T (e ◃ x) (fun v => e ◃ z v) = job T x z := by simp [job]

@[simp] theorem job_ten (x : S.gen.pt A) (y : S.gen.pt B) (z : S.Refs A) (w : S.Refs B) :
    job T (x ⊗ₛ y) (joint z w) = job T x z + job T y w := by
  simp [job,joint,mul_add,Finset.sum_add_distrib]

@[simp] theorem job_shift (a : ℝ) (x : S.gen.pt A) (z : S.Refs A) :
    job T (shift a x) z = job T x z := by simp [job]

theorem job_scale {a : ℝ} (ha : 0 ≤ a) (x : S.gen.pt A) (z : S.Refs A) :
    job T (scale a x) z = a * job T x z := by
  simp only [job,cJ_scale _ _ ha,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def sensitivity (z : S.Refs A) :=
  ∑ v ∈ T, P.weight v * rdisp (z v)

theorem job_le (x y : S.gen.pt A) (z : S.Refs A) :
    job T x z - job T y z ≤ dist x y * sensitivity T z := by
  rw [job,job,sensitivity,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (S.cJ_lip ..)) (P.pos v).le

theorem sensitivity_twice (z : S.Refs A) (w : S.Refs B) :
    sensitivity T (joint (joint z z) (joint w w)) =
      Real.sqrt 2 * sensitivity T (joint z w) := by
  simp only [sensitivity,joint,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_left_comm]
  congr 1
  apply (sq_eq_sq₀ (rdisp_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (rdisp_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),rdisp_ten,rdisp_ten,rdisp_ten,rdisp_ten]
  ring

end System

namespace HSystem

variable (S : HSystem P G) (T : Finset P)
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System

@[expose] def cpay (z : S.Refs A) (x : S.gen.pt A) : WithTop ℝ :=
  S.h x + ↑(-job T x z)

theorem isExpense_cpay (z : S.Refs A) : IsExpense (S.cpay T z) 0 := by
  let w : S.Refs A := fun v => shift (-vol (z v)) (z v)
  have hv (v) : vol (w v) = 0 := by simp [w]
  have e : S.cpay T z = aug P.weight (S.solar A) S.h T w := by
    funext x
    simp [cpay,aug,job,cJ,Jsum,w,Solar.J_shift_right,mul_comm,sub_eq_add_neg]
  rw [e]
  simpa [hv] using (S.isAR A).isExpense_aug T w

@[simp] theorem cpay_zero (z : S.Refs A) : S.cpay T z 0 = 0 :=
  (S.isExpense_cpay T z).zero

@[simp] theorem cpay_act (e : A ≅ B) (z : S.Refs A) (x : S.gen.pt A) :
    S.cpay T (fun v => e ◃ z v) (e ◃ x) = S.cpay T z x := by simp [cpay]

@[simp] theorem cpay_ten (z : S.Refs A) (w : S.Refs B)
    (x : S.gen.pt A) (y : S.gen.pt B) :
    S.cpay T (joint z w) (x ⊗ₛ y) = S.cpay T z x + S.cpay T w y := by
  simp only [cpay,h_ten,job_ten,neg_add,WithTop.coe_add]
  exact add_add_add_comm ..

theorem cpay_scale (z : S.Refs A) {a : ℝ} (ha : 0 ≤ a) (x : S.gen.pt A) :
    S.cpay T z (scale a x) = a.toNNReal • S.cpay T z x :=
  (S.isExpense_cpay T z).map_scale ha _

@[simp] theorem cpay_shift (z : S.Refs A) (a : ℝ) (x : S.gen.pt A) :
    S.cpay T z (shift a x) = S.cpay T z x := by simp [cpay]

/-- Symmetrizing by a point stabilizer. -/
theorem cpay_mid (z : S.Refs A) (x : S.gen.pt A) (e : A ≅ A)
    (he : ∀ v, e ◃ z v = z v) :
    S.cpay T z (mid x (e ◃ x)) ≤ S.cpay T z x := by
  have f := S.isExpense_cpay T z
  have k := S.cpay_act T e z x
  rw [funext he] at k
  apply (mix_convex_cost _ _ f.lsc f.submod f.map_shift (near _ _) in_half).trans
  rw [k,← add_smul,← Real.toNNReal_add (by norm_num) (by norm_num),
    sub_add_cancel,Real.toNNReal_one,one_smul]

section Trials

open Chance

variable (b : Bool) (x : Chance S.gen A) (y : Chance S.gen B)
variable (z : S.Refs A) (w : S.Refs B)

private theorem swap_trial :
    S.cpay T (joint z w) (Chance.cross b x y) =
      S.cpay T (joint w z) (Chance.cross b y x) := by
  rw [← S.cpay_act T (β_ A B),cross_braid]
  simp [joint]
  rfl

private theorem half_trial :
    S.cpay T (joint z (joint w w)) (Chance.cross b x y.twice) ≤
      S.cpay T (joint z w) (Chance.cross b x y) := by
  rw [cross_twice]
  apply (S.cpay_mid T _ _ _ (fun v => by simp [joint])).trans
  have p : joint z (joint w w) =
      (fun v => (α_ A B B) ◃ joint (joint z w) w v) := by ext; simp [joint]
  rw [p,cpay_act,cpay_ten,cpay_zero,add_zero]

private theorem step_trial :
    S.cpay T (joint (joint z z) (joint w w)) (Chance.cross b x.twice y.twice) ≤
      S.cpay T (joint z w) (Chance.cross b x y) := by
  apply (S.half_trial ..).trans
  rw [swap_trial]
  exact (S.half_trial ..).trans_eq (S.swap_trial ..)

private theorem job_linear :
    job T (linear b x y) (joint z w) =
      Chance.slope b (vol y.val) * job T x.val z + Chance.slope b (vol x.val) * job T y.val w := by
  rw [linear,job_shift,job_ten,job_scale T (slope_nonneg ..),job_scale T (slope_nonneg ..)]

private theorem job_twice :
    job T (linear b x.twice y.twice) (joint (joint z z) (joint w w)) =
      job T (linear b x y) (joint z w) := by
  rw [job_linear,job_linear,vol_twice,vol_twice,twice,twice,
    job_scale T (by norm_num),job_scale T (by norm_num),job_ten,job_ten]
  ring

private theorem twice_orbit {t : ℝ} (ht : 0 ≤ t) :
    S.gen.orb (scale (2*t) (linear b x.twice y.twice)) =
      S.gen.orb (scale t (linear b x y)) ^ 2 := by
  have h (C : G) (u : Chance S.gen C) (r : ℝ) (hr : 0 ≤ r) :
      scale (2*t) (scale r u.twice.val) =
        scale t (scale r u.val) ⊗ₛ scale t (scale r u.val) := by
    rw [twice,ten_scale,ten_scale,scale_scale ht hr,
      scale_scale (by positivity) hr,scale_scale (by positivity) (by norm_num),
      show 2*t*r*(1/2) = t*r by ring]
  have s (C : G) (u : S.gen.pt C) (a : ℝ) :
      shift (2*t*a) (u ⊗ₛ u) = shift (t*a) u ⊗ₛ shift (t*a) u := by
    rw [shift_ten,ten_shift,shift_shift]
    congr 1
    ring
  rw [linear,linear,vol_twice,vol_twice,
    scale_shift (by positivity),scale_shift ht,← ten_scale,← ten_scale,
    h _ x _ (slope_nonneg ..),h _ y _ (slope_nonneg ..),
    ← shift_ten, s]
  conv_rhs => rw [← shift_ten]
  simp only [orb_ten,pow_two]
  exact mul_mul_mul_comm ..

private theorem trials (k : ℕ) :
    ∃ (C D : G) (x' : Chance S.gen C) (y' : Chance S.gen D)
      (z' : S.Refs C) (w' : S.Refs D),
      S.gen.orb (scale (2^k) (linear b x' y')) = S.gen.orb (linear b x y) ^ (2^k) ∧
      job T (linear b x' y') (joint z' w') = job T (linear b x y) (joint z w) ∧
      sensitivity T (joint z' w') = Real.sqrt (2^k) * sensitivity T (joint z w) ∧
      2^k * (x'.sd * y'.sd) = x.sd * y.sd ∧
      S.cpay T (joint z' w') (Chance.cross b x' y') ≤
        S.cpay T (joint z w) (Chance.cross b x y) := by
  induction k with
  | zero => exact ⟨A,B,x,y,z,w,by simp⟩
  | succ k ih =>
    obtain ⟨_,_,x',y',z',w',horb,hj,hs,hd,h⟩ := ih
    refine ⟨_,_,x'.twice,y'.twice,joint z' z',joint w' w',?_,?_,?_,?_,
      (S.step_trial ..).trans h⟩
    · rw [pow_succ',twice_orbit _ _ _ _ (by positivity),horb,← pow_mul,pow_succ]
    · rw [job_twice,hj]
    · rw [sensitivity_twice,hs,pow_succ',Real.sqrt_mul (by norm_num),mul_assoc]
    · rw [pow_succ,sd_mul_twice,mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hd]

theorem cpay_le_coe (z : S.Refs A) (u : S.gen.pt A) (r : ℝ) :
    S.cpay T z u ≤ ↑r ↔ S.h u ≤ ↑(r + job T u z) := by
  rw [cpay,← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := job T u z)),
    add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,add_zero,← WithTop.coe_add]

private theorem sqrt_squeeze (a r c : ℝ)
    (h : ∀ k : ℕ, 2^k * a ≤ 2^k * r + Real.sqrt (2^k) * c) :
    a ≤ r := by
  by_contra! lt
  obtain ⟨k,hk⟩ := ((Real.tendsto_sqrt_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).eventually
      (eventually_gt_atTop (c / (a-r)))).exists
  have p : c < Real.sqrt (2^k) * (a-r) :=
    (div_lt_iff₀ (sub_pos.mpr lt)).mp hk
  have e := mul_lt_mul_of_pos_left p (by positivity : 0 < Real.sqrt (2^k))
  rw [← mul_assoc _ _ (a-r),← pow_two,Real.sq_sqrt (by positivity)] at e
  linarith only [e,h k]

/-- Lower bound by the linearization, with no finiteness assumptions. -/
theorem cpay_cross_ge :
    S.cpay T (joint z w) (linear b x y) ≤
      S.cpay T (joint z w) (Chance.cross b x y) := by
  refine Cost.upper fun r hr => ?_
  rw [cpay_le_coe]
  refine Cost.lower fun a ha => WithTop.coe_le_coe.mpr ?_
  obtain ⟨C,_,amp⟩ := S.amplify ha
  refine sqrt_squeeze _ _ ((C + sensitivity T (joint z w)) * (x.sd * y.sd)) fun k => ?_
  obtain ⟨_,_,x',y',z',w',horb,hj,hs,hd,h⟩ := S.trials T b x y z w k
  have hh := (S.cpay_le_coe ..).mp (h.trans hr.le)
  have h₂ : 0 ≤ (2:ℝ)^k := by positivity
  have hi := Cost.smul_le hh ((2:ℝ)^k).toNNReal
  rw [← S.h_scale h₂,Cost.nn_smul_coe h₂] at hi
  have gap := amp (2^k) _ _ horb _ hi
  rw [dist_scale_scale h₂,dist_comm,dist_linear,hd,Nat.cast_pow,Nat.cast_ofNat] at gap
  have err := mul_le_mul_of_nonneg_left
    (job_le T (Chance.cross b x' y') (linear b x' y') (joint z' w')) h₂
  rw [hj,hs,dist_linear,← mul_assoc _ _ (Real.sqrt (2^k)*_),hd] at err
  linarith only [gap,err]

/-- Same, giving the linearized price in terms of the two prices. -/
theorem cpay_cross_lower :
    (Chance.slope b (vol y.val)).toNNReal • S.cpay T z x.val +
      (Chance.slope b (vol x.val)).toNNReal • S.cpay T w y.val ≤
        S.cpay T (joint z w) (Chance.cross b x y) := by
  apply le_trans _ (S.cpay_cross_ge ..)
  rw [linear,cpay_shift,cpay_ten,
    S.cpay_scale _ _ (slope_nonneg ..),S.cpay_scale _ _ (slope_nonneg ..)]

end Trials

section Rect

open SharedCat

variable {x : Inds (S.gen.pt A)} {y : Inds (S.gen.pt B)}

@[simp] theorem cpay_finite (z : S.Refs A) (x : S.gen.pt A) :
    S.cpay T z x ≠ ⊤ ↔ S.h x ≠ ⊤ := by simp [cpay]

private theorem split_tensor {a b c d : WithTop ℝ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : c+d ≤ a+b) (hc : q.toNNReal • a + p.toNNReal • b ≤ c)
    (hd : (1-q).toNNReal • a + (1-p).toNNReal • b ≤ d) :
    c = q.toNNReal • a + p.toNNReal • b ∧ d = (1-q).toNNReal • a + (1-p).toNNReal • b := by
  have s : q.toNNReal • a + p.toNNReal • b +
      ((1-q).toNNReal • a + (1-p).toNNReal • b) = a+b := by
    rw [add_add_add_comm,← add_smul,← add_smul,
      ← Real.toNNReal_add hp.1 (sub_nonneg.mpr hp.2),
      ← Real.toNNReal_add hq.1 (sub_nonneg.mpr hq.2)]
    simp
  rw [← s] at h
  constructor
  · apply le_antisymm _ hc
    exact (WithTop.add_le_add_iff_right (by simp [Cost.smul_eq_top,ha,hb])).mp
      ((add_le_add le_rfl hd).trans h)
  · apply le_antisymm _ hd
    exact (WithTop.add_le_add_iff_left (by simp [Cost.smul_eq_top,ha,hb])).mp
      ((add_le_add hc le_rfl).trans h)

theorem cpay_rect (hx : S.h x.val ≠ ⊤) (hy : S.h y.val ≠ ⊤)
    (z : S.Refs A) (w : S.Refs B) :
    S.cpay T (joint z w) (x.val ⊗ₛ 0 ⊓ 0 ⊗ₛ y.val) =
      (size y).toNNReal • S.cpay T z x.val + (size x).toNNReal • S.cpay T w y.val ∧
    S.cpay T (joint z w) (x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val) =
      (1-size y).toNNReal • S.cpay T z x.val + (1-size x).toNNReal • S.cpay T w y.val := by
  apply split_tensor (Chance.ofInd x).rank_mem (Chance.ofInd y).rank_mem
    ((S.cpay_finite ..).mpr hx) ((S.cpay_finite ..).mpr hy)
  · simpa using (S.isExpense_cpay T (joint z w)).submod (x.val ⊗ₛ 0) (0 ⊗ₛ y.val)
  · rw [← Chance.cross_ind_and]
    exact S.cpay_cross_lower T false (Chance.ofInd x) (Chance.ofInd y) z w
  · rw [← Chance.cross_ind_or]
    exact S.cpay_cross_lower T true (Chance.ofInd x) (Chance.ofInd y) z w

@[simp] theorem cpay_empty (z : S.Refs A) : S.cpay ∅ z = S.h := by
  funext x; simp [cpay,job]

theorem h_indRect (hx : S.h x.val ≠ ⊤) (hy : S.h y.val ≠ ⊤) :
    S.h (indRect x y).val =
      (size y).toNNReal • S.h x.val + (size x).toNNReal • S.h y.val := by
  simpa using (S.cpay_rect ∅ hx hy 0 0).1

theorem h_indUnion (hx : S.h x.val ≠ ⊤) (hy : S.h y.val ≠ ⊤) :
    S.h (x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val) =
      (1-size y).toNNReal • S.h x.val + (1-size x).toNNReal • S.h y.val := by
  simpa using (S.cpay_rect ∅ hx hy 0 0).2

private theorem cJ_split {r : S.gen.pt (A ⊗ B)} {p q : ℝ}
    (hx : S.h x.val ≠ ⊤) (hy : S.h y.val ≠ ⊤) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ U (z : S.Refs A) (w : S.Refs B), S.cpay U (joint z w) r =
      q.toNNReal • S.cpay U z x.val + p.toNNReal • S.cpay U w y.val)
    (v : P) (z : (S.loc v).pt A) (w : (S.loc v).pt B) :
    S.cJ v r (z ⊗ₛ w) = q * S.cJ v x.val z + p * S.cJ v y.val w := by
  classical
  let u : S.Refs A := Function.update 0 v z
  let t : S.Refs B := Function.update 0 v w
  obtain ⟨a,ha⟩ := Cost.get hx
  obtain ⟨b,hb⟩ := Cost.get hy
  have e : S.h r = ↑(q*a+p*b) := by
    simpa [ha,hb,Cost.nn_smul_coe hp,Cost.nn_smul_coe hq] using h ∅ u t
  have k := h {v} u t
  simp only [cpay,e,ha,hb,← WithTop.coe_add,Cost.nn_smul_coe hp,
    Cost.nn_smul_coe hq,WithTop.coe_eq_coe,job,Finset.sum_singleton,joint,u,t,
    Function.update_self] at k
  apply mul_left_cancel₀ (P.pos v).ne'
  linarith only [k]

variable (hx : S.h x.val ≠ ⊤) (hy : S.h y.val ≠ ⊤)
variable (v : P) (z : (S.loc v).pt A) (w : (S.loc v).pt B)
include hx hy

theorem cJ_indRect :
    S.cJ v (indRect x y).val (z ⊗ₛ w) =
      size y * S.cJ v x.val z + size x * S.cJ v y.val w :=
  S.cJ_split hx hy (Chance.ofInd x).rank_mem.1 (Chance.ofInd y).rank_mem.1
    (fun U z w => (S.cpay_rect U hx hy z w).1) v z w

theorem cJ_indUnion :
    S.cJ v (x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val) (z ⊗ₛ w) =
      (1-size y) * S.cJ v x.val z + (1-size x) * S.cJ v y.val w :=
  S.cJ_split hx hy (sub_nonneg.mpr (Chance.ofInd x).rank_mem.2)
    (sub_nonneg.mpr (Chance.ofInd y).rank_mem.2)
    (fun U z w => (S.cpay_rect U hx hy z w).2) v z w

theorem J_indRect :
    (S.solar (A ⊗ B) v).J (indRect x y).val (z ⊗ₛ w) =
      size y * (S.solar A v).J x.val z + size x * (S.solar B v).J y.val w := by
  have k := S.cJ_indRect hx hy v z w
  rw [cJ,← Inds.size_eq_vol,size_indRect,vol_ten,cJ,← Inds.size_eq_vol,cJ,
    ← Inds.size_eq_vol] at k
  linarith only [k]

theorem J_indUnion :
    (S.solar (A ⊗ B) v).J (x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val) (z ⊗ₛ w) =
      (1-size y) * (S.solar A v).J x.val z +
      (1-size x) * (S.solar B v).J y.val w +
      size y * vol z + size x * vol w := by
  have e : vol (x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val) = size x + size y - size x * size y := by
    rw [← Chance.cross_ind_or,Chance.vol_cross]; rfl
  have k := S.cJ_indUnion hx hy v z w
  rw [cJ,e,vol_ten,cJ,← Inds.size_eq_vol,cJ,← Inds.size_eq_vol] at k
  linarith only [k]

end Rect
end HSystem
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer

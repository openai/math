module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Regular


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

variable (s : Setup)

variable (p : Nat.Primes)

def clear : ℂ := if (pp p).Coprime s.N then 1 else 0

lemma clear_sq : s.clear p ^ 2 = s.clear p := by
  unfold clear; split <;> simp

private lemma recBoth (k r : ℕ) :
    s.L (pp p ^ (k+1) * pp p ^ (r+1)) =
      s.L (pp p ^ (k+1)) * s.L (pp p ^ (r+1)) -
      s.clear p * (s.L (pp p ^ k) * s.L (pp p ^ r)) := by
  let i : Fork (pp p ^ (k+1)) (pp p ^ (r+1)) :=
    ⟨1,_,_,one_mul _,one_mul _⟩
  let j : Fork (pp p ^ (k+1)) (pp p ^ (r+1)) :=
    ⟨pp p,_,_, (pow_succ' _ _).symm, (pow_succ' _ _).symm⟩
  have h : i ≠ j := fun e => p.prop.ne_one
    (congrArg PNat.val (congrArg Fork.d e.symm))
  have mobp : mob (pp p) = -1 := by
    simp [mob, pp, ArithmeticFunction.moebius_apply_prime p.prop]
  rw [← (s.inverted ..).tsum_eq, tsum_eq_sum (s := {i,j})]
  · rw [Finset.sum_pair h]
    simp [i,j,mobp,clear,sub_eq_add_neg,ite_mul]
    split <;> simp
  · intro l hl
    by_cases hm : mob l.d = 0
    · rw [hm,zero_mul]
    exfalso
    have hd : l.d.val ∣ p.val := ((mob_squarefree hm).dvd_pow_iff_dvd (Nat.succ_ne_zero k)).mp
      (PNat.dvd_iff.mp (dv l.fst))
    apply hl
    rcases (Nat.dvd_prime p.prop).mp hd with hd|hd
    · have eq : l = i := Fork.ext (PNat.coe_inj.mp hd)
      simp [eq]
    · have eq : l = j := Fork.ext (PNat.coe_inj.mp hd)
      simp [eq]

private lemma recOne (k : ℕ) :
    s.L (pp p ^ (k+2)) = s.L (pp p ^ (k+1)) * s.L (pp p) - s.clear p * s.L (pp p ^ k) := by
  have h := s.recBoth p k 0
  rw [← pow_add] at h
  simpa [s.one] using h

private lemma recEven (k : ℕ) :
    s.L ((pp p ^ (k+2))^2) =
      (s.L (pp p)^2 - 2*s.clear p) * s.L ((pp p ^ (k+1))^2) -
      s.clear p^2 * s.L ((pp p ^ k)^2) := by
  simp only [← pow_mul, Nat.add_mul]
  linear_combination (s.recOne p (k*2+2)) +
    s.L (pp p) * (s.recOne p (k*2+1)) + s.clear p * (s.recOne p (k*2))

lemma both_summable {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => s.even z (pp p ^ k)) ∧
    Summable (fun k : ℕ => s.sqCoeff z (pp p ^ k)) := by
  obtain ⟨C,hC⟩ := s.growth (z.re/4) (by linarith)
  have h : Pays (fun k : ℕ => -(z.re/2) * ht (pp p ^ k)) := by
    have hp : 0 < ht (pp p) := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    refine (summable_geometric_of_lt_one (Real.exp_pos (-(z.re/2) * ht (pp p))).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).congr fun k => ?_
    beta_reduce
    rw [← Real.exp_nat_mul, ht_pow]; ring_nf
  constructor
  · refine (h.const_add C).summable fun k =>
      ((hC _).mul (step_tab ..)).mono ?_
    simp only [ht_pow]; push_cast; linarith
  · refine (h.const_add (2*C)).summable fun k => ?_
    rw [sqCoeff,sq]
    exact (((hC _).mul (hC _)).mul (step_tab ..)).mono (by linarith)

def Qloc (z : ℂ) : ℂ :=
  (1 + s.clear p * step z (pp p))^2 - s.L (pp p)^2 * step z (pp p)

def Aloc (z : ℂ) : ℂ := ∑' k : ℕ, s.even z (pp p ^ k)

def Bsq (z : ℂ) : ℂ := ∑' k : ℕ, s.sqCoeff z (pp p ^ k)

lemma Aloc_eq {z : ℂ} (hz : 0 < z.re) :
    s.Qloc p z * s.Aloc p z = 1 + s.clear p * step z (pp p) := by
  have h : HasSum _ (s.Aloc p z) := (s.both_summable p hz).1.hasSum
  have h₁ := (hasSum_nat_add_iff' 1).mpr h
  have h₂ := (hasSum_nat_add_iff' 2).mpr h
  have e := h₂.unique
    (((h₁.mul_left ((s.L (pp p)^2-2*s.clear p)*step z (pp p))).sub
      (h.mul_left (s.clear p^2 * step z (pp p)^2))).congr_fun fun k => by
        simp only [even, step_pow]
        rw [s.recEven]
        ring)
  simp [Finset.sum_range_succ, even_one] at e
  have el : s.L (pp p ^ 2) = s.L (pp p) ^ 2 - s.clear p := by
    simpa [s.one,sq] using s.recOne p 0
  rw [even, el] at e
  unfold Qloc
  linear_combination e

lemma Bsq_eq {z : ℂ} (hz : 0 < z.re) :
    (1 - s.clear p * step z (pp p)) * s.Bsq p z = s.Aloc p z := by
  have h : HasSum _ (s.Aloc p z) := (s.both_summable p hz).1.hasSum
  have hb : HasSum _ (s.Bsq p z) := (s.both_summable p hz).2.hasSum
  have e := ((hasSum_nat_add_iff' 1).mpr h).unique
    ((((hasSum_nat_add_iff' 1).mpr hb).sub
      (hb.mul_left (s.clear p * step z (pp p)))).congr_fun fun k => by
        simp only [even, step_pow, sqCoeff]
        rw [sq (pp p ^ (k+1)), s.recBoth]
        ring)
  simp [even_one,sqCoeff,s.one,step_one] at e
  linear_combination -e

open scoped ComplexOrder

lemma L_sq_nn (n : ℕ+) : 0 ≤ s.L n ^ 2 := by
  have h : ((s.L n).re : ℂ) = s.L n := Complex.ext (by simp) (by simp [s.real])
  rw [← h, ← Complex.ofReal_pow]
  exact_mod_cast sq_nonneg (s.L n).re

lemma clear_cases : s.clear p = 0 ∨ s.clear p = 1 := by unfold clear; split <;> simp

lemma step_pos (t : ℝ) (n : ℕ+) : 0 < step t n := by
  rw [step, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  exact_mod_cast Real.exp_pos _

lemma step_sub {t : ℝ} (ht : 0 < t) : 0 < 1 - step t (pp p) := by
  refine sub_pos.mpr ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (Complex.re_le_norm _) (step_lt p (by simpa))
  · exact (step_pos _ _).2.symm

lemma step_one_sub : 0 < 1 - step 1 (pp p) := mod_cast step_sub p zero_lt_one

lemma Qloc_pos {t : ℝ} (ht : 0 < t) : 0 < s.Qloc p t := by
  have hz : 0 < (t : ℂ).re := ht
  have hb : 0 < s.Bsq p t := by
    refine (s.both_summable p hz).2.tsum_pos
      (fun k => mul_nonneg (s.L_sq_nn _) (step_pos t _).le) 0 ?_
    simp [sqCoeff, step_one, s.one]
  have ha : 0 < s.Aloc p t := by
    rw [← s.Bsq_eq p hz]
    refine mul_pos ?_ hb
    rcases s.clear_cases p with h|h
    · simp [h]
    · simpa [h] using step_sub p ht
  rw [← mul_div_cancel_right₀ (s.Qloc p t) ha.ne', s.Aloc_eq p hz]
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg
    ((s.clear_cases p).elim (by simp +contextual) (by simp +contextual))
    (step_pos _ _).le)) ha


/-- Reciprocal Rankin factor. At a good prime, this is the reciprocal
symmetric-square factor `(1-x)Qloc` times another `(1-x)`. -/
def Rloc (z : ℂ) : ℂ :=
  (1 - s.clear p * step z (pp p)) ^ 2 * s.Qloc p z

lemma Rloc_pos : 0 < s.Rloc p 1 := by
  refine mul_pos (pow_pos ?_ _) (by simpa using s.Qloc_pos p zero_lt_one)
  rcases s.clear_cases p with h|h
  · simp [h]
  · simpa [h] using step_one_sub p

lemma Rloc_eq {z : ℂ} (hz : 0 < z.re) :
    s.Rloc p z * s.Bsq p z = 1 - s.clear p * step (2*z) (pp p) := by
  unfold Rloc
  rw [step_two]
  linear_combination
    (1 - s.clear p * step z (pp p)) * s.Qloc p z * (s.Bsq_eq p hz) +
    (1 - s.clear p * step z (pp p)) * (s.Aloc_eq p hz) -
    step z (pp p)^2 * (s.clear_sq p)

lemma step_sub_ne {z : ℂ} (hz : 0 < z.re) : 1 - step z (pp p) ≠ 0 :=
  sub_ne_zero.mpr fun h => (step_lt p hz).ne (by rw [← h,norm_one])

lemma Rloc_ne {z : ℂ} (hz : 0 < z.re) : s.Rloc p z ≠ 0 := by
  refine left_ne_zero_of_mul (b := s.Bsq p z) ?_
  rw [s.Rloc_eq p hz]
  rcases s.clear_cases p with h|h
  · simp [h]
  · rw [h,one_mul]; exact step_sub_ne p (by simp; linarith)


lemma RS_prod {z : ℂ} (hz : 1 < z.re) :
    HasProd (fun p => (s.Rloc p z)⁻¹) (s.RS z) := by
  have hz₂ : 1 < (2*z).re := by simp; linarith
  have bz := primeSeries (f := s.sqCoeff z)
    (by simp [sqCoeff,s.one,step_one])
    (by intro m n h; simp only [sqCoeff, s.mult h, step_mul]; ring)
    (s.sq_summable hz).hasSum
  have th := maskSeries s.N (step_sum hz₂).summable (step_one _) (fun _ => step_mul ..)
  refine (th.mul bz).congr_fun fun p => ?_
  apply inv_eq_of_mul_eq_one_right
  change s.Rloc p z * (_ * s.Bsq p z) = 1
  rw [mul_left_comm, s.Rloc_eq _ (by linarith : 0 < z.re),
    step_pow_sum p (by linarith), clear]
  split
  · rw [one_mul, inv_mul_cancel₀ (step_sub_ne p (by linarith))]
  · simp


lemma pp_L_sq : ‖s.L (pp p)^2‖ ≤ 4 := by
  have ht : 0 ≤ s.Qloc p 0 := by
    refine ge_of_tendsto ?_ (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0) |>.mono
      (fun _ h => (s.Qloc_pos p h).le))
    rw [← Complex.ofReal_zero]
    exact (show ContinuousAt (fun t : ℝ => s.Qloc p t) 0 by unfold Qloc step; fun_prop).continuousWithinAt
  have h4 : s.L (pp p)^2 ≤ 4 := by
    simp only [Qloc,step,neg_zero,zero_mul,Complex.exp_zero,mul_one,sub_nonneg] at ht
    apply ht.trans
    rcases s.clear_cases p with hp|hp <;> norm_num [hp]
  rw [← Complex.norm_of_nonneg' (s.L_sq_nn _)] at h4
  exact_mod_cast h4

lemma Q_bound {z : ℂ} (hz : 0 < z.re) : ‖s.Qloc p z - 1‖ ≤ 7 * ‖step z (pp p)‖ := by
  let x := step z (pp p)
  have hx : ‖x‖ < 1 := step_lt p hz
  have hc : ‖s.clear p‖ ≤ 1 := by rcases s.clear_cases p with h|h <;> simp [h]
  rw [show s.Qloc p z - 1 =
    ((2+s.clear p*x)*s.clear p - s.L (pp p)^2) * x by unfold Qloc x; ring, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ _ := norm_sub_le ..
    _ ≤ 7 := by
      grw [norm_mul, norm_add_le, norm_mul, hx.le, hc, s.pp_L_sq]
      norm_num; linarith

lemma Q_max {z : ℂ} (hz : 0 < z.re) : ‖s.Qloc p z‖ ≤ 8 := by
  rw [← sub_add_cancel (s.Qloc p z) 1]
  grw [norm_add_le,s.Q_bound p hz,(step_lt p hz).le]
  norm_num

lemma R_max {z : ℂ} (hz : 0 < z.re) : ‖s.Rloc p z‖ ≤ 32 := by
  rw [Rloc]
  have hc : ‖s.clear p‖ ≤ 1 := by rcases s.clear_cases p with h|h <;> simp [h]
  grw [norm_mul, norm_pow, norm_sub_le,norm_mul,hc,(step_lt p hz).le,s.Q_max p hz]
  norm_num


/-- Local error factor, outside the primes of M. -/
def Err (z : ℂ) : ℂ :=
  (1 - step z (pp p)) * (s.Qloc p z + (p.val : ℂ)*(1 + step z (pp p))) / (p.val+1)

lemma Err_pos : 0 < s.Err p 1 := by
  refine div_pos (mul_pos (step_one_sub p)
    (add_pos ?_ (mul_pos (by exact_mod_cast p.prop.pos) (add_pos one_pos ?_)))) (by positivity)
  · simpa using s.Qloc_pos p zero_lt_one
  · simpa using step_pos 1 (pp p)

lemma Err_bound {z : ℂ} (hz : 0 < z.re) :
    ‖s.Err p z - 1‖ ≤ 15 * ‖step z (pp p)‖ / p.val + ‖step z (pp p)‖^2 := by
  let x := step z (pp p)
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [show s.Err p z - 1 =
    (s.Qloc p z - 1 - s.Qloc p z * x - p.val * x^2) / (p.val+1) by
      unfold Err x
      field_simp
      ring, norm_div]
  have e : ‖(p.val : ℂ) + 1‖ = (p.val : ℝ) + 1 := by rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [e]
  apply le_trans (div_le_div_of_nonneg_left (norm_nonneg _) hp (by linarith))
  rw [div_le_iff₀ hp, add_mul,div_mul_cancel₀ _ hp.ne']
  grw [norm_sub_le,norm_sub_le,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
    s.Q_bound p hz, s.Q_max p hz]
  apply le_of_eq
  dsimp only [x]
  ring


/-- Reciprocal local factor of the good symmetric square. -/
def SymRec (z : ℂ) : ℂ := (1 - step z (pp p)) * s.Qloc p z

lemma SymRec_ne {z : ℂ} (hz : 0 < z.re) : s.SymRec p z ≠ 0 :=
  mul_ne_zero (step_sub_ne p hz)
    (right_ne_zero_of_mul (show _ * s.Qloc p z ≠ 0 from s.Rloc_ne p hz))

lemma Err_mul {z : ℂ} (hz : 0 < z.re) (hp : (pp p).Coprime s.M0) :
    (∑' k : ℕ, s.cash z (pp p ^ k)) * s.SymRec p z = s.Err p z := by
  have h := (((s.both_summable p hz).1.hasSum.mul_left (p.val : ℂ)).add
    (hasSum_ite_eq (0:ℕ) (1:ℂ))).div_const ((p.val : ℂ)+1)
  have he : (∑' k : ℕ, s.cash z (pp p ^ k)) =
      (p.val * s.Aloc p z + 1) / (p.val+1) := by
    apply HasSum.tsum_eq
    refine h.congr_fun fun k => ?_
    split
    · subst k; rw [pow_zero, even_one, cash_one]
      field_simp
    · rename_i hk; rw [cash,saving_pow p hk]; ring

  rw [he, SymRec, Err, div_mul_eq_mul_div]
  congr 1
  have hs : s.clear p = 1 := _root_.ite_eq_left ((hp.symm.coprime_dvd_left s.level).symm)
  have ha := s.Aloc_eq p hz
  rw [hs] at ha
  linear_combination (p.val : ℂ) * (1 - step z (pp p)) * ha

def ErrorAt (z : ℂ) := if (pp p).Coprime s.M0 then s.Err p z else 1

def Error (z : ℂ) := ∏' p, s.ErrorAt p z

lemma Error_bound {l : ℝ} (hl : 1/2 < l) : 0 < s.Error 1 ∧
    ∃ C, ∀ z : ℂ, l ≤ z.re →
    HasProd (fun p => s.ErrorAt p z) (s.Error z) ∧
    DifferentiableAt ℂ s.Error z ∧ Tab (s.Error z) C := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hl (show (1:ℝ)/2 < 1 by norm_num))
  let U := {z : ℂ | a < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hcost := ((pays_ht (-(2*a)) (by linarith)).comp pp pp_inj).const_add (Real.log 16)
  have hd p z (_ : z ∈ U) : DifferentiableAt ℂ (s.ErrorAt p) z := by
    unfold ErrorAt
    split
    · unfold Err Qloc step; fun_prop
    · fun_prop
  have hb p z (hz : z ∈ U) :
      Tab (s.ErrorAt p z - 1) (Real.log 16 + -(2*a)*ht (pp p)) := by
    change a < z.re at hz
    unfold ErrorAt
    split
    · rw [Tab,Real.exp_add,Real.exp_log (by norm_num)]
      apply (s.Err_bound p (by linarith)).trans
      rw [step_re,mul_div_assoc,show (p.val : ℝ) = rexp (ht (pp p)) from (exp_ht (pp p)).symm,
        ← Real.exp_sub,sq,← Real.exp_add,
        show ∀ x : ℝ, 16*x = 15*x + x from fun _ => by ring]
      gcongr <;> nlinarith [ht_nonneg (pp p),(lt_min_iff.mp ha').2]
    · simp [Tab,(Real.exp_pos _).le]
  have h := hcost.normal hu hb hd
  have ho : (1 : ℂ) ∈ U := (lt_min_iff.mp ha').2
  refine ⟨hcost.prod_pos (h 1 ho).1 (fun p => hb p _ ho) ?_,
    ⟨_,fun z hz => h z ((lt_min_iff.mp ha').1.trans_le hz)⟩⟩
  intro p
  unfold ErrorAt
  split
  · exact s.Err_pos p
  · exact one_pos

/-- Product of density factors, positive. -/
lemma density_pos (a : ℕ+) : 0 < density a := by
  refine ((pays_ht (-2) (by norm_num)).comp pp pp_inj).prod_pos (density_prod a) ?_ ?_
  · intro p
    split
    · rw [sub_right_comm, sub_self, zero_sub, Tab,
        norm_neg,norm_pow,norm_inv,Complex.norm_natCast,neg_mul,Real.exp_neg,
        two_mul,Real.exp_add,exp_ht]
      exact le_of_eq (by simp [pp,sq])
    · simp [Tab,(Real.exp_pos _).le]
  · intro p
    split
    · have h : (p.val : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
      have h' := sub_pos.mpr (pow_lt_one₀ (by positivity) h (by decide : (2:ℕ) ≠ 0))
      simpa using (show ∀ x : ℝ, 0 < x → (0 : ℂ) < x from fun x hx => ⟨hx,rfl⟩) _ h'
    · exact one_pos



/-! ## Continuation interface -/

open BSD.P1.BRS

lemma reg_one : reg 1 = 1 := by
  refine tendsto_nhds_unique
    ((reg_an (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (riemannZeta_residue_one.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (reg_eq hz).symm

structure Radiant (F : ℂ → ℂ) : Prop where
  pos : 0 < F 1
  diff (z : ℂ) (hz : 1/2 < z.re) : DifferentiableAt ℂ F z
  poly (l r : ℝ) (hl : 1/2 < l) :
    ∃ C R, ∀ z : ℂ, l ≤ z.re → z.re ≤ r → Tab (F z) (C + R * wind z.im)

lemma Radiant.mul {F G} (h : Radiant F) (k : Radiant G) :
    Radiant (fun z => F z * G z) where
  pos := mul_pos h.pos k.pos
  diff _ hz := (h.diff _ hz).mul (k.diff _ hz)
  poly l r hl :=
    let ⟨C,R,h'⟩ := h.poly l r hl
    let ⟨D,S,k'⟩ := k.poly l r hl
    ⟨C+D,R+S, fun z x y => ((h' z x y).mul (k' z x y)).mono (by linarith)⟩

structure Rank where
  F : ℂ → ℂ
  lit : Radiant F
  eq_RS {z : ℂ} (hz : 1 < z.re) : F z = (z-1) * s.RS z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

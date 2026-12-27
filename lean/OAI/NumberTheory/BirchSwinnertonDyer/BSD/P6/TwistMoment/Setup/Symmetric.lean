module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Riemann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Disk


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

variable (s : Setup)

open BSD.P1.BRS
open scoped ComplexOrder

/-! ## Reciprocal zeta estimate -/

private lemma reg_ne {z : ℂ} (h : 1/2 < z.re) : reg z ≠ 0 := by
  by_cases hz : z = 1
  · simp [hz,reg_one]
  rw [reg_eq hz]
  refine mul_ne_zero (sub_ne_zero.mpr hz) ?_
  intro e
  apply h.ne'
  refine P1.riemann_hypothesis z e ?_ hz
  rintro ⟨n,rfl⟩
  simp at h
  linarith

private lemma radiate_inv : Radiant (fun z => (reg z)⁻¹) where
  pos := by simp [reg_one]
  diff _ hz := (reg_an (by linarith)).differentiableAt.inv (reg_ne hz)
  poly l b hl := by
    let t := max (max l b) 2
    have ht : 1 < t := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    obtain ⟨δ,hδ,low⟩ := reg_lower ht
    let d := t-l
    let r := d+(l-1/2)/4
    let R := d+(l-1/2)/2
    let k := ((r+d)/(r-d))^2
    let A := (3:ℝ)*(1+t+R)^3
    refine ⟨k*(Real.log A - Real.log δ),k*3, fun z zl zb => ?_⟩
    let c : ℂ := ⟨t,z.im⟩
    have gt (w : ℂ) (hw : ‖w‖ ≤ R) : 1/2 < (c+w).re := by
      rw [Complex.add_re]
      change _ < t + _
      unfold R d at hw
      linarith [abs_le.mp (Complex.abs_re_le_norm w)]
    let M := A * (rexp (wind z.im))^3
    let F w := reg (c+w)
    have td : 0 ≤ d := sub_nonneg.mpr ((le_max_left ..).trans (le_max_left ..))
    have hR : 0 ≤ R := by unfold R; linarith
    have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
    have af : AnalyticOnNhd ℂ F (Metric.closedBall 0 R) := fun w hw =>
      (reg_an (by linarith [gt w (mem_closedBall_zero_iff.mp hw)])).comp (by fun_prop)
    have ag : AnalyticOnNhd ℂ (fun w => (F w)⁻¹) (Metric.closedBall 0 R) := fun w hw =>
      (af w hw).inv (reg_ne (gt w (mem_closedBall_zero_iff.mp hw)))
    have bound : ‖(reg z)⁻¹‖ ≤ (M/δ)^k := by
      rw [show reg z = F (z-c) from by simp [F]]
      apply Disk.bound (x := 0) (by unfold r; linarith) (by unfold r R; linarith) af ag _
        (by simpa) hδ
      · exact low (c+0) (by simp [c])
      · grw [Complex.norm_le_abs_re_add_abs_im]
        have bt : b ≤ t := (le_max_right ..).trans (le_max_left ..)
        simp [c, abs_of_nonpos (show z.re-t ≤ 0 by linarith)]
        linarith
      · intro w hw
        have wn := mem_sphere_zero_iff_norm.mp hw
        constructor

        · apply (reg_bound (by linarith [gt w wn.le])).trans
          unfold M A
          rw [mul_assoc (3:ℝ), ← mul_pow, exp_wind]
          have cn : ‖c‖ ≤ t + |z.im| := by
            simpa [c,abs_of_pos (show 0 < t by linarith)] using
              Complex.norm_le_abs_re_add_abs_im c
          gcongr
          grw [norm_add_le, cn, wn]
          nlinarith [abs_nonneg z.im]
        · rw [mul_inv_cancel₀ (reg_ne (gt w wn.le)), norm_one]
          exact one_le_mul_of_one_le_of_one_le hA
            (one_le_pow₀ (Real.one_le_exp (wind_nonneg _)))
    have a : 0 < A := zero_lt_one.trans_le hA
    refine bound.trans ?_
    unfold M
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) hδ.ne',
      Real.log_mul a.ne' (by positivity), Real.log_pow, Real.log_exp]
    exact le_of_eq (by congr 1; push_cast; ring)


/-! ## Removing primes -/

private lemma lit_prod {f : Nat.Primes → ℂ → ℂ} (h : ∀ p, Radiant (f p))
    (S : Finset Nat.Primes) : Radiant (fun z => ∏ p ∈ S, f p z) := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨one_pos,fun _ _ => differentiableAt_const _,fun _ _ _ =>
      ⟨0,0,by simp [Tab]⟩⟩
  | insert p S hp ih =>
    simp only [Finset.prod_insert hp]
    exact (h p).mul ih

private lemma lit_R (p : Nat.Primes) : Radiant (s.Rloc p) where
  pos := s.Rloc_pos p
  diff _ _ := by unfold Rloc Qloc step; fun_prop
  poly _ _ hl := ⟨32,0,fun z hz _ => by
    rw [zero_mul,add_zero]
    exact (s.R_max p (by linarith)).trans (le_fee _)⟩

private lemma lit_zeta (p : Nat.Primes) :
    Radiant (fun z => (1 - step z (pp p))⁻¹) where
  pos := inv_pos.mpr (step_one_sub p)
  diff _ hz := (show DifferentiableAt ℂ (fun z => 1 - step z (pp p)) _ by
    unfold step; fun_prop).inv (step_sub_ne p (by linarith))
  poly l _ hl := by
    have he : 0 < 1-rexp (-l*ht (pp p)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (pp_growth _)))
    refine ⟨(1-rexp (-l*ht (pp p)))⁻¹,0,fun z hz _ => ?_⟩
    rw [Tab,norm_inv,zero_mul,add_zero]
    apply le_trans _ (le_fee _)
    apply inv_anti₀ he
    apply le_trans _ (norm_sub_norm_le ..)

    rw [norm_one,step_re]
    exact sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hz) (ht_nonneg _))) _

namespace Rank
variable {s : Setup} (r : s.Rank)

/-- Incomplete symmetric square, omitting primes of M;
Rankin over zeta, after removing the primes from both. -/
def song (z : ℂ) :=
  (r.F z * (reg z)⁻¹) *
    ∏ p ∈ support s.M0, s.Rloc p z * (1 - step z (pp p))⁻¹

lemma lit_song : Radiant r.song :=
  (r.lit.mul radiate_inv).mul
    (lit_prod (fun p => (lit_R _ _).mul (lit_zeta p)) _)

lemma song_prod {z : ℂ} (hz : 1 < z.re) :
    HasProd (fun p => if (pp p).Coprime s.M0 then (s.SymRec p z)⁻¹ else 1) (r.song z) := by
  have hne := reg_ne (z:=z) (by linarith)
  rw [reg_eq (ne_of_apply_ne Complex.re hz.ne')] at hne
  rw [song, r.eq_RS hz, reg_eq (ne_of_apply_ne Complex.re hz.ne'), mul_inv,
    mul_mul_mul_comm (z-1),
    mul_inv_cancel₀ (left_ne_zero_of_mul hne), one_mul]
  have inv : HasProd (fun p => 1 - step z (pp p)) (riemannZeta z)⁻¹ := by
    simpa only [HasProd, ← Finset.prod_inv_distrib, inv_inv] using
      Tendsto.inv₀ (zeta_prod hz) (right_ne_zero_of_mul hne)
  let f (p : Nat.Primes) := s.Rloc p z * (1 - step z (pp p))⁻¹
  have cut : HasProd ((support s.M0 : Set Nat.Primes).mulIndicator f)
      (∏ p ∈ support s.M0, f p) :=
    hasProd_subtype_iff_mulIndicator.mp (Finset.hasProd _ f)
  refine (((s.RS_prod hz).mul inv).mul cut).congr_fun fun p => ?_
  have h0 : 0 < z.re := by linarith
  have n := step_sub_ne p h0
  simp only [Set.mulIndicator,Finset.mem_coe]
  split
  · rename_i h
    rw [_root_.ite_eq_right (support_cp.mp h)]
    have hs : s.clear p = 1 := _root_.ite_eq_left ((h.symm.coprime_dvd_left s.level).symm)
    have e : s.Rloc p z = (1 - step z (pp p)) * s.SymRec p z := by
      rw [Rloc, hs, SymRec]; ring
    rw [e, mul_inv]
    field_simp
  · rename_i h
    rw [support_cp, not_not] at h
    rw [_root_.ite_eq_left h]
    unfold f
    field_simp [s.Rloc_ne p h0]

def scaleD (z : ℂ) := r.song z * s.Error z

lemma lit_D : Radiant r.scaleD := by
  apply r.lit_song.mul
  exact {
    pos := (s.Error_bound (l:=1) (by norm_num)).1
    diff := fun z hz => (((s.Error_bound hz).2.choose_spec) z le_rfl).2.1
    poly := fun _ _ hl =>
      let ⟨C,h⟩ := (s.Error_bound hl).2
      ⟨C,0,fun z hz _ => by simpa using (h z hz).2.2⟩
  }

lemma D_series {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun m : Hard s.M0 => s.L (m.1^2) * cexp (-z*ht m.1) * saving m.1) (r.scaleD z) := by
  have hp := maskSeries s.M0 (s.cash_summable hz) (s.cash_one z) (fun h => s.cash_mul h z)
  obtain ⟨_,h⟩ := (s.Error_bound (l := 1) (by norm_num)).2
  have he := hp.unique (((r.song_prod hz).mul (h z hz.le).1).congr_fun fun p => by
    simp only [ErrorAt]
    split
    · rename_i hp
      have h0 : 0 < z.re := by linarith
      rw [← s.Err_mul p h0 hp,mul_left_comm,inv_mul_cancel₀ (s.SymRec_ne p h0),mul_one]
    · simp)
  rw [scaleD, ← he]
  exact mask_hard.mp (mask_sum _ (s.cash_summable hz)).hasSum

def ocean : s.Ocean where
  A := density s.M0
  p := saving
  merge m hm := by
    rw [← density_saving hm]
    refine (mask_hard (f := fun a => mob a * cexp (-2 * ht a) * bill a m)).mp ?_
    refine ((density_sum (m*s.M0)).mul_right _).congr_fun fun a => ?_
    simp only [mask,cp_mul₂,bill]
    have sym : m.Coprime a ↔ a.Coprime m := ⟨.symm,.symm⟩
    simp only [sym,ite_and]
    split_ifs <;> simp [bite,step]
  cheap := saving_le
  D := r.scaleD
  posA := density_pos _
  posD := r.lit_D.pos
  series _ hz := r.D_series hz
  diff := r.lit_D.diff
  poly := r.lit_D.poly

end Rank

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

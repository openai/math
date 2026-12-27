module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Bright.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Dig.Recurrence

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology


open FP

variable {α : Type} [Code α]

private theorem double {v : α → ℝ} (hv : AR v) :
    AR (fun x => Real.exp (-Real.exp (v x)/2)) := by
  apply AF.limit (g := fun x => Real.exp (-expClipR (2*x.2) (v x.1) / 2))
  · apply AF.expR (by with_reducible_and_instances fun_prop) (F.const 0)
    intro x; simp only [Nat.cast_zero, neg_div, neg_nonpos, expClipR]; positivity
  intro x n
  rcases le_total (v x) ((2*n:ℕ):ℝ) with h|h
  · rw [expClipR_eq h, sub_self, norm_zero]; exact (ulp_pos _).le
  · rw [expClipR, min_eq_left h, Real.norm_of_nonneg]
    · apply (sub_le_self _ (Real.exp_pos _).le).trans
      refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_le_ulp n)
      push_cast; linarith [Real.add_one_le_exp (2*n)]
    · apply sub_nonneg.mpr; gcongr

private theorem quick {v : α → ℝ} (hv : AR v) : AC (fun x => K (I*v x)) := by
  simp_rw [K_axis]
  have h : AR (fun x => Real.exp (-(v x)^2)) :=
    AF.expR (by fun_prop) (F.const 0) (fun _ => by simp [sq_nonneg])
  have hp : AR (fun x => π*v x) := by with_reducible_and_instances fun_prop
  apply AF.ofReal
  refine (((double hp).mul (double hp.neg)).mul h).congr (fun x => ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.cosh_eq]
  ring_nf

private theorem κ_fast : AR (fun _ : α => κ) := by
  unfold κ back
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul]
  apply AF.re
  apply AF.div _ (by with_reducible_and_instances fun_prop)
  refine wide (g := fun _ z => K (I*z)) (fun _ hv => quick hv) (F.const 3) ?_
  intro x z hz
  refine ⟨?_, (K_decay (by simpa using hz)).trans ?_⟩
  · have := diff_K; fun_prop
  · simp; linarith [abs_nonneg z.re]

private theorem bright : Bright (fun _ : α => seed) where
  diff _ := diff_seed
  bound := by
    refine ⟨_, F.const 27000, fun x z hz => (seed_decay hz).trans ?_⟩
    apply (mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg z.im]))).trans
    push_cast; linarith [Real.add_one_le_exp 27000]
  eval _ hv := AF.div (quick hv) (AF.invConst _ κ_fast.ofReal)

variable {B : α → ℝ} {H : α → FilterOp}

theorem kernel_impl (hB : AR B) (hB' : ∃ b : α → ℕ, F b ∧ ∀ x, |B x| ≤ b x) (hf : Fast H)
    {v : α → ℝ} (hv : AR v) :
    AC (fun x => kernel (B x) (H x) (v x)) := by
  suffices h : ∀ p : ℕ, Bright (fun x => beams (B x) p seed) from hf F.ident (h 4) hv
  intro p
  induction p with
  | zero => exact bright
  | succ p ih =>
    obtain ⟨b,hb,h⟩ := hB'
    simp only [beams, Function.iterate_succ_apply']
    refine ih.fan (by with_reducible_and_instances fun_prop) AF.zero ⟨b,hb,fun x => ?_⟩
    simp [abs_div]
    linarith [h x, abs_nonneg (B x)]

private def sym (Y : ℝ) (z : ℂ) :=
  phi (I*(Y+z)) + phi (-(I*(Y+z)))

private def packet (B : ℝ) (H : FilterOp) (d Y : ℝ) (z : ℂ) :=
  sym Y z * (exp (I*d*z) * lens B H (I*z))

private lemma packet_axis (B : ℝ) (H : FilterOp) (d Y v : ℝ) :
    packet B H d Y v = gamma (Y+v) * row B H d v := by
  rw [packet,sym, ← ofReal_add, phi_gamma]
  rfl

private theorem gamma_fast {y : α → ℝ} (hy : AR y) :
    AR (fun x => gamma (y x)) :=
  AF.mul (by fun_prop) (AF.sub (Dig.fast hy) (by with_reducible_and_instances fun_prop))

private theorem sym_bound {Y : ℝ} {m : ℕ} (hY : |Y| ≤ 2^m)
    {z : ℂ} (hz : |z.im| ≤ 1/2) :
    DifferentiableAt ℂ (sym Y) z ∧ ‖sym Y z‖ ≤ Real.exp (66 + (m + |z.re|)) := by
  let w := I*(Y+z)
  have hw : w.re ∈ Icc (-(1/2)) 2 := by
    simp [w]; constructor <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
  have hw' : (-w).re ∈ Icc (-(1/2)) 2 := by
    simp [w]; constructor <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
  constructor
  · have d : DifferentiableAt ℂ (fun t : ℂ => I*(Y+t)) z := by fun_prop
    exact ((phi_strip hw.1).comp z d).add ((phi_strip hw'.1).comp z d.neg)
  · refine (norm_add_le ..).trans ((add_le_add (phi_norm hw) (phi_norm hw')).trans ?_)
    rw [neg_im, abs_neg]
    have hi : |w.im| ≤ Real.exp (m + |z.re|) := by
      simp only [w, I_mul_im, add_re, ofReal_re]
      rw [Real.exp_add]
      refine (abs_add_le ..).trans ?_
      have h : 1 ≤ Real.exp m := Real.one_le_exp (by positivity)
      nlinarith [hY.trans (two_pow_le_exp m), abs_nonneg z.re, Real.add_one_le_exp |z.re|]
    rw [Real.exp_add]
    have h : 1 ≤ Real.exp (m + |z.re|) := Real.one_le_exp (by positivity)
    nlinarith [Real.add_one_le_exp 66]

private theorem packet_bound {B : ℝ} {J : ℝ → ℂ} {H : FilterOp} (he : Enhance (B/8) 2 J H)
    {d Y : ℝ} {b n m : ℕ} (hB : |B| ≤ b) (hd : |d| ≤ n) (hY : |Y| ≤ 2^m)
    {z : ℂ} (hz : |z.im| ≤ 1/2) :
    DifferentiableAt ℂ (packet B H d Y) z ∧
      ‖packet B H d Y z‖ ≤ Real.exp (54066 + b + n + m - 2*|z.re|) := by
  obtain ⟨hs,h⟩ := sym_bound hY hz
  unfold packet
  constructor
  · have := lens_diff he; fun_prop
  rw [norm_mul, norm_mul, norm_exp]
  have h₁ : (I*d*z).re ≤ n := by
    apply (le_abs_self _).trans
    simpa [abs_mul] using (mul_le_of_le_one_right (abs_nonneg d)
      (hz.trans (by norm_num))).trans hd
  have h₂ := lens_decay he (z := I*z) (by simpa using hz)
  rw [I_mul_im, ← mul_assoc] at h₂
  have h₃ : ‖lens B H (I*z)‖ ≤ Real.exp 54000 * Real.exp (B-3*|z.re|) :=
    h₂.trans (by gcongr; linarith [Real.add_one_le_exp 54000])
  refine (mul_le_mul h (mul_le_mul (Real.exp_le_exp.mpr h₁) h₃ (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans ?_
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith [(le_abs_self B).trans hB]

theorem arch_impl {J : α → ℝ → ℂ}
    (hB : AR B) (hB' : ∃ b : α → ℕ, F b ∧ ∀ x, |B x| ≤ b x) (hf : Fast H)
    (he : ∀ x, Enhance (B x / 8) 2 (J x) (H x)) {d Y : α → ℝ}
    (hd : AR d) (hd' : ∃ b : α → ℕ, F b ∧ ∀ x, |d x| ≤ b x) (hY : AR Y) :
    AC (fun x => archTerm (row (B x) (H x) (d x)) (Y x)) := by
  obtain ⟨m,hm,hm'⟩ := hY.size
  obtain ⟨n,hn,hn'⟩ := hd'
  obtain ⟨b,hb,hb'⟩ := hB'
  simp_rw [archTerm, ← packet_axis]
  apply AF.div _ (by with_reducible_and_instances fun_prop)
  refine wide ?_ (b := fun x => 54066 + b x + n x + m x)
    (by with_reducible_and_instances fun_prop) ?_
  · intro β _ a t ha ht
    simp_rw [packet_axis, row]
    refine AF.mul (gamma_fast ((hY.comp ha).add ht)).ofReal (AF.mul ?_
      (kernel_impl (hB.comp ha) ⟨_,hb.comp ha,fun _ => hb' _⟩ (hf.comp ha) ht))
    exact AF.expC (by with_reducible_and_instances fun_prop) (F.const 0) (fun x => by simp)
  · intro x z hz
    push_cast
    exact packet_bound (he x) (hb' x) (hn' x) (hm' x) hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

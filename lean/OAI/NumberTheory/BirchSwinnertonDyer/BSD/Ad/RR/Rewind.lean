module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Postal

/-! # Spooling and recentering

Truncate shifted inputs in exterior powers. Recenter outputs after
truncating in interior powers. At cutoff N, rank-mixer coefficients
cost exp(2|shift|·N), residuals decay exponentially.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f g : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}


variable {N : ℕ}

/-- Exterior polynomial. -/
def spool (b : Fin N → ℂ) := poly negExp b

lemma spool_sum (b : Fin N → ℂ) :
    spool b = ∑ k : Fin N, b k • tone 0 (minus k) := by
  ext; simp [spool,poly,negExp,mul_comm]

lemma spool_inv (b : Fin N → ℂ) (w : ℂ) :
    spool b w = w⁻¹ * ∑ k : Fin N, w⁻¹ ^ k.val * b k := by
  simp [spool,poly,negExp,minus_pow,pow_succ',mul_assoc,Finset.mul_sum]

lemma spool_hol (b : Fin N → ℂ) (hw : w ≠ 0) : AnalyticAt ℂ (spool b) w :=
  analyticAt_poly _ _ hw

lemma spool_nat (b : Fin N → ℂ) (i : ℕ) : coeff i (spool b) = 0 := by
  rw [spool,coeff_poly]
  exact Finset.sum_eq_zero fun k _ => _root_.ite_eq_right ((minus_neg k).trans_le (Int.natCast_nonneg i)).ne

namespace Rig
variable (a : Rig p H)

def run (j : ι) (b : Fin N → ℂ) := ∑ k, b k • a.col j k

lemma run_fits (j : ι) (b : Fin N → ℂ) : (a.v j).Fits (a.run j b) (spool b) := by
  rw [spool_sum]
  exact Vessel.Fits.sum fun k _ => ((a.v j).mode_fits a.zero _).smul _

lemma run_coeff (i j : ι) (b : Fin N → ℂ) (n : ℕ) :
    coeff n ((a.v i).read (a.run j b)) = ∑ k : Fin N, a.graph i n j k * b k := by
  simp [run,graph,Vessel.tap_coeff,mul_comm]

end Rig

namespace Rewind

/-- Input base function after inverting. -/
def baseFn (z : ℂ) (m : ℕ) (w : ℂ) := w^m / (1-z*w)^(m+1)

/-- Input mixer. -/
def wind (z : ℂ) (m k : ℕ) := coeff k (baseFn z m)

/-- Output mixer. -/
def shift (z : ℂ) (n k : ℕ) := coeff n (fun w => (z+w)^k)

lemma base_eq (hw : w ≠ 0) (m : ℕ) :
    tone z (minus m) w = w⁻¹ * baseFn z m w⁻¹ := by
  rw [tone,minus_pow,baseFn,show (w-z)⁻¹ = w⁻¹/(1-z*w⁻¹) by field_simp,
    div_pow,pow_succ' w⁻¹,mul_div_assoc]

variable {d : ℝ} {m : ℕ}

private lemma base_good (hd : d ≤ 1/2) (hz : ‖z‖ ≤ d) (hm : m < N) (hw : ‖w‖ ≤ 1) :
    AnalyticAt ℂ (baseFn z m) w ∧ ‖baseFn z m w‖ ≤ exp (2*d*N) := by
  have hd0 := (norm_nonneg _).trans hz
  have h1 : 1-d ≤ ‖1-z*w‖ := by
    have := norm_le_norm_sub_add 1 (z*w)
    rw [norm_one,norm_mul] at this
    nlinarith [norm_nonneg z]
  have hp : 0 < 1-d := by linarith
  refine ⟨(analyticAt_id.pow _).div
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow _)
    (pow_ne_zero _ (norm_pos_iff.mp (hp.trans_le h1))), ?_⟩
  have hb : ‖1-z*w‖⁻¹ ≤ exp (2*d) := by
    calc
      _ ≤ (1-d)⁻¹ := (inv_le_inv₀ (hp.trans_le h1) hp).mpr h1
      _ ≤ 2*d+1 := by rw [inv_le_iff_one_le_mul₀ hp]; nlinarith
      _ ≤ _ := Real.add_one_le_exp _
  rw [baseFn,norm_div,norm_pow,norm_pow,div_eq_mul_inv,← inv_pow,← pow_exp]
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg w) hw)).trans ?_
  exact (pow_le_pow_left₀ (by positivity) hb _).trans
    (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hm)

lemma wind_bound (hd : d ≤ 1/2) (hz : ‖z‖ ≤ d) (hm : m < N) (k : ℕ) :
    ‖wind z m k‖ ≤ exp (2*d*N) :=
  (soft_analytic (fun _ => base_good hd hz hm)).cauchy_one le_rfl k

lemma shift_bound (hz : ‖z‖ ≤ d) (hm : m < N) (n : ℕ) :
    ‖shift z n m‖ ≤ exp (2*d*N) := by
  have hd := (norm_nonneg _).trans hz
  refine Soft.cauchy_one (R:=1) (soft_analytic fun w hw =>
    ⟨(analyticAt_const.add analyticAt_id).pow _,?_⟩) le_rfl n
  change ‖(z+w)^m‖ ≤ _
  rw [norm_pow,← pow_exp]
  have h : ‖z+w‖ ≤ exp (2*d) :=
    (norm_add_le ..).trans (by linarith [Real.add_one_le_exp (2*d)])
  exact (pow_le_pow_left₀ (by positivity) h m).trans
    (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hm.le)

variable {α R : ℝ}

lemma wind_collar (hα : 0 < α) (hd : d ≤ 1/2) (hd' : 2*d ≤ α)
    (hz : ‖z‖ ≤ d) (hm : m < N) (R : ℝ) :
    Collar R (exp (3*α))
      (tone z (minus m) - spool (fun k : Fin N => wind z m k))
      (tailK (exp (-α)) 1 * exp (-α*N)) := by
  have h1 := Real.one_le_exp (by positivity : 0 ≤ 3*α)
  have ht : exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hk := tailK_pos one_pos ht
  have ne (w : ℂ) (hw : exp (3*α) ≤ ‖w‖) : w ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hw)
  refine ⟨by positivity,fun w hw =>
    (tone_hol (ne_of_apply_ne _ (by linarith [hw.1] : ‖w‖ ≠ ‖z‖)) _).sub
      (spool_hol _ (ne w hw.1)),fun w hw => ?_⟩
  have hs : exp (-(3*α)) ≤ exp (-α) := Real.exp_le_exp.mpr (by linarith)
  have hw' : ‖w⁻¹‖ ≤ exp (-(3*α)) := by
    rw [norm_inv,Real.exp_neg, inv_le_inv₀ (norm_pos_iff.mpr (ne w hw.1)) (Real.exp_pos _)]
    exact hw.1
  have hh := hw'.trans (hs.trans ht.le)
  have h := (((soft_analytic fun _ => base_good hd hz hm).tail
    (Real.exp_pos _) hs ht N) w⁻¹ hw').2
  have ha := holAt_complex.mpr (base_good hd hz hm hh).1
  rw [(ha.sub (taylor_hol ..)).fill_eq,Pi.sub_apply,taylor_eq,pow_exp_div,mul_assoc,← Real.exp_add] at h
  rw [Pi.sub_apply,base_eq (ne w hw.1),spool_inv,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans (h.trans ?_)
  gcongr
  rw [← add_mul]; gcongr; linarith

lemma shift_eq (f : ℂ → ℂ) (z : ℂ) (n N : ℕ) :
    coeff n (offset z (taylor N f)) = ∑ k : Fin N, shift z n k * coeff k f := by
  change coeff n (fun w => taylor N f (z+w)) = _
  simp only [taylor_eq, coeff_fun_sum]
  exact Finset.sum_congr rfl fun k _ => coeff_mul_const n (fun w => (z+w)^k.val) _

lemma error_shift (hα : 0 < α) (hR : exp (3*α) < R) (hz : ‖z‖+1 ≤ exp α)
    {f g : ℂ → ℂ} {A B : ℝ} (hb : 0 ≤ B)
    (hf : Soft R f A) (he : Soft R (f-g) (B * exp (-α*N))) (n : ℕ) :
    ‖coeff n (offset z f) - ∑ k : Fin N, shift z n k * coeff k g‖ ≤
      (B + tailK (exp (3*α)) R * (A+B)) * exp (-α*N) := by
  have hr := (Real.exp_pos _).trans hR
  have hs : exp α ≤ exp (3*α) := Real.exp_le_exp.mpr (by linarith)
  have hK := tailK_pos hr hR
  have ha := hf.nonneg hr.le
  have hle : exp (-α*N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hg : Soft R g (A+B) := by
    simpa using hf.sub (he.mono (mul_le_of_le_one_right hb hle))
  have h := (he.shrink (hs.trans hR.le)).add (hg.tail (Real.exp_pos _) hs hR N)
  rw [sub_add_sub_cancel,pow_exp_div] at h
  rw [← shift_eq,← map_sub,← map_sub,add_mul]
  refine ((h.shift hz).cauchy_one le_rfl n).trans ?_
  gcongr; linarith

end Rewind

namespace Rig
open Rewind
open Sum (inl inr)

variable {S : Type} [Fintype S] {H : Config X (S ⊕ S)}
  [CompactSpace X] (a : Rig p H) {α : ℝ}

lemma tracks (hα : 0 < α) (hR : exp (3*α) < a.R) :
    ∀ᶠ C in atTop, ∀ᶠ δ in 𝓝 0, ∀ L M N : ℕ, L ≤ N →
      Tracks a.graph N (a.link δ L M) (C * exp (2*‖δ‖*N)) (C * exp (-α*N)) := by
  have ht : exp α ≤ exp (3*α) := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨A,hA,h⟩ := (ample_pos.and (jump_all a.v a.sep hR)).exists
  let B := A * tailK (exp (-α)) 1
  have hb : 0 ≤ B := mul_nonneg hA.le (tailK_pos one_pos
    (Real.exp_lt_one_iff.mpr (by linarith))).le
  filter_upwards [ample_one,eventually_ge_atTop (B + tailK (exp (3*α)) a.R * (A+B))]
    with C hC hC'
  have hh : ∀ᶠ δ in 𝓝 (0:S⊕S → ℂ), ‖δ‖ ≤ 1/2 ∧ 2*‖δ‖ ≤ α ∧ ‖δ‖+1 ≤ exp α := by
    have e := Real.one_lt_exp_iff.mpr hα
    have sm (r : ℝ) (hr : 0 < r) : ∀ᶠ δ in 𝓝 (0:S⊕S → ℂ), ‖δ‖ ≤ r :=
      continuousAt_id.norm.eventually (ge_mem_nhds (by simpa))
    filter_upwards [sm (1/2) (by norm_num),sm (α/2) (by linarith),sm (exp α-1) (by linarith)]
      with δ h1 h2 h3 using ⟨h1,by linarith,by linarith⟩
  filter_upwards [hh] with δ hδ L M N hl
  have hu i : ‖δ i‖+1 ≤ exp α := (add_le_add_left (norm_le_pi_norm δ i) 1).trans hδ.2.2
  have ec : exp (2*‖δ‖*N) ≤ C * exp (2*‖δ‖*N) := le_mul_of_one_le_left (by positivity) hC
  let idx (k : Fin L) := L-1-k.val
  have hi k : idx k < N := by unfold idx; omega
  refine ⟨fun i n k => shift (δ (inr i)) n k, fun j m k => wind (δ (inl j)) (idx m) k,
    fun i n k => (shift_bound (norm_le_pi_norm δ _) k.isLt n).trans ec,
    fun j m k => (wind_bound hδ.1 (norm_le_pi_norm δ _) (hi m) k).trans ec,
    fun i n j m => ?_⟩
  let z := δ (inl j)
  have hz : ‖z‖+1 ≤ exp (3*α) := (hu _).trans ht
  have hz' : ‖z‖ ≤ a.R := by linarith
  let f := (a.v (inl j)).mode z (minus (idx m))
  let b (k : Fin N) := wind z (idx m) k
  let F := (a.v (inr i)).read f
  let G := (a.v (inr i)).read (a.run (inl j) b)
  have fit := (a.v (inl j)).mode_fits hz' (minus (idx m))
  have hf : Soft a.R F A := by
    simpa [F,f] using h _ (inr i) _ _ _ fit (collar_one hz _ _)
  have he : Soft a.R (F-G) (B * exp (-α*N)) := by
    simpa [F,G,f,B,mul_assoc] using h _ (inr i) _ _ _ (fit.sub (a.run_fits _ b))
      (wind_collar hα hδ.1 hδ.2.1 (norm_le_pi_norm δ _) (hi m) _)
  rw [link,show (m:ℤ)-L = minus (idx m) by unfold idx minus; omega]
  unfold through
  change ‖coeff _ (offset _ F) -
    ∑ k : Fin N, shift _ n k * (∑ l : Fin N, a.graph _ _ _ l * b l)‖ ≤ _
  simp only [← a.run_coeff]
  exact (error_shift hα hR (hu _) hb hf he n).trans (by gcongr)

lemma service {d : X → ℕ} (hd : (Function.support d).Finite) : Service H a.graph d := by
  obtain ⟨α,hα,hR⟩ := small_rate a.gt 3
  obtain ⟨C,hC,hp,ht⟩ := (ample_one.and ((a.postal hd).and (a.tracks hα hR))).exists
  refine ⟨α,hα,C,fun δ => 2*‖δ‖,?_,?_⟩
  · simpa using! (continuousAt_const (y:=(2:ℝ))).mul
      (continuousAt_id (x:=(0 : S ⊕ S → ℂ))).norm |>.tendsto
  filter_upwards [hp,ht] with δ hp ht L M N h
  refine ⟨_,hp L M, ht L M N ?_⟩
  have : (L:ℝ) ≤ N := by nlinarith
  exact_mod_cast this

end Rig

lemma score_post [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Fintype S] [Nonempty S] (H : Config X (S ⊕ S)) (d : X → ℕ)
    (hd : (Function.support d).Finite) :
    ∃ g, Portable H g ∧ Service H g d := by
  obtain ⟨_,⟨a⟩⟩ := rig_exists H
  exact ⟨a.graph,a.portable,a.service hd⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR

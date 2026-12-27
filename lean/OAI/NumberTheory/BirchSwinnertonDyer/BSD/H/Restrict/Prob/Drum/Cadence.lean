module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Margin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Concert
import Mathlib.Algebra.Order.Star.Real

/-!
# Probe trials: concentration and timing

All intervals at once. Under the null the total elapsed log likelihood
ratio at a late time must be too negative for the sum of the certified
drop thresholds, so each new trial has full allowance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Drum

open ProbabilityTheory MeasureTheory Real Set

set_option maxHeartbeats 20000

variable {n m : ℕ}
variable (d : Drum n m)

lemma noise_exists :
    ∃ μ : Measure (Room n), IsGaussian μ ∧
      (∀ i, avg μ (coord i) = 0) ∧
      (0 ≤ d.info → ∀ i j, cvs μ (coord i) (coord j) =
        if i = j then 2*d.drift else 0) := by
  let v := max 0 (2*d.drift)
  obtain ⟨μ,g,a,c⟩ := exists_normal (K := Fin n) (fun _ => 0)
    (S := Matrix.diagonal fun _ => v) (.diagonal (fun _ => le_max_left ..))
  refine ⟨μ,g,a,fun h i j => ?_⟩
  have hv : 0 ≤ 2*d.drift := by unfold drift; positivity
  rw [c,Matrix.diagonal_apply]
  simp [v,hv]

def base := d.noise_exists.choose

instance : IsGaussian d.base := d.noise_exists.choose_spec.1

lemma base_avg (i) : avg d.base (coord i) = 0 :=
  d.noise_exists.choose_spec.2.1 i

lemma base_cov (h : 0 ≤ d.info) (i j) :
    cvs d.base (coord i) (coord j) = if i = j then 2*d.drift else 0 :=
  d.noise_exists.choose_spec.2.2 h i j

def solo (s : Finset (Fin n)) : StrongDual ℝ (Room n) := ∑ i ∈ s, coord i

lemma solo_avg (s) : avg d.base (solo s) = 0 := by simp [solo,base_avg]

lemma solo_cov (h : 0 ≤ d.info) (s) (i) :
    cvs d.base (solo s) (coord i) = if i ∈ s then 2*d.drift else 0 := by
  rw [cvs_comm]
  simp [solo,d.base_cov h]

lemma solo_var (h : 0 ≤ d.info) (s) :
    cvs d.base (solo s) (solo s) = s.card * (2*d.drift) := by
  nth_rw 2 [solo]
  rw [map_sum]
  simpa using Finset.sum_congr (s₁ := s) rfl
    (fun i hi => (d.solo_cov h s i).trans (_root_.ite_eq_left hi))

def cost (s : Finset (Fin n)) := s.card * d.drift

lemma variance (h : 0 ≤ d.info) (s) :
    cvs d.base (solo s) (solo s) = 2*d.cost s := by rw [d.solo_var h,cost]; ring

lemma gain_eq (s x) : d.gain s x = solo s x - d.cost s := by
  simp [solo,gain,cost]

lemma expense (h : 0 ≤ d.info) (s x) :
    solo s x - cg d.base (solo s) = d.gain s x := by
  rw [cg,d.solo_avg,d.variance h,d.gain_eq]; ring

def loud (s) := shift d.base (solo s)

instance (s) : IsGaussian (d.loud s) :=
  inferInstanceAs (IsGaussian (shift _ _))

lemma loud_avg (h : 0 ≤ d.info) (s) (i) :
    avg (d.loud s) (coord i) = if i ∈ s then 2*d.drift else 0 := by
  rw [loud,avg_shift,d.base_avg,zero_add,d.solo_cov h]

lemma loud_cov (s) (i j) :
    cvs (d.loud s) (coord i) (coord j) = cvs d.base (coord i) (coord j) :=
  cvs_shift ..

lemma loud_empty (h : 0 ≤ d.info) : d.loud ∅ = d.base := by
  apply gaussian_ext_coord _ (d.loud_cov _)
  simp [d.loud_avg h,d.base_avg]

variable {ι : Type} [Fintype ι] {r : Round ι}

/-- Cost and capacity regime for a drum. -/
structure Ready (s : Stage r) : Prop where
  ok : r.Ok
  large : s.T^10 ≤ (n:ℝ)
  small : (n:ℝ) ≤ 2*s.T^10
  step : d.step = r.ε
  target : d.target = (r.N:ℝ)^3
  quota : d.quota = ⌈(r.N:ℝ)^4 / d.drift⌉₊
  low : s.T ≤ d.info
  high : d.info ≤ s.T^2
  cap : m*r.ε ≤ (1-r.ε) * d.info

namespace Ready

variable {d} {s : Stage r} (h : d.Ready s)
include h

lemma nonneg : 0 ≤ d.info := (h.ok.T_pos s).le.trans h.low

lemma info_pos : 0 < d.info := (h.ok.T_pos s).trans_le h.low

lemma n_pos : (0:ℝ) < n := (pow_pos (h.ok.T_pos s) _).trans_le h.large

lemma drift_pos : 0 < d.drift := div_pos h.info_pos h.n_pos

lemma drift_small : s.T * d.drift ≤ 1 / s.T := by
  rw [drift]
  have a := h.large
  have b := h.high
  have := h.n_pos
  have := h.info_pos
  have := h.ok.T_pos s
  powerlog a b ⊢
  linarith only [a,b,h.ok.climb s,h.ok.steps]

lemma drift_le : d.drift ≤ 1 / s.T :=
  (le_mul_of_one_le_left h.drift_pos.le (h.ok.T_one s)).trans h.drift_small

lemma quota_low : (r.N:ℝ)^4 ≤ d.quota*d.drift :=
  (div_le_iff₀ h.drift_pos).mp (by rw [h.quota]; exact Nat.le_ceil _)

lemma quota_high : d.quota*d.drift ≤ (r.N:ℝ)^4 + 1 := by
  have := h.drift_pos
  calc
    _ ≤ ((r.N:ℝ)^4/d.drift+1)*d.drift := by rw [h.quota]; gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by
      rw [add_mul,div_mul_cancel₀ _ h.drift_pos.ne',one_mul]
      gcongr
      exact h.drift_le.trans (div_le_self (by norm_num) (h.ok.T_one s))

private lemma margin : 4*(r.N:ℝ)/(r.ε/4) ≤ (r.N:ℝ)^2 := by
  have := r.ε_pos
  have := h.ok.N_pos
  powerlog
  linarith only [h.ok.steps,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

private lemma big :
    (r.N:ℝ)^2 < d.target ∧ 1 ≤ d.target ∧
      2*d.target ≤ (r.N:ℝ)^4/2 := by
  rw [h.target]
  have := h.ok.N_pos
  refine ⟨?_,?_,?_⟩ <;> powerlog <;> linarith only [h.ok.steps]

private lemma spare :
    (r.N:ℝ)^2 + d.quota*d.drift ≤ r.ε*d.info/4 := by
  calc
    _ ≤ 4*(r.N:ℝ)^4 := by
      have := pow_le_pow_right₀ h.ok.one_le_N (by decide : 2≤4)
      linarith only [this,h.quota_high,one_le_pow₀ (n := 2) h.ok.one_le_N]
    _ ≤ _ := by
      have := h.info_pos
      have := h.ok.N_pos
      have := h.ok.T_pos s
      have := r.ε_pos
      have a := h.low
      powerlog a ⊢
      linarith only [a,h.ok.steps,h.ok.climb s,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

/-- At a given scale, the usual Chernoff bound does not fail by
more than the specified margin, simultaneously on runs. -/
private def tight (d : Drum n m) (μ : Measure (Room n)) (B t : ℝ) :=
  {x | ∀ a b, |solo (run a b) x - avg μ (solo (run a b))| ≤ B/t + t*d.cost (run a b)}

private def quiet (d : Drum n m) (s : Stage r) μ :=
  tight d μ (4*r.N) (r.ε/4) ∩ tight d μ (4*r.N) s.T

private lemma tight_mass (A) (B) {t : ℝ} (ht : 0 < t) :
    (d.loud A).real (tight d (d.loud A) B t)ᶜ ≤ ((n:ℝ)+1)^2 * (2*exp (-B)) := by
  let μ := d.loud A
  let M (S) := avg μ (solo S)
  let R (S) := B/t + t*d.cost S
  have pair (S) :
      μ.real {x | R S < |solo S x - M S|} ≤ 2*exp (-B) := by
    have var : cvs μ (solo S) (solo S) = 2*d.cost S :=
      (cvs_shift ..).trans (d.variance h.nonneg S)
    have e : t*R S = B + t^2*d.cost S := by dsimp [R]; field_simp
    simp only [lt_abs,_root_.Set.ofPred_or,two_mul]
    refine (measureReal_union_le ..).trans (add_le_add
      (chernoff μ (t • solo S) (measurableSet_lt measurable_const (by fun_prop)) ?_)
      (chernoff μ ((-t) • solo S) (measurableSet_lt measurable_const (by fun_prop)) ?_))
    · intro x hx
      have g : R S < solo S x - avg μ (solo S) := hx
      simp [cg,var]
      linear_combination t*g - e
    · intro x hx
      have g : R S < -(solo S x - avg μ (solo S)) := hx
      simp [cg,var]
      linear_combination t*g - e
  calc
    _ = μ.real (⋃ a, ⋃ b, {x | R (run a b) < |solo (run a b) x - M (run a b)|}) := by
      refine congrArg μ.real ?_
      ext
      simp [tight,R,M,μ]
    _ ≤ ∑ _ : Time n, ∑ _ : Time n, 2*exp (-B) :=
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ =>
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ => pair _))
    _ = _ := by simp [Time,sq,mul_assoc]

lemma logn : log ((n:ℝ)+1) ≤ 1100*r.L^2 := calc
  _ ≤ log (4*s.T^10) := log_le_log (by positivity) (by
      linarith only [h.small,one_le_pow₀ (n := 10) (h.ok.T_one s)])
  _ ≤ _ := by
    have := h.ok.T_pos s
    powerlog_expand
    linarith only [h.ok.steps,h.ok.cliff,h.ok.T_log s,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

private lemma quiet_mass (A) :
    (d.loud A).real (quiet d s (d.loud A))ᶜ ≤ exp (-(r.N:ℝ)) := by
  rw [quiet,compl_inter]
  refine (measureReal_union_le ..).trans
    ((add_le_add (h.tight_mass A _ (div_pos r.ε_pos (by norm_num)))
      (h.tight_mass A _ (h.ok.T_pos s))).trans ?_)
  rw [← two_mul]
  powerlog
  linarith only [h.ok.steps,h.ok.cliff,h.logn]

variable {A : Finset (Fin n)} {x : Room n}

private lemma jump (q : x ∈ quiet d s (d.loud A)) (i) : |x i - d.drift| ≤ d.step^3 := by
  have u := q.2 i.castSucc i.succ
  rw [run_succ le_rfl, run, Finset.sdiff_self] at u
  simp [solo,d.loud_avg h.nonneg,cost] at u
  rw [h.step]
  have := h.ok.T_pos s
  have := h.ok.N_pos
  have := r.ε_pos
  have hi : (4*r.N+1+1)/s.T ≤ r.ε^3 := by
    refine le_trans (b := 100*r.N/s.T) ?_ ?_
    · gcongr; linarith only [h.ok.big_N]
    · powerlog; linarith only [h.ok.steps,h.ok.climb s]
  rw [add_div,add_div] at hi
  rw [abs_le]
  split at u <;> constructor <;>
    linarith only [abs_le.mp u,h.drift_small,h.drift_le,h.drift_pos,hi]

private lemma null_bound (q : x ∈ quiet d s (d.loud ∅)) (a b) :
    d.gain (run a b) x ≤ (r.N:ℝ)^2 - (1-r.ε/4)*d.cost (run a b) := by
  have u := q.1 a b
  rw [d.loud_empty h.nonneg,solo_avg] at u
  rw [gain_eq]
  linarith only [abs_le.mp u,h.margin]

private lemma loud_bound {a} (q : x ∈ quiet d s (d.loud (span a)ᶜ)) (b) :
    (1-r.ε/4)*d.cost (run a b) - (r.N:ℝ)^2 ≤ d.gain (run a b) x := by
  have u := q.1 a b
  have e : avg (d.loud (span a)ᶜ) (solo (run a b)) = 2*d.cost (run a b) := by
    rw [solo,map_sum]
    calc
      _ = ∑ _ ∈ run a b, 2*d.drift :=
        Finset.sum_congr rfl fun i hi =>
          (d.loud_avg h.nonneg ..).trans (_root_.ite_eq_left (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,cost]; ring
  rw [e] at u
  rw [gain_eq]
  linarith only [abs_le.mp u,h.margin]

private lemma endpoint {a} (ha : d.Fits a) :
    ∃ b, a ≤ b ∧ b.val ≤ a.val + d.quota ∧
      2*d.target ≤ (1-r.ε/4)*d.cost (run a b) := by
  let b : Time n := ⟨a.val + d.quota, Nat.lt_succ_of_le ha⟩
  have e : b.val = a.val + d.quota := rfl
  have ab : a ≤ b := Fin.le_def.mpr (Nat.le_add_right ..)
  refine ⟨b,ab,e.le,?_⟩
  rw [cost,card_run ab,e,Nat.add_sub_cancel_left]
  refine h.big.2.2.trans ?_
  rw [div_eq_inv_mul]
  have lo : 2⁻¹ ≤ 1-r.ε/4 := by linarith only [r.ε_lt]
  exact mul_le_mul lo h.quota_low (by positivity) ((by norm_num : (0:ℝ) ≤ 2⁻¹).trans lo)

private lemma takeover {a} (ha : d.Fits a) (q : x ∈ quiet d s (d.loud (span a)ᶜ)) :
    ∃ k b, x ∈ d.beat k a b := by
  obtain ⟨b,lo,hi,e⟩ := h.endpoint ha
  refine d.beat_exists (by linarith only [h.big]) lo hi (fun g => ?_) (h.jump q)
  linarith only [g.2,h.loud_bound q b,h.big,e]

private lemma reject {a} (ha : d.Fits a) (q : x ∈ quiet d s (d.loud ∅)) :
    ∃ b, x ∈ d.beat false a b := by
  obtain ⟨b,lo,hi,e⟩ := h.endpoint ha
  have far : d.gain (run a b) x ∉ d.inside := by
    intro g; linarith only [g.1,h.null_bound q a b,h.big,h.step,r.ε_lt,e]
  obtain ⟨k,c,hc⟩ := d.beat_exists (by linarith only [h.big]) lo hi far (h.jump q)
  cases k
  · exact ⟨_,hc⟩
  · have nonneg : 0 ≤ (1-r.ε/4)*d.cost (run a c) :=
      mul_nonneg (by linarith only [r.ε_lt]) (mul_nonneg (by positivity) h.drift_pos.le)
    linarith only [hc.2.2.1,h.null_bound q a c,h.big,nonneg]

private lemma cap_spare (j : ℕ) (hj : j ≤ m) :
    j*(d.step+d.step^3) ≤ (1-r.ε/2) * d.info := by
  rw [h.step]
  have e := r.ε_pos
  calc
    _ ≤ m * (r.ε+r.ε^3) := by gcongr
    _ = (1+r.ε^2)*(m*r.ε) := by ring
    _ ≤ (1+r.ε^2)*((1-r.ε)*d.info) := mul_le_mul_of_nonneg_left h.cap (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h.nonneg
      nlinarith only [r.ε_pos, r.ε_le, pow_nonneg e.le 3]

private lemma fits (q : x ∈ quiet d s (d.loud ∅)) {j : ℕ} (hj : j ≤ m) {a}
    (g : -(j*(d.step+d.step^3)) ≤ d.gain (span a) x) : d.Fits a := by
  have eq : n*d.drift = d.info := by rw [drift]; field_simp [h.n_pos.ne']
  suffices (a.val:ℝ)*d.drift + d.quota*d.drift ≤ d.info by
    rw [←add_mul, ←eq,mul_le_mul_iff_left₀ h.drift_pos] at this
    exact_mod_cast this
  have w := h.null_bound q 0 a
  rw [run,span_zero,Finset.sdiff_empty,cost,card_span] at w
  have u : a.val*d.drift ≤ d.info := by
    rw [← eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ a.isLt) h.drift_pos.le
  have := mul_le_mul_of_nonneg_left u r.ε_pos.le
  linarith only [w,g,h.spare,h.cap_spare j hj,this]

private lemma queue (q : x ∈ quiet d s (d.loud ∅)) {j : ℕ} (hj : j ≤ m) :
    ∃ a, x ∈ d.offer j a ∧ -(j*(d.step+d.step^3)) ≤ d.gain (span a) x := by
  induction j with
  | zero =>
    refine ⟨0,?_,by simp [gain]⟩
    rw [offer]
    exact ⟨h.fits q hj (by simp [gain]),rfl⟩
  | succ j ih =>
    obtain ⟨a,hx,g⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨b,hb⟩ := h.reject (fit hx) q
    have gb : -((j.succ:ℝ)*(d.step+d.step^3)) ≤ d.gain (span b) x := by
      have hd : -(d.step+d.step^3) ≤ d.gain (run a b) x := hb.2.2.1
      rw [d.gain_run hb.1.1.le] at hd
      push_cast
      linarith only [hd,g]
    refine ⟨_,?_,gb⟩
    rw [offer]
    exact ⟨h.fits q hj gb,a,hb.1.1,hx,hb⟩

lemma offer_rate (j : ℕ) (hj : j ≤ m) :
    1 - exp (-(r.N:ℝ)) ≤ d.base.real (⋃ a, d.offer j a) := by
  rw [← d.loud_empty h.nonneg, sub_le_comm,
    ← probReal_univ (μ := d.loud ∅),
    ← measureReal_compl (MeasurableSet.iUnion fun _ => (d.heard_offer ..).meas)]
  refine le_trans (measureReal_mono (compl_subset_compl.mpr ?_)) (h.quiet_mass ∅)
  intro x q
  obtain ⟨a,hx,_⟩ := h.queue q hj
  exact mem_iUnion.mpr ⟨a,hx⟩

lemma result_cover (j : ℕ) (a) :
    let μ := d.loud (span a)ᶜ
    μ.real (d.offer j a) ≤
      μ.real (⋃ b, d.result j false a b) + μ.real (⋃ b, d.result j true a b) + exp (-(r.N:ℝ)) := by
  intro μ
  refine le_trans ?_ (add_le_add (measureReal_union_le ..) (h.quiet_mass (span a)ᶜ))
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  intro x hx
  by_cases q : x ∈ quiet d s (d.loud (span a)ᶜ)
  · obtain ⟨k,b,hb⟩ := h.takeover (fit hx) q
    left; cases k
    · exact Or.inl (mem_iUnion.mpr ⟨b,hx,hb⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨b,hx,hb⟩)
  · exact Or.inr q

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Drum

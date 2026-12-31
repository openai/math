module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Scatter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Orbit

/-!
# Low test centers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open Metric

def Pale (a : K) := IsIntegral ℤ a ∧ ∀ σ : Emb, ‖σ a‖ = 1

open Polynomial in
lemma pale_root (σ : Emb) {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z^n = 1) :
    ∃ a, Pale a ∧ σ a = z := by
  have mem : z ∈ ((X^n-C 1 : Polynomial K).map σ).roots := by
    rw [mem_roots (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hn 1))]
    simp [IsRoot,hz]
  rw [(IsAlgClosed.splits _).roots_map] at mem
  obtain ⟨a,_,e⟩ := Multiset.mem_map.mp mem
  have p : a^n = 1 := σ.injective (by rw [map_pow,map_one,e,hz])
  refine ⟨a,⟨IsIntegral.of_pow hn (by rw [p]; exact isIntegral_one),fun τ => ?_⟩,e⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
  rw [← norm_pow,← map_pow,p,map_one,norm_one,one_pow]

def waveC (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)

lemma wave_rat (q : ℚ) : waveC (q * (2 * Real.pi)) ^ q.den = 1 := by
  rw [waveC,← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I q.num using 2
  push_cast
  rw [Rat.cast_def]
  have : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  field_simp

lemma pale_wave (σ : Emb) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, Pale a ∧ dist (σ a) (waveC t) < ε := by
  let c := 2 * Real.pi
  have cp : 0 < c := by dsimp [c]; positivity
  have ct : Continuous (fun r => waveC (r*c)) := by unfold waveC; fun_prop
  have near : ∀ᶠ r in 𝓝 (t/c), dist (waveC (r*c)) (waveC t) < ε :=
    ct.continuousAt.eventually (show ball (waveC t) ε ∈ 𝓝 (waveC (t/c*c)) from by
      rw [div_mul_cancel₀ _ cp.ne']; exact ball_mem_nhds _ hε)
  obtain ⟨_,⟨q,rfl⟩,good⟩ :=
    ((mem_closure_iff_frequently.mp (Rat.denseRange_cast (t/c))).and_eventually near).exists
  obtain ⟨a,ha,e⟩ := pale_root σ q.den_pos (wave_rat q)
  exact ⟨a,ha,by rwa [e]⟩

lemma wave_add (t u : ℝ) : waveC (t+u) = waveC t * waveC u := by
  rw [waveC,waveC,waveC,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_pair {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ t u, waveC t + waveC u = z := by
  let v := Real.arccos (‖z‖/2)
  have hv : Real.cos v = ‖z‖/2 :=
    Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith)
  have cv : Complex.cos v = (‖z‖:ℂ)/2 := by rw [← Complex.ofReal_cos,hv]; push_cast; rfl
  have w : waveC v + waveC (-v) = (‖z‖:ℂ) := by
    rw [waveC,waveC,Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,
      Complex.cos_neg,Complex.sin_neg,cv]
    ring
  exact ⟨v+z.arg, -v+z.arg, by
    rw [wave_add,wave_add,← add_mul,w,waveC,Complex.norm_mul_exp_arg_mul_I]⟩

lemma low_near (σ : Emb) {z : ℂ} (hz : ‖z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, Low a ∧ dist (σ a) z < ε := by
  obtain ⟨t,u,rfl⟩ := wave_pair hz
  obtain ⟨a,ha,da⟩ := pale_wave σ t (half_pos hε)
  obtain ⟨b,hb,db⟩ := pale_wave σ u (half_pos hε)
  refine ⟨a+b,⟨ha.1.add hb.1,fun τ => ?_⟩,?_⟩
  · rw [map_add]
    exact (norm_add_le ..).trans (by rw [ha.2 τ,hb.2 τ]; norm_num)
  · rw [map_add]
    exact (dist_add_add_le ..).trans_lt (by linarith)

variable {μ : Type} [Fintype μ]

lemma low_locus (σ : Emb) {p : μ → ℂ} (hp : ‖p‖ ≤ 1)
    {Q : (μ → ℂ) → Prop} (h : ∀ᶠ z in 𝓝 p, Q z) :
    ∃ x, (∀ i, Low (x i)) ∧ Q (liftPt σ x) := by
  obtain ⟨ε,hε,near⟩ := Metric.eventually_nhds_iff.mp h
  choose x hx good using (fun i => low_near σ ((norm_le_pi_norm p i).trans hp) hε)
  exact ⟨x,hx,near ((dist_pi_lt_iff hε).mpr good)⟩

def gust (σ : Emb) (z : μ → ℂ) (f : Poly μ) := Real.log ‖roam σ z f‖

def faint (σ : Emb) (r : ℝ) (z : μ → ℂ) (f : Poly μ) :=
  Real.log (‖roam σ z f‖ + Real.exp (premium f - r))

omit [Fintype μ] in
lemma echo_faint (x : μ → K) (σ : Emb) (r : ℝ) :
    echo x r σ = faint σ r (liftPt σ x) :=
  funext fun f => by rw [echo,faint,roam_lift]

/-- Regularity means nonvanishing at every twist. -/
def Calm (σ : Emb) (p : μ → ℂ) (t : Tw μ) :=
  ∀ g ∈ t, roam σ p g.f ≠ 0

omit [Fintype μ] in
lemma tendsto_bill {ι : Type*} {u : Filter ι} {t : Tw μ} {v : ι → Poly μ → ℝ}
    {w : Poly μ → ℝ}
    (h : ∀ g ∈ t, Tendsto (fun i => v i g.f) u (𝓝 (w g.f))) :
    Tendsto (fun i => bill (v i) t) u (𝓝 (bill w t)) := by
  induction t using Multiset.induction_on with
  | empty => simp_rw [bill_zero]; exact tendsto_const_nhds
  | cons g t ih =>
    simp_rw [bill_cons]
    exact (tendsto_const_nhds.mul (h g (by simp))).add (ih (fun g hg => h g (by simp [hg])))

variable {σ : Emb} {p : μ → ℂ} {t : Tw μ}

omit [Fintype μ] in
lemma faint_limit (h : Calm σ p t) :
    Tendsto (fun r => bill (faint σ r p) t) atTop (𝓝 (bill (gust σ p) t)) := by
  refine tendsto_bill (fun g hg => ?_)
  have e : Tendsto (fun r => Real.exp (premium g.f - r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b => by
      filter_upwards [eventually_ge_atTop (premium g.f - b)] with r hr
      linarith)
  apply Tendsto.log _ (norm_ne_zero_iff.mpr (h g hg))
  simpa using (tendsto_const_nhds (x := ‖roam σ p g.f‖)).add e

lemma low_test (hp : ‖p‖ < 1) (h : Calm σ p t) {ε : ℝ} (hε : 0 < ε) :
    ∃ x r, (∀ i, Low (x i)) ∧ 0 < r ∧
      bill (echo x r σ) t < bill (gust σ p) t + ε ∧
      ∀ᶠ z in 𝓝 p, Safe (liftPt σ x) r z := by
  obtain ⟨r,hr,lt⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((faint_limit h).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  have cont : Tendsto (fun w => bill (faint σ r w) t) (𝓝 p)
      (𝓝 (bill (faint σ r p) t)) :=
    tendsto_bill fun g _ => (((roam_cont σ g.f).continuousAt.norm).add (tendsto_const_nhds (x:=Real.exp (premium g.f - r)))).log
      (ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _)))
  have small : ∀ᶠ w in 𝓝 p, ‖w‖ + Real.exp r * ‖p-w‖ < 1 :=
    (show Continuous (fun w => ‖w‖ + Real.exp r * ‖p-w‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨x,hx,ok,gap⟩ := low_locus σ hp.le ((cont.eventually (gt_mem_nhds lt)).and small)
  refine ⟨x,r,hx,hr,by rwa [echo_faint],?_⟩
  have c : Continuous (fun w => ‖liftPt σ x‖ + Real.exp r * ‖w-liftPt σ x‖) := by fun_prop
  exact c.continuousAt.eventually (ge_mem_nhds gap)

variable {ι : Type*} {u : Filter ι} {τ : ι → Emb} {z : ι → μ → ℂ}

lemma gust_limit (h : Calm σ p t) (hσ : ∀ a, ∀ᶠ i in u, τ i a = σ a) (hz : Tendsto z u (𝓝 p)) :
    Tendsto (fun i => bill (gust (τ i) (z i)) t) u (𝓝 (bill (gust σ p) t)) :=
  tendsto_bill fun g hg => (tendsto_roam hσ hz g.f).norm.log (norm_ne_zero_iff.mpr (h g hg))

lemma Calm.stays (h : Calm σ p t) (hσ : ∀ a, ∀ᶠ i in u, τ i a = σ a) (hz : Tendsto z u (𝓝 p)) :
    ∀ᶠ i in u, Calm (τ i) (z i) t := by
  classical
  filter_upwards [eventually_all.mpr (fun g : t.toFinset =>
    (tendsto_roam hσ hz g.val.f).eventually
      (eventually_ne_nhds (h g (Multiset.mem_toFinset.mp g.2))))] with i hi g hg
  exact hi ⟨g,Multiset.mem_toFinset.mpr hg⟩

omit [Fintype μ] in
lemma Calm.rope {n : ℕ} (h : Calm σ p t) (hn : GoodIndex n t) :
    ‖roam σ p (rope n t)‖ = Real.exp (n.factorial * bill (gust σ p) t) := by
  induction t using Multiset.induction_on with
  | empty => rw [rope_zero,bill_zero]; simp
  | cons g t ih =>
    have ht (g') (hg' : g' ∈ t) : g' ∈ g ::ₘ t := by simp [hg']
    rw [rope_cons,map_mul,map_pow,norm_mul,norm_pow,
      ih (fun g hg => h g (ht g hg)) (fun g hg => hn g (ht g hg)),
      bill_cons,mul_add,Real.exp_add,← mul_assoc,← hn g (by simp),
      Real.exp_nat_mul,Real.exp_nat_mul,gust,Real.exp_log (norm_pos_iff.mpr (h g (by simp)))]

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsControl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsCut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Angular memory and energy

For Schwartz news: integrability at every angle, angular homogeneity,
polarization, positivity, obstruction to constant-energy segments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
open NP NP.G.Flux
open scoped ContDiff

variable {f g h : News}

namespace Power
open SmoothBranching.Extensions

variable {n : V 3}

lemma tx_sky (u : ℝ) (hn : n ∈ sky) : tx u n ∈ cyl :=
  show rad (sp (tx u n)) = 1 by rw [sp_tx]; exact hn

lemma smooth_line (h : Smooth f) (hn : n ∈ sky) :
    Continuous (fun u => f (tx u n)) :=
  continuous_iff_continuousAt.mpr fun u =>
    (h.angular _ (tx_sky u hn)).cd.continuousAt.comp (f := fun v => tx v n) (x := u)
      (continuous_id'.tx continuous_const).continuousAt

lemma sq_nonneg' (M : Mat 3 3) : 0 ≤ sq M := by unfold sq; positivity

lemma sq_smul (a : ℝ) (M : Mat 3 3) : sq (a • M) = a^2 * sq M := by
  simp only [sq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma sq_pos {M : Mat 3 3} (h : M ≠ 0) : 0 < sq M := by
  by_contra! he
  have z := le_antisymm he (sq_nonneg' M)
  refine h (Matrix.ext fun i j => sq_eq_zero_iff.mp ?_)
  have r := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp z i (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp r j (Finset.mem_univ _)

lemma sq_cd : ContDiff ℝ ∞ sq := by
  have elem i j : ContDiff ℝ ∞ fun A : Mat 3 3 => A i j :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_id i) j
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (elem i j).pow 2

end Power

lemma pair_self (A : Mat 3 3) : fluxPair A A = 1/8 * Power.sq A := by
  simp only [fluxPair, Power.sq, pow_two]

lemma pair_self_nonneg (A : Mat 3 3) : 0 ≤ fluxPair A A := by
  rw [pair_self]
  unfold Power.sq
  positivity

lemma pair_comm (A B : Mat 3 3) : fluxPair A B = fluxPair B A := by
  unfold fluxPair
  simp only [mul_comm]

@[simp] lemma pair_zero_left (A : Mat 3 3) : fluxPair 0 A = 0 := by simp [fluxPair]

@[simp] lemma pair_zero_right (A : Mat 3 3) : fluxPair A 0 = 0 := by
  rw [pair_comm, pair_zero_left]

lemma pair_add_left (A B C : Mat 3 3) : fluxPair (A+B) C = fluxPair A C + fluxPair B C := by
  simp [fluxPair, add_mul, Finset.sum_add_distrib, mul_add]

lemma pair_add_right (A B C : Mat 3 3) : fluxPair A (B+C) = fluxPair A B + fluxPair A C := by
  rw [pair_comm, pair_add_left, pair_comm B, pair_comm C]

lemma pair_smul_left (c : ℝ) (A B : Mat 3 3) : fluxPair (c • A) B = c * fluxPair A B := by
  simp [fluxPair, mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm]

lemma pair_smul_right (c : ℝ) (A B : Mat 3 3) : fluxPair A (c • B) = c * fluxPair A B := by
  rw [pair_comm, pair_smul_left, pair_comm]

lemma Smooth.axis_dir (hf : Smooth f) (t : ℝ) (n : V 3) :
    f (tx t (dir n)) = f (tx t n) := by
  simpa using (hf.degree (tx t n)).symm

lemma Smooth.memory_tensor (hf : Smooth f) {n : V 3} (hn : n ∈ sky) :
    (memory f n).IsSymm ∧ memory f n *ᵥ n = 0 ∧ (memory f n).trace = 0 :=
  Power.integral_in (Power.transverse n) _ fun t => by
    simpa only [sp_tx] using Power.smooth_mem hf (Power.tx_sky t hn)

lemma integrable_news (hf : Schwartz f) (n : V 3) :
    Integrable (fun t => f (tx t n)) := by
  by_cases hn : n = 0
  · simp [hn, hf.zero]
  simpa only [hf.toSmooth.axis_dir] using
    (rapid hf 2).integrable le_rfl (sky_ring (rad_dir hn))

lemma integrable_pair (hf : Schwartz f) (hg : Schwartz g) (n : V 3) :
    Integrable (fun t => fluxPair (f (tx t n)) (g (tx t n))) := by
  by_cases hn : n = 0
  · simp [hn, hf.zero]
  simpa only [hf.toSmooth.axis_dir, hg.toSmooth.axis_dir] using
    ((rapid hf 2).flux (rapid hg 2)).integrable (by norm_num) (sky_ring (rad_dir hn))

lemma Smooth.memory_dir (hf : Smooth f) (n : V 3) : memory f (dir n) = memory f n := by
  simp only [memory, hf.axis_dir]

lemma Smooth.memory_zero (hf : Smooth f) : memory f 0 = 0 := by simp [memory, hf.zero]

lemma Smooth.bracket_dir (hf : Smooth f) (hg : Smooth g) (n : V 3) :
    bracket f g (dir n) = bracket f g n := by
  simp only [bracket, hf.axis_dir, hg.axis_dir]

lemma Smooth.bracket_zero (hf : Smooth f) (g : News) : bracket f g 0 = 0 := by
  simp [bracket, hf.zero]

lemma Smooth.energy_dir (hf : Smooth f) (n : V 3) : energy f (dir n) = energy f n :=
  hf.bracket_dir hf n

lemma Smooth.energy_zero (hf : Smooth f) : energy f 0 = 0 :=
  hf.bracket_zero f

@[simp] lemma memory_zero : memory 0 = 0 := by
  funext n
  simp [memory]

lemma memory_add (hf : Schwartz f) (hg : Schwartz g) :
    memory (f + g) = memory f + memory g := by
  funext n
  exact integral_add (integrable_news hf n) (integrable_news hg n)

lemma memory_smul (c : ℝ) (f : News) :
    memory (c • f) = c • memory f := by
  funext n
  exact integral_smul c (fun t => f (tx t n))

lemma memory_sub (hf : Schwartz f) (hg : Schwartz g) :
    memory (f - g) = memory f - memory g := by
  funext n
  exact integral_sub (integrable_news hf n) (integrable_news hg n)

lemma bracket_comm (f g : News) : bracket f g = bracket g f := by
  funext n
  simp only [bracket, pair_comm (f _)]

@[simp] lemma bracket_zero_left (f : News) : bracket 0 f = 0 := by
  funext n
  simp [bracket]

@[simp] lemma bracket_zero_right (f : News) : bracket f 0 = 0 := by
  rw [bracket_comm, bracket_zero_left]

lemma bracket_add_left (hf : Schwartz f) (hg : Schwartz g) (hh : Schwartz h) :
    bracket (f + g) h = bracket f h + bracket g h := by
  funext n
  simp only [bracket, Pi.add_apply, pair_add_left,
    integral_add (integrable_pair hf hh n) (integrable_pair hg hh n)]

lemma bracket_add_right (hf : Schwartz f) (hg : Schwartz g) (hh : Schwartz h) :
    bracket f (g + h) = bracket f g + bracket f h := by
  rw [bracket_comm, bracket_add_left hg hh hf, bracket_comm g, bracket_comm h]

lemma bracket_smul_left (c : ℝ) (f g : News) :
    bracket (c • f) g = c • bracket f g := by
  funext n
  simp [bracket, pair_smul_left, integral_const_mul]

lemma bracket_smul_right (c : ℝ) (f g : News) :
    bracket f (c • g) = c • bracket f g := by
  rw [bracket_comm, bracket_smul_left, bracket_comm]

lemma bracket_sub_left (hf : Schwartz f) (hg : Schwartz g) (hh : Schwartz h) :
    bracket (f - g) h = bracket f h - bracket g h := by
  rw [eq_sub_iff_add_eq, ← bracket_add_left (hf.sub hg) hg hh, sub_add_cancel]

lemma bracket_sub_right (hf : Schwartz f) (hg : Schwartz g) (hh : Schwartz h) :
    bracket f (g - h) = bracket f g - bracket f h := by
  rw [eq_sub_iff_add_eq, ← bracket_add_right hf (hg.sub hh) hh, sub_add_cancel]

lemma bracket_disjoint (hd : ∀ p, f p = 0 ∨ g p = 0) : bracket f g = 0 := by
  have h (p) : fluxPair (f p) (g p) = 0 := by rcases hd p with h|h <;> simp [h]
  funext n
  simp [bracket, h]

@[simp] lemma energy_zero : energy 0 = 0 := bracket_zero_left _

lemma energy_nonneg (f : News) (n : V 3) : 0 ≤ energy f n :=
  integral_nonneg (fun _ => pair_self_nonneg _)

lemma energy_add (hf : Schwartz f) (hg : Schwartz g) :
    energy (f + g) = energy f + energy g + (2:ℝ) • bracket f g := by
  unfold energy
  rw [bracket_add_left hf hg (hf.add hg), bracket_add_right hf hf hg,
    bracket_add_right hg hf hg, bracket_comm g, two_smul]
  abel

lemma energy_add_disjoint (hf : Schwartz f) (hg : Schwartz g)
    (hd : ∀ p, f p = 0 ∨ g p = 0) :
    energy (f + g) = energy f + energy g := by
  rw [energy_add hf hg, bracket_disjoint hd, smul_zero, add_zero]

lemma energy_smul (c : ℝ) (f : News) :
    energy (c • f) = c ^ 2 • energy f := by
  unfold energy
  rw [bracket_smul_left, bracket_smul_right, pow_two, mul_smul]

lemma energy_pos (hf : Schwartz f) {n : V 3} (hn : n ∈ sky)
    {t} (h : f (tx t n) ≠ 0) : 0 < energy f n := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := t) ?_ (integrable_pair hf hf n)
    (fun _ => pair_self_nonneg _) ?_
  · simp only [pair_self]
    exact continuous_const.mul
      (Power.sq_cd.continuous.comp (Power.smooth_line hf.toSmooth hn))
  · rw [pair_self]
    exact (mul_pos (by norm_num) (Power.sq_pos h)).ne'

private lemma definite (hf : Schwartz f) (h : ∀ n ∈ sky, energy f n = 0) : f = 0 := by
  funext p
  rw [hf.degree, Pi.zero_apply]
  by_cases hp : sp p = 0
  · simp [hp, hf.zero]
  let n := dir (sp p)
  have hn : n ∈ sky := rad_dir hp
  by_contra ne
  exact (energy_pos hf hn ne).ne' (h n hn)

/-- Strict convexity obstruction in VI §1.4: no nontrivial straight segment
can preserve the angular energy. -/
theorem no_segment (hf : Schwartz f) (hg : Schwartz g) {I : V 3 → ℝ}
    (h : ∀ w ∈ segment ℝ f g, ∀ n ∈ sky, energy w n = I n) : f = g := by
  refine sub_eq_zero.mp (definite (hf.sub hg) fun n hn => ?_)
  have hm : (1/2:ℝ) • (f + g) ∈ segment ℝ f g :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, (smul_add ..).symm⟩
  have m := h _ hm n hn
  rw [energy_smul, energy_add hf hg] at m
  rw [energy, bracket_sub_left hf hg (hf.sub hg),
    bracket_sub_right hf hf hg, bracket_sub_right hg hf hg, bracket_comm g f]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at m ⊢
  rw [← energy, ← energy]
  linarith [h f (left_mem_segment ..) n hn, h g (right_mem_segment ..) n hn]

open Filter NP.G in
lemma Power.jump (s : Schwartz f) (h : CompactTime f) (σ : News) (hs : Angular σ)
    (hp : Primitive σ f) (n : V 3) (hn : n ∈ sky) :
    ∀ᶠ u in atBot, (2:ℝ) • σ (tx u n) = memory f n := by
  obtain ⟨ht, ht'⟩ := (HasDecay.of_schwartz s).shear_spec
  have e := primitive_unique hs ht.angular hp ht'
  obtain ⟨a, ha⟩ := h
  filter_upwards [eventually_lt_atBot (-a)] with u hu
  rw [e (Power.tx_sky u hn), dataS_tx, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv =>
    ha _ ((le_neg.mpr ((not_lt.mp hv).trans hu.le)).trans (neg_le_abs _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News

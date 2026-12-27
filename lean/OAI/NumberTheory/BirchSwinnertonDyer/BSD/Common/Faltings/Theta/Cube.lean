module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gateaux

/-!
# Solving the doubling equation in three variables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Filter Metric Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure IsCube (f : E × E × E → ℂˣ) : Prop where
  hol : AnalyticAt ℂ (fun x => (f x:ℂ)) 0
  one : ∀ x y z, x = 0 ∨ y = 0 ∨ z = 0 → f (x,y,z) = 1

namespace IsCube

variable {f : E × E × E → ℂˣ}

private lemma analytic_sum [FiniteDimensional ℂ E]
    {u : ℕ → ℝ} (hu : Summable u) {g : ℕ → E → ℂ} {s : Set E}
    (hs : IsOpen s) (hd : ∀ n, DifferentiableOn ℂ (g n) s)
    (hb : ∀ n, ∀ x ∈ s, ‖g n x‖ ≤ u n) {x} (hx : x ∈ s) :
    AnalyticAt ℂ (fun x => ∑' n, g n x) x := by
  apply Plate.analyticAt_of_gateaux
  filter_upwards [hs.mem_nhds hx] with y hy
  have hc := continuousOn_tsum (fun n => (hd n).continuousOn) hu hb
  refine ⟨hc.continuousAt (hs.mem_nhds hy), fun v => ?_⟩
  let l (z : ℂ) := y + z • v
  have h : Differentiable ℂ l := by unfold l; fun_prop
  have op := hs.preimage h.continuous
  have d := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun n => (hd n).comp h.differentiableOn (mapsTo_preimage l s))
    op (fun n _ hz => hb n _ hz)
  exact d.differentiableAt (op.mem_nhds (show l 0 ∈ s by simpa [l]))

private lemma shrunk {r : ℝ} {x : E} (hx : ‖x‖ < r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z • x‖ < r := by
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) hx

private lemma step {r : ℝ} {x : E} (hx : ‖x‖ < r) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (g : E → ℂ) (hg : g 0 = 0) {b : ℝ}
    (h : ∀ y, ‖y‖ < r → DifferentiableAt ℂ g y ∧ ‖g y‖ ≤ b) :
    ‖g (z • x)‖ ≤ b * ‖z‖ := by
  have hd : DifferentiableOn ℂ g (ball 0 r) :=
    fun _ hy => (h _ (mem_ball_zero_iff.mp hy)).1.differentiableWithinAt
  have i := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd
    (R₂ := b) (fun y hy => by simpa [hg] using (h _ (mem_ball_zero_iff.mp hy)).2)
    (mem_ball_zero_iff.mpr (shrunk hx hz))
  rw [hg,dist_zero_right,dist_zero_right,norm_smul] at i
  have rp := lt_of_le_of_lt (norm_nonneg _) hx
  have bp := (norm_nonneg _).trans (h _ hx).2
  refine i.trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ rp, mul_assoc]
  gcongr

private lemma decay {r : ℝ} (g : E × E × E → ℂ)
    (zero : ∀ a b c, a = 0 ∨ b = 0 ∨ c = 0 → g (a,b,c) = 0)
    (hd : ∀ x, ‖x‖ < r → DifferentiableAt ℂ g x ∧ ‖g x‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {x} (hx : ‖x‖ < r) :
    ‖g (z • x)‖ ≤ ‖z‖^3 := by
  have iff (a b c : E) : ‖(a,b,c)‖ < r ↔ ‖a‖ < r ∧ ‖b‖ < r ∧ ‖c‖ < r := by
    simp [Prod.norm_def]
  obtain ⟨a,b,c⟩ := x
  obtain ⟨ha,hb,hc⟩ := (iff ..).mp hx
  rw [show ‖z‖^3 = 1 * ‖z‖ * ‖z‖ * ‖z‖ by ring]
  refine step ha hz (fun a' => g (a',z • b,z • c)) (zero _ _ _ (by simp)) ?_
  intro a' ha'
  refine ⟨DifferentiableAt.comp (f := fun a' => (a',z • b,z • c)) _
    (hd _ ((iff ..).mpr ⟨ha', shrunk hb hz, shrunk hc hz⟩)).1 (by fun_prop),
    step hb hz (fun b' => g (a',b',z • c)) (zero _ _ _ (by simp)) ?_⟩
  intro b' hb'
  refine ⟨DifferentiableAt.comp (f := fun b' => (a',b',z • c)) _
    (hd _ ((iff ..).mpr ⟨ha', hb', shrunk hc hz⟩)).1 (by fun_prop),
    step hc hz (fun c' => g (a',b',c')) (zero _ _ _ (by simp)) ?_⟩
  intro c' hc'
  have h := hd _ ((iff ..).mpr ⟨ha', hb', hc'⟩)
  exact ⟨DifferentiableAt.comp (f := fun c' => (a',b',c')) _ h.1 (by fun_prop), h.2⟩

private def term (f : E × E × E → ℂˣ) (n : ℕ) (x : E × E × E) :=
  (4:ℂ)^n * Complex.log (f (((2:ℂ)⁻¹)^n • x))

variable (h : IsCube f)
include h

private lemma log_zero (a b c : E) (hz : a = 0 ∨ b = 0 ∨ c = 0) :
    Complex.log (f (a,b,c)) = 0 := by
  rw [h.one a b c hz, Units.val_one, Complex.log_one]

private lemma near_zero :
    ∃ r : ℝ, 0 < r ∧ ∀ n, ∀ x, ‖x‖ < r →
      DifferentiableAt ℂ (term f n) x ∧ ‖term f n x‖ ≤ ((2:ℝ)⁻¹)^n := by
  let g x := Complex.log (f x)
  have s : (f 0:ℂ) ∈ Complex.slitPlane := by
    have e : f 0 = 1 := h.one 0 0 0 (by simp)
    simp [e]
  have c : Tendsto g (𝓝 0) (𝓝 0) := by
    have d : DifferentiableAt ℂ g 0 := h.hol.differentiableAt.clog s
    have e : g 0 = 0 := h.log_zero 0 0 0 (by simp)
    exact e ▸ d.continuousAt.tendsto
  have i : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ g x ∧ ‖g x‖ ≤ 1 := by
    filter_upwards [h.hol.eventually_analyticAt,
      h.hol.continuousAt (Complex.isOpen_slitPlane.mem_nhds s),
      c (ball_mem_nhds _ one_pos)] with x hx sx gx
    exact ⟨hx.differentiableAt.clog sx,(mem_ball_zero_iff.mp gx).le⟩
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp i
  simp only [dist_zero_right] at hd
  refine ⟨r,hr,fun n x hx => ?_⟩
  have hp : ‖((2:ℂ)⁻¹)^n‖ ≤ 1 := by
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    norm_num
  constructor
  · exact ((hd (shrunk hx hp)).1.comp x
      (show DifferentiableAt ℂ (fun x => ((2:ℂ)⁻¹)^n • x) x by fun_prop)).const_mul _
  · have h1 := decay g h.log_zero (fun _ hx => hd hx) hp hx
    rw [term,norm_mul]
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
    rw [norm_pow,norm_pow, pow_right_comm, ← mul_pow]
    norm_num

omit h in
private lemma term_shift (k n : ℕ) (x : E × E × E) :
    term f (n+k) x = 4^k * term f n (((2:ℂ)⁻¹)^k • x) := by
  rw [term,term,pow_add,pow_add,smul_smul]
  ring

omit h in
private lemma geom : Summable (fun n : ℕ => ((2:ℝ)⁻¹)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable (x : E × E × E) : Summable (fun n => term f n x) := by
  obtain ⟨r,hr,hd⟩ := h.near_zero
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (by norm_num : ‖(2:ℂ)⁻¹‖ < 1)).smul_const x
  rw [zero_smul] at t
  obtain ⟨k,hk⟩ := (t.eventually (ball_mem_nhds _ hr)).exists
  have s : Summable (fun n => term f n (((2:ℂ)⁻¹)^k • x)) :=
    geom.of_norm_bounded (fun n => (hd n _ (mem_ball_zero_iff.mp hk)).2)
  exact (summable_nat_add_iff k).mp
    ((s.mul_left _).congr (fun n => (term_shift ..).symm))

/-- Correct a doubling equation. -/
lemma solve [FiniteDimensional ℂ E] :
    ∃ g : E × E × E → ℂˣ, IsCube g ∧ ∀ x, g (x+x) = f x * g x ^ 4 := by
  let u (x) := ∑' n, term f n x
  let v x := u ((2:ℂ)⁻¹ • x)
  let g x := Units.mk0 _ (Complex.exp_ne_zero (v x))
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨r,hr,hd⟩ := h.near_zero
    have hu : AnalyticAt ℂ u ((2:ℂ)⁻¹ • 0) :=
      analytic_sum geom isOpen_ball
        (fun n _ hx => (hd n _ (mem_ball_zero_iff.mp hx)).1.differentiableWithinAt)
        (fun n _ hx => (hd n _ (mem_ball_zero_iff.mp hx)).2)
        (by rw [smul_zero]; exact mem_ball_self hr)
    have hv : AnalyticAt ℂ v 0 :=
      hu.comp ((analyticAt_id (𝕜 := ℂ) (z := (0:E × E × E))).const_smul (c := (2:ℂ)⁻¹))
    exact hv.cexp
  · intro a b c hz
    have z (n) : term f n ((2:ℂ)⁻¹ • (a,b,c)) = 0 := by
      rw [term,smul_smul,Prod.smul_mk,Prod.smul_mk,h.log_zero,mul_zero]
      rcases hz with rfl | rfl | rfl <;> simp
    have e : v (a,b,c) = 0 := by simp only [v,u,z,tsum_zero]
    exact Units.ext (show Complex.exp (v _) = 1 by rw [e,Complex.exp_zero])
  · intro x
    have e : v (x+x) = Complex.log (f x) + (↑(4:ℕ):ℂ) * v x := by
      unfold v u
      rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num), (h.summable x).tsum_eq_zero_add]
      simp_rw [term_shift 1,pow_one]
      rw [tsum_mul_left,term,pow_zero,pow_zero,one_smul,one_mul]
      norm_num
    apply Units.ext
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    change Complex.exp (v _) = (f x:ℂ) * Complex.exp (v x)^4
    rw [e,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log (f x).ne_zero]

lemma trivial (eqn : ∀ x, f (x+x) = f x ^ 4) (x) : f x = 1 := by
  have const (n) : Complex.exp (term f n x) = f x := by
    induction n generalizing x with
    | zero =>
        rw [term,pow_zero,pow_zero,one_smul,one_mul,Complex.exp_log (f x).ne_zero]
    | succ n ih =>
        rw [term_shift,pow_one,pow_one]
        rw [show (4:ℂ) = ↑(4:ℕ) by norm_num, Complex.exp_nat_mul, ih,
          ← Units.val_pow_eq_pow_val, ← eqn, ← two_smul ℂ, smul_inv_smul₀ (by norm_num)]
  have t := (h.summable x).tendsto_atTop_zero.cexp
  simp only [const,Complex.exp_zero] at t
  exact Units.ext (tendsto_nhds_unique tendsto_const_nhds t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.IsCube

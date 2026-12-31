module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.PrescribingOutputHorizontalCurl
import Mathlib.Algebra.Group.ForwardDiff
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.LocalFourierGaugeOnHorizontalPlots
import OAI.Analysis.VectorCalculus.DifferentialOperators


open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Edges

open Set Metric Filter
open scoped FastVector ContDiff Topology

/-! ## Recover small secants -/

section

/-- A linear combination of samples at real sites `x`. -/
structure Comb where
  s : Finset ℕ
  x : ℕ → ℝ
  w : ℕ → ℝ

/-- Apply to pre-evaluated data. -/
def Comb.mix {E : Type} [AddCommMonoid E] [SMul ℝ E] (c : Comb) (f : ℕ → E) :=
  ∑ i ∈ c.s, c.w i • f i

def Comb.mass (c : Comb) := ∑ i ∈ c.s, |c.w i|

namespace Recovery

open scoped fwdDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic disk bound. -/
structure Disk (f : ℂ → E) (u : ℂ) (R M : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (ball u R)
  bound (z : ℂ) : z ∈ ball u R → ‖f z‖ ≤ M

variable {h u δ R M : ℝ} {n : ℕ} {f : ℂ → E}

lemma Disk.ds [CompleteSpace E] {c} (hf : Disk f c R M) (hr : 0 < R) :
    Disk (dslope f c) c R (2 * M / R) :=
  ⟨(Complex.differentiableOn_dslope (ball_mem_nhds c hr)).mpr hf.diff,
    fun _ => Holo.norm_dslope_le hr hf.diff hf.bound⟩

/-- Shave the domain, halve the bound. Iterated below. -/
lemma Disk.shift [CompleteSpace E] {c} (hf : Disk f c R M) (hh : 0 < h) :
    Disk (Δ_[(h : ℂ)] f) c (R - 4 * h) (M / 2) := by
  have sub : ball c (R - 4 * h) ⊆ ball c R := ball_subset_ball (by linarith)
  have sub' {z} (hz : z ∈ ball c (R - 4 * h)) : ball z (4 * h) ⊆ ball c R :=
    fun w hw => (dist_triangle w z c).trans_lt (by linarith [mem_ball.mp hz, mem_ball.mp hw])
  have h1 (z : ℂ) : z + h ∈ ball z (4 * h) := by
    simp [mem_ball, dist_eq_norm, abs_of_pos hh]; linarith
  refine ⟨(hf.diff.comp (differentiableOn_id.add_const _) (fun z hz =>
    sub' hz (h1 z))).sub (hf.diff.mono sub), ?_⟩
  intro z hz
  have hd : Disk f z (4 * h) M := ⟨hf.diff.mono (sub' hz), fun _ hw => hf.bound _ (sub' hz hw)⟩
  change ‖f _ - f _‖ ≤ _
  rw [← sub_smul_dslope, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left ((hd.ds (by positivity)).bound _ (h1 z)) hh.le).trans
    (le_of_eq (by field_simp; ring))

lemma Disk.iter [CompleteSpace E] {c} (hf : Disk f c R M) (hh : 0 < h) (k : ℕ) :
    Disk (Δ_[(h : ℂ)]^[k] f) c (R - k * (4 * h)) (M / 2 ^ k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      pow_succ, div_mul_eq_div_div]
    exact ih.shift hh

def row (n : ℕ) := Finset.range (2 * n + 1)
def rest (n : ℕ) := (row n).erase n
def bin (n j : ℕ) := (((-1 : ℤ) ^ (2 * n - j) * (2 * n).choose j : ℤ) : ℝ)
def coeff (n j : ℕ) := -(bin n j / bin n n)
def offset (n : ℕ) (δ h : ℝ) (j : ℕ) := δ + (j - n : ℝ) * h

lemma bin_abs (n j) : |bin n j| = (2 * n).choose j := by simp [bin, abs_mul, abs_pow]

lemma bin_big (n) : 1 ≤ |bin n n| := by
  rw [bin_abs]; exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2 * n))

lemma coeff_small (n j) : |coeff n j| ≤ 1 := by
  rw [coeff, abs_neg, abs_div, div_le_one (by linarith [bin_big n]), bin_abs, bin_abs]
  exact_mod_cast (by simpa using Nat.choose_le_middle j (2 * n) :
    (2 * n).choose j ≤ (2 * n).choose n)

lemma center (n) : n ∈ row n := Finset.mem_range.mpr (by omega)

/-- Central finite difference recovers `g` at `u+δ` from samples on other grid sites
(up to difference term). Coefficients have size at most one. -/
lemma identity {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (n : ℕ) (u δ h : ℝ) :
    g ↑(u + δ) - (∑ j ∈ rest n, coeff n j • g ↑(u + offset n δ h j)) =
    (bin n n)⁻¹ • Δ_[(h : ℂ)]^[2 * n] g ↑(u + offset n δ h 0) := by
  have e : Δ_[(h : ℂ)]^[2 * n] g ↑(u + offset n δ h 0) =
      ∑ j ∈ row n, bin n j • g ↑(u + offset n δ h j) := by
    rw [fwdDiff_iter_eq_sum_shift]
    apply Finset.sum_congr rfl
    intro j _
    rw [bin, Int.cast_smul_eq_zsmul, show ((u + offset n δ h 0 : ℝ) : ℂ) + j • (h : ℂ) =
      ↑(u + offset n δ h j) by unfold offset; push_cast; rw [nsmul_eq_mul]; ring]
  have pos : 0 < |bin n n| := by linarith [bin_big n]
  rw [e, ← Finset.add_sum_erase _ _ (center n), smul_add,
    inv_smul_smul₀ (abs_pos.mp pos), show offset n δ h n = δ by simp [offset],
    sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff, neg_smul, neg_neg, smul_smul, div_eq_inv_mul]

lemma coeff_sum (hn : 1 ≤ n) : ∑ j ∈ rest n, coeff n j = 1 := by
  have e := identity (fun _ => (1 : ℝ)) n 0 0 0
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
  rw [hk, Function.iterate_succ_apply', Complex.ofReal_zero, fwdDiff] at e
  symm; simpa [sub_eq_zero] using e

/-- Small increment `δ` compared to grid step `h`; grid length affordable. -/
structure ScaleOK (n : ℕ) (δ h R : ℝ) : Prop where
  many : 1 ≤ n
  pos : 0 < δ
  small : δ < h / 2
  budget : 100 * (n * h) ≤ R

namespace ScaleOK
variable (s : ScaleOK n δ h R) {j : ℕ}
include s

lemma step_pos : 0 < h := by linarith [s.small, s.pos]
lemma step_le : h ≤ n * h := le_mul_of_one_le_left s.step_pos.le (by exact_mod_cast s.many)
lemma radius : δ < R := by linarith [s.small, s.step_le, s.budget, s.pos]

lemma far (hj : j ≠ n) : h / 2 < |offset n δ h j| := by
  unfold offset
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith [s.small,
      mul_le_mul_of_nonneg_right h1 s.step_pos.le]
  · have h1 : (n : ℝ) + 1 ≤ j := by exact_mod_cast hgt
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith [s.pos, s.step_pos, mul_le_mul_of_nonneg_right h1 s.step_pos.le]

lemma close (hj : j ∈ row n) :
    |offset n δ h j| < R - ((2 * n : ℕ) : ℝ) * (4 * h) := by
  have h1 : (j : ℝ) ≤ 2 * n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold offset; push_cast
  rw [abs_lt]
  constructor <;> linarith [s.pos, s.small, s.step_le, s.budget,
    mul_le_mul_of_nonneg_right h1 s.step_pos.le, mul_nonneg (Nat.cast_nonneg j) s.step_pos.le]

lemma nz (hj : j ∈ rest n) : offset n δ h j ≠ 0 :=
  abs_pos.mp (by linarith [s.step_pos, s.far (Finset.mem_erase.mp hj).1])

end ScaleOK

def weight (n : ℕ) (δ h : ℝ) (j : ℕ) := coeff n j / offset n δ h j

/-- Plugging secants into the `g`-stencil of `identity`. Store total weight of base
points (at `u`) in slot `n`. -/
def comb (n : ℕ) (u δ h : ℝ) : Comb where
  s := row n
  x j := if j = n then u else u + offset n δ h j
  w j := if j = n then -(∑ i ∈ rest n, weight n δ h i) else weight n δ h j

variable (s : ScaleOK n δ h R)
include s

lemma combine {F : Type} [AddCommGroup F] [Module ℝ F] (u) (f g : ℝ → F)
    (eqn : ∀ d, f (u + d) - f u = d • g (u + d)) :
    let c := comb n u δ h
    c.mix (fun j => f (c.x j)) =
      ∑ j ∈ rest n, coeff n j • g (u + offset n δ h j) := by
  dsimp only [Comb.mix, comb]
  rw [← Finset.add_sum_erase _ _ (center n), ite_eq_left rfl, ite_eq_left rfl,
    neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib]
  unfold rest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, ite_eq_right (Finset.mem_erase.mp hj).1,
    add_comm, ← sub_eq_add_neg, ← smul_sub, eqn, smul_smul, weight,
    div_mul_cancel₀ _ (s.nz hj)]

lemma affine {F : Type} [AddCommGroup F] [Module ℝ F] (u) (a b : F) :
    let c := comb n u δ h
    c.mix (fun j => a + c.x j • b) = b := by
  refine (combine s u (fun v => a + v • b) (fun _ => b) (by simp [add_smul])).trans ?_
  rw [← Finset.sum_smul, coeff_sum s.many, one_smul]

lemma node (u) :
    let c := comb n u δ h
    ∀ j ∈ c.s, |c.x j - u| < R := by
  intro c j hj
  dsimp only [c, comb]
  split
  · simpa using s.pos.trans s.radius
  · rw [add_sub_cancel_left]
    exact (s.close hj).trans_le (sub_le_self _ (mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) s.step_pos.le)))

lemma size (u) :
    (comb n u δ h).mass ≤ 2 * (2 * n * (2 / h)) := by
  have hw : ∑ j ∈ rest n, |weight n δ h j| ≤ 2 * n * (2 / h) := by
    have card : (rest n).card = 2 * n := by
      rw [rest, Finset.card_erase_of_mem (center n), row, Finset.card_range, Nat.add_sub_cancel]
    refine (Finset.sum_le_sum (g := fun _ => 2 / h) (fun j hj => ?_)).trans (by simp [card])
    rw [weight, abs_div]
    pay [coeff_small n j, s.step_pos, s.far (Finset.mem_erase.mp hj).1]
  dsimp only [Comb.mass, comb]
  rw [← Finset.add_sum_erase _ _ (center n), ite_eq_left rfl, abs_neg, two_mul (2 * _ * _)]
  exact add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hw)
    ((Finset.sum_le_sum (fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1])).trans hw)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Accuracy for the `δ`-secant at `u`: combine disk-difference bound and stencil
identity, applied to `dslope`. -/
lemma estimate (hf : Disk f u R M) :
    let c := comb n u δ h
    ‖δ⁻¹ • (f ↑(u + δ) - f ↑u) - c.mix (fun j => f ↑(c.x j))‖ ≤
      (2 * M / R) / 2 ^ (2 * n) := by
  dsimp only
  have e (d : ℝ) : f ↑(u + d) - f ↑u = d • dslope f ↑u ↑(u + d) := by
    rw [← sub_smul_dslope, show (↑(u + d) : ℂ) - ↑u = d by push_cast; abel]
    exact IsScalarTower.algebraMap_smul ℂ d _
  rw [combine s u (fun x => f ↑x) (fun x => dslope f ↑u ↑x) e,
    e δ, inv_smul_smul₀ s.pos.ne', identity, norm_smul]
  have hi : ‖(bin n n)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (bin_big n)
  refine (mul_le_of_le_one_left (norm_nonneg _) hi).trans
    (((hf.ds (s.pos.trans s.radius)).iter s.step_pos _).bound _ ?_)
  simpa [mem_ball, dist_eq_norm] using s.close (j := 0) (Finset.mem_range.mpr (by omega))

end Recovery

open Recovery

def radius (p : TierBudgets) := p.D ^ (0.0001 : ℝ)

attribute [local trop_rule] radius.eq_1

/-- A single, affordable stencil recovers secants of *any* component with the disk
bound, with exactness on affine functions. -/
theorem recover (p : TierBudgets) (u : ℝ) :
    ∃ c : Comb,
      (∀ j ∈ c.s, |c.x j - u| < radius p) ∧
      c.mass ≤ p.D ^ (-0.001 : ℝ) ∧
      (∀ a b : VortexLayer.Target, c.mix (fun j => a + c.x j • b) = b) ∧
      ∀ f : ℂ → C3, Disk f u (radius p) (p.E ^ 10) →
        ‖p.factor • (f ↑(u + p.factor⁻¹) - f ↑u) - c.mix (fun j => f ↑(c.x j))‖ ≤
          (p.bond 159000)⁻¹ := by
  obtain ⟨n, hlo, hhi⟩ : ∃ n : ℕ, p.tierBudget 160000 ≤ n ∧ (n : ℝ) ≤ p.tierBudget 160001 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by payfund [])).le.trans (by payfund [])⟩
  let h := radius p / (100 * n)
  have s : ScaleOK n p.factor⁻¹ h (radius p) := by
    refine ⟨?_, by payfund [], ?_, ?_⟩
    · exact_mod_cast (show (1 : ℝ) ≤ n by payfund [hlo])
    · unfold h; payfund [hlo, hhi]
    · unfold h; payfund [hlo]
  refine ⟨_, node s u, (size s u).trans (by unfold h; payfund [hlo, hhi]),
    affine s u, fun f hf => ?_⟩
  have hb : p.bond 160000 ≤ 2 ^ (2 * n) := by
    rw [p.bond_eq]
    have he : Real.exp (1 / 2) ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le.trans (by norm_num)
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le he _)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast; linarith
  have hh := estimate s hf
  dsimp only at hh
  rw [inv_inv] at hh
  exact hh.trans (by payfund [hb])

end

/-! ## Portrait transfer -/

section

variable {p : TierBudgets} {d : Port}

open VortexLayer

variable {Λ : Finset ℝ} {K : Set R3}

lemma rim_ball (hd : d.OK p) {X : R3} (hx : X ∈ d.inside) :
    closedBall X 8 ⊆ rim d := by
  have h : 8 + 0.1 * d.period ≤ 0.11 * d.period := by
    have hh : 8 ≤ 0.01 * d.period := by
      unfold Port.period; payfund [hd.cell.1, hd.cell.2, hd.size.2]
    linarith
  intro y hy
  have hh (i) (hi : |X i| ≤ 0.1 * d.period) : |y i| ≤ 0.11 * d.period :=
    (show |y i| ≤ |y i - X i| + |X i| by simpa using abs_add_le (y i - X i) (X i)).trans
      ((add_le_add ((PiLp.norm_apply_le (y - X) i).trans hy) hi).trans h)
  exact ⟨hh _ hx.1, hh _ hx.2⟩

namespace Comb
variable (c : Comb)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → R3 → E} {x : R3}

lemma dist {u v : ℕ → E} {a : ℝ} (h : ∀ i ∈ c.s, ‖u i - v i‖ ≤ a) :
    ‖c.mix u - c.mix v‖ ≤ c.mass * a := by
  rw [mix, mix, ← Finset.sum_sub_distrib, mass, Finset.sum_mul]
  exact norm_sum_le_of_le _ (fun i hi => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _))

lemma real_dist {u v : ℕ → ℝ} {a : ℝ} (h : ∀ i ∈ c.s, |u i - v i| ≤ a) :
    |c.mix u - c.mix v| ≤ c.mass * a := c.dist (u := u) (v := v) h

lemma near {x : E} {u v : ℕ → E} {a b : ℝ}
    (hx : ‖x - c.mix u‖ ≤ a) (h : ∀ i ∈ c.s, ‖u i - v i‖ ≤ b) :
    ‖x - c.mix v‖ ≤ a + c.mass * b :=
  (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hx (c.dist h))

lemma jet {a : ℝ} (h : ∀ i ∈ c.s, JetBoundAt 2 1 1 (f i) x a) :
    JetBoundAt 2 1 1 (fun y => c.mix (fun i => f i y)) x (c.mass * a) := by
  rw [mass, Finset.sum_mul]
  exact JetBoundAt.sum (fun i hi => (h i hi).const_smul (c.w i))

lemma pd_mix (j) (h : ∀ i ∈ c.s, DifferentiableAt ℝ (f i) x) :
    partialDeriv j (fun y => c.mix (fun i => f i y)) x = c.mix (fun i => partialDeriv j (f i) x) := by
  unfold mix
  refine (partialDeriv_sum j (fun i hi => (h i hi).const_smul (c.w i))).trans ?_
  exact Finset.sum_congr rfl (fun i _ => partialDeriv_const_smul ..)

lemma curl_mix {f : ℕ → R3 → R3} (h : ∀ i ∈ c.s, ContDiffAt ℝ 2 (f i) x) :
    curl (fun y => c.mix (fun i => f i y)) =ᶠ[𝓝 x]
    (fun y => c.mix (fun i => curl (f i) y)) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ c.s, DifferentiableAt ℝ (f i) y :=
    (eventually_all_finset c.s).mpr (fun i hi => ((h i hi).eventually (by decide)).mono
      (fun _ hd => hd.differentiableAt (by decide)))
  filter_upwards [he] with y hy
  exact (curl_op.sum (fun i hi => (hy i hi).const_smul (c.w i))).trans
    (Finset.sum_congr rfl (fun i _ => curl_op.const_smul ..))

lemma coord (u : ℕ → R3) (i : Fin 3) : (c.mix u) i = c.mix (fun j => u j i) := by
  change EuclideanSpace.proj i _ = _
  unfold mix; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => rfl

def mode (f : Target) (k : ℝ) (x : R3) :=
  if k = 0 then partialDeriv 0 (f 0) x else f k x

lemma signal_diff {f} (hf : RequestOK p d K Λ f) :
    Differentiable ℝ (signal Λ f) := by
  have hm (k) (hk : k ∈ Λ) : ContDiff ℝ 1 (mode f k) := by
    unfold mode
    by_cases h : k = 0
    · subst k
      simpa using contDiff_partialDeriv (hf.budget 0 hk 2).contDiff 0 (show 1 + 1 ≤ _ by decide)
    · simpa [h] using (hf.budget k hk 1).contDiff
  suffices ContDiff ℝ 1 (signal Λ f) from this.differentiable one_ne_zero
  apply ContDiff.sum
  intro k hk
  change ContDiff ℝ 1 (fun x => Complex.reCLM (mode f k x * wave k x))
  exact Complex.reCLM.contDiff.comp ((hm k hk).mul (by
    change ContDiff ℝ 1 (fun x : R3 => Complex.exp (Complex.I * Complex.ofRealCLM (k * x 0)))
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).contDiff))).cexp))

lemma signal_mix {f} (hf : ∀ i ∈ c.s, RequestOK p d K Λ (f i)) :
    signal Λ (c.mix f) = fun y => c.mix (fun i => signal Λ (f i) y) := by
  have he (k) : c.mix f k = fun x => c.mix (fun i => f i k x) := by
    funext x; simp [mix, Finset.sum_apply]
  funext x
  have hm (k) (hk : k ∈ Λ) : mode (c.mix f) k x = c.mix (fun i => mode (f i) k x) := by
    by_cases h : k = 0
    · subst k
      simp only [mode, ↓reduceIte, he]
      exact c.pd_mix _ (fun i hi =>
        ((hf i hi).budget _ hk 1).contDiff.differentiable (by decide) _)
    · simp [mode, h, he]
  unfold signal mix
  simp only [Finset.smul_sum]
  symm; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  change c.mix (fun i => (mode (f i) k x * wave k x).re) =
    (mode (c.mix f) k x * wave k x).re
  rw [hm k hk]
  simp only [mix, Finset.sum_mul, smul_mul_assoc, Complex.re_sum, Complex.smul_re]

open Spec

lemma footprint_plane (z : R2) (hz : z ∈ cube2 2) (X : R3) :
    X + Mark.xy.embed z ∈ closedBall X 8 := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact (Mark.embed_bound _ hz).trans (by norm_num)

/-- Sup approximation by a given linear combination of samples. -/
def Close (p : TierBudgets) (d : Port) (z : Pair) (samples : ℕ → Pair) : Prop :=
  ∀ j x, x ∈ rim d →
    ‖z.get j x - c.mix (fun i => (samples i).get j x)‖ ≤ (p.bond 154000)⁻¹

/-- Approximate via samples each with (`RawPortrait`-level) price bounds. Sup error
even cheaper, as prices are capped. -/
lemma release (hd : d.OK p) (hm : c.mass ≤ p.D ^ (-0.001 : ℝ))
    {z samples} (hc : c.Close p d z samples)
    (hs : ∀ i ∈ c.s, ReleaseGauge p d Λ (samples i) (p.b ^ (-250 : ℝ))) :
    ReleaseGauge p d Λ z (p.T ^ (0.00001 : ℝ)) := by
  intro X hX w hw j
  have cap : Real.exp w.cap ≤ p.bond 149900 := by
    rw [TierBudgets.bond_eq, Real.exp_le_exp]
    exact hw.elim (·.cap) (·.2.cap)
  let f (x : R3) := c.mix (fun i => (samples i).get j x)
  have hi : Bound w .xy X f (c.mass * p.b ^ (-250 : ℝ)) := by
    rw [mass, Finset.sum_mul]
    exact Gauge.sum _ (fun i hi => (hs i hi X hX w hw j).csmul (c.w i))
  have err : Bound w .xy X (fun x => z.get j x - f x) 1 := by
    apply sheet_tiny zero_le_one
    intro y
    exact (hc _ _ (rim_ball hd hX (footprint_plane _ y.property _))).trans (by
      rw [Real.exp_neg]; payfund [cap, Real.exp_pos w.cap])
  exact (((err.add hi).mono (by payfund [hm]))).congr (fun _ => sub_add_cancel _ _)

/-- Approximate via samples; use linear combination of proxies directly as proxy. -/
lemma portrait (hd : d.OK p) (hm : c.mass ≤ p.D ^ (-0.001 : ℝ))
    {z samples} (hc : c.Close p d z samples)
    {f} (hf : ∀ i ∈ c.s, RequestOK p d K Λ (f i))
    (hs : ∀ i ∈ c.s, RawPortrait p d Λ (f i) (samples i)) :
    Portrait p d Λ (c.mix f) z := by
  refine ⟨?_, c.release hd hm hc (fun i hi => (hs i hi).spectrum)⟩
  intro X hX
  choose! F hF using fun i hi => (hs i hi).hits X hX
  have eqc {x} (hx : x ∈ closedBall X 1) :=
    c.curl_mix (fun i hi => ((hF i hi).jet.smooth hx : ContDiffAt ℝ 2 _ _))
  have room : closedBall X 1 ⊆ rim d :=
    (closedBall_subset_closedBall (by norm_num)).trans (rim_ball hd hX)
  have hx : X ∈ closedBall X 1 := mem_closedBall_self zero_le_one
  refine ⟨fun y => c.mix (fun i => F i y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ hy => (c.jet (fun i hi => (hF i hi).jet _ hy)).weaken (by payfund [hm])
  · exact fun _ hy => ((c.jet (fun i hi => (hF i hi).jetcurl _ hy)).congr (eqc hy)).weaken
      (by payfund [hm])
  · exact fun _ hy => (c.near (hc false _ (room hy)) (fun i hi =>
      (hF i hi).near _ hy)).trans (by payfund [hm])
  · intro y hy
    rw [(eqc hy).eq_of_nhds]
    exact (c.near (hc true _ (room hy)) (fun i hi => (hF i hi).nearcurl _ hy)).trans
      (by payfund [hm])
  · rw [(eqc hx).eq_of_nhds, c.coord, c.signal_mix hf]
    exact (c.real_dist (fun i hi => (hF i hi).third)).trans (by payfund [hm])
  · intro j hj
    rw [partialDeriv_eq_of_eventuallyEq (eqc hx), c.pd_mix j (fun i hi =>
      ((hF i hi).jetcurl.smooth hx).differentiableAt (by decide)), c.coord,
      c.signal_mix hf, c.pd_mix j (fun i hi => signal_diff (hf i hi) _)]
    exact (c.real_dist (fun i hi => (hF i hi).horiz _ hj)).trans (by payfund [hm])

end Comb

variable {f g : Target} {z active : ℝ → Pair}

lemma base_portrait (hd : d.OK p) (hh : Ghost p d z active) {u} (hu : |u| ≤ 0.86)
    (hr : RequestOK p d K Λ f) (hs : RawPortrait p d Λ f (active u)) :
    Portrait p d Λ f (z u) := by
  let c : Comb := ⟨{0}, fun _ => u, fun _ => 1⟩
  have hm : c.mass ≤ p.D ^ (-0.001 : ℝ) := by simp [c, Comb.mass]; payfund []
  have hc : c.Close p d (z u) (fun _ => active u) := by
    intro j x hx
    simpa [c, Comb.mix] using (hh.leak j x hx u hu).trans (show _ ≤ (p.bond 154000)⁻¹ by payfund [])
  simpa [c, Comb.mix] using c.portrait hd hm hc (f := fun _ => f) (fun _ _ => hr) (fun _ _ => hs)

lemma snap_eq (p : TierBudgets) (u : ℝ) (z : ℝ → Pair) (j x) :
    (snapshot p u z).get j x =
      p.factor • ((z (u + p.factor⁻¹)).get j x - (z u).get j x) := by cases j <;> rfl

attribute [local trop_rule] radius.eq_1

/-- The signal and spectral promises for the true fields `z`, on the family and on secants.
Use base estimates on the nearby active fields, and analytic dependence on `z`. -/
public theorem ghost (hd : d.OK p) (hh : Ghost p d z active)
    (hs : ∀ v : ℝ, |v| ≤ 0.86 →
      RequestOK p d K Λ (f + v • g) ∧ RawPortrait p d Λ (f + v • g) (active v)) :
    Verdict p d Λ f g z := by
  refine ⟨fun u hu => base_portrait hd hh hu (hs u hu).1 (hs u hu).2, ?_⟩
  intro u hu
  -- Secant: the recovery stencil mixes the affine-line targets to exactly `g`.
  obtain ⟨c, hnode, hm, haff, hest⟩ := recover p u
  have inside {v : ℝ} (hv : |v - u| < radius p) : |v| ≤ 0.86 := by
    have hs' : |v - u| ≤ 0.01 := by payfund [hv]
    simpa using (abs_add_le (v - u) u).trans ((add_le_add hs' hu).trans (by norm_num))
  rw [← haff f g]
  refine c.portrait hd hm (samples := fun i => active (c.x i)) ?_
    (fun i hi => (hs _ (inside (hnode i hi))).1)
    (fun i hi => (hs _ (inside (hnode i hi))).2)
  intro j x hx
  -- Sup error: apply recovery at each point to `z`, then switch samples by `leak`.
  obtain ⟨F, hf, hb, hz⟩ := hh.holo j x hx u hu
  have hz' (v : ℝ) (hv : |v - u| < radius p) :
      F ↑v = ofRealVec ℂ ((z v).get j x) := by
    apply hz v (inside hv)
    simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, radius] using hv
  have h := hest F ⟨hf, hb⟩
  have he : c.mix (fun i => F ↑(c.x i)) =
      ofRealVec ℂ (c.mix (fun i => (z (c.x i)).get j x)) := by
    rw [Comb.mix, Comb.mix, map_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hz' _ (hnode i hi), map_smul])
  rw [he, hz' (u + p.factor⁻¹) (by rw [add_sub_cancel_left]; payfund []),
    hz' u (by rw [sub_self, abs_zero]; payfund []), ← map_sub, ← map_smul, ← map_sub,
    norm_ofRealVec, ← snap_eq] at h
  exact (c.near h (fun i hi => hh.leak j x hx _ (inside (hnode i hi)))).trans (by payfund [hm])

end

end VorticityPreparation.LayerGeneration.Purify.Edges

end

end OAI.MathematicalPhysics.NavierStokes

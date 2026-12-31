module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Program
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.BasicProfile

/-!
# Depth decoder via ghost tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open DigitRing MeasureTheory Filter
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p

def Ready (p h k : ℕ) (b : ℝ) :=
  ∀ i < k, rate p h i * b ≤ Real.log p

lemma Ready.mono {h k b} (hr : Ready p h k b) {d} (hd : d ≤ b) :
    Ready p h k d := fun i hi =>
  (mul_le_mul_of_nonneg_left hd (rate_pos ..).le).trans (hr i hi)

lemma ready (p : ℕ) [Fact p.Prime] (k : ℕ) (b : ℝ) :
    ∀ᶠ h in atTop, Ready p h k b := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have H (i : Fin k) : ∀ᶠ h : ℕ in atTop, rate p h i * b ≤ Real.log p := by
    simp only [rate, zpow_sub₀ (zero_lt_one.trans hp).ne', zpow_natCast]
    exact (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp) |>.mul_const b)
      |>.eventually_le_const (by rw [zero_mul]; exact Real.log_pos hp)
  filter_upwards [eventually_all.mpr H] with h hh i hi using hh ⟨i,hi⟩

variable {X : Type} {h k : ℕ}

def Close (h : ℕ) (y : X → R) (r : Fin k × X → QpBar p) : Prop :=
  ∀ v, ‖algebraMap _ (Cp p) (r v) - ((y v.2).coeff v.1).val.val h‖ ≤ (p : ℝ)⁻¹

lemma exists_close (h k) (y : X → R) : ∃ r, Close (k:=k) h y r := by
  choose r hr using fun w => (Cp.denseRange p).exists_dist_lt w
    (inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) : 0 < (p : ℝ)⁻¹)
  exact ⟨fun _ => r _, fun _ => by rw [← dist_eq_norm, dist_comm]; exact (hr _).le⟩

variable {y : X → AinfC p} {r : Fin k × X → QpBar p}

lemma Close.scalar [DigitLaws] (hcl : Close h y r) {i} (hi : i < k) (u : X) :
    Grade ((Ainf.thetaIterate p (Cp p) ((i : ℤ)-h) (y u) : Cp p) -
      moments p i (fun j => pad (algebraMap _ (Cp p) ∘ r) j u)) (((i : ℝ)+1)*Real.log p) := by
  apply (DigitLaws.scalarGhostTest (y u) h k
    (fun j => pad (algebraMap _ (Cp p) ∘ r) j u)).mpr _ i hi
  intro j hj
  rw [pad, dite_eq_left hj, Grade, Real.exp_neg,
    Real.exp_log (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)]
  exact hcl (⟨j,hj⟩,u)

variable [Finite X]
variable {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
variable (a : Apt N) (c : Chart) {t : ℝ} {x : L → X}

lemma output_moments {i} (hi : i < k) :
    moments p i (fun j => (program p X c h k j).output S a t x r) =
    ∑ᶠ u, moments p i (fun j => pad (algebraMap _ (Cp p) ∘ r) j u) •
      (S.cuts t a).proj (panel p c h i) (S.bit t (x ⁻¹' {u})) := by
  simp only [UpgradeProgram.output, program, aeval_polynomial]
  rw [moments_solve,input]
  congr 1
  funext u
  rw [pad,dite_eq_left hi,Algebra.smul_def]
  congr 1
  simp only [moments,map_sum,map_mul,map_pow,map_natCast]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < k := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hi
  simp only [pad,dite_eq_left hj',Function.comp_apply,← IsScalarTower.algebraMap_apply]


variable [DigitLaws] [ProfileAPI]

lemma ghost_test (hx : Bits holds (0,t) x) (hcl : Close h y r) :
    GhostTest p k (fun i => (program p X c h k i).output S a t x r)
      (fun i => ghost ((i : ℤ)-h) ((S.digitCuts t a).proj c.cell (S.evalDigit t x y))) := by
  intro i hi
  dsimp only
  rw [(S.cutData t a).ghost_proj,S.evalDigit_ghost hx,S.signal_def]
  change Grade ((S.cuts t a).proj (panel p c h i) _ -
    moments p i (fun j => (program p X c h k j).output S a t x r)) _
  let := Fintype.ofFinite X
  rw [output_moments S a c hi,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    map_sum, ← Finset.sum_sub_distrib]
  apply grade_sum
  intro u _
  rw [S.proj_smul,← sub_smul,Grade,norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hcl.scalar hi u)
  refine (S.norm_proj_le _ _ _).trans ?_
  set b := S.bit t (x ⁻¹' {u})
  have hb : b ^ 2 = b := by rw [sq]; exact S.bit_isIdempotentElem (hx _)
  have g : ‖b‖ ^ 2 = ‖b‖ := by rw [← norm_pow_eq,hb]
  nlinarith

lemma decode (hx : Bits holds (0,t) x) (hcl : Close h y r)
    {l} (hl : l ≤ k) {b} (hr : Ready p h k b) :
    (∀ q ∈ c.cell, ENNReal.ofReal b ≤ S.profile a t x (Reading.digit l y) q) ↔
    (∀ i < l, Grade ((program p X c h k i).output S a t x r) (rate p h i * b)) := by
  simp only [S.profile_digit]
  refine Iff.trans (b := ENNReal.ofReal b ≤ depth l
    ((S.digitCuts t a).proj c.cell (S.evalDigit t x y))) ?_ ?_
  · exact ⟨fun g => (S.cutData t a).digit_glue (.of_forall g) (fun h => (c.away h).elim),
      fun g q hq => g.trans ((S.cutData t a).depth_le_digitProfile _ _ hq)⟩
  · exact depth_ghostTest (h := h) (fun _ hi => hr _ (hi.trans_le hl))
      (fun _ hi => ghost_test S a c hx hcl _ (hi.trans_le hl))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

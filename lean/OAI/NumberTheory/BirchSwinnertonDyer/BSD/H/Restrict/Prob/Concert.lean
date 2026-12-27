module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Normal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Broad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.State
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Concert

Observation packets with scores and pathwise Gaussian law. Existence
on flat packets via AR. Covariance on shared footprints automatic.
Also tools for a pair of scores.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob

open SharedCat P2 ProbabilityTheory MeasureTheory Real Set
open scoped BigOperators

set_option maxHeartbeats 15000

variable {K : Type} [Fintype K]

lemma exists_normal (m : K → ℝ) {S : Matrix K K ℝ} (h : S.PosSemidef) :
    ∃ μ : Measure (K → ℝ), IsGaussian μ ∧
      (∀ i, avg μ (coord i) = m i) ∧ (∀ i j, cvs μ (coord i) (coord j) = S i j) := by
  classical
  let ν := multivariateGaussian (WithLp.toLp 2 m) S
  let Z : K → StrongDual ℝ (EuclideanSpace ℝ K) := fun i => EuclideanSpace.proj i
  refine ⟨ν.map (listen Z),inferInstance,fun i => ?_,fun i j => ?_⟩
  · rw [avg_listen]
    change (∫ x, x ∂ν) i = _
    rw [integral_id_multivariateGaussian]
  · rw [cvs_listen, cvs_eq]
    exact covariance_eval_multivariateGaussian h i j

/-- A packet of score observations sharing pathwise Gaussian law. -/
structure Take (Y K : Type) [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [Fintype K] where
  mic : K → Score Y
  law : Measure (K → ℝ)
  [gaussian : IsGaussian law]
  centered : ∀ i, avg law (coord i) = 0
  plays : Score.Coherent mic (fun i x => x i) law

attribute [instance] Take.gaussian

variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

namespace Take

variable (u : Take Y K)

lemma avg_zero (X : StrongDual ℝ (K → ℝ)) : avg u.law X = 0 := by
  obtain ⟨a,rfl⟩ := linear_coord X
  simp [u.centered]

lemma level (i : K) (a : ℝ) : size ((u.mic i).level a) = u.law.real {x | a ≤ coord i x} :=
  u.plays.level ..

lemma level_inf (i j : K) (a b : ℝ) :
    size ((u.mic i).level a ⊓ (u.mic j).level b) =
      u.law.real ({x | a ≤ coord i x} ∩ {x | b ≤ coord j x}) :=
  u.plays.level_inf ..

lemma gap (i j : K) (a b : ℝ) :
    dirDist ((u.mic i).level a) ((u.mic j).level b) =
      u.law.real ({x | a ≤ coord i x} ∩ {x | coord j x < b}) := by
  rw [dirDist,level,level_inf, sub_eq_iff_eq_add']
  have hc : {x : K → ℝ | coord j x < b} = {x | b ≤ coord j x}ᶜ :=
    by ext; simp
  rw [hc]
  exact (measureReal_inter_add_sdiff
    (measurableSet_le measurable_const (measurable_pi_apply j))).symm

variable [CompleteSpace Y]

lemma pair (i j : K) :
    (u.mic i).pair (u.mic j) = u.law.map (fun x => (coord i x, coord j x)) := by
  apply Score.ext_real_rect
  intro a b
  rw [Score.pair_rect, level_inf, map_measureReal_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

lemma cvs_mic (i j : K) :
    cvs u.law (coord i) (coord j) = (u.mic i).inner (u.mic j) := by
  rw [Score.inner, pair, integral_map, cvs_eq, covariance]
  · simp only [←avg_eq,avg_zero,sub_zero]
  all_goals fun_prop

lemma share (v : Take Y K) {S : Set K} (h : ∀ i ∈ S, u.mic i = v.mic i) :
    Share u.law v.law S where
  mean i _ := by rw [avg_zero,avg_zero]
  cov i hi j hj := by rw [cvs_mic,cvs_mic,h i hi,h j hj]

end Take

variable [CompleteSpace Y]
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {I : Type} [Fintype I] {F : (I → Score X) → Score Y}

/-- Observation packet for flat tuple inputs, with per-observation rescaling. -/
lemma Spreads.take (h : Spreads F) (f : K → I → Score X)
    (hL : ∀ k i, (f k i).L2) (hf : ∀ i, Score.Flat (fun k => f k i))
    {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ∃ u : Take Y K, (∀ k, u.mic k = (F (f k)).scale (c k)) ∧
      ∀ j k, cvs u.law (coord j) (coord k) =
        c j * c k * 𝔼 i, (f j i).inner (f k i) := by
  let z := fun k i => (f k i).scale (c k)
  have hzf := fun i => (hf i).scale c
  have hzL := fun k i => (hL k i).scale (c k)
  obtain ⟨μ,hμ,m,v⟩ := exists_normal (fun _ => 0)
    (Score.posSemidef_expect z hzf hzL)
  let u : Take Y K := {
    mic := fun k => F (z k)
    law := μ
    centered := m
    plays := h.coherent z hzL hzf _ IsGaussian.hasGaussianLaw_id
      (fun k => (avg_eq μ (coord k)).symm.trans (m k))
      (fun j k => (cvs_eq μ (coord j) (coord k)).symm.trans (v j k))
  }
  refine ⟨u,fun k => h.map_scale _ _ (hL k) (hc k),fun j k => (v j k).trans ?_⟩
  simp only [Matrix.of_apply,z,Score.scale_inner _ _ (hc j),Score.inner_scale _ _ (hc k),
    ← Finset.mul_expect,mul_assoc]

variable {G : Score X → Score Y}

lemma Broad.take (h : Broad G) (f : K → Score X)
    (hL : ∀ k, (f k).L2) (hf : Score.Flat f)
    {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ∃ u : Take Y K, (∀ k, u.mic k = (G (f k)).scale (c k)) ∧
      ∀ j k, cvs u.law (coord j) (coord k) =
        c j * c k * (f j).inner (f k) := by
  obtain ⟨_,e,h⟩ := h 0
  obtain ⟨u,m,v⟩ := h.take (fun k _ => f k) (fun k _ => hL k) (fun _ => hf) hc
  refine ⟨u,fun k => ?_, fun j k => by simpa using v j k⟩
  rw [m,e _ (hL k)]

lemma Broad.duet (h : Broad G) {f g : Score X} (hf : f.L2) (hg : g.L2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ u : Take Y Bool, u.mic false = (G f).scale a ∧ u.mic true = (G g).scale b ∧
      cvs u.law (coord false) (coord false) = a^2 * f.inner f ∧
      cvs u.law (coord true) (coord true) = b^2 * g.inner g ∧
      cvs u.law (coord false) (coord true) = a*b * f.inner g := by
  let p : Bool → Score X := (_root_.cond · g f)
  let c : Bool → ℝ := (_root_.cond · b a)
  obtain ⟨u,m,v⟩ := h.take p (Bool.forall_bool.mpr ⟨hf,hg⟩) (Score.flat_pair _)
    (c := c) (Bool.forall_bool.mpr ⟨ha,hb⟩)
  simp only [sq]
  exact ⟨u,m _,m _,v _ _,v _ _,v _ _⟩

lemma Take.restrict_law (u : Take Y K) (i j : K) (a : ℝ) :
    ((u.mic j).restrict ((u.mic i).level a)).law =
      (u.law.restrict {x | a ≤ coord i x}).map (coord j) := by
  apply Score.ext_real_Ici
  intro t
  rw [Score.law_Ici, size_Iic, Score.level_restrict, Score.coe_restrictMap,
    level_inf, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    measureReal_restrict_apply ((coord j).continuous.measurable measurableSet_Ici)]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob

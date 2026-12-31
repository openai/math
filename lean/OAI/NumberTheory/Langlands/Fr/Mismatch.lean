module

public import OAI.NumberTheory.Langlands.Fr.SmallJoin
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry
import OAI.NumberTheory.Langlands.Fr.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.StepOn.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Short-time distance between framed rays detects residual mismatches. -/

public section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period Set MeasureTheory Filter Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {g b : GL ι ℚ_[p]} {M N P : ℝ → Fr p ι} {t T : ℝ}

lemma measurableSet_mismatch (hM : StepOn M (slit p)) (hN : StepOn N (slit p)) :
    MeasurableSet {u ∈ slit p | ¬ Agree (M u) (N u)} := by
  obtain ⟨f, -, hf⟩ := (hM.map₂ hN (fun x y => ¬ Agree x y)).exists_simpleFunc
  have e : {u ∈ slit p | ¬ Agree (M u) (N u)} = slit p ∩ f ⁻¹' {True} := by
    ext u
    exact and_congr_right fun hu => by simp [hf hu]
  rw [e]
  exact measurableSet_Ioc.inter (f.measurableSet_fiber _)

lemma mismatch_le_height [DegreeAPI p] (hM : StepOn M (slit p))
    (hN : StepOn N (slit p)) (hP : StepOn P (slit p))
    (h : ∀ u ∈ slit p, SmallJoin (M u) (N u) (P u)) :
    volume.real {u ∈ slit p | ¬ Agree (M u) (N u)} ≤
      height M + height N - 2 * height P := by
  let A := {u ∈ slit p | ¬ Agree (M u) (N u)}
  have hA : MeasurableSet A := measurableSet_mismatch hM hN
  have e : ∫ u in slit p, A.indicator (fun _ => (1 : ℝ)) u = volume.real A := by
    rw [setIntegral_indicator hA, inter_eq_right.mpr (show A ⊆ slit p from fun _ hu => hu.1)]
    simp
  have hsum : IntegrableOn (fun a => (deg (M a) : ℝ) + deg (N a)) (slit p) :=
    (integrable_deg hM).add (integrable_deg hN)
  rw [← e, height, height, height,
    ← integral_add (integrable_deg hM) (integrable_deg hN), ← integral_const_mul,
    ← integral_sub hsum
      ((integrable_deg hP).const_mul 2)]
  refine setIntegral_mono_on
    ((integrableOn_const (by simp [slit])).indicator hA)
    (hsum.sub ((integrable_deg hP).const_mul 2))
    measurableSet_Ioc ?_
  intro u hu
  obtain ⟨d, hd, hx, hy⟩ := (h u hu).upper
  have xm := hx.deg_le hd
  have ym := hy.deg_le hd
  by_cases ha : u ∈ A
  · rw [indicator_of_mem ha]
    have hn : ¬(deg (P u) = deg (M u) ∧ deg (P u) = deg (N u)) :=
      fun ⟨e₁,e₂⟩ => ha.2 ((h u hu).eq e₁ e₂)
    exact_mod_cast (show (1 : ℤ) ≤ deg (M u) + deg (N u) - 2 * deg (P u) by omega)
  · rw [indicator_of_notMem ha]
    exact_mod_cast (show (0 : ℤ) ≤ deg (M u) + deg (N u) - 2 * deg (P u) by omega)

lemma bounds_smallJoin (hM : Bounds g b M T) (hN : Bounds g b N T)
    (hP : StepOn P (slit p)) (h : ∀ u ∈ slit p, SmallJoin (M u) (N u) (P u))
    (hp : SubTo T M P) : Bounds g b P T :=
  ⟨hP, hM.le, hM.lower.trans hp, fun u hu =>
    span_le.mp ((h u hu).lower _ |>.trans
      (sup_le (hM.upper u hu).span (hN.upper u hu).span))⟩

lemma path_smallJoin (hM : Bounds g b M T)
    (h : ∀ u ∈ slit p, SmallJoin (M u) (N u) (P u))
    (hm : SubTo T M P) (hn : SubTo T N P) (ht : t ≤ T) :
    EqOn (path g b M t ⊔ path g b N t) (path g b P t) (slit p) := by
  intro u hu
  have e := le_antisymm (sup_le (hm.mono ht u hu).span (hn.mono ht u hu).span)
    ((h u hu).lower _)
  rw [Pi.sup_apply, path, path, path, raw, raw, raw,
    ← shape_sup g b ((hM.mono ht).upper u hu).span deep_le_span deep_le_span, e]

variable [Fr.API p] [ShellAPI]

lemma dSq_smallJoin (hT : 0 ≤ T) (hM : Bounds g b M T) (hN : Bounds g b N T)
    (hP : StepOn P (slit p)) (h : ∀ u ∈ slit p, SmallJoin (M u) (N u) (P u))
    (hm : SubTo T M P) (hn : SubTo T N P) :
    (physical p (Rel g b)).dSq (path g b M T) (path g b N T) =
      T^2 * (height M + height N - 2 * height P) := by
  have hp := path_ray (bounds_smallJoin hM hN hP h hm)
  have e := (path_ray hM).overlap (path_ray hN) hT le_rfl le_rfl
  have ei : (∫ t in 0..T, (physical p (Rel g b)).cost (path g b M t ⊔ path g b N t)) =
      ∫ t in 0..T, t * rate g P := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro t ht
    have eqn := path_smallJoin hM h hm hn ht.2
    dsimp only
    rw [← hp.cost ht]
    exact congrArg₂ (· - ·) (gapOn_congr (fun _ _ => rfl) eqn)
      (gapOn_congr eqn (fun _ _ => rfl))
  rw [ei, intervalIntegral.integral_mul_const, integral_id, sub_self, zero_mul] at e
  unfold rate at e
  linarith only [e]

lemma eventually_mismatch (hT : 0 < T) (hM : Bounds g b M T) (hN : Bounds g b N T) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t^2 * volume.real {u ∈ slit p | ¬ Agree (M u) (N u)} ≤
        (physical p (Rel g b)).dSq (path g b M t) (path g b N t) := by
  choose f hf using (exists_smallJoin (p := p) (ι := ι))
  let P := fun u => f (M u) (N u)
  have hP : StepOn P (slit p) := hM.step.map₂ hN.step f
  have h : ∀ u ∈ slit p, SmallJoin (M u) (N u) (P u) := fun _ _ => hf ..
  have hm := eventually_subTo hM.step hP (fun u hu => by
    obtain ⟨d, hd, he, _⟩ := (h u hu).upper
    exact ⟨_, hd, he⟩)
  have hn := eventually_subTo hN.step hP (fun u hu => by
    obtain ⟨d, hd, _, he⟩ := (h u hu).upper
    exact ⟨_, hd, he⟩)
  filter_upwards [Ioc_mem_nhdsGT hT, hm.filter_mono nhdsWithin_le_nhds,
    hn.filter_mono nhdsWithin_le_nhds] with t ht hm' hn'
  rw [dSq_smallJoin ht.1.le (hM.mono ht.2) (hN.mono ht.2) hP h hm' hn']
  exact mul_le_mul_of_nonneg_left (mismatch_le_height hM.step hN.step hP h) (sq_nonneg _)

end OAI.NumberTheory.Langlands.Fr

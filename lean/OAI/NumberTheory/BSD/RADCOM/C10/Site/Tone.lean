module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Noise
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differentiation under diagonal noise

Weighted integral along slots. First and second directional derivatives
under diagonal variation are realized by scores on those slots.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle

open MeasureTheory Filter Topology
open scoped NNReal

variable {C : Type} [Fintype C]

/-- Unit diagonal variation. -/
@[expose] public def axis (i : C) : HMat C := (QMat.unitCol i).cov

namespace Air

variable (n : Air)

/-- Diagonal noise. -/
@[expose] public def chord (ω : n.Ω.power C) : HMat C :=
  HMat.diag (n.θ ∘ ω)

/-- Weighted average. -/
@[expose] public def tone (f : HMat C → ℝ) (w : n.Ω.power C → ℝ) (S : HMat C) :=
  ∫ ω, f (S + n.chord ω) * w ω ∂(n.Ω.power C).μ

public theorem chord_cont : Continuous (n.chord (C := C)) := by
  unfold chord
  exact HMat.continuous_diag.comp (continuous_pi fun _ => n.cont.comp (continuous_apply _))

public theorem chord_nonneg (ω : n.Ω.power C) : 0 ≤ n.chord ω :=
  HMat.diag_nonneg.mpr (fun _ => n.nonneg _)

/- Global regularity and extension principle. -/

private theorem int_weight {Ω : Samples} {f w : Ω → ℝ}
    (hf : Continuous f) (hw : Integrable w Ω.μ) :
    Integrable (fun ω => f ω * w ω) Ω.μ := by
  obtain ⟨_, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hw.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall fun ω => hb ω trivial)

omit [Fintype C] in
private theorem lip_weight {Ω : Samples} {f : HMat C → ℝ} {w : Ω → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hw : Integrable w Ω.μ)
    {g : Ω → HMat C} (hg : Continuous g) :
    ∃ L, LipschitzWith L (fun S => ∫ ω, f (S + g ω) * w ω ∂Ω.μ) := by
  have hi S : Integrable (fun ω => f (S + g ω) * w ω) Ω.μ :=
    int_weight (hf.continuous.comp (continuous_const.add hg)) hw
  refine ⟨⟨K * ∫ ω, ‖w ω‖ ∂Ω.μ, mul_nonneg K.coe_nonneg
    (integral_nonneg (fun _ => norm_nonneg _))⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm, ← integral_sub (hi x) (hi y)]
  have h := hw.norm.const_mul (K * dist x y)
  refine (norm_integral_le_of_norm_le h (Eventually.of_forall (fun ω => ?_))).trans_eq ?_
  · rw [← sub_mul, norm_mul, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by simpa using hf.dist_le_mul (x + g ω) (y + g ω))
      (norm_nonneg _)
  · rw [integral_const_mul]; exact mul_right_comm _ _ _

public theorem plus_mem {S : HMat C} (hS : S ∈ region C) (ω) :
    S + n.chord ω ∈ region C := by
  have h : X S ≤ X (S + n.chord ω) := by
    rw [X_add]
    exact le_add_of_nonneg_right (HMat.push_nonneg (n.chord_nonneg _) _)
  change (P C).Legal _ at hS ⊢
  obtain ⟨h₁, y, hy, hy'⟩ := hS
  exact ⟨h₁, y, hy, hy'.of_le (sub_le_sub h le_rfl)⟩

private theorem extension {f : HMat C → ℝ} (hf : LocallyLipschitzOn (region C) f)
    {S : HMat C} (hS : S ∈ region C) :
    ∃ g L, LipschitzWith L g ∧ ∀ w, n.tone f w =ᶠ[𝓝 S] n.tone g w := by
  obtain ⟨t, ht, htS, htr⟩ := exists_compact_subset isOpen_region hS
  let u := (fun p : HMat C × n.Ω.power C => p.1 + n.chord p.2) '' (t ×ˢ Set.univ)
  have hu : IsCompact u :=
    (ht.prod isCompact_univ).image (continuous_fst.add (n.chord_cont.comp continuous_snd))
  have hr : u ⊆ region C := by
    rintro _ ⟨p, hp, rfl⟩
    exact n.plus_mem (htr hp.1) p.2
  obtain ⟨_, h⟩ := (hf.mono hr).exists_lipschitzOnWith_of_compact hu
  obtain ⟨g, hg, he⟩ := h.extend_real
  refine ⟨_, _, hg, fun w => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp htS] with T hT
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    congrArg (· * _) (he (show T + n.chord ω ∈ u from ⟨(T, ω), ⟨hT, trivial⟩, rfl⟩)))

public theorem tone_lip {f : HMat C → ℝ} (hf : LocallyLipschitzOn (region C) f)
    {w} (hw : Integrable w (n.Ω.power C).μ) :
    LocallyLipschitzOn (region C) (n.tone f w) := by
  intro S hS
  obtain ⟨g, _, hg, he⟩ := n.extension hf hS
  obtain ⟨L, hl⟩ := lip_weight hg hw n.chord_cont
  refine ⟨L, _, mem_nhdsWithin_of_mem_nhds (he w), fun x hx y hy => ?_⟩
  change n.tone f w x = _ at hx
  change n.tone f w y = _ at hy
  rw [hx, hy]
  exact hl x y

/- Single out one slot while integrating unused noise on the same slot. -/

open Function

section
variable [DecidableEq C] (i : C)

private theorem resample (Ω : Samples) :
    MeasurePreserving (fun p => update p.2 i p.1)
      (Ω.μ.prod (Ω.power C).μ) (Ω.power C).μ := by
  let ν := (Ω.power C).μ
  let f (p : Ω.carrier × (Ω.power C)) := update p.2 i p.1
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i <;> simp [f, h] <;> fun_prop
  let g := Prod.map (fun ω : Ω.power C => ω i) (id : (Ω.power C) → _)
  have hg : MeasurePreserving g (ν.prod ν) (Ω.μ.prod ν) :=
    (measurePreserving_eval _ _).prod (.id _)
  let h (j : C) : Ω.carrier × Ω.carrier → Ω.carrier :=
    if j = i then Prod.fst else Prod.snd
  have hh (j) : MeasurePreserving (h j) (Ω.μ.prod Ω.μ) Ω.μ := by
    unfold h
    split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have t := (measurePreserving_pi _ _ hh).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ C _ _).symm
  change MeasurePreserving (fun p j => h j (p.1 j, p.2 j)) (ν.prod ν) ν at t
  have e : f ∘ g = fun p j => h j (p.1 j, p.2 j) := by
    funext p j
    by_cases hj : j = i <;> simp [f, g, h, hj]
  refine ⟨hf, ?_⟩
  change Measure.map f (Ω.μ.prod ν) = ν
  rw [← hg.map_eq, Measure.map_map hf hg.measurable, e]
  exact t.map_eq

private def omitSlot (ω : n.Ω.power C) : HMat C :=
  n.chord ω - n.θ (ω i) • axis i

private theorem chord_resample (ω : n.Ω.power C) (x) :
    n.chord (update ω i x) = n.θ x • axis i + n.omitSlot i ω := by
  apply HMat.ext_apply
  intro j k
  simp [chord, omitSlot, QMat.diag_apply, axis, QMat.mul_apply,
    finsum_eq_sum_of_fintype, QMat.unitCol_apply, QMat.unitRow_apply]
  have hc (t : ℝ) : t • (1 : Quaternion ℝ) = (t : Quaternion ℝ) := by
    simpa using Quaternion.smul_coe t 1
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k; simp [hc]
    · simp [hk, Ne.symm hk]
  · simp [hj]

private def marginal (f : HMat C → ℝ) (r : n.Ω.power C → ℝ) (S : HMat C) (t : ℝ) :=
  ∫ ω, f (S + t • axis i + n.omitSlot i ω) * r ω ∂(n.Ω.power C).μ

private theorem single_out {f : HMat C → ℝ} (hf : Continuous f)
    {w r} (hw : Integrable w (n.Ω.power C).μ) {v : n.Ω → ℝ}
    (h : ∀ ω x, w (update ω i x) = r ω * v x)
    (S : HMat C) (t : ℝ) :
    n.tone f w (S + t • axis i) =
      ∫ x, n.marginal i f r S (t + n.θ x) * v x ∂n.Ω.μ := by
  let g ω := f (S + t • axis i + n.chord ω) * w ω
  have hg : Integrable g (n.Ω.power C).μ :=
    int_weight (hf.comp (continuous_const.add n.chord_cont)) hw
  have hr := resample i n.Ω
  have eq := integral_map hr.measurable.aemeasurable (f := g)
    (hr.map_eq.symm ▸ hg.aestronglyMeasurable)
  have hi := hr.integrable_comp_of_integrable hg
  simp only [comp_def] at hi
  rw [hr.map_eq, integral_prod _ hi] at eq
  refine eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [marginal]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ω
  simp [g, chord_resample, h, add_smul, add_assoc, mul_assoc]

private theorem tone_shift_lip {f : HMat C → ℝ} {K} (hf : LipschitzWith K f)
    (S : HMat C)
    {r w u} (hr : Integrable r (n.Ω.power C).μ)
    (hw : Integrable w (n.Ω.power C).μ)
    (hu : Integrable u (n.Ω.power C).μ)
    {v k} (shift : n.Shift v k)
    (h : ∀ ω x, w (update ω i x) = r ω * v x)
    (h' : ∀ ω x, u (update ω i x) = r ω * k x) :
    HasDerivAt (fun t : ℝ => n.tone f w (S + t • axis i)) (n.tone f u S) 0 := by
  have ho : Continuous (n.omitSlot i) :=
    n.chord_cont.sub ((n.cont.comp (continuous_apply i)).smul continuous_const)
  obtain ⟨_, hl⟩ := lip_weight hf hr ho
  have ha : Continuous fun t : ℝ => S + t • axis i := by fun_prop
  have hc : Continuous (n.marginal i f r S) := hl.continuous.comp ha
  have e := n.single_out i hf.continuous hu h' S 0
  simp only [zero_smul, add_zero, zero_add] at e
  rw [funext (n.single_out i hf.continuous hw h S), e]
  exact shift hc

private theorem tone_shift {f : HMat C → ℝ}
    (hf : LocallyLipschitzOn (region C) f) {S} (hS : S ∈ region C)
    {r w u} (hr : Integrable r (n.Ω.power C).μ)
    (hw : Integrable w (n.Ω.power C).μ)
    (hu : Integrable u (n.Ω.power C).μ)
    {v k} (shift : n.Shift v k)
    (h : ∀ ω x, w (update ω i x) = r ω * v x)
    (h' : ∀ ω x, u (update ω i x) = r ω * k x) :
    HasDerivAt (fun t : ℝ => n.tone f w (S + t • axis i)) (n.tone f u S) 0 := by
  obtain ⟨g, _, hg, he⟩ := n.extension hf hS
  have ha : Continuous fun t : ℝ => S + t • axis i := by fun_prop
  rw [(he u).self_of_nhds]
  refine (n.tone_shift_lip i hg S hr hw hu shift h h').congr_of_eventuallyEq ?_
  exact (he w).comp_tendsto (by simpa using ha.tendsto 0)

end
end Air
namespace Noise

variable (n : Noise)

@[expose] public def first (i : C) (ω : n.Ω.power C) := n.ξ (ω i)

open scoped Classical in
@[expose] public def second (i j : C) (ω : n.Ω.power C) :=
  if i = j then n.ξ₂ (ω i) else n.ξ (ω i) * n.ξ (ω j)

public theorem mem_first (i : C) : MemLp (n.first i) 2 (n.Ω.power C).μ :=
  n.square.comp_measurePreserving (measurePreserving_eval _ i)

public theorem int_first (i : C) : Integrable (n.first i) (n.Ω.power C).μ :=
  (n.mem_first i).integrable (by norm_num)

public theorem int_second (i j : C) : Integrable (n.second i j) (n.Ω.power C).μ := by
  unfold second
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact (measurePreserving_eval _ i).integrable_comp_of_integrable n.integrable
  · simp only [ite_eq_right h]
    exact (n.mem_first i).integrable_mul (n.mem_first j)

variable {f : HMat C → ℝ} {S : HMat C}

public theorem deriv (hf : LocallyLipschitzOn (region C) f)
    (hS : S ∈ region C) (i : C) :
    HasDerivAt (fun t : ℝ => n.toAir.tone f 1 (S + t • axis i))
      (n.toAir.tone f (n.first i) S) 0 := by
  classical
  exact n.toAir.tone_shift i hf hS (integrable_const 1) (integrable_const 1)
    (n.int_first i) n.shift (by simp) (by simp [first])

public theorem deriv₂ (hf : LocallyLipschitzOn (region C) f)
    (hS : S ∈ region C) (i j : C) :
    HasDerivAt (fun t : ℝ => n.toAir.tone f (n.first j) (S + t • axis i))
      (n.toAir.tone f (n.second i j) S) 0 := by
  classical
  by_cases h : i = j
  · subst j
    exact n.toAir.tone_shift i hf hS (integrable_const 1) (n.int_first i)
      (n.int_second i i) n.shift₂ (by simp [first]) (by simp [second])
  · exact n.toAir.tone_shift i hf hS (n.int_first j) (n.int_first j)
      (n.int_second i j) n.shift (by simp [first, Ne.symm h])
      (by simp [first, second, h, Ne.symm h, mul_comm])

end Noise
end OAI.NumberTheory.BSD.RADCOM.C10.Isle

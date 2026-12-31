module

public import OAI.NumberTheory.Langlands.Arch.Spherical.Xi
public import OAI.NumberTheory.Langlands.Arch.Spherical.Gram
import OAI.NumberTheory.Langlands.Arch.Spherical.Schur
import OAI.NumberTheory.Langlands.Continuity
public import OAI.Topology.Langlands.SubgroupSecondCountable
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shell estimate for the block Levi
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MeasureTheory.Langlands

open MGL _root_.MeasureTheory HilbRep
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable {ι : Type} [Fintype ι] {d : ι → ℕ}

def inc : (∀ i, maxK (d i) K) →ₜ* ∀ i, MGL (d i) K where
  toFun k i := (k i).val
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop

omit [Fintype ι] [LocalFld K] in
lemma inc_apply (k : ∀ i, maxK (d i) K) (i : ι) : inc k i = (k i).val := rfl

variable [MeasurableSpace K] [BorelSpace K]

abbrev dk (d : ι → ℕ) : Measure (∀ i, maxK (d i) K) :=
  Measure.pi fun _ => haarProb _

abbrev two (d : ι → ℕ) : Measure ((∀ i, maxK (d i) K) × (∀ i, maxK (d i) K)) :=
  (dk d).prod (dk d)

section
variable {X S : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ]

lemma ci {f : S → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma ca [TopologicalSpace X] {f : X → S → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ s, f x s ∂μ) := by
  have lip : LipschitzWith 1 (fun g : C(S, ℝ) => ∫ s, g s ∂μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro g g'
    rw [dist_eq_norm, ← integral_sub (ci g.continuous) (ci g'.continuous)]
    refine (norm_integral_le_of_norm_le_const
      (.of_forall (fun s => (g - g').norm_coe_le_norm s))).trans ?_
    simp [dist_eq_norm]
  let F (x : X) : C(S,ℝ) := ⟨f x, h.comp (continuous_const.prodMk continuous_id)⟩
  exact lip.continuous.comp (ContinuousMap.continuous_of_continuous_uncurry F h)

lemma extend_avg {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (τ : HilbRep G) {V : Set τ} (dense : Dense V)
    {g : S → G} (cg : Continuous g) (C : ℝ)
    (h : ∀ w ∈ V, ∀ v ∈ V,
      (∫ s, ‖⟪w,τ.ρ (g s) v⟫_ℂ‖ ∂μ) ≤ C * (‖w‖^2 + ‖v‖^2))
    (w v : τ) :
    (∫ s, ‖⟪w,τ.ρ (g s) v⟫_ℂ‖ ∂μ) ≤ C * (‖w‖^2 + ‖v‖^2) := by
  have cl : IsClosed {p : τ × τ |
      (∫ s, ‖⟪p.1,τ.ρ (g s) p.2⟫_ℂ‖ ∂μ) ≤ C * (‖p.1‖^2 + ‖p.2‖^2)} :=
    isClosed_le (ca ((continuous_fst.comp continuous_fst).inner
      (τ.continuous_ρ_apply (cg.comp continuous_snd) (continuous_snd.comp continuous_fst))).norm)
      (by fun_prop)
  exact closure_minimal (fun p hp => h _ hp.1 _ hp.2) cl (dense.prod dense (w,v))

end

def ratio (g : ∀ i, MGL (d i) K) (k : ∀ i, maxK (d i) K) (x : ∀ i, MGL (d i) K) :=
  ∏ i, P (x i * (k i).val * g i) / P (x i)

variable (g : ∀ i, MGL (d i) K)

omit [MeasurableSpace K] [BorelSpace K] in
lemma ratio_pos (k x) : 0 < ratio g k x :=
  Finset.prod_pos fun _ _ => div_pos (P_pos _) (P_pos _)

omit [MeasurableSpace K] [BorelSpace K] in
lemma ratio_cont : Continuous (Function.uncurry (ratio g)) := by
  unfold Function.uncurry ratio
  refine continuous_finsetProd _ fun i _ => Continuous.div ?_ ?_ (fun _ => (P_pos _).ne')
  all_goals fun_prop

lemma uncurry_comp {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] (f : B → X → ℝ) (k : A → B)
    (h : Continuous (Function.uncurry f)) (c : Continuous k) :
    Continuous (Function.uncurry (fun a => f (k a))) :=
  h.comp ((c.comp continuous_fst).prodMk continuous_snd)

lemma ratio_avg (x) : ∫ k, ratio g k x ∂dk d = ∏ i, Xi (g i) := by
  unfold ratio dk
  rw [integral_fintype_prod_eq_prod (fun i (k : maxK (d i) K) =>
    P (x i * k.val * g i) / P (x i))]
  simp only [mean_ratio]

omit [MeasurableSpace K] [BorelSpace K] in
lemma ratio_flip (k l x) :
    ratio g k x * ratio g⁻¹ l (x * (inc k * g * (inc l)⁻¹)) = 1 := by
  rw [ratio, ratio, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  simp only [Pi.mul_apply, Pi.inv_apply, inc_apply]
  simp only [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel_right]
  rw [P_right, ← Subgroup.coe_inv,P_right _ ((l i)⁻¹)]
  exact div_mul_div_cancel₀ (P_pos _).ne' |>.trans (div_self (P_pos _).ne')

variable [IsArch K] [HasArchCell]

set_option synthInstance.maxSize 256 in
lemma weight (w v : (∀ i, MGL (d i) K) → ℂ) (cw : Continuous w) (cv : Continuous v)
    (iw : Integrable (fun x => ‖w x‖ ^ 2) (box d 1))
    (iv : Integrable (fun x => ‖v x‖ ^ 2) (box d fun i => detNorm (g i))) :
    (∫ s, ‖∫ x, ⟪w x,v (x * (inc s.1 * g * (inc s.2)⁻¹))⟫_ℂ ∂box d 1‖ ∂two d) ≤
      (∏ i, Xi (g i)) * ((∫ x, ‖w x‖ ^ 2 ∂box d 1) +
                         (∫ x, ‖v x‖ ^ 2 ∂box d fun i => detNorm (g i))) := by
  let G (s : (∀ i, maxK (d i) K) × (∀ i, maxK (d i) K)) :=
    inc s.1 * g * (inc s.2)⁻¹
  let b i := detNorm (g i)
  have r s : MeasurePreserving (· * G s) (box d 1) (box d b) := by
    have : b = fun i => detNorm (G s i) := by
      ext i
      simp [G,b,inc_apply,detNorm_of_mem_maxK (Subtype.property _)]
    rw [this]
    exact box_right _
  refine weighted_bound (fun s x => x * G s) r (fun s => ratio g s.1) (fun s => ratio g⁻¹ s.2)
    (uncurry_comp (ratio g) Prod.fst (ratio_cont g) continuous_fst)
    (uncurry_comp (ratio g⁻¹) Prod.snd (ratio_cont g⁻¹) continuous_snd)
    (fun s x => ratio_pos g s.1 x) (fun s x => ratio_pos g⁻¹ s.2 x)
    ?_ ?_ (fun s x => ratio_flip g s.1 s.2 x) w v cw cv
    iw iv
  · intro x
    rw [two, integral_fun_fst (fun k => ratio g k x), ratio_avg]
    simp
  · intro x
    rw [two, integral_fun_snd (fun k => ratio g⁻¹ k x), ratio_avg]
    simp [Xi_inv]

set_option synthInstance.maxSize 256 in
theorem shell_avg (π : ∀ i, HilbRep (MGL (d i) K))
    (h : ∀ i, ShellRegular (localHaar _ K) (π i)) (w v : tensor π) :
    (∫ s, ‖⟪w,(tensor π).ρ (inc s.1 * g * (inc s.2)⁻¹) v⟫_ℂ‖ ∂two d) ≤
      (∏ i, Xi (g i)) * (‖w‖^2 + ‖v‖^2) := by
  refine extend_avg (μ:=two d) (tensor π) (dense_tensorPure π) (by fun_prop) _ ?_ w v
  clear v w
  intro w hw v hv
  let G (s : (∀ i, maxK (d i) K) × (∀ i, maxK (d i) K)) :=
    inc s.1 * g * (inc s.2)⁻¹
  let b i := detNorm (g i)
  obtain ⟨t,T⟩ := tensor_gram π h
  let f := test (tensor π) t
  have e s :
      ⟪w,(tensor π).ρ (G s) v⟫_ℂ = ∫ x, ⟪f w x, f v (x * G s)⟫_ℂ ∂box d 1 := by
    rw [← (T w hw _ (stable π (G s) v hv) 1 (fun _ => zero_lt_one)).2]
    simp only [← test_mul, f]
  change (∫ s, ‖⟪w,(tensor π).ρ (G s) v⟫_ℂ‖ ∂two d) ≤ _
  simp only [e]
  obtain ⟨iw,ew⟩ := (T w hw w hw 1 (fun _ => zero_lt_one)).diagonal
  obtain ⟨iv,ev⟩ := (T v hv v hv b (fun _ => detNorm_pos _)).diagonal
  rw [← ew, ← ev]
  exact weight g _ _ (continuous_test ..) (continuous_test ..) iw iv

end OAI.NumberTheory.Langlands.Arch.Spherical

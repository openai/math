module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.TwinPlace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.Lip
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Orbit data, costs, and reading the density seminorm. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open RS Filter Topology Metric Matrix
open scoped Matrix.Norms.Operator

variable {X : Type*} [MetricSpace X]
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Charged orbit for an isometric action, with quantitative speed bound. -/
structure Scene (c : Charge X) (F : Matrix α α ℂ → X) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  step : ∀ i j z, ‖z‖ ≤ 1/2 → dist (F (1 + single i j z)) (F 1) ≤ B * ‖z‖
  shift : ∀ g, IsUnit g → ∃ p : X → X, Isometry p ∧
    (∀ f : ℂ → X, c.mass (p ∘ f) = c.mass f) ∧
    ∀ h, IsUnit h → p (F h) = F (g*h)

/-- Functional reading the density from a derivative. -/
structure Reads (c : Charge X) (F : Matrix α α ℂ → X)
    (s : Seminorm ℝ (ℂ →L[ℝ] Matrix α α ℂ)) : Prop where
  density : ∀ f : ℂ → Matrix α α ℂ, ∀ z, ContDiffAt ℝ 1 f z → f z = 1 →
    HasDensityAt (c.mass (F ∘ f)) z (s (fderiv ℝ f z)^2)

variable {c : Charge X} {F : Matrix α α ℂ → X} {B : ℝ}
    {s : Seminorm ℝ (ℂ →L[ℝ] Matrix α α ℂ)}

namespace Scene

lemma dist_mul (hc : Scene c F B) {g h} (hg : IsUnit g) (hh : IsUnit h) :
    dist (F (g*h)) (F g) = dist (F h) (F 1) := by
  obtain ⟨p,hi,-,he⟩ := hc.shift g hg
  rw [← hi.dist_eq (F h),he h hh,he 1 isUnit_one,mul_one]

lemma cost (hc : Scene c F B) : ElementaryCost (fun g => dist (F g) (F 1)) B where
  nonneg := hc.nonneg
  one := (dist_self _).le
  mul g h hg hh := (dist_triangle _ (F g) _).trans_eq (by rw [hc.dist_mul hg hh,add_comm])
  single := hc.step

lemma lipAt (hc : Scene c F B) {g} (hg : IsUnit g) : LipAt F g := by
  have hl := hc.cost.locallyLipschitzOn (fun _ _ a b => (hc.dist_mul a b).le)
  simpa only [nhdsWithin_eq_nhds.mpr (Units.isOpen.mem_nhds hg), LipAt] using! hl hg

lemma bound (hc : Scene c F B) :
    ∀ᶠ g in 𝓝 1, dist (F g) (F 1) ≤ 2 * (Fintype.card α : ℝ)^2 * B * ‖g-1‖ :=
  (elementary_bound_eventually ℂ α).mono fun _ h => h.2 _ _ hc.cost

end Scene

namespace Reads

lemma test (hc : Reads c F s) (A : ℂ →L[ℝ] Matrix α α ℂ) :
    HasDensityAt (c.mass fun z => F (1 + A z)) 0 (s A ^ 2) := by
  have he : fderiv ℝ (fun z => 1 + A z) 0 = A :=
    (A.hasFDerivAt.const_add 1).fderiv
  simpa only [he] using! hc.density (fun z => 1 + A z) 0
    (contDiffAt_const.add A.contDiff.contDiffAt) (by simp)

variable {Y : Type*} [MetricSpace Y] {d : Charge Y}
    {β : Type} [Fintype β] [DecidableEq β]
    {G : Matrix β β ℂ → Y} {t : Seminorm ℝ (ℂ →L[ℝ] Matrix β β ℂ)}
    {A : ℂ →L[ℝ] Matrix α α ℂ} {A' : ℂ →L[ℝ] Matrix β β ℂ}

lemma compare (hc : Reads c F s) (hd : Reads d G t)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ),
      c.mass (fun z => F (1+A z)) (closedBall 0 r) =
      d.mass (fun z => G (1+A' z)) (closedBall 0 r)) :
    s A = t A' := by
  apply (sq_eq_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  refine tendsto_nhds_unique ?_ (hd.test A').tendsto
  refine (hc.test A).tendsto.congr' ?_
  filter_upwards [h] with r hr
  rw [hr]

lemma map (hc : Reads c F s) (hd : Reads d G t) (hf : LipAt F 1)
    (p : X → Y)
    (hp : ∀ f : ℂ → X, ∀ u : Set ℂ, MeasurableSet u → (∀ z ∈ u, NiceAt f z) →
      d.mass (p ∘ f) u = c.mass f u)
    (h : ∀ᶠ z in 𝓝 0, p (F (1+A z)) = G (1+A' z)) :
    s A = t A' := by
  have hn : LipAt (fun z => F (1+A z)) 0 := by
    exact hf.comp_of_eq (lipAt_const.add A.lipschitzWith.lipAt) (by simp)
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp (hn.eventually.and (eventually_eventually_nhds.mpr h))
  apply hc.compare hd
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr
  have hh := closedBall_subset_ball hr (x := (0:ℂ))
  rw [← hp _ _ measurableSet_closedBall (fun z hz => (hs (hh hz)).1.niceAt)]
  exact d.congr measurableSet_closedBall (fun z hz => (hs (hh hz)).2)

lemma phase (hc : Reads c F s) {D : ℂ →L[ℝ] Matrix α α ℂ}
    {p : ℂ} (hp : ‖p‖=1) (h : ∀ v, D v = A (p*v)) :
    s D = s A := by
  have hp' : p ≠ 0 := norm_ne_zero_iff.mp (hp.symm ▸ one_ne_zero)
  let e := Patch.affine 0 p hp'
  apply hc.compare hc
  refine .of_forall fun r => ?_
  have he : e '' closedBall 0 r = closedBall 0 r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [e, norm_mul,hp] using hw
    · intro hz
      refine ⟨z/p, by simpa [norm_div,hp] using hz, ?_⟩
      simp [e,mul_div_cancel₀ _ hp']
  conv_rhs => rw [← he]
  rw [c.patch e _ measurableSet_closedBall (by simp [e])]
  congr 2
  ext z
  simp [e,h]

lemma homogeneous (hc : Reads c F s) {D : ℂ →L[ℝ] Matrix α α ℂ}
    (p : ℂ) (h : ∀ v, D v = A (p*v)) :
    s D = ‖p‖ * s A := by
  by_cases hp : p = 0
  · have hD : D = 0 := ContinuousLinearMap.ext fun v => by simp [h,hp]
    simp [hD,hp]
  calc
    _ = s (‖p‖ • A) := by
      apply hc.phase (p := p / ‖p‖) (by simp [hp])
      intro v
      rw [h, _root_.smul_apply, ← map_smul, Complex.real_smul, ← mul_assoc,
        mul_div_cancel₀ _ (by simpa)]
    _ = _ := by rw [map_smul_eq_mul, norm_norm]

open Twin

lemma bloom_norm (hc : Reads c F s) (i j : α) (z : ℂ) :
    s (bloom i j z) = ‖z‖ * s (bloom i j 1) :=
  hc.homogeneous z (fun v => by simp only [bloom_apply,mul_one,mul_comm z v])

lemma rise_bound (hc : Reads c F s)
    (R : Matrix α α ℂ) {C : ℝ} (hn : 0 ≤ C)
    (h : ∀ i j, R i j ≠ 0 → s (bloom i j 1) ≤ C) :
    s (rise R) ≤ (Fintype.card α : ℝ)^2 * ‖R‖ * C := by
  calc
    _ ≤ ∑ i, ∑ j, s (bloom i j (R i j)) := by
      unfold rise
      have lemma1 (u : Finset α) (f : α → ℂ →L[ℝ] Matrix α α ℂ) :
          s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, s (f i) := by
        induction u using Finset.induction_on with
        | empty => simp
        | insert _ _ ha ih =>
          rw [Finset.sum_insert ha,Finset.sum_insert ha]
          exact (map_add_le_add ..).trans (add_le_add le_rfl ih)
      exact (lemma1 ..).trans (Finset.sum_le_sum fun _ _ => lemma1 ..)
    _ ≤ ∑ _i : α, ∑ _j : α, ‖R‖ * C := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases z : R i j = 0
      · rw [z,bloom_zero,map_zero]; positivity
      rw [hc.bloom_norm]
      exact mul_le_mul (entry_le_op ..) (h i j z) (apply_nonneg ..) (norm_nonneg _)
    _ = _ := by simp; ring

omit [Fintype β] in
lemma bloom_map {c₂ : Charge Y} {F₂ : Two → Y} {s₂ : Seminorm ℝ (ℂ →L[ℝ] Two)}
    (hc : Reads c F s) (h₂ : Reads c₂ F₂ s₂) (hl : LipAt F₂ 1)
    (e : Fin 2 ⊕ β ≃ α) (p : Y → X)
    (hp : ∀ f : ℂ → Y, ∀ u : Set ℂ, MeasurableSet u → (∀ z ∈ u, NiceAt f z) →
      c.mass (p ∘ f) u = c₂.mass f u)
    (h : ∀ g, IsUnit g → p (F₂ g) = F (place e g)) :
    s (bloom (e (.inl 0)) (e (.inl 1)) 1) = s₂ (bloom 0 1 1) := by
  symm
  apply h₂.map hc hl p hp
  have ht : Tendsto (fun v => (1+bloom 0 1 1 v : Two)) (𝓝 0) (𝓝 1) := by
    simpa using! ((continuous_const (y := (1:Two))).add (bloom 0 1 1).continuous).tendsto 0
  filter_upwards [ht.eventually (Units.isOpen.eventually_mem isUnit_one)] with v hv
  rw [h _ hv,place_bloom]

end Reads
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

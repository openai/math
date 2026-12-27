module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Analyticity from separate (or Gâteaux) holomorphicity and continuity,
for finite dimensional source and Banach target. Iterate the one-variable
Cauchy formula; induct on number of directions, strengthening to allow
testing along a separating family of linear maps on the target (when the
target is a continuous function space, this lets us test pointwise). -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter
open scoped Topology

namespace BSD.Plate

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

namespace Scan

open Metric Complex
open scoped Real

section Extend
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [Zero B] {s : Set A}

open Classical in
def extend (f : C(s, B)) (x : A) : B := if h : x ∈ s then f ⟨x, h⟩ else 0

lemma extend_eq (f : C(s, B)) {x : A} (h : x ∈ s) : extend f x = f ⟨x, h⟩ :=
  _root_.dite_eq_left h

lemma extend_cont (f : C(s, B)) : ContinuousOn (extend f) s := by
  rw [_root_.continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr (fun x => (extend_eq f x.property).symm)

end Extend

abbrev S (r : ℝ) := sphere (0 : ℂ) r
variable {r : ℝ} (hr : 0 < r)

omit [NormedSpace ℂ F] in
lemma extend_int (hr : 0 < r) (f : C(S r, F)) : CircleIntegrable (extend f) 0 r :=
  (extend_cont f).circleIntegrable hr.le

def path (hr : 0 < r) : C(S r, F) →L[ℂ] F :=
  let a : C(S r, F) →ₗ[ℂ] F := {
    toFun f := (2 * π * I)⁻¹ • circleIntegral (extend f) 0 r
    map_add' f g := by
      rw [← smul_add, ← circleIntegral.integral_add (extend_int hr f) (extend_int hr g)]
      apply congrArg
      apply circleIntegral.integral_congr hr.le
      intro z hz
      simp only [extend_eq _ hz]
      rfl
    map_smul' a f := by
      rw [RingHom.id_apply, smul_comm a, ← circleIntegral.integral_smul a]
      apply congrArg
      apply circleIntegral.integral_congr hr.le
      intro z hz
      simp only [extend_eq _ hz]
      rfl }
  a.mkContinuous r fun f =>
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le fun z hz => by
      rw [extend_eq f hz]; exact f.norm_coe_le_norm _

lemma map_path [CompleteSpace F] [CompleteSpace G] (L : F →L[ℂ] G) (f : C(S r, F)) :
    L (path hr f) = (2 * π * I)⁻¹ • circleIntegral (fun z => L (extend f z)) 0 r := by
  change L ((2 * π * I)⁻¹ • circleIntegral (extend f) 0 r) = _
  rw [map_smul, circleIntegral,
    ← L.intervalIntegral_comp_comm (extend_int hr f).out]
  simp only [map_smul]
  rfl

def denom (r : ℝ) (w : ℂ) : C(S r, ℂ) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(S r, ℂ)) - w • 1

lemma denom_apply (w : ℂ) (z : S r) : denom r w z = z - w := by simp [denom]

lemma denom_unit {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) : IsUnit (denom r w) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro z
  rw [denom_apply, sub_ne_zero]
  exact fun he => (mem_ball.mp hw).ne (he ▸ z.property)

def kernel (r : ℝ) (w : ℂ) : C(S r, ℂ) :=
  Ring.inverse (denom r w)

lemma kernel_apply {w : ℂ} (hw : w ∈ ball 0 r) (z : S r) :
    kernel r w z = (z - w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← denom_apply]
  exact ContinuousMap.congr_fun (Ring.inverse_mul_cancel _ (denom_unit hw)) z

lemma kernel_analytic (hr : 0 < r) : AnalyticAt ℂ (kernel r) 0 := by
  have h : AnalyticAt ℂ (denom r) 0 := analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have k : AnalyticAt ℂ Ring.inverse (denom r 0) :=
    analyticAt_inverse (denom_unit (mem_ball_self hr)).unit
  exact k.comp h

lemma cauchy_analytic (hr : 0 < r) {x : E} {f : E → C(S r, F)} {w : E → ℂ}
    (hf : AnalyticAt ℂ f x) (hw : AnalyticAt ℂ w x) (hw0 : w x = 0) :
    AnalyticAt ℂ (fun y => path hr (kernel r (w y) • f y)) x := by
  have : IsScalarTower ℂ C(S r, ℂ) C(S r, F) :=
    ⟨fun a b f => ContinuousMap.ext fun z => smul_assoc a (b z) (f z)⟩
  have : IsBoundedSMul C(S r, ℂ) C(S r, F) :=
    .of_norm_smul_le fun a f =>
      (ContinuousMap.norm_le _ (by positivity)).mpr fun z =>
        (norm_smul_le (a z) (f z)).trans
          (mul_le_mul (a.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  have k : AnalyticAt ℂ (kernel r) (w x) := hw0.symm ▸ kernel_analytic hr
  exact ((path hr).analyticAt _).comp ((k.comp hw).smul hf)

lemma cauchy_eval [CompleteSpace F] [CompleteSpace G] (L : F →L[ℂ] G)
    {a : C(S r, F)} {b : ℂ → G} (hb : DifferentiableOn ℂ b (closedBall 0 r))
    (he : ∀ z : S r, L (a z) = b z)
    {w : ℂ} (hw : w ∈ ball 0 r) :
    L (path hr (kernel r w • a)) = b w := by
  rw [map_path]
  refine Eq.trans ?_
    ((hb.diffContOnCl_ball Subset.rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw)
  apply congrArg
  apply circleIntegral.integral_congr hr.le
  intro z hz
  simp only [extend_eq _ hz]
  change L (kernel r w ⟨z, hz⟩ • a ⟨z, hz⟩) = _
  rw [map_smul, kernel_apply hw, he]

def Along (V : Set E) (f : E → G) (x : E) : Prop :=
  ∀ v ∈ V, DifferentiableAt ℂ (fun z : ℂ => f (x + z • v)) 0

variable {V : Set E} {x : E}

lemma Along.atLine {v : E} {f : E → G} {z : ℂ}
    (h : Along V f (x + z • v)) (hv : v ∈ V) :
    DifferentiableAt ℂ (fun w : ℂ => f (x + w • v)) z := by
  have h1 := h v hv
  rw [← sub_self z] at h1
  have h2 := DifferentiableAt.comp (f := fun w => w - z) z h1 (differentiableAt_id.sub_const z)
  simpa only [Function.comp_def, add_assoc, ← add_smul, add_sub_cancel] using h2

/-- Continuous and weakly holomorphic along directions near a point. -/
def Good (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G]
    (V : Set E) (f : E → F) (x : E) : Prop :=
  ∃ (ι : Type) (L : ι → F →L[ℂ] G),
    (∀ a b, (∀ i, L i a = L i b) → a = b) ∧
    ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, Along V (L i ∘ f) y

variable {f : E → F} [CompleteSpace F] [CompleteSpace G]

lemma Good.shift (hf : Good G V f x) {v : E} (hv : v ∈ V) :
    ∃ (r : ℝ) (hr : 0 < r) (g : E → C(S r, F)), Good G V g x ∧
      ∀ᶠ y in 𝓝 x, ∀ w ∈ ball (0 : ℂ) r,
        path hr (kernel r w • g y) = f (y + w • v) := by
  obtain ⟨ι, L, sep, hf⟩ := hf
  have hlim : Tendsto (fun p : E × ℂ => p.1 + p.2 • v) (𝓝 (x, 0)) (𝓝 x) := by
    simpa using (show Continuous (fun p : E × ℂ => p.1 + p.2 • v) by fun_prop).tendsto (x, 0)
  rw [nhds_prod_eq] at hlim
  obtain ⟨U, hU, t, ht, hsub⟩ := Filter.mem_prod_iff.mp (hlim.eventually hf)
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.mp ht
  have hbox : ∀ y ∈ U, ∀ z ∈ closedBall (0 : ℂ) r,
      ContinuousAt f (y + z • v) ∧ ∀ i, Along V (L i ∘ f) (y + z • v) :=
    fun y hy z hz => @hsub (y, z) ⟨hy, hrt hz⟩
  have hz (z : S r) : z.val ∈ closedBall (0 : ℂ) r :=
    sphere_subset_closedBall z.property
  let a : C(U × S r, F) := ⟨fun p => f (p.1.val + p.2.val • v), by
    rw [continuous_iff_continuousAt]
    intro p
    apply ContinuousAt.comp (f := fun p : U × S r => p.1.val + p.2.val • v)
      (hbox _ p.1.property _ (hz p.2)).1
    fun_prop⟩
  let g := extend a.curry
  have ge (y) (hy : y ∈ U) (z : S r) : g y z = f (y + z.val • v) :=
    ContinuousMap.congr_fun (extend_eq a.curry hy) z
  refine ⟨r, hr, g, ⟨ι × S r, fun p => (L p.1).comp (ContinuousMap.evalCLM ℂ p.2),
    fun a b h => ContinuousMap.ext fun z => sep _ _ fun i => h (i, z), ?_⟩, ?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
    refine ⟨(extend_cont a.curry).continuousAt hy, ?_⟩
    rintro ⟨i, z⟩ u hu
    apply ((hbox y (mem_of_mem_nhds hy) _ (hz z)).2 i u hu).congr_of_eventuallyEq
    have hlim : Tendsto (fun w : ℂ => y + w • u) (𝓝 0) (𝓝 y) := by
      simpa using (show Continuous (fun w : ℂ => y + w • u) by fun_prop).tendsto 0
    filter_upwards [hlim hy] with w hw
    change L i (g (y + w • u) z) = L i (f (y + z.val • v + w • u))
    rw [ge _ hw, add_right_comm]
  · filter_upwards [hU] with y hy w hw
    apply sep
    intro i
    exact cauchy_eval hr (L i) (b := fun z => L i (f (y + z • v)))
      (fun _ hz => (((hbox y hy _ hz).2 i).atLine hv).differentiableWithinAt)
      (fun z => congrArg (L i) (ge _ hy z)) hw

lemma Good.scan (hf : Good G V f x) {ι : Type} (s : Finset ι)
    (v : ι → E) (hv : ∀ i, v i ∈ V) (w : ι → E → ℂ)
    (hw : ∀ i, AnalyticAt ℂ (w i) x) (hw0 : ∀ i, w i x = 0) :
    AnalyticAt ℂ (fun y => f (x + ∑ i ∈ s, w i y • v i)) x := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert i s hi ih =>
    obtain ⟨r, hr, g, hg, he⟩ := hf.shift (hv i)
    apply (cauchy_analytic hr (ih hg) (hw i) (hw0 i)).congr
    have hlim : Tendsto (fun y => x + ∑ i ∈ s, w i y • v i) (𝓝 x) (𝓝 x) := by
      have h : ContinuousAt (fun y => x + ∑ i ∈ s, w i y • v i) x := by
        have h (i) := (hw i).continuousAt
        fun_prop
      simpa [hw0] using h.tendsto
    have hl : Tendsto (w i) (𝓝 x) (𝓝 0) := (hw0 i) ▸ (hw i).continuousAt.tendsto
    filter_upwards [hlim.eventually he, hl (ball_mem_nhds _ hr)] with y hy hy'
    refine (hy _ hy').trans ?_
    rw [Finset.sum_insert hi, ← add_assoc, add_right_comm]

lemma Good.analyticAt [FiniteDimensional ℂ E] (hf : Good G V f x)
    (hs : Submodule.span ℂ V = ⊤) :
    AnalyticAt ℂ f x := by
  obtain ⟨ι, b, hb⟩ : ∃ (ι : Type) (b : Module.Basis ι ℂ E), ∀ i, b i ∈ V :=
    ⟨_,Module.Basis.ofSpan hs.ge, fun i => Module.Basis.ofSpan_subset hs.ge ⟨i,rfl⟩⟩
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  have hw (i) : AnalyticAt ℂ (fun y => b.repr (y - x) i) x :=
    ((b.coord i).toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.sub (analyticAt_const (v := x)))
  simpa only [b.sum_repr, add_sub_cancel] using
    hf.scan Finset.univ b hb _ hw (by simp)

end Scan

public section

variable [FiniteDimensional ℂ E] [CompleteSpace F]
variable {f : E → F} {x : E} {V : Set E}

/-- Continuous on a neighborhood and weakly holomorphic in spanning directions
there implies analytic. -/
theorem analyticAt_of_weak [CompleteSpace G] {ι : Type} (L : ι → F →L[ℂ] G)
    (sep : ∀ a b, (∀ i, L i a = L i b) → a = b)
    (hs : Submodule.span ℂ V = ⊤)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, ∀ v ∈ V,
      DifferentiableAt ℂ (fun z : ℂ => L i (f (y + z • v))) 0) :
    AnalyticAt ℂ f x :=
  (show Scan.Good G V f x from ⟨ι,L,sep,hf⟩).analyticAt hs

theorem analyticAt_of_separate (hs : Submodule.span ℂ V = ⊤)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ v ∈ V,
      DifferentiableAt ℂ (fun z : ℂ => f (y + z • v)) 0) :
    AnalyticAt ℂ f x :=
  analyticAt_of_weak (fun _ : Unit => .id ℂ F) (fun _ _ h => h ()) hs
    (hf.mono fun _ h => ⟨h.1, fun _ => h.2⟩)

theorem analyticAt_of_gateaux (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ v,
    DifferentiableAt ℂ (fun z : ℂ => f (y + z • v)) 0) :
    AnalyticAt ℂ f x :=
  analyticAt_of_separate Submodule.span_univ
    (hf.mono fun _ h => ⟨h.1, fun v _ => h.2 v⟩)

theorem analyticAt_detect [CompleteSpace G] {ι : Type} (L : ι → F →L[ℂ] G)
    (sep : ∀ a b, (∀ i, L i a = L i b) → a = b)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i,
      DifferentiableAt ℂ (fun y => L i (f y)) y) :
    AnalyticAt ℂ f x := by
  apply analyticAt_of_weak L sep Submodule.span_univ
  filter_upwards [hf] with y hy
  refine ⟨hy.1, fun i v _ => ?_⟩
  exact DifferentiableAt.comp (f := fun z : ℂ => y + z • v)
    (g := fun y => L i (f y)) _ (by simpa using hy.2 i) (by fun_prop)

theorem analyticAt_iff_differentiable :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
  ⟨fun h => h.eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt,
    fun h => analyticAt_detect (fun _ : Unit => .id ℂ F) (fun _ _ he => he ())
      (h.mono fun _ hy => ⟨hy.continuousAt, fun _ => hy⟩)⟩

/-- Compatible continuous family is analytic as a continuous-map-valued
function if pointwise holomorphic (on a common neighborhood). -/
theorem analyticAt_continuousMap {K : Type} [TopologicalSpace K] [CompactSpace K]
    {f : E → C(K, F)} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∀ k, DifferentiableAt ℂ (fun y => f y k) y) :
    AnalyticAt ℂ f x :=
  analyticAt_detect (fun k => ContinuousMap.evalCLM ℂ k)
    (fun _ _ h => ContinuousMap.ext h) hf

/-- Curried version, assuming local conditions near each point of a compact set. -/
theorem analyticAt_curry {K : Type} [TopologicalSpace K] [CompactSpace K]
    {f : E × K → F}
    (hf : ∀ k : K, ∀ᶠ p in 𝓝 (x, k), ContinuousAt f p ∧
      DifferentiableAt ℂ (fun y => f (y,p.2)) p.1) :
    ∃ g : E → C(K,F), AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, ∀ k, g y k = f (y,k) := by
  let W := {p | ContinuousAt f p ∧ DifferentiableAt ℂ (fun y => f (y,p.2)) p.1}
  have hW : {x} ×ˢ univ ⊆ interior W := by
    rintro ⟨_,k⟩ ⟨rfl,_⟩
    exact mem_interior_iff_mem_nhds.mpr (hf k)
  obtain ⟨U,V,ho,-,hx,hV,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hW
  have hU : U ∈ 𝓝 x := ho.mem_nhds (hx rfl)
  have hw (y) (hy : y ∈ U) (k : K) : (y,k) ∈ W :=
    interior_subset (h ⟨hy,hV trivial⟩)
  let a : C(U × K, F) := ⟨fun p => f (p.1.val,p.2),
    continuous_iff_continuousAt.mpr fun p =>
      ContinuousAt.comp (f := fun p : U × K => (p.1.val,p.2))
        (hw _ p.1.property p.2).1 (by fun_prop)⟩
  let g := Scan.extend a.curry
  have he (y) (hy : y ∈ U) (k) : g y k = f (y,k) :=
    ContinuousMap.congr_fun (Scan.extend_eq a.curry hy) k
  refine ⟨g, analyticAt_continuousMap ?_, ?_⟩
  · filter_upwards [hU] with y hy
    refine ⟨(Scan.extend_cont a.curry).continuousAt (ho.mem_nhds hy),
      fun k => (hw y hy k).2.congr_of_eventuallyEq ?_⟩
    filter_upwards [ho.mem_nhds hy] with z hz using he z hz k
  · filter_upwards [hU] using he

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

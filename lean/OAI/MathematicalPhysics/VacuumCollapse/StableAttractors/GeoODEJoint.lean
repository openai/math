module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.MeanValue

-- internal

/-!
# Parameter dependence in C^k

Calculus for a family `f : P → E → F` with continuous spatial jets
through order k on the product of parameter and space (locally; see
`Joint`). For k infinite, as with `ContDiffAt`, the neighborhood may depend
on the finite order; use `joint_iff_forall_nat` to reduce.

Operations are as expected: `Joint.comp` composes two such families,
`Joint.post` postcomposes with a fixed `ContDiffAt` map, `Joint.param` changes
the parameter continuously; `post'`, `param'` for globally nice functions.
`joint_succ_iff` for induction. Dot notation intended throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

public section

set_option autoImplicit false

open Filter Function
open scoped Topology

variable {P Q E F G : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k j : ℕ∞} {p : P} {q : Q} {x : E} {f : P → E → F}

theorem Joint.of_le (hf : Joint k f p x) (h : j ≤ k) : Joint j f p x :=
  fun i hi => hf i (hi.trans h)

theorem joint_iff_forall_nat :
    Joint k f p x ↔ ∀ n : ℕ, (n : ℕ∞) ≤ k → Joint n f p x :=
  ⟨fun hf _ h => hf.of_le h, fun h n hn => h n hn n le_rfl⟩

theorem Joint.eventually (hf : Joint k f p x) (hk : k ≠ ⊤) :
    ∀ᶠ z in 𝓝 (p, x), Joint k f z.1 z.2 := /-impl-/ by
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hk
  simp only [Joint, Nat.cast_le]
  apply (eventually_all_finite (Set.finite_Iic m)).mpr
  intro n hn
  exact (hf n (Nat.cast_le.mpr hn)).eventually_nhds

theorem Joint.contDiffAt (hf : Joint k f p x) :
    ContDiffAt ℝ k (f p) x := /-impl-/ by
  cases k with
  | top => exact contDiffAt_infty.mpr (fun n => (hf n le_top).self_of_nhds.1)
  | coe n => exact (hf n le_rfl).self_of_nhds.1

theorem joint_zero_iff :
    Joint 0 f p x ↔ ∀ᶠ z in 𝓝 (p, x), ContinuousAt (uncurry f) z := /-impl-/ by
  have curry (z : P × E) :
      ContinuousAt (fun a : P × E => iteratedFDeriv ℝ 0 (f a.1) a.2) z ↔
      ContinuousAt (uncurry f) z := by
    simp_rw [iteratedFDeriv_zero_eq_comp, comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toHomeomorph.comp_continuousAt_iff _ _
  constructor
  · intro h
    filter_upwards [h 0 (by simp)] with z hz
    exact (curry z).mp hz.2
  · intro h n hn
    obtain rfl : n = 0 := by simpa using hn
    filter_upwards [h, h.eventually_nhds] with z hz hz'
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, contDiffAt_zero]
      have hs (y : E) : ContinuousAt (fun u => (z.1, u)) y :=
        continuousAt_const.prodMk_nhds continuousAt_id
      refine ⟨_, (hs z.2).eventually hz', ?_⟩
      exact fun y hy => (ContinuousAt.comp hy (hs y)).continuousWithinAt
    · exact (curry z).mpr hz

theorem Joint.continuousAt (hf : Joint k f p x) :
    ContinuousAt (uncurry f) (p, x) :=
  (joint_zero_iff.mp (hf.of_le bot_le)).self_of_nhds

theorem Joint.continuousAt_iteratedFDeriv (hf : Joint k f p x)
    {n : ℕ} (hn : (n : ℕ∞) ≤ k) :
    ContinuousAt (fun z : P × E => iteratedFDeriv ℝ n (f z.1) z.2) (p, x) :=
  (hf n hn).self_of_nhds.2

theorem Joint.congr {g : P → E → F} (hf : Joint k f p x)
    (h : uncurry g =ᶠ[𝓝 (p, x)] uncurry f) :
    Joint k g p x := /-impl-/ by
  intro n hn
  have hs : ∀ᶠ z in 𝓝 (p, x), g z.1 =ᶠ[𝓝 z.2] f z.1 := by
    filter_upwards [h.eventually_nhds] with z hz
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz
  filter_upwards [hf n hn, hs, hs.eventually_nhds] with z hz he he'
  refine ⟨hz.1.congr_of_eventuallyEq he, hz.2.congr ?_⟩
  filter_upwards [he'] with a ha
  exact (ha.symm.iteratedFDeriv ℝ n).self_of_nhds

theorem Joint.param {g : Q → P} (hf : Joint k f (g q) x)
    (hg : ∀ᶠ z in 𝓝 q, ContinuousAt g z) :
    Joint k (fun a => f (g a)) q x := /-impl-/ by
  intro n hn
  have hc (z : Q × E) (h : ContinuousAt g z.1) :
      ContinuousAt (fun a : Q × E => (g a.1, a.2)) z :=
    (h.comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [continuousAt_fst.eventually hg,
    (hc (q, x) hg.self_of_nhds).eventually (hf n hn)] with z hz he
  exact ⟨he.1, he.2.comp_of_eq (hc z hz) rfl⟩

theorem Joint.param' {g : Q → P} (hf : Joint k f (g q) x) (hg : Continuous g) :
    Joint k (fun a => f (g a)) q x :=
  hf.param (Eventually.of_forall (fun _ => hg.continuousAt))

/-- Recursive characterization. The explicit continuity hypothesis on
the values matters as the spatial derivative can't see integration constants. -/
theorem joint_succ_iff :
    Joint (k + 1) f p x ↔
      Joint 0 f p x ∧
      (∀ᶠ z in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2) ∧
      Joint k (fun a => fderiv ℝ (f a)) p x := /-impl-/ by
  have curry (n : ℕ) (z : P × E) :
      ContinuousAt (fun a : P × E => iteratedFDeriv ℝ (n + 1) (f a.1) a.2) z ↔
      ContinuousAt (fun a : P × E => iteratedFDeriv ℝ n (fderiv ℝ (f a.1)) a.2) z := by
    simp_rw [iteratedFDeriv_succ_eq_comp_right, comp_apply]
    let L := continuousMultilinearCurryRightEquiv' ℝ n E F
    exact L.symm.toHomeomorph.comp_continuousAt_iff _ _
  constructor
  · intro hf
    refine ⟨hf.of_le bot_le, ?_, ?_⟩
    · filter_upwards [hf 1 (by simp)] with z hz
      exact hz.1.differentiableAt (by simp)
    intro n hn
    filter_upwards [hf (n + 1) (by rw [Nat.cast_add, Nat.cast_one]; gcongr)] with z hz
    rw [Nat.cast_add, Nat.cast_one] at hz
    exact ⟨hz.1.fderiv_right_succ, (curry n z).mp hz.2⟩
  · rintro ⟨hc, hd, hf⟩ (_ | n) hn
    · exact hc 0 (by simp)
    rw [Nat.cast_succ, ENat.add_le_add_iff_right (by simp)] at hn
    filter_upwards [hf n hn, hd.eventually_nhds] with z hz he
    constructor
    · rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨_, ⟨_, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he,
        fun _ hu => DifferentiableAt.hasFDerivAt hu⟩, hz.1⟩
    · exact (curry n z).mpr hz.2

theorem Joint.fderiv (hf : Joint k f p x) (h : j + 1 ≤ k) :
    Joint j (fun a => fderiv ℝ (f a)) p x :=
  (joint_succ_iff.mp (hf.of_le h)).2.2

theorem Joint.differentiableAt (hf : Joint 1 f p x) : DifferentiableAt ℝ (f p) x :=
  hf.contDiffAt.differentiableAt (by simp)

theorem Joint.continuousAt_fderiv (hf : Joint 1 f p x) :
    ContinuousAt (fun z : P × E => _root_.fderiv ℝ (f z.1) z.2) (p, x) :=
  (hf.fderiv (j := 0) le_rfl).continuousAt

theorem joint_const_param {g : E → F} (hg : ContDiffAt ℝ k g x) :
    Joint k (fun _ => g) p x := /-impl-/ by
  intro n hn
  have h : ContDiffAt ℝ n g x := hg.of_le (WithTop.coe_le_coe.mpr hn)
  filter_upwards [continuousAt_snd.eventually (h.eventually (by simp))] with z hz
  exact ⟨hz, (hz.continuousAt_iteratedFDeriv le_rfl).comp continuousAt_snd⟩

theorem joint_const_space {g : P → F}
    (hg : ∀ᶠ z in 𝓝 p, ContinuousAt g z) :
    Joint k (fun a (_ : E) => g a) p x := /-impl-/ by
  rintro (_ | n) _
  · suffices Joint 0 (fun a (_ : E) => g a) p x from this 0 (by simp)
    rw [joint_zero_iff]
    filter_upwards [continuousAt_fst.eventually hg] with _ hz
    exact hz.comp continuousAt_fst
  · exact .of_forall fun _ => ⟨contDiffAt_const, by
      simp_rw [iteratedFDeriv_succ_const]; exact continuousAt_const⟩

theorem joint_const_space' {g : P → F} (hg : Continuous g) :
    Joint k (fun a (_ : E) => g a) p x :=
  joint_const_space (.of_forall fun _ => hg.continuousAt)

theorem joint_const {y : F} : Joint k (fun _ (_ : E) => y) p x :=
  joint_const_param contDiffAt_const

theorem joint_id : Joint k (fun _ (x : E) => x) p x :=
  joint_const_param contDiffAt_id

theorem Joint.comp {g : P → F → G} (hg : Joint k g p (f p x)) (hf : Joint k f p x) :
    Joint k (fun a y => g a (f a y)) p x := /-impl-/ by
  intro n hn
  have he := ((hf.of_le hn).eventually (by simp)).and <|
    (continuousAt_fst.prodMk hf.continuousAt).eventually ((hg.of_le hn).eventually (by simp))
  change ∀ᶠ z in 𝓝 (p, x), Joint n f z.1 z.2 ∧ Joint n g z.1 (f z.1 z.2) at he
  filter_upwards [he, he.eventually_nhds] with z hz he'
  obtain ⟨u, v⟩ := hz
  refine ⟨v.contDiffAt.comp _ u.contDiffAt, ?_⟩
  -- Continuity as in mathlib's `HasFTaylorSeriesUpToOn.comp`.
  have ht : ContinuousAt (fun a : P × E =>
      (ftaylorSeries ℝ (g a.1) (f a.1 a.2)).taylorComp (ftaylorSeries ℝ (f a.1) a.2) n) z := by
    apply tendsto_finsetSum
    intro c _
    let B := c.compAlongOrderedFinpartitionL ℝ E F G
    have mu := continuousAt_pi.mpr fun i =>
      u.continuousAt_iteratedFDeriv (Nat.cast_le.mpr (c.partSize_le i))
    have mv := (v.continuousAt_iteratedFDeriv (Nat.cast_le.mpr c.length_le)).comp_of_eq
      (continuousAt_fst.prodMk u.continuousAt) rfl
    exact B.continuous_uncurry_of_multilinear.continuousAt.comp (mv.prodMk mu)
  refine ht.congr ?_
  filter_upwards [he'] with a ha
  exact (iteratedFDeriv_comp ha.2.contDiffAt ha.1.contDiffAt le_rfl).symm

theorem Joint.post {g : F → G} (hf : Joint k f p x)
    (hg : ContDiffAt ℝ k g (f p x)) :
    Joint k (fun a y => g (f a y)) p x :=
  (joint_const_param hg).comp hf

theorem Joint.post' {g : F → G} (hf : Joint k f p x)
    (hg : ContDiff ℝ k g) :
    Joint k (fun a y => g (f a y)) p x :=
  hf.post hg.contDiffAt

theorem Joint.prodMk {g : P → E → G} (hf : Joint k f p x) (hg : Joint k g p x) :
    Joint k (fun a y => (f a y, g a y)) p x := /-impl-/ by
  intro n hn
  have he := (hf n hn).and (hg n hn)
  filter_upwards [he, he.eventually_nhds] with z h h'
  refine ⟨h.1.1.prodMk h.2.1, ?_⟩
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G
  refine (L.continuous.continuousAt.comp (h.1.2.prodMk h.2.2)).congr ?_
  filter_upwards [h'] with a ha
  exact (iteratedFDeriv_prodMk ha.1.1 ha.2.1 le_rfl).symm

theorem Joint.fst {f : P → E → F × G} (hf : Joint k f p x) :
    Joint k (fun a y => (f a y).1) p x :=
  hf.post' contDiff_fst

theorem Joint.snd {f : P → E → F × G} (hf : Joint k f p x) :
    Joint k (fun a y => (f a y).2) p x :=
  hf.post' contDiff_snd

theorem Joint.add {g : P → E → F} (hf : Joint k f p x) (hg : Joint k g p x) :
    Joint k (fun a y => f a y + g a y) p x :=
  (hf.prodMk hg).post' (contDiff_fst.add contDiff_snd)

theorem Joint.sub {g : P → E → F} (hf : Joint k f p x) (hg : Joint k g p x) :
    Joint k (fun a y => f a y - g a y) p x :=
  (hf.prodMk hg).post' (contDiff_fst.sub contDiff_snd)

theorem Joint.neg (hf : Joint k f p x) :
    Joint k (fun a y => - f a y) p x :=
  hf.post' contDiff_id.neg

theorem Joint.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : P → E → A} (hf : Joint k f p x) (hg : Joint k g p x) :
    Joint k (fun a y => f a y * g a y) p x :=
  (hf.prodMk hg).post' (contDiff_fst.mul contDiff_snd)

theorem Joint.smul {f : P → E → ℝ} {g : P → E → F} (hf : Joint k f p x) (hg : Joint k g p x) :
    Joint k (fun a y => f a y • g a y) p x :=
  (hf.prodMk hg).post' (contDiff_fst.smul contDiff_snd)

theorem Joint.clm_apply {f : P → E → F →L[ℝ] G} {g : P → E → F}
    (hf : Joint k f p x) (hg : Joint k g p x) :
    Joint k (fun a y => f a y (g a y)) p x :=
  (hf.prodMk hg).post' (contDiff_fst.clm_apply contDiff_snd)

theorem joint_sum {ι : Type*} {s : Finset ι} {f : ι → P → E → F}
    (hf : ∀ i ∈ s, Joint k (f i) p x) :
    Joint k (fun a y => ∑ i ∈ s, f i a y) p x := /-impl-/ by
  rw [show (fun a y => ∑ i ∈ s, f i a y) = ∑ i ∈ s, f i from by ext; simp]
  exact Finset.sum_induction f (fun g => Joint k g p x) (fun _ _ => Joint.add) joint_const hf

theorem joint_pi {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    {f : P → E → (i : ι) → H i} :
    Joint k f p x ↔ ∀ i, Joint k (fun a y => f a y i) p x := /-impl-/ by
  classical
  constructor
  · exact fun h i => h.post' (ContinuousLinearMap.proj i).contDiff
  intro h
  let L (i : ι) : H i →L[ℝ] (j : ι) → H j := ContinuousLinearMap.single ℝ H i
  have : Joint k (fun a y => ∑ i, L i (f a y i)) p x :=
    joint_sum fun i _ => (h i).post' (L i).contDiff
  simpa [L, Finset.univ_sum_single] using this

theorem joint_of_contDiffAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : B} {f : B → E → F}
    (h : ContDiffAt ℝ k (uncurry f) (p, x)) :
    Joint k f p x :=
  ((joint_const_space' continuous_id).prodMk joint_id).post h

/-! ### Uniform estimates -/

/-- Local mean value inequality uniform in parameters. -/
theorem eventually_norm_image_sub_le {C : ℝ} (L : P → E →L[ℝ] F)
    (h : ∀ᶠ z in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2 ∧
      ‖fderiv ℝ (f z.1) z.2 - L z.1‖ ≤ C) :
    ∀ᶠ z in 𝓝 (p, x, x),
      ‖f z.1 z.2.1 - f z.1 z.2.2 - L z.1 (z.2.1 - z.2.2)‖ ≤ C * ‖z.2.1 - z.2.2‖ := /-impl-/ by
  obtain ⟨V, hV, U, hU, h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hU
  have hm := Metric.ball_mem_nhds x hr
  filter_upwards [prod_mem_nhds hV (prod_mem_nhds hm hm)] with z hz
  have d y hy := h (a := (z.1, y)) ⟨hz.1, hb hy⟩
  exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (d y hy).1) (fun y hy => (d y hy).2) hz.2.2 hz.2.1

theorem eventually_dist_image_le {C : ℝ}
    (h : ∀ᶠ z in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2 ∧ ‖fderiv ℝ (f z.1) z.2‖ ≤ C) :
    ∀ᶠ z in 𝓝 (p, x, x), dist (f z.1 z.2.1) (f z.1 z.2.2) ≤ C * dist z.2.1 z.2.2 := /-impl-/ by
  simpa only [zero_apply, sub_zero, dist_eq_norm] using
    eventually_norm_image_sub_le (f := f) (p := p) (x := x) (C := C) (fun _ => 0)
      (by simpa only [sub_zero] using h)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

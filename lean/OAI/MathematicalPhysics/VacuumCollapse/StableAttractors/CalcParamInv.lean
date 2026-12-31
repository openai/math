module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNearest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff -- internal
import Mathlib.Analysis.Normed.Module.FiniteDimension

-- internal

/-!
# Germ inversion with parameter

* `CAt.inverse_facts`: a few ways to use the inverse function theorem,
  in finite dimensions. Consequences `CAt.exists_inverse` (germ) and `inverse_on` (open set).
  * `nearFixInv`: single inverse near every regular fixed point.
* `paramInv`: last-slot inverse with uniform choice across parameter space,
  using the nearest-preimage `localInv`. Local smoothness (`paramInv_spec`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞} {x : E}

theorem CAt.inverse_facts [FiniteDimensional ℝ E] {f : E → E}
    (hf : CAt k f x) (hk : 1 ≤ k) (hi : Function.Injective (fderiv ℝ f x)) :
    map f (𝓝 x) = 𝓝 (f x) ∧
    (∀ g : E → E, (∀ᶠ z in 𝓝 x, g (f z) = z) → CAt k g (f x)) ∧
    (∃ S ∈ 𝓝 x, S.InjOn f) ∧
    (∀ᶠ z in 𝓝 x, Function.Injective (fderiv ℝ f z)) := /-impl-/ by
  have := FiniteDimensional.complete ℝ E
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have d : HasFDerivAt f e.toContinuousLinearMap x := (hf.diff hk).hasFDerivAt
  have hn : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  have hs := hf.hasStrictFDerivAt' d hn
  refine ⟨hs.map_nhds_eq_of_equiv, fun g hg => ?_, ?_, ?_⟩
  · exact (hf.to_localInverse d hn).congr_of_eventuallyEq (hs.localInverse_unique hg)
  · let G := hs.toOpenPartialHomeomorph f
    exact ⟨_, G.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source, G.injOn⟩
  · have h : ∀ᶠ z in 𝓝 x, (fderiv ℝ f z).IsInvertible :=
      hf.continuousAt_fderiv hn (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, rfl⟩)
    exact h.mono fun _ hz => hz.injective

theorem CAt.exists_inverse [FiniteDimensional ℝ E] {f : E → E}
    (hf : CAt k f x) (hk : 1 ≤ k) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ g : E → E, CAt k g (f x) ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧ (∀ᶠ y in 𝓝 (f x), f (g y) = y) := /-impl-/ by
  obtain ⟨hm, reg, ⟨s, hs, inj⟩, -⟩ := hf.inverse_facts hk hi
  have left := eventually_of_mem hs inj.leftInvOn_invFunOn
  refine ⟨_, reg _ left, left, ?_⟩
  rw [← hm, eventually_map]
  exact left.mono fun _ e => congrArg f e

theorem inverse_on [FiniteDimensional ℝ E] {f : E → E} {s : Set E}
    (hs : IsOpen s) (hf : COn k f s) (hk : 1 ≤ k)
    (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    IsOpen (f '' s) ∧ ∀ g, Set.LeftInvOn g f s → COn k g (f '' s) := /-impl-/ by
  have h x hx := (hf x hx).inverse_facts hk (hi x hx)
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (h x hx).1]
    exact image_mem_map (hs.mem_nhds hx)
  · rintro g hg _ ⟨x, hx, rfl⟩
    exact (h x hx).2.1 g (eventually_of_mem (hs.mem_nhds hx) hg)

/-- Preimage closest to target, if available. -/
def nearFixInv {E : Type} [NormedAddCommGroup E] (f : E → E) (y : E) : E := /-impl-/
  localInv f y y

theorem CAt.nearFixInv [FiniteDimensional ℝ E] {f : E → E}
    (hf : CAt k f x) (hk : 1 ≤ k) (hi : Function.Injective (fderiv ℝ f x)) (hx : f x = x) :
    CAt k (StableAttractors.nearFixInv f) (f x) ∧
    (∀ᶠ z in 𝓝 x, StableAttractors.nearFixInv f (f z) = z) ∧
    (∀ᶠ y in 𝓝 (f x), f (StableAttractors.nearFixInv f y) = y) := /-impl-/ by
  obtain ⟨hm, reg, ⟨s, hs, inj⟩, -⟩ := hf.inverse_facts hk hi
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hs
  have left : ∀ᶠ z in 𝓝 x, StableAttractors.nearFixInv f (f z) = z := by
    have h := (continuousAt_id.dist hf.continuousAt).add
      (hf.continuousAt.dist (continuousAt_const (y := x)))
    filter_upwards [hs, h.eventually (gt_mem_nhds (a := r) (by simpa [hx]))] with z hz lt
    refine localInv_eq rfl (fun w hw le => inj (sub ?_) hz hw)
    exact (dist_triangle w (f z) x).trans_lt ((add_le_add_left le _).trans_lt lt)
  refine ⟨reg _ left, left, ?_⟩
  rw [← hm, eventually_map]
  exact left.mono fun _ e => congrArg f e

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Adjoining the parameter as a new output: injectivity criterion on the
differential reduces to that on the last-slot differential. -/
theorem triangular_injective {g : P × E → E} {p : P} (d : DifferentiableAt ℝ g (p, x))
    (hi : Function.Injective (fderiv ℝ (fun y => g (p, y)) x)) :
    Function.Injective (fderiv ℝ (fun z => (z.1, g z)) (p, x)) := /-impl-/ by
  rw [(hasFDerivAt_fst.prodMk d.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ e
  have : u = 0 := congrArg Prod.fst e
  subst u
  refine Prod.ext rfl ((injective_iff_map_eq_zero _).mp hi v ?_)
  rw [fderiv_right d]
  exact congrArg Prod.snd e

/-- Last-slot preimage closest to the anchor `x`, if available. -/
def paramInv {E : Type} [NormedAddCommGroup E] {P : Type}
    (g : P × E → E) (x : E) (z : P × E) : E := /-impl-/
  localInv (fun y => g (z.1, y)) x z.2

theorem paramInv_spec [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {g : P × E → E} {p : P} (hg : ∀ᶠ z in 𝓝 (p, x), CAt k g z) (hk : 1 ≤ k)
    (hi : Function.Injective (fderiv ℝ (fun y => g (p, y)) x)) :
    (∀ᶠ z in 𝓝 (p, x), paramInv g x (z.1, g z) = z.2) ∧
    ∀ᶠ z in 𝓝 (p, g (p, x)), CAt k (paramInv g x) z ∧ g (z.1, paramInv g x z) = z.2 := /-impl-/ by
  let f (z : P × E) := (z.1, g z)
  have hf : ∀ᶠ z in 𝓝 (p, x), CAt k f z := hg.mono fun _ h => contDiffAt_fst.prodMk h
  obtain ⟨hm, -, ⟨S, hS, h⟩, hj⟩ := hf.self_of_nhds.inverse_facts hk
    (triangular_injective (hg.self_of_nhds.diff hk) hi)
  have left : ∀ᶠ z in 𝓝 (p, x), paramInv g x (f z) = z.2 := by
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hS
    filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
    refine localInv_eq rfl (fun w hw wd => ?_)
    have hwd : (z.1, w) ∈ Metric.ball (p, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz ⊢
      exact ⟨hz.1, wd.trans_lt hz.2⟩
    exact congrArg Prod.snd (h (hrS hwd) (hrS hz) (Prod.ext rfl hw))
  refine ⟨left, ?_⟩
  rw [← hm, eventually_map]
  filter_upwards [hf, hj, left.eventually_nhds] with z hz hi he
  exact ⟨((hz.inverse_facts hk hi).2.1 (fun y => (y.1, paramInv g x y))
    (he.mono fun _ h => Prod.ext rfl h)).snd, by rw [he.self_of_nhds]⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

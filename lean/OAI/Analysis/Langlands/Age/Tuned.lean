module

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tuned functions

Practical criterion for finite mode content on compact groups.
Closed under continuous linear, bilinear operations.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.Analysis.Langlands.Age

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Continuous, with near-one left shifts in finite span. -/
structure Tuned (f : G → E) : Prop where
  continuous : Continuous f
  shifts : ∃ (ι : Type) (_ : Fintype ι) (a : G → ι → ℝ) (b : ι → G → E),
    ∀ᶠ x in 𝓝 1, ∀ y, f (x*y) = ∑ i, a x i • b i y

namespace Tuned

variable {f g : G → E}

theorem const (v : E) : Tuned (fun _ : G => v) where
  continuous := continuous_const
  shifts := ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => v, by simp⟩

theorem comp (hf : Tuned f) (q : H →ₜ* G) : Tuned (fun x => f (q x)) where
  continuous := hf.continuous.comp q.continuous
  shifts := by
    obtain ⟨ι, _, a, b, h⟩ := hf.shifts
    have ht : Tendsto q (𝓝 1) (𝓝 1) := by simpa using q.continuous.tendsto 1
    refine ⟨ι, inferInstance, a ∘ q, fun i => b i ∘ q, ?_⟩
    filter_upwards [ht.eventually h] with x hx y
    rw [map_mul]
    exact hx (q y)

theorem add (hf : Tuned f) (hg : Tuned g) : Tuned (fun x => f x + g x) where
  continuous := hf.continuous.add hg.continuous
  shifts := by
    obtain ⟨ι, _, a, b, h⟩ := hf.shifts
    obtain ⟨κ, _, c, d, h'⟩ := hg.shifts
    refine ⟨ι ⊕ κ, inferInstance, fun x => Sum.elim (a x) (c x), Sum.elim b d, ?_⟩
    filter_upwards [h,h'] with x hx hx' y
    rw [hx, hx', Fintype.sum_sum_type]; rfl

theorem map (hf : Tuned f) (φ : E →L[ℝ] F) : Tuned (fun x => φ (f x)) where
  continuous := φ.continuous.comp hf.continuous
  shifts := by
    obtain ⟨ι, _, a, b, h⟩ := hf.shifts
    refine ⟨ι, inferInstance, a, fun i y => φ (b i y), ?_⟩
    filter_upwards [h] with x hx y
    simp [hx]

theorem bilinear (hf : Tuned f) {g : G → F} (hg : Tuned g) (φ : E →L[ℝ] F →L[ℝ] L) :
    Tuned (fun x => φ (f x) (g x)) where
  continuous := (φ.continuous.comp hf.continuous).clm_apply hg.continuous
  shifts := by
    obtain ⟨ι, _, a, b, h⟩ := hf.shifts
    obtain ⟨κ, _, c, d, h'⟩ := hg.shifts
    refine ⟨ι × κ, inferInstance, fun x i => c x i.2 * a x i.1,
      fun i y => φ (b i.1 y) (d i.2 y), ?_⟩
    filter_upwards [h,h'] with x hx hx' y
    rw [hx,hx', map_sum φ, sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    simp [mul_smul]

theorem neg (hf : Tuned f) : Tuned (fun x => -f x) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

theorem sub (hf : Tuned f) (hg : Tuned g) : Tuned (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → G → E}
    (h : ∀ i ∈ s, Tuned (f i)) : Tuned (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem smul {c : G → ℝ} (hc : Tuned c) (hf : Tuned f) : Tuned (fun x => c x • f x) :=
  hc.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : G → R}
    (hf : Tuned f) (hg : Tuned g) : Tuned (fun x => f x * g x) :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ R)

theorem ofReal {f : G → ℝ} (hf : Tuned f) : Tuned (fun x => (f x : ℂ)) :=
  hf.map Complex.ofRealCLM

theorem re {f : G → ℂ} (hf : Tuned f) : Tuned (fun x => (f x).re) :=
  hf.map Complex.reCLM

theorem im {f : G → ℂ} (hf : Tuned f) : Tuned (fun x => (f x).im) :=
  hf.map Complex.imCLM

theorem conj {f : G → ℂ} (hf : Tuned f) : Tuned (fun x => starRingEnd ℂ (f x)) :=
  hf.map Complex.conjCLE.toContinuousLinearMap

theorem locallyConstant [IsTopologicalGroup G] [CompactSpace G]
    (hf : IsLocallyConstant f) : Tuned f where
  continuous := hf.continuous
  shifts := by
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => f, ?_⟩
    have : ∀ᶠ x in 𝓝 1, ∀ y ∈ Set.univ, f (x*y) = f y := by
      refine isCompact_univ.eventually_forall_of_forall_eventually (fun y _ => ?_)
      filter_upwards [((continuous_fst.mul continuous_snd).tendsto (1,y)).eventually
          (hf.eventually_eq _),
        (continuous_snd.tendsto (1,y)).eventually (hf.eventually_eq _)]
        with z h h'
      apply h.trans; simpa using h'.symm
    simpa

theorem of_complex_shifts {ι : Type} [Fintype ι] {f : G → ℂ}
    (hc : Continuous f) (a : G → ι → ℂ) (b : ι → G → ℂ)
    (h : ∀ᶠ x in 𝓝 1, ∀ y, f (x*y) = ∑ i, a x i * b i y) :
    Tuned f where
  continuous := hc
  shifts := by
    refine ⟨ι ⊕ ι, inferInstance,
      fun x => Sum.elim (fun i => (a x i).re) (fun i => (a x i).im),
      Sum.elim b (fun i y => Complex.I * b i y), ?_⟩
    filter_upwards [h] with x hx y
    rw [hx, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp [Complex.real_smul, ← mul_assoc, ← add_mul]

end Tuned
end OAI.Analysis.Langlands.Age

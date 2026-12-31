module

public import OAI.NumberTheory.Langlands.RS.IntegralFE
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Helpers for Rankin–Selberg induction

* `Balance`: two integrands have the same integral (with absolute convergence).
* `Has`: integral FE with factor for general pairs of families of integrands,
  and some linear properties.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS

open Filter MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- Both functions integrable, and having the same integral. -/
structure Balance (μ : Measure X) (f : X → ℂ) (ν : Measure Y) (g : Y → ℂ) : Prop where
  left : Integrable f μ
  right : Integrable g ν
  eq : ∫ x, f x ∂μ = ∫ y, g y ∂ν

lemma Balance.smul {f g} (h : Balance μ f ν g) (c : ℂ) : Balance μ (c • f) ν (c • g) :=
  ⟨h.left.smul _, h.right.smul _, by simp [integral_const_mul, h.eq]⟩

lemma balance_fubini [SFinite μ] [SFinite ν]
    (F : X → Y → ℂ) (hi : Integrable (Function.uncurry F) (μ.prod ν)) {f g}
    (h : ∀ x, ∫ y, F x y ∂ν = f x) (h' : ∀ y, ∫ x, F x y ∂μ = g y) :
    Balance μ f ν g := by
  rw [← funext h, ← funext h']
  exact ⟨hi.integral_prod_left, hi.integral_prod_right, integral_integral_swap hi⟩

/-- Integrable functions with integral zero. -/
def vanish (μ : Measure X) : Submodule ℂ (X → ℂ) where
  carrier := { f | Integrable f μ ∧ ∫ x, f x ∂μ = 0 }
  zero_mem' := ⟨integrable_zero _ _ _, integral_zero _ _⟩
  add_mem' := by
    rintro f g ⟨hi, h⟩ ⟨hj, h'⟩
    exact ⟨hi.add hj, by rw [integral_add' hi hj, h, h', add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hi, h⟩
    exact ⟨hi.smul _, by simp [integral_const_mul, h]⟩

lemma Balance.vanish {f g} (h : Balance μ f ν g) (hf : ∫ x, f x ∂μ = 0) :
    g ∈ vanish ν :=
  ⟨h.right, h.eq.symm.trans hf⟩

/-- A meromorphic continuation of integrals. -/
def Rep (μ : Measure X) (F : ℂ → X → ℂ) (I : Mer) : Prop :=
  ∀ᶠ s in comap Complex.re atTop,
    Integrable (F s) μ ∧ I ∈ Mer.Reg s ∧ I s = ∫ x, F s x ∂μ

variable {F F' : ℂ → X → ℂ} {I : Mer}

lemma Rep.transfer {G} (h : Rep ν G I)
    (hb : ∀ᶠ s in comap Complex.re atTop, Balance μ (F s) ν (G s)) :
    Rep μ F I := by
  filter_upwards [h, hb] with s h hb
  exact ⟨hb.left, h.2.1, h.2.2.trans hb.eq.symm⟩

lemma Rep.congr (h : Rep μ F I) (he : F' =ᶠ[comap Complex.re atTop] F) : Rep μ F' I := by
  filter_upwards [h, he] with s h he
  rwa [he]

lemma rep_zero : Rep μ 0 0 := by simp [Rep]

lemma Rep.add (h : Rep μ F I) {J} (h' : Rep μ F' J) : Rep μ (F + F') (I + J) := by
  filter_upwards [h, h'] with s hf hg
  rcases hf with ⟨hi, hI, e⟩
  rcases hg with ⟨hj, hJ, f⟩
  exact ⟨hi.add hj, add_mem hI hJ, by
    rw [Mer.add_apply_reg hI hJ, e, f, Pi.add_apply, integral_add' hi hj]⟩

lemma Rep.mul (h : Rep μ F I) {c : Mer}
    (hc : ∀ᶠ s in comap Complex.re atTop, c ∈ Mer.Reg s) :
    Rep μ (fun s => c s • F s) (c * I) := by
  filter_upwards [h, hc] with s hf hc
  rcases hf with ⟨hi, hI, e⟩
  exact ⟨hi.smul _, mul_mem hc hI, by rw [Mer.mul_apply_reg hc hI, e]; simp [integral_const_mul]⟩

lemma Rep.smul (h : Rep μ F I) (c : ℂ) : Rep μ (c • F) (Mer.const c * I) :=
  h.mul (.of_forall fun _ => Mer.const_mem_Reg ..)

/-- Has a meromorphic continuation pair with factor `γ`. -/
def Has (μ : Measure X) (γ : Mer) (F F' : ℂ → X → ℂ) : Prop :=
  ∃ I, Rep μ F I ∧ Rep μ F' (Mer.reflect 1 (γ * I))

variable {γ δ : Mer}

lemma Has.transfer {G G'} (h : Has ν γ G G')
    (h₁ : ∀ᶠ s in comap Complex.re atTop, Balance μ (F s) ν (G s))
    (h₂ : ∀ᶠ s in comap Complex.re atTop, Balance μ (F' s) ν (G' s)) :
    Has μ γ F F' := by
  obtain ⟨I, h, h'⟩ := h
  exact ⟨I, h.transfer h₁, h'.transfer h₂⟩

lemma Has.smul_dual (h : Has μ γ F F') (c : ℂ) :
    Has μ (Mer.const c * γ) F (c • F') := by
  obtain ⟨I, h, h'⟩ := h
  refine ⟨I, h, ?_⟩
  rw [mul_assoc, map_mul, Mer.reflect_const]
  exact h'.smul c

lemma has_zero : Has μ γ 0 0 :=
  ⟨0, rep_zero, by simpa using rep_zero (μ := μ)⟩

lemma Has.add (h : Has μ γ F F') {G G'} (k : Has μ γ G G') :
    Has μ γ (F + G) (F' + G') := by
  obtain ⟨I, h, h'⟩ := h
  obtain ⟨J, k, k'⟩ := k
  exact ⟨_, h.add k, by rw [mul_add, map_add]; exact h'.add k'⟩

lemma Has.smul (h : Has μ γ F F') (c : ℂ) : Has μ γ (c • F) (c • F') := by
  obtain ⟨I, h, h'⟩ := h
  refine ⟨_, h.smul c, ?_⟩
  rw [mul_left_comm, map_mul, Mer.reflect_const]
  exact h'.smul c

lemma Has.mul (h : Has μ γ F F') {c d : Mer} (hd : d = Mer.reflect 1 (δ * c))
    (hc : ∀ᶠ s in comap Complex.re atTop, c ∈ Mer.Reg s ∧ d ∈ Mer.Reg s) :
    Has μ (δ * γ) (fun s => c s • F s) (fun s => d s • F' s) := by
  obtain ⟨I, h, h'⟩ := h
  refine ⟨_, h.mul (hc.mono fun _ => And.left), ?_⟩
  rw [mul_mul_mul_comm, map_mul, ← hd]
  exact h'.mul (hc.mono fun _ => And.right)

variable {ι : Type*}

lemma has_sum {F F' : ι → ℂ → X → ℂ} (h : ∀ i, Has μ γ (F i) (F' i)) (t : Finset ι) :
    Has μ γ (∑ i ∈ t, F i) (∑ i ∈ t, F' i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using has_zero (μ := μ) (γ := γ)
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h _).add ih

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : ℂ → V →ₗ[ℂ] (X → ℂ))

lemma has_span {S : Set V}
    (h : ∀ v ∈ S, Has μ γ (fun s => A s v) (fun s => B s v))
    {v} (hv : v ∈ Submodule.span ℂ S) :
    Has μ γ (fun s => A s v) (fun s => B s v) := by
  induction hv using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero =>
    simp_rw [map_zero]
    exact has_zero
  | add _ _ _ _ ih ik =>
    simp_rw [map_add]
    exact ih.add ik
  | smul _ _ _ ih =>
    simp_rw [map_smul]
    exact ih.smul _

lemma has_combination [Fintype ι] {x y : ι → V} {u v : ℂ → V} {c : ι → Mer}
    (h : ∀ i, Has μ γ (fun s => A s (x i)) (fun s => B s (y i)))
    (he : ∀ᶠ s in comap Complex.re atTop,
      (∀ i, c i ∈ Mer.Reg s) ∧ u s = ∑ i, c i s • x i ∧
      (∀ i, Mer.reflect 1 (δ * c i) ∈ Mer.Reg s) ∧
      v s = ∑ i, Mer.reflect 1 (δ * c i) s • y i) :
    Has μ (δ * γ) (fun s => A s (u s)) (fun s => B s (v s)) := by
  obtain ⟨I, h₁, h₂⟩ := has_sum (fun i => (h i).mul rfl (he.mono
    fun _ hh => ⟨hh.1 i, hh.2.2.1 i⟩)) Finset.univ
  refine ⟨_, h₁.congr ?_, h₂.congr ?_⟩
  · filter_upwards [he] with s hs
    simp [hs.2.1]
  · filter_upwards [he] with s hs
    simp [hs.2.2.2]

section

open RS
variable {K : Type} [CommRing K] {m : ℕ}

/-- Tilde on functions. -/
def tildeL : (MGL m K → ℂ) →ₗ[ℂ] (MGL m K → ℂ) :=
  ⟨⟨tilde, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable [TopologicalSpace K] [UnitVol K]

/-- Equal-rank integrand, as linear in its right Whittaker slot. -/
def equalL (W : MGL m K → ℂ) (f : (Fin m → K) → ℂ) (s : ℂ) :
    (MGL m K → ℂ) →ₗ[ℂ] (MGL m K → ℂ) where
  toFun Y := ieqFn W Y f s
  map_add' _ _ := by ext; simp [ieqFn]; ring
  map_smul' _ _ := by ext; simp [ieqFn]; ring

/-- Adjacent-rank integrand, as linear in its left Whittaker slot. -/
def adjL (Y : MGL m K → ℂ) (s : ℂ) :
    (MGL (m+1) K → ℂ) →ₗ[ℂ] (MGL m K → ℂ) where
  toFun W := iadjFn W Y s
  map_add' _ _ := by ext; simp [iadjFn]; ring
  map_smul' _ _ := by ext; simp [iadjFn]; ring

end

end OAI.NumberTheory.Langlands.ArchRS

module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Laws on a finite type

Elementary operations on real probability masses on a finite type,
in particular mixture and pushforward. We only work in this finite setting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- A probability mass on a finite type. -/
structure Law (α : Type*) [Finite α] where
  mass : α → ℝ
  mass_nonneg (x : α) : 0 ≤ mass x
  mass_sum [Fintype α] : ∑ x, mass x = 1

namespace Law

open scoped Classical

variable {α β : Type*} [Finite α] [Finite β]

instance : FunLike (Law α) α ℝ where
  coe := mass
  coe_injective _ _ h := by cases ‹Law α›; cases ‹Law α›; congr

@[ext] lemma ext {μ ν : Law α} (h : ∀ x, μ x = ν x) : μ = ν :=
  DFunLike.ext _ _ h

lemma nonneg (μ : Law α) (x : α) : 0 ≤ μ x := μ.mass_nonneg x

@[simp] lemma sum_eq_one [Fintype α] (μ : Law α) : ∑ x, μ x = 1 := μ.mass_sum

section Expect

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Expectation under the given law. -/
def expect (μ : Law α) (f : α → V) : V :=
  letI := Fintype.ofFinite α
  ∑ x, μ x • f x

theorem expect_eq [inst : Fintype α] (μ : Law α) (f : α → V) :
    μ.expect f = ∑ x, μ x • f x := by
  cases Subsingleton.elim inst (Fintype.ofFinite α)
  rfl

@[simp] lemma expect_const (μ : Law α) (c : V) :
    μ.expect (fun _ => c) = c := by
  let := Fintype.ofFinite α
  rw [expect_eq, ← Finset.sum_smul, sum_eq_one, one_smul]

lemma expect_add (μ : Law α) (f g : α → V) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  simp only [expect, smul_add, Finset.sum_add_distrib]

lemma expect_smul {R : Type*} [Monoid R] [DistribMulAction R V] [SMulCommClass ℝ R V]
    (μ : Law α) (r : R) (f : α → V) :
    μ.expect (fun x => r • f x) = r • μ.expect f := by
  simp only [expect, smul_comm (_ : ℝ) r, Finset.smul_sum]

lemma expect_sum {ι : Type*} (μ : Law α) (s : Finset ι) (f : ι → α → V) :
    μ.expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.expect (f i) := by
  simp only [expect, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma expect_linearMap {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (μ : Law α) (L : V →ₗ[ℝ] W) (f : α → V) :
    μ.expect (fun x => L (f x)) = L (μ.expect f) := by
  simp [expect]

lemma expect_single [DecidableEq α] (μ : Law α) (x : α) (v : V) :
    μ.expect (fun y => if y = x then v else 0) = μ x • v := by
  simp [expect]

end Expect

lemma expect_nonneg (μ : Law α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.expect f := by
  let := Fintype.ofFinite α
  rw [expect_eq]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (hf x)

@[simp] lemma expect_indicator [DecidableEq α] (μ : Law α) (x : α) :
    μ.expect (fun y => if y = x then 1 else 0) = μ x := by
  rw [expect_single, smul_eq_mul, mul_one]

lemma ext_expect {μ ν : Law α}
    (h : ∀ f : α → ℝ, μ.expect f = ν.expect f) : μ = ν := by
  ext
  rw [← expect_indicator, h, expect_indicator]

/-- Uniform distribution. -/
def uniform (α : Type*) [Finite α] [Nonempty α] : Law α where
  mass _ := (Nat.card α : ℝ)⁻¹
  mass_nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  mass_sum := by simp [Nat.card_eq_fintype_card]

lemma uniform_apply [Nonempty α] (x : α) :
    uniform α x = (Nat.card α : ℝ)⁻¹ := rfl

/-- Point mass at `x`. -/
def point (x : α) : Law α where
  mass y := if y = x then 1 else 0
  mass_nonneg _ := by split <;> simp
  mass_sum := by simp

lemma point_apply [DecidableEq α] (x y : α) :
    point x y = if y = x then 1 else 0 := by
  change (point x).mass y = _
  dsimp [point]
  split_ifs <;> rfl

/-- Mixture of distributions. -/
def bind (μ : Law α) (ν : α → Law β) : Law β where
  mass y := μ.expect (fun x => ν x y)
  mass_nonneg y := expect_nonneg _ (fun x => (ν x).nonneg y)
  mass_sum := by
    intro
    rw [← expect_sum (f := fun y x => ν x y)]
    simp

lemma bind_apply (μ : Law α) (ν : α → Law β) (y : β) :
    μ.bind ν y = μ.expect (fun x => ν x y) := rfl

/-- Pushforward under a map. -/
def map (μ : Law α) (f : α → β) : Law β := μ.bind fun x => point (f x)

lemma map_apply [DecidableEq β] (μ : Law α) (f : α → β) (y : β) :
    μ.map f y = μ.expect (fun x => if f x = y then 1 else 0) := by
  simp only [map, bind_apply, point_apply, eq_comm (a := y)]

section

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

lemma expect_uniform [Nonempty α] [Fintype α] (f : α → V) :
    (uniform α).expect f = (Nat.card α : ℝ)⁻¹ • ∑ x, f x := by
  simp only [expect_eq, uniform_apply, Finset.smul_sum]

@[simp] lemma expect_point (x : α) (f : α → V) : (point x).expect f = f x := by
  let := Fintype.ofFinite α
  simp [expect_eq, point_apply]

@[simp] lemma expect_bind (μ : Law α) (ν : α → Law β) (f : β → V) :
    (μ.bind ν).expect f = μ.expect (fun x => (ν x).expect f) := by
  simp only [expect, bind_apply, Finset.sum_smul, Finset.smul_sum, smul_eq_mul, mul_smul]
  rw [Finset.sum_comm]


@[simp] lemma expect_map (μ : Law α) (f : α → β) (g : β → V) :
    (μ.map f).expect g = μ.expect (fun x => g (f x)) := by simp [map]

end

@[simp] lemma map_id (μ : Law α) : μ.map id = μ := by
  apply ext_expect
  simp

lemma map_map {γ : Type*} [Finite γ] (μ : Law α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ext_expect
  simp

lemma map_apply_of_injective (μ : Law α) {f : α → β} (hf : Function.Injective f) (x : α) :
    μ.map f (f x) = μ x := by
  simp [map_apply, hf.eq_iff]

lemma map_apply_of_notMem (μ : Law α) {f : α → β} {y : β} (hy : y ∉ Set.range f) :
    μ.map f y = 0 := by
  have : ∀ x, f x ≠ y := fun x h => hy ⟨_, h⟩
  simp [map_apply, this]

lemma ext_uniform [Nonempty α] (μ : Law α) (h : ∀ x y, μ x = μ y) : μ = uniform α := by
  let := Fintype.ofFinite α
  ext x
  rw [uniform_apply, Nat.card_eq_fintype_card]
  have hx := μ.sum_eq_one
  conv_lhs at hx =>
    arg 2; ext y; rw [h y x]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hx
  exact eq_inv_of_mul_eq_one_right hx

lemma map_uniform_of_bijective [Nonempty α] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) : (uniform α).map f = uniform β := by
  apply ext_uniform
  rintro x y
  obtain ⟨x, rfl⟩ := hf.2 x
  obtain ⟨y, rfl⟩ := hf.2 y
  rw [map_apply_of_injective _ hf.1, map_apply_of_injective _ hf.1,
    uniform_apply, uniform_apply]

lemma map_uniform_of_homogeneous [Nonempty α] [Nonempty β]
    (f : α → β)
    (h : ∀ x y : β, ∃ (a : α → α) (b : β → β),
      Function.Bijective a ∧ Function.Injective b ∧ b x = y ∧ f ∘ a = b ∘ f) :
    (uniform α).map f = uniform β := by
  apply ext_uniform
  intro x y
  obtain ⟨a, b, ha, hb, rfl, he⟩ := h x y
  conv_rhs =>
    rw [← map_uniform_of_bijective ha, map_map, he, ← map_map]
  exact (map_apply_of_injective _ hb x).symm

section Group

variable {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G']

lemma map_uniform_of_surjective (f : G →* G') (hf : Function.Surjective f) :
    (uniform G).map f = uniform G' := by
  apply map_uniform_of_homogeneous
  intro x y
  obtain ⟨g, hg⟩ := hf (y * x⁻¹)
  refine ⟨(g * ·), (f g * ·), ?_, ?_, ?_, ?_⟩
  · exact Group.mulLeft_bijective _
  · exact (Group.mulLeft_bijective _).1
  · simp [hg]
  · ext; simp

/-- Uniform law of a left coset. -/
def coset (S : Subgroup G) (g : G) : Law G :=
  (uniform S).map (fun s => g * s)

lemma coset_apply (S : Subgroup G) (g x : G) [Decidable (g⁻¹ * x ∈ S)] :
    coset S g x = if g⁻¹ * x ∈ S then (Nat.card S : ℝ)⁻¹ else 0 := by
  let f : S → G := fun s => g * s
  change (uniform S).map f x = _
  split
  · rename_i h
    let s : S := ⟨_, h⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (mul_left_cancel he)
    have : f s = x := by simp [f, s]
    rw [← this, map_apply_of_injective _ hf, uniform_apply]
  · rename_i h
    apply map_apply_of_notMem
    rintro ⟨s, rfl⟩
    apply h
    simp [f]

lemma expect_coset {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (S : Subgroup G) [Fintype S] (g : G) (f : G → V) :
    (coset S g).expect f = (Nat.card S : ℝ)⁻¹ • ∑ s : S, f (g * s) := by
  rw [coset, expect_map, expect_uniform]

/-- The law is conjugacy invariant. -/
def IsCentral (μ : Law G) : Prop :=
  ∀ x g : G, μ (x * g * x⁻¹) = μ g

end Group

end Law

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OAI.NumberTheory.Transcendence.FilteredFrobenius.HodgeNumber

/-!
Adapted vector-space basis for the Laurent symbol filtration.
-/

@[expose] public section
noncomputable section

open Function Module

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

variable {ι : Type*}

/-- Basis adapted to a natural-number filtration. -/
structure WeightedBasis (F : ℕ → Submodule k V) (b : Basis ι k V) (wt : ι → ℕ) : Prop where
  mem (i) : b i ∈ F (wt i)
  coord (n) (x) (h : x ∈ F n) (i) (hi : wt i < n) : b.repr x i = 0

namespace WeightedBasis

variable {F : ℕ → Submodule k V} {a q : ℕ}

lemma exists_of_antitone [Fintype ι]
    (anti : Antitone F) (top : F a = ⊤) (bot : F q = ⊥) (b₀ : Basis ι k V) :
    ∃ (b : Basis ι k V) (wt : ι → ℕ), WeightedBasis F b wt := by
  have := Module.Finite.of_basis b₀
  have ht : OAI.NumberTheory.Transcendence.FilteredFrobenius.FiniteFiltration (fun i => F i.toNat) :=
    ⟨fun _ _ h => anti (Int.toNat_le_toNat h), ⟨q, by simpa⟩, ⟨a, by simpa⟩⟩
  obtain ⟨b,w,h⟩ := ht.adapted b₀
  refine ⟨b,fun i => (w i).toNat,h.mem,?_⟩
  intro n x hx i hi
  exact h.coord n x (by simpa) i (by omega)

variable {b : Basis ι k V} {wt : ι → ℕ} (h : WeightedBasis F b wt)
include h

lemma wt_lt (anti : Antitone F) (bot : F q = ⊥) (i) : wt i < q := by
  by_contra! le
  have := anti le (h.mem i)
  rw [bot] at this
  exact b.ne_zero i this

lemma le_wt (top : F a = ⊤) (i) : a ≤ wt i := by
  by_contra! lt
  simpa using h.coord a (b i) (top ▸ Submodule.mem_top) i lt

lemma coord_sum [Fintype ι] (n) (c : ι → k) (hc : ∑ i, c i • b i ∈ F n)
    (i) (hi : wt i < n) : c i = 0 := by
  classical
  simpa [Finsupp.single_apply] using h.coord n _ hc i hi

end WeightedBasis


/--
Given an antitone filtration `N` on a space of representatives for obstruction
classes `H`, ending in the zero-class subspace, and permission to rechoose
representatives with property `good`, produce weighted adapted generators
for the image of step `a`, in representative form.

Applied with N r = vanishing restriction to thickness r.
-/
lemma exists_weighted_reps
    {H : Type*} [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    (π : V →ₗ[k] H) (N : ℕ → Submodule k V) (a q : ℕ) (good : ℕ → V → Prop)
    (anti : Antitone N) (last : ∀ x, x ∈ N q ↔ π x = 0)
    (lift : ∀ r, a ≤ r → r < q → ∀ x ∈ N r, ∃ y, good r y ∧ x - y ∈ N q) :
    ∃ (Z : Type) (_ : Fintype Z) (wt : Z → ℕ) (ζ : Z → V),
      (∀ z, a ≤ wt z) ∧ (∀ z, wt z < q) ∧
      (∀ z, good (wt z) (ζ z)) ∧
      (∀ r (c : Z → k), ∑ z, c z • ζ z ∈ N r → ∀ z, wt z < r → c z = 0) ∧
      (∀ x ∈ N a, ∃ c : Z → k, x - ∑ z, c z • ζ z ∈ N q) := by
  let W := (N a).map π
  let F (r : ℕ) := ((N r).map π).comap W.subtype
  have hm : Antitone F := fun _ _ h =>
    Submodule.comap_mono (Submodule.map_mono (anti h))
  have hi : F a = ⊤ := top_unique (fun x _ => x.property)
  have lo : F q = ⊥ := by
    refine bot_unique ?_
    rintro x ⟨y,hy,h⟩
    exact Subtype.ext (h.symm.trans ((last y).mp hy))
  let Z := Fin (finrank k W)
  obtain ⟨b,wt,hb⟩ := WeightedBasis.exists_of_antitone hm hi lo (finBasis k W)
  have le := hb.le_wt hi
  have lt := hb.wt_lt hm lo
  have lifts (z : Z) : ∃ y, good (wt z) y ∧ π y = W.subtype (b z) := by
    obtain ⟨x,hx,h⟩ := hb.mem z
    obtain ⟨y,hy,hxy⟩ := lift _ (le z) (lt z) x hx
    rw [last, map_sub, sub_eq_zero] at hxy
    exact ⟨y,hy,hxy.symm.trans h⟩
  choose ζ good val using lifts
  have sum (c : Z → k) :
      π (∑ z, c z • ζ z) = W.subtype (∑ z, c z • b z) := by
    simp only [map_sum, map_smul, val]
  refine ⟨Z,inferInstance,wt,ζ,le,lt,good,?_,?_⟩
  · intro r c hc
    exact hb.coord_sum r c ⟨_,hc,sum c⟩
  · intro x hx
    let x' : W := ⟨π x, x, hx, rfl⟩
    refine ⟨b.repr x', ?_⟩
    rw [last, map_sub, sub_eq_zero, sum, Basis.sum_repr]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD

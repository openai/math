module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Getting shears over an index-five kernel

Say we have full image in GL (finite rank ≥ 2). Then on restriction to the kernel
of a map to a group of order five we still have all the shears.
Indeed we get the square by taking a commutator, and also the fifth
power (enough in characteristic two).

Thus the image spans the full matrix algebra. We state this via
generation of tuples (of column vectors), i.e., the orbit of a basis
spans all possible images of that basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

namespace Shear

open Function Module

variable {R V ι : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [DecidableEq ι] (b : Basis ι R V)

variable {Γ G : Type} [Group Γ] [CommGroup G]
    (ρ : Γ →* (V ≃ₗ[R] V)) (π : Γ →* G)

def flip (i j : ι) (c : R) : V →ₗ[R] V :=
  b.constr R fun k => if k = j then -b j + c • b i else b k

lemma involution {i j : ι} (h : i ≠ j) (c : R) :
    flip b i j c ∘ₗ flip b i j c = LinearMap.id := by
  apply b.ext
  intro k
  by_cases hk : k = j <;> simp [flip, hk, h]

variable (hρ : Surjective ρ) (hπ : ∀ g, π g ^ 5 = 1)
include hρ hπ

lemma lift {i j : ι} (h : i ≠ j) (c : R) :
    ∃ g ∈ π.ker, ∀ k, ρ g (b k) = b k + if k = j then c • b i else 0 := by
  let t (c : R) : V ≃ₗ[R] V := _root_.LinearEquiv.ofLinearMap _ _ (involution b h c) (involution b h c)
  have inv (c : R) : (t c)⁻¹ = t c := rfl
  let s := t 0 * t c
  obtain ⟨x,hx⟩ := hρ (t 0)
  obtain ⟨y,hy⟩ := hρ (t c)
  have sq : s ^ 2 ∈ π.ker.map ρ := by
    refine ⟨x * y * x⁻¹ * y⁻¹, ?_, ?_⟩
    · simp
    · simp only [map_mul, map_inv, hx, hy, inv, pow_two, s, mul_assoc]
  have fifth : s ^ 5 ∈ π.ker.map ρ :=
    ⟨(x*y)^5, (map_pow π _ _).trans (hπ _), by rw [map_pow, map_mul, hx, hy]⟩
  have hs : s ∈ π.ker.map ρ := by
    have e : s = s ^ 5 / (s ^ 2 * s ^ 2) := by
      rw [eq_div_iff_mul_eq', ← pow_add, ← pow_succ']
    rw [e]
    exact div_mem fifth (mul_mem sq sq)
  obtain ⟨g,hg,he⟩ := hs
  refine ⟨g,hg,fun k => ?_⟩
  rw [he]
  change flip b i j 0 (flip b i j c (b k)) = _
  by_cases hk : k = j <;> simp [flip, hk, h]

lemma span [Fintype ι] [Nontrivial ι] (S : AddSubgroup (ι → V))
    (hS : ∀ g ∈ π.ker, (fun i => ρ g (b i)) ∈ S) (x : ι → V) : x ∈ S := by
  rw [← Finset.univ_sum_single x]
  refine S.sum_mem fun j _ => ?_
  let l : V →ₗ[R] (ι → V) := LinearMap.single R (fun _ => V) j
  change l (x j) ∈ S
  rw [← b.sum_repr (x j), map_sum]
  suffices ∀ i (c : R), l (c • b i) ∈ S from S.sum_mem fun i _ => this _ _
  have off (i : ι) (h : i ≠ j) (g : Γ) (hg : g ∈ π.ker) (c : R) :
      l (ρ g (c • b i)) ∈ S := by
    obtain ⟨a,ha,e⟩ := lift b ρ π hρ hπ h c
    convert S.sub_mem (hS _ (mul_mem hg ha)) (hS g hg) using 1
    funext k
    by_cases hk : k = j <;> simp [l, hk, e]
  have off' (i : ι) (h : i ≠ j) (c : R) : l (c • b i) ∈ S := by
    simpa using off i h 1 (one_mem _) c
  intro i c
  by_cases eq : i = j
  · rw [eq]
    obtain ⟨k,hk⟩ := exists_ne j
    obtain ⟨g,hg,e⟩ := lift b ρ π hρ hπ hk.symm 1
    have h := off k hk g hg c
    rw [map_smul, e, _root_.ite_eq_left rfl, one_smul, smul_add, map_add] at h
    simpa using S.sub_mem h (off' k hk c)
  · exact off' i eq c

end Shear

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

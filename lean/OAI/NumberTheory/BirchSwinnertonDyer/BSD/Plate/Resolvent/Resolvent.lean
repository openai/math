module
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Locally finite operators via large resolvent sets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


open Cardinal Filter Function Module

namespace Resolvent

variable {k V : Type} [Field k] [Uncountable k] [AddCommGroup V] [Module k V]

open scoped Cardinal


omit [Uncountable k] in
theorem countable_eigenvalues (hdim : Module.rank k V ≤ ℵ₀) (f : End k V) :
    {a | f.HasEigenvalue a}.Countable := by
  let U := {a | f.HasEigenvalue a}
  choose y hy using fun a : U => End.HasEigenvalue.exists_hasEigenvector a.property
  exact mk_le_aleph0_iff.mp
    (((f.eigenvectors_linearIndependent U y hy).cardinal_le_rank).trans hdim)

omit [Uncountable k] in
theorem countable_not_injective (hdim : Module.rank k V ≤ ℵ₀) (f : End k V) :
    {a : k | ¬ Function.Injective (f - a • (1 : End k V))}.Countable := by
  refine (countable_eigenvalues hdim f).mono fun a h => ?_
  obtain ⟨x,y,e,hxy⟩ := Function.not_injective_iff.mp h
  have eig : End.HasEigenvector f a (x-y) := by
    rw [End.hasEigenvector_iff, End.mem_eigenspace_iff]
    refine ⟨sub_eq_zero.mp ?_, sub_ne_zero.mpr hxy⟩
    change (f - a • (1 : End k V)) (x-y) = 0
    rw [map_sub, e, sub_self]
  exact End.HasUnifEigenvector.hasUnifEigenvalue eig

/-- If a fixed vector is in the image of almost all `f - a`
even applied to a given subspace, there is a finite-dimensional
invariant subspace inside it containing that vector. -/
theorem exists_finite_of_nearly_all
    (hdim : Module.rank k V ≤ ℵ₀) (f : End k V) (S : Submodule k V) (x : V)
    (h : ∀ᶠ a : k in cofinite, ∃ y ∈ S, f y - a • y = x) :
    ∃ W : Submodule k V, W ≤ S ∧ x ∈ W ∧ FiniteDimensional k W ∧ ∀ y ∈ W, f y ∈ W := by
  let s := {y ∈ (S : Set V) | ∃ a : k, f y - a • y = x}
  let P := Submodule.span k s
  have hx : x ∈ P := by
    -- If x is outside that span, project along x. Then almost every
    -- scalar is an eigenvalue of the resulting endomorphism.
    by_contra hn
    have hne : P.mkQ x ≠ 0 := by simpa using hn
    obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one k hne
    let p : End k V := LinearMap.id - (g.comp P.mkQ).smulRight x

    have hp : p x = 0 := by
      change x - g (P.mkQ x) • x = 0
      rw [hg, one_smul, sub_self]
    have he : ∀ᶠ a : k in cofinite, End.HasEigenvalue (p.comp f) a := by
      filter_upwards [h] with a ⟨y, hy, hey⟩
      have hym : y ∈ P := Submodule.subset_span ⟨hy, a, hey⟩
      have hyq : P.mkQ y = 0 := by simpa using hym
      have hyp : p y = y := by
        change y - g (P.mkQ y) • x = y
        rw [hyq, map_zero, zero_smul, sub_zero]
      suffices eig : End.HasEigenvector (p.comp f) a y by
        exact End.HasUnifEigenvector.hasUnifEigenvalue eig
      rw [End.hasEigenvector_iff, End.mem_eigenspace_iff]
      constructor
      · rw [LinearMap.comp_apply, sub_eq_iff_eq_add.mp hey, map_add, hp, map_smul, hyp, zero_add]
      · rintro rfl
        apply hn
        simp [← hey]
    have he' := (countable_eigenvalues hdim (p.comp f)).union
      ((mem_cofinite.mp he).countable)
    rw [Set.union_compl_self, Set.countable_univ_iff] at he'
    exact not_countable he'
  obtain ⟨t, ht, hx'⟩ := Submodule.mem_span_finite_of_mem_span hx
  let W := Submodule.span k (t : Set V)
  refine ⟨W, Submodule.span_le.mpr (fun _ h => (ht h).1), hx',
    Finite.span_of_finite k t.finite_toSet, ?_⟩
  have : W ≤ W.comap f := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨a, ha⟩ := (ht hy).2
    show f y ∈ W
    rw [sub_eq_iff_eq_add.mp ha]
    exact W.add_mem hx' (W.smul_mem a (Submodule.subset_span hy))
  exact fun _ h => this h


/-- On a countably generated space with cofinite resolvent set,
injectivity entails bijectivity. -/
theorem surjective_of_injective (hdim : Module.rank k V ≤ ℵ₀) (f : End k V)
    (hf : ∀ᶠ a : k in cofinite, Bijective fun x => f x - a • x) (hi : Injective f) :
    Surjective f := by
  intro x
  obtain ⟨W, -, hx, hfin, h⟩ := exists_finite_of_nearly_all hdim f ⊤ x (by
    simp only [Submodule.mem_top, true_and]
    filter_upwards [hf] with _ ha using ha.surjective x)
  let r : End k W := f.restrict fun {y} => h y
  have hr : Injective r := fun _ _ e => Subtype.ext (hi <| congrArg Subtype.val e)
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hr ⟨x, hx⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Finitely many commuting operators with cofinite resolvent set
on a countably generated space have a joint eigenvector. -/
theorem exists_joint_eigenvector [IsAlgClosed k] [Nontrivial V]
    (hdim : Module.rank k V ≤ ℵ₀) {ι : Type} (f : ι → End k V)
    (hf : ∀ i, ∀ᶠ a : k in cofinite, Bijective fun x => f i x - a • x)
    (hc : ∀ i j x, f i (f j x) = f j (f i x)) (s : Finset ι) :
    ∃ x : V, x ≠ 0 ∧ ∀ i ∈ s, ∃ b : k, f i x = b • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_ne (0 : V)
  | @insert i s hi ih =>

    obtain ⟨x, hx, hb⟩ := ih
    choose b hb using hb
    let S := ⨅ (j : ι) (hj : j ∈ s), (f j).eigenspace (b j hj)
    obtain ⟨W, hS, hxw, hfin, h⟩ := exists_finite_of_nearly_all hdim (f i) S x (by
      filter_upwards [hf i] with a ha
      obtain ⟨y, rfl⟩ := ha.surjective x
      refine ⟨y, ?_, rfl⟩
      simp only [S, Submodule.mem_iInf, End.mem_eigenspace_iff]
      intro j hj
      apply ha.injective
      dsimp only
      rw [hc i j, map_smul, ← map_smul (f j), ← map_sub, hb j hj,
        smul_sub, smul_comm (b j hj) a])
    let r : End k W := (f i).restrict fun {y} => h y
    have : Nontrivial W := ⟨⟨⟨x, hxw⟩, 0, fun e => hx (congrArg Subtype.val e)⟩⟩
    obtain ⟨a, ha⟩ := r.exists_eigenvalue
    obtain ⟨y, hy⟩ := ha.exists_hasEigenvector
    rw [End.hasEigenvector_iff, End.mem_eigenspace_iff] at hy
    refine ⟨y, fun e => hy.2 (Subtype.ext e), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨a, congrArg Subtype.val hy.1⟩
    · have := hS y.property
      simp only [S, Submodule.mem_iInf, End.mem_eigenspace_iff] at this
      exact ⟨_, this j hj⟩


/-- Eigencharacter on the span of given parameters, with some linear
extension to the whole parameter space. -/
theorem exists_eigencharacter [IsAlgClosed k] [Nontrivial V]
    (hdim : Module.rank k V ≤ ℵ₀) {W : Type*} [AddCommGroup W] [Module k W]
    (f : W →ₗ[k] End k V) {ι : Type} [_root_.Finite ι] (w : ι → W)
    (hf : ∀ i, ∀ᶠ a : k in cofinite, Bijective fun x => f (w i) x - a • x)
    (hc : ∀ u v x, f u (f v x) = f v (f u x)) :
    ∃ (x : V) (_ : x ≠ 0) (ℓ : W →ₗ[k] k),
      ∀ u ∈ Submodule.span k (Set.range w), f u x = ℓ u • x := by
  let := Fintype.ofFinite ι
  obtain ⟨x, hx, h⟩ := exists_joint_eigenvector hdim (f ∘ w) hf
    (fun i j => hc (w i) (w j)) Finset.univ
  obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one k hx
  let ℓ : W →ₗ[k] k := g.comp (f.flip x)
  refine ⟨x, hx, ℓ, fun u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨a, ha⟩ := h i (Finset.mem_univ _)
    change f (w i) x = _ at ha
    change _ = g (f (w i) x) • x
    rw [ha, map_smul, hg, smul_eq_mul, mul_one]

  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add, LinearMap.add_apply, hu, hv, map_add, add_smul]
  | smul a u _ hu =>
    rw [map_smul, LinearMap.smul_apply, hu, map_smul, smul_assoc]

end Resolvent
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

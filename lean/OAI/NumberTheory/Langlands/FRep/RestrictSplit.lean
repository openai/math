module

public import OAI.NumberTheory.Langlands.FRep.RestrictAdj
public import OAI.NumberTheory.Langlands.FRep.ScalarSimple
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Restriction and extension

* Restriction after extension gives a sum of copies.
* Restriction preserves semisimplicity.
* Extension to splitting field after restriction (finite separable extension)
  gives a sum of conjugates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {k l : Type} {G : Type*} [Field k] [Field l] [Algebra k l]
  [FiniteDimensional k l] [Group G] (X : FRep l G) (Y : FRep k G)

variable (l) in
theorem restrictScalars_baseChange :
    ((Y.baseChange l).restrictScalars k).Iso (Y.copies (Module.finrank k l)) := by
  let b := Module.finBasis k l
  let f : l ⊗[k] Y ≃ₗ[k] Fin (Module.finrank k l) → Y :=
    (TensorProduct.equivFinsuppOfBasisLeft b).trans (Finsupp.linearEquivFunOnFinite ..)
  refine ⟨Equiv.mkOf _ _ ((ResScalar.equiv k l (l ⊗[k] Y)).trans f) ?_⟩
  intro g (x : l ⊗[k] Y)
  change f ((Y.baseChange l).ρ g x) = (Y.copies _).ρ g (f x)
  induction x with
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | tmul c y =>
    funext i
    change f ((Y.baseChange l).ρ g (c ⊗ₜ[k] y)) i = Y.ρ g (f (c ⊗ₜ[k] y) i)
    have hf y : f (c ⊗ₜ[k] y) i = b.repr c i • y :=
      congrArg (fun s => s i) (TensorProduct.equivFinsuppOfBasisLeft_apply_tmul b c y)
    rw [ρ_baseChange_tmul, hf, hf, map_smul]

variable (k) in
theorem Semisimple.restrictScalars {X : FRep l G} (h : X.Semisimple) :
    (X.restrictScalars k).Semisimple := by
  refine h.induction (P := fun X => (X.restrictScalars k).Semisimple)
    (fun _ _ e => (e.restrictScalars k).semisimple.mp)
    (by rw [restrictScalars_zero]; exact semisimple_zero)
    (fun X _ hx _ ih => ?_)
  rw [restrictScalars_prod]
  refine Semisimple.prod ?_ ih
  obtain ⟨S, hS⟩ := (X.restrictScalars k).exists_simple_sub (by
    rw [dim_restrictScalars]
    exact mul_pos Module.finrank_pos hx.dim_pos)
  have hpos := hS.embeds_iff.mp ((X.restrictScalars k).embeds_sub S)
  rw [homDim_restrictScalars_right, Nat.mul_pos_iff_of_pos_left Module.finrank_pos, homDim_pos] at hpos
  obtain ⟨f, hf⟩ := hpos
  have hs := (FRep.restrictScalars_baseChange l _).semisimple.mpr (hS.semisimple.copies _)
  exact hs.of_surjective (f.restrictScalars k) (hx.surjective hf)

theorem Semisimple.of_restrictScalars [PerfectField k] {X : FRep l G}
    (h : (X.restrictScalars k).Semisimple) : X.Semisimple :=
  (h.baseChange l).of_surjective _ (X.baseChangeCounit_surjective k)

variable (k) in
theorem semisimple_restrictScalars_iff [PerfectField k] :
    (X.restrictScalars k).Semisimple ↔ X.Semisimple :=
  ⟨Semisimple.of_restrictScalars, Semisimple.restrictScalars k⟩

variable (k) (m : Type) [Field m] [Algebra k m]

/-- Diagonal semilinear map to all conjugates. -/
def conjugatesDiag : X.restrictScalars k →ₛₗ[algebraMap k m]
    pi (fun σ : l →ₐ[k] m => X.map σ.toRingHom) where
  toFun x σ := X.toMap σ.toRingHom x
  map_add' _ _ := funext fun σ => map_add (X.toMap σ.toRingHom) _ _
  map_smul' c x := funext fun σ => by
    change X.toMap σ.toRingHom (algebraMap k l c • (show X from x)) = algebraMap k m c • _
    rw [map_smulₛₗ, show σ.toRingHom (algebraMap k l c) = _ from σ.commutes c]

/-- Canonical map to the product of conjugates. -/
def conjugatesHom : ((X.restrictScalars k).baseChange m).Hom
    (pi (fun σ : l →ₐ[k] m => X.map σ.toRingHom)) := by
  have h := (X.restrictScalars k).isBC_toBaseChange m
  exact ⟨h.lift (conjugatesDiag k X m), fun g => h.ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ρ_toBaseChange,
      IsBC.lift_apply, IsBC.lift_apply]
    exact funext fun σ => (X.ρ_toMap σ.toRingHom g x).symm⟩

@[simp] theorem conjugatesHom_toBaseChange (x : X.restrictScalars k) (σ : l →ₐ[k] m) :
    X.conjugatesHom k m ((X.restrictScalars k).toBaseChange m x) σ =
    X.toMap σ.toRingHom (X.restrictScalarsEquiv k x) :=
  congrFun (((X.restrictScalars k).isBC_toBaseChange m).lift_apply (conjugatesDiag k X m) x) σ

set_option backward.isDefEq.respectTransparency.types false in
theorem conjugatesHom_surjective : Function.Surjective (X.conjugatesHom k m) := by
  classical
  let A (σ : l →ₐ[k] m) := X.map σ.toRingHom
  let S := (X.conjugatesHom k m).toLinearMap.range
  let v (σ : l →ₐ[k] m) := X.toMap σ.toRingHom
  have mem_eq {x y} (e : x = y) : y ∈ S → x ∈ S := by rw [e]; exact id
  have aux (τ : l →ₐ[k] m) (s : Finset (l →ₐ[k] m)) (hs : τ ∉ s) :
      ∃ b : (l →ₐ[k] m) → m, b τ = 1 ∧ (∀ σ ∈ s, b σ = 0) ∧
        ∀ x : X, (fun σ => b σ • v σ x) ∈ S := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, rfl, by simp, fun x =>
        ⟨(X.restrictScalars k).toBaseChange m x, funext fun σ =>
          (X.conjugatesHom_toBaseChange k m x σ).trans (one_smul _ _).symm⟩⟩
    | @insert μ s _ ih =>
      obtain ⟨hne, hts⟩ := not_or.mp (mt Finset.mem_insert.mpr hs)
      obtain ⟨b, hb, hz, hm⟩ := ih hts
      obtain ⟨c, hc⟩ : ∃ c, τ c ≠ μ c := Function.ne_iff.mp (DFunLike.coe_injective.ne hne)
      let d := (τ c - μ c)⁻¹
      refine ⟨fun σ => d * (b σ * σ c - μ c * b σ), ?_, ?_, fun x => ?_⟩
      · dsimp only
        rw [hb, one_mul, mul_one]; exact inv_mul_cancel₀ (sub_ne_zero.mpr hc)
      · intro σ hσ
        dsimp only
        rcases Finset.mem_insert.mp hσ with rfl | h
        · rw [mul_comm (b σ), sub_self, mul_zero]
        · rw [hz _ h, zero_mul, mul_zero, sub_self, mul_zero]
      · refine mem_eq ?_ (S.smul_mem d (S.sub_mem (hm (c • x)) (S.smul_mem (μ c) (hm x))))
        funext σ
        change _ = d • (b σ • v σ (c • x) - μ c • b σ • v σ x)
        rw [map_smulₛₗ, mul_smul, sub_smul, mul_smul, mul_smul]
        rfl
  intro y
  change y ∈ S
  rw [← sum_single A y]
  refine S.sum_mem fun τ _ => ?_
  refine (X.isBC_toMap τ.toRingHom).inductionOn (motive := fun z => single A τ z ∈ S) (y τ)
    (fun x => ?_) (fun _ _ h g => map_add (single A τ) _ _ ▸ S.add_mem h g)
    (fun a _ h => map_smul (single A τ) _ _ ▸ S.smul_mem a h)
  obtain ⟨b, hb, hz, hm⟩ := aux τ (Finset.univ.erase τ) (by simp)
  refine mem_eq ?_ (hm x)
  funext σ
  by_cases h : σ = τ
  · subst σ
    rw [hb, one_smul]; simp [v]
  · rw [hz σ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩), zero_smul]; simp [h]

theorem conjugatesHom_bijective (h : Fintype.card (l →ₐ[k] m) = Module.finrank k l) :
    Function.Bijective (X.conjugatesHom k m) :=
  Hom.bijective_of_surjective_of_dim _ (X.conjugatesHom_surjective k m) (by simp [h])

/-- After base change to a sufficiently large splitting field,
restriction splits canonically into conjugates. -/
def conjugatesEquiv (h : Fintype.card (l →ₐ[k] m) = Module.finrank k l) :
    ((X.restrictScalars k).baseChange m).Equiv
      (pi (fun σ : l →ₐ[k] m => X.map σ.toRingHom)) :=
  (X.conjugatesHom k m).ofBijective (X.conjugatesHom_bijective k m h)

theorem conjugatesEquiv_apply (h) (x) :
    X.conjugatesEquiv k m h x = X.conjugatesHom k m x := rfl

theorem baseChange_restrictScalars [Algebra.IsSeparable k l] [IsAlgClosed m] :
    ((X.restrictScalars k).baseChange m).Iso
      (pi (fun σ : l →ₐ[k] m => X.map σ.toRingHom)) :=
  ⟨X.conjugatesEquiv k m (AlgHom.card ..)⟩

end OAI.NumberTheory.Langlands.FRep

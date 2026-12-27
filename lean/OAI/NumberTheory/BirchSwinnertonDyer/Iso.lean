module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Etale

/-! # Computing up to isomorphism -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

open BSDSpec.Moon Coh
open BSDSpec.Abelian.Etale (constant free)
open scoped BSDSpec.Abelian BSDSpec.Abelian.Etale
open AlgebraicGeometry
open CategoryTheory.Abelian
open scoped TensorProduct

scoped instance : constant.Additive := by
  unfold constant
  infer_instance

variable {X Y Z : Scheme.{0}} {w m n : ℕ} {ℓ : Nat.Primes}

lemma pre_id (x : FinH X w m) : pre m (𝟙 X) x = x := by
  unfold Coh.pre
  rw [free.map_id]
  exact Ext.mk₀_id_comp x

lemma pre_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : FinH Z w m) :
    pre m (f ≫ g) x = pre m f (pre m g x) := by
  unfold Coh.pre
  rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀]
  exact Ext.comp_assoc_of_second_deg_zero _ _ x (zero_add _)

lemma killed (x : FinH X w m) : m • x = 0 := by
  have e : m • 𝟙 (AddCommGrpCat.of (ZMod m)) = 0 := by
    ext a
    rw [AddCommGrpCat.hom_nsmul]
    rw [AddMonoidHom.smul_apply]
    change m • (a : ZMod m) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let c := constant.obj (.of (ZMod m))
  have h : m • 𝟙 c = 0 := by
    have hm := congrArg constant.map e
    rw [Functor.map_nsmul, constant.map_id, Functor.map_zero] at hm
    exact hm
  let t : (c ⟶ c) →+ FinH X w m :=
    (Ext.precomp x _ (add_zero w)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have u : t (𝟙 c) = x := Ext.comp_mk₀_id x
  rw [← u, ← map_nsmul, h, map_zero]

local instance : Module (ZMod m) (FinH X w m) := AddCommGroup.zmodModule killed
local instance : Module ℤ_[ℓ] (FinH X w (ℓ.1^n)) := Module.compHom _ (PadicInt.toZModPow n)

lemma residue (a : ℤ_[ℓ]) (x : FinH X w (ℓ.1^n)) :
    a • x = (a.toZModPow n).val • x := by
  change a.toZModPow n • x = _
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ.1^n)), ZMod.natCast_zmod_val]

lemma reduce_residue (a : ℤ_[ℓ]) (x : FinH X w (ℓ.1^n)) (h : m ≤ n) :
    reduce (pow_dvd_pow ℓ.1 h) (a • x) = a • reduce (pow_dvd_pow ℓ.1 h) x := by
  let ϕ := ZMod.castHom (pow_dvd_pow ℓ.1 h) (ZMod (ℓ.1^m))
  have e : ϕ (a.toZModPow n) = a.toZModPow m :=
    DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) a
  rw [residue, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ.1^m)), ← map_natCast ϕ, ZMod.natCast_zmod_val, e]
  rfl

scoped instance residueModule : Module ℤ_[ℓ] (H X w ℓ) :=
  let M : Submodule ℤ_[ℓ] ((n : ℕ) → FinH X w (ℓ.1^n)) := {
    H X w ℓ with
    smul_mem' a _ hx n := (reduce_residue a _ n.le_succ).trans (congrArg (a • ·) (hx n))
  }
  M.module

lemma h_residue (a : ℤ_[ℓ]) (x : H X w ℓ) (n) :
    (a • x).val n = (a.toZModPow n).val • x.val n :=
  residue a (x.val n)

lemma pull_id (x : H X w ℓ) : pull (𝟙 X) x = x :=
  Subtype.ext (funext fun _ => pre_id _)

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : H Z w ℓ) :
    pull (f ≫ g) x = pull f (pull g x) :=
  Subtype.ext (funext fun _ => pre_comp _ _ _)

lemma pull_smul (f : X ⟶ Y) (x : H Y w ℓ) (a : ℤ_[ℓ]) :
    pull f (a • x) = a • pull f x := by
  refine Subtype.ext (funext fun n => ?_)
  change pre _ f ((a • x).val n) = _
  rw [h_residue, h_residue, map_nsmul]
  rfl

def pullEquiv (i : X ≅ Y) : H Y w ℓ ≃ₗ[ℤ_[ℓ]] H X w ℓ where
  __ := pull i.hom
  invFun := pull i.inv
  left_inv x := show pull i.inv (pull i.hom x) = x by rw [← pull_comp, Iso.inv_hom_id, pull_id]
  right_inv x := show pull i.hom (pull i.inv x) = x by rw [← pull_comp, Iso.hom_inv_id, pull_id]
  map_smul' a x := pull_smul _ x a

open BSDSpec.Trace

variable {K : Type} [Field K] [Algebra ℚ_[ℓ] ℂ]
  {V W : Rho (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)}
  {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)}

scoped instance : Algebra ℤ_[ℓ] ℂ := Algebra.compHom ℂ (algebraMap ℤ_[ℓ] ℚ_[ℓ])

lemma computes_iff : Computes f w ℓ V ↔
    ∃ e : ℂ ⊗[ℤ_[ℓ]] (H (geo f) w ℓ) ≃ₗ[ℂ] V,
      ∀ σ x, e (1 ⊗ₜ pull (galois f σ) x) = V.ρ σ (e (1 ⊗ₜ x)) := by
  refine ⟨?_, fun h => ⟨residueModule, h_residue, h⟩⟩
  rintro ⟨inst, h, e⟩
  obtain rfl : inst = residueModule :=
    Module.ext (funext fun a => funext fun x =>
      Subtype.ext (funext fun n => (h a x n).trans (h_residue a x n).symm))
  exact e

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Computes.unique
    (h : Computes f w ℓ V) (h' : Computes f w ℓ W) : V.Iso W := by
  obtain ⟨e, he⟩ := computes_iff.mp h
  obtain ⟨i, hi⟩ := computes_iff.mp h'
  refine ⟨Representation.Equiv.mk (e.symm.trans i) fun σ => LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective v
  change i (e.symm (V.ρ σ (e x))) = W.ρ σ (i (e.symm (e x)))
  rw [e.symm_apply_apply]
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    rw [← show z • (1:ℂ) = z from mul_one z, ← TensorProduct.smul_tmul']
    rw [map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
    rw [← he, e.symm_apply_apply, hi]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Computes.of_iso
    (h : Computes f w ℓ V) (i : V.Iso W) : Computes f w ℓ W := by
  obtain ⟨e, he⟩ := computes_iff.mp h
  obtain ⟨i⟩ := i
  refine computes_iff.mpr ⟨e.trans i.toLinearEquiv, fun σ x => ?_⟩
  rw [LinearEquiv.trans_apply, he]
  exact i.isIntertwining _ _ σ _

lemma transport_geo
    (h : Computes f w ℓ V) (i : geo f ≅ geo g)
    (hi : ∀ σ, i.hom ≫ galois g σ = galois f σ ≫ i.hom) : Computes g w ℓ V := by
  obtain ⟨e, he⟩ := computes_iff.mp h
  refine computes_iff.mpr
    ⟨(LinearEquiv.baseChange _ ℂ _ _ (pullEquiv i)).trans e, fun σ x => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  change e (1 ⊗ₜ pull i.hom (pull _ x)) = V.ρ σ (e (1 ⊗ₜ pull i.hom x))
  rw [← pull_comp, hi, pull_comp, he]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Computes.transport
    (h : Computes f w ℓ V) (i : X ≅ Y) (hi : i.hom ≫ g = f) : Computes g w ℓ V := by
  have hi' : i.inv ≫ f = g := (i.eq_inv_comp.mpr hi).symm
  let j : geo f ≅ geo g := {
    hom := pullback.map _ _ _ _ i.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hi]) (by simp)
    inv := pullback.map _ _ _ _ i.inv (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hi']) (by simp)
    hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.map]
    inv_hom_id := by apply pullback.hom_ext <;> simp [pullback.map]
  }
  refine transport_geo h j fun σ => ?_
  apply pullback.hom_ext <;> simp [j, galois, pullback.map]

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer

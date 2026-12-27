module

public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate

/-!
# H¹ comparison

`H1.exists_iso`: via the Weil pairing, an H¹ model
is isomorphic to the Tate module representation of the dual abelian variety
(twisted by the inverse cyclotomic character), including pullbacks.
`H1.nonempty`: existence of an H¹ model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common
open scoped RepNotation TensorProduct

variable {K : Type} [Field K]

namespace H1

open scoped RepNotation

variable {A : Points K} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] (X Y : H1 A ℓ)

lemma pair_injective : Function.Injective X.pair := fun _ b h =>
  (X.perfect _ (X.linear b)).unique h rfl

theorem compare : ∃ e : X.V ≃ₗ[ℂ] Y.V, ∀ x, Y.pair (e x) = X.pair x := by
  choose f hf using fun x => (Y.perfect _ (X.linear x)).exists
  choose g hg using fun y => (X.perfect _ (Y.linear y)).exists
  refine ⟨{ toFun := f, invFun := g, map_add' := ?_, map_smul' := ?_,
            left_inv := ?_, right_inv := ?_ }, hf⟩
  · intros; apply Y.pair_injective; simp [hf]
  · intros; apply Y.pair_injective; simp [hf]
  · intro; apply X.pair_injective; simp [hf, hg]
  · intro; apply Y.pair_injective; simp [hf, hg]

theorem iso : ∃ e : X.ρ ≃ᵣ Y.ρ, ∀ u x, e (X.pull u x) = Y.pull u (e x) := by
  obtain ⟨e, he⟩ := X.compare Y
  have : ∀ σ x, e (X.ρ σ x) = Y.ρ σ (e x) := by
    intro σ x
    apply Y.pair_injective
    rw [he]
    ext
    rw [galois, galois, he]
  refine ⟨.ofLinearEquiv e this, fun u x => Y.pair_injective ?_⟩
  change Y.pair (e _) = Y.pair (Y.pull u (e _))
  rw [he]; ext; rw [natural, natural, he]

end H1

namespace Weil

theorem transport {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] [FiniteDimensional K M] [Algebra K ℂ]
    (p : N ≃ₗ[K] Module.Dual K M) :
    ∃ e : ℂ ⊗[K] N ≃ₗ[ℂ] (M →ₗ[K] ℂ),
      ∀ z y x, e (z ⊗ₜ y) x = z * algebraMap K ℂ (p y x) := by
  let f := TensorProduct.congr (LinearEquiv.refl K ℂ) p ≪≫ₗ
    TensorProduct.comm K ℂ _ ≪≫ₗ dualTensorHomEquiv K M ℂ
  have hf (z y x) : f (z ⊗ₜ y) x = z * algebraMap K ℂ (p y x) := by
    simp [f, dualTensorHomEquiv, Algebra.smul_def, mul_comm]
  refine ⟨{ f with map_smul' := ?_ }, hf⟩
  change ∀ a x, f (a • x) = a • f x
  intro a x
  induction x with
  | add _ _ ih jh => rw [smul_add, map_add, ih, jh, map_add, smul_add]
  | tmul z x => ext; simp [TensorProduct.smul_tmul', hf, mul_assoc]

variable (G : GS K) (ℓ : Nat.Primes)

def iT : tate G.spec ℓ ≃+ G.Tp ℓ where
  toFun x := ⟨x.val, x.2.1, x.2.2⟩
  invFun x := ⟨x, x.zero', x.step'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def iV : tate G.spec ℓ →+ G.Vp ℓ :=
  (TensorProduct.mk _ _ _ 1).toAddMonoidHom.comp (iT G ℓ).toAddMonoidHom

variable [Algebra ℚ_[ℓ] ℂ]

def restrict : (G.Vp ℓ →ₗ[ℚ_[ℓ]] ℂ) →ₗ[ℂ] tate G.spec ℓ →+ ℂ where
  toFun f := f.toAddMonoidHom.comp (iV G ℓ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_linear (f) : IsLinear (restrict G ℓ f) := by
  intro a x y h
  have he : iT G ℓ y = a • iT G ℓ x := Tate.ext h
  change f (1 ⊗ₜ iT G ℓ y) = _ * f (1 ⊗ₜ iT G ℓ x)
  rw [he, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (A := ℚ_[ℓ]),
    map_smul, Algebra.smul_def]
  rfl

lemma restrict_perfect (f : tate G.spec ℓ →+ ℂ) (hf : IsLinear f) :
    ∃! v, restrict G ℓ v = f := by
  let := Module.compHom ℂ (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] ℂ := by
    refine ⟨fun a b c => ?_⟩
    change ((a : ℚ_[ℓ]) * b) • c = (a : ℚ_[ℓ]) • (b • c)
    rw [mul_smul]
  let F : G.Tp ℓ →ₗ[ℤ_[ℓ]] ℂ :=
    { f.comp (iT G ℓ).symm.toAddMonoidHom with
      map_smul' := fun a x =>
        (hf a ((iT G ℓ).symm x) ((iT G ℓ).symm (a • x)) (fun _ => rfl)).trans
          (Algebra.smul_def (a : ℚ_[ℓ]) _).symm }
  refine ⟨F.liftBaseChange ℚ_[ℓ], ?_, ?_⟩
  · ext x
    change F.liftBaseChange ℚ_[ℓ] (1 ⊗ₜ iT G ℓ x) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  · intro v hv
    ext x
    change v (1 ⊗ₜ x) = F.liftBaseChange ℚ_[ℓ] (1 ⊗ₜ x)
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact DFunLike.congr_fun hv ((iT G ℓ).symm x)

omit [Algebra ℚ_[ℓ] ℂ] in
lemma iV_act (σ : GalAbs K) (x) :
    iV G ℓ (onTate (G.spec.act σ) x) = G.ρV ℓ σ (iV G ℓ x) :=
  (GS.ρV_tmul ℓ σ 1 (iT G ℓ x)).symm

omit [Algebra ℚ_[ℓ] ℂ] in
lemma iV_map (u : G.spec.Hom G.spec) (x) :
    iV G ℓ (onTate (u.app _) x) = (Points.homEquiv G G u).onVp ℓ (iV G ℓ x) :=
  (GS.onVp_tmul ℓ (Points.homEquiv G G u) 1 (iT G ℓ x)).symm

end Weil

variable [CharZero K]

def invCyc (K : Type) [Field K] [CharZero K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    GalAbs K →* ℂ where
  toFun σ := algebraMap ℚ_[ℓ] ℂ (algebraMap ℤ_[ℓ] ℚ_[ℓ] (cyc K ℓ (σ⁻¹)).val)
  map_one' := by simp
  map_mul' := by intros; rw [mul_inv_rev, map_mul, Units.val_mul, map_mul, map_mul, mul_comm]

variable (A : AV K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

namespace Weil

open GS

theorem pairing :
    ∃ e : A.dual.VpC ℓ ≃ₗ[ℂ] (A.Vp ℓ →ₗ[ℚ_[ℓ]] ℂ),
      (∀ σ y x, e (((A.dual.ρVC ℓ).twist (invCyc K ℓ)) σ y) x =
        e y (A.ρV ℓ (σ⁻¹) x)) ∧
      (∀ (u : A.Hom A) y x, e ((AV.dualHom u).onVpC ℓ y) x =
        e y (u.onVp ℓ x)) := by
  obtain ⟨g, hg⟩ := Gm.exists_gen K ℓ
  let ι := (Gm.genV hg).symm
  let p : A.dual.Vp ℓ ≃ₗ[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (A.Vp ℓ) :=
    A.weilVEquiv ℓ ≪≫ₗ LinearEquiv.arrowCongr (.refl _ _) ι
  obtain ⟨e, he⟩ := transport p
  change ∀ z y x, e (z ⊗ₜ y) x = z * algebraMap ℚ_[ℓ] ℂ (ι (A.weilV ℓ y x)) at he
  refine ⟨e, ?_, ?_⟩
  · intro σ y x
    induction y using _root_.TensorProduct.inductionOn with
    | add _ _ ih jh => simp only [map_add, LinearMap.add_apply, ih, jh]
    | tmul z y =>
      have h := A.weilV_gal ℓ σ⁻¹ (A.dual.ρV ℓ σ y) x
      rw [Representation.inv_self_apply, Gm.ρV_cyc] at h
      rw [Representation.twist_apply, LinearMap.smul_apply, GS.ρVC_tmul,
        map_smul, LinearMap.smul_apply, he, he, h, map_smul, smul_eq_mul,
        smul_eq_mul, map_mul]
      exact mul_left_comm _ _ _
  · intro u y x
    induction y using _root_.TensorProduct.inductionOn with
    | add _ _ ih jh => simp only [map_add, LinearMap.add_apply, ih, jh]
    | tmul z y =>
      rw [GS.onVpC_tmul, he, he, AV.weilV_adj]

@[instance_reducible]
def model : H1 A.spec ℓ where
  V := A.dual.VpC ℓ
  ρ := (A.dual.ρVC ℓ).twist (invCyc K ℓ)
  pull u := (AV.dualHom (A := A) (B := A)
    (Points.homEquiv _ _ u)).onVpC ℓ
  pair := restrict A.toGS ℓ ∘ₗ (pairing A ℓ).choose.toLinearMap
  linear _ := restrict_linear _ _ _
  perfect f hf := by
    let e := (pairing A ℓ).choose
    change ∃! y, restrict _ _ (e y) = f
    obtain ⟨x,hx,hu⟩ := restrict_perfect _ _ f hf
    refine ⟨e.symm x, by simpa using hx, fun y hy => e.injective ?_⟩
    rw [e.apply_symm_apply]
    exact hu _ hy
  galois σ v x := by
    let e := (pairing A ℓ).choose
    change e _ (iV A.toGS ℓ x) = e v (iV A.toGS ℓ (onTate _ x))
    rw [iV_act]
    exact (pairing A ℓ).choose_spec.1 σ v _
  natural u v x := by
    let e := (pairing A ℓ).choose
    change e _ (iV A.toGS ℓ x) = e v (iV A.toGS ℓ (onTate _ x))
    rw [iV_map]
    exact (pairing A ℓ).choose_spec.2 _ v _

end Weil

theorem H1.nonempty : Nonempty (H1 A.spec ℓ) :=
  ⟨Weil.model A ℓ⟩

theorem H1.exists_iso (H : H1 A.spec ℓ) :
    ∃ e : H.ρ ≃ᵣ (A.dual.ρVC ℓ).twist (invCyc K ℓ),
      ∀ (u : A.Hom A) x, e (H.pull ((Points.homEquiv _ _).symm u) x) =
        (AV.dualHom u).onVpC ℓ (e x) := by
  obtain ⟨e,he⟩ := H.iso (Weil.model A ℓ)
  exact ⟨e, fun u x => he ((Points.homEquiv _ _).symm u) x⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

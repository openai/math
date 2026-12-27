module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-!
# Comparison: projected factors and rank

* `action_eq`, `projRank_eq` on points
* `H1.exists_range` for pullback on H¹
* `H1.exists_dual_range` for homology
* `isProj_iff`, `projectionOk` for Euler products
-/
set_option autoImplicit false
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.Common CategoryTheory
open scoped TensorProduct RepNotation

/-! ## Points -/

section
variable {R S : Type} [CommRing R] [CommRing S] (X : GS R)

lemma action_eq (f : R →+* S) (b : X.spec.Coeff) :
    X.spec.action f b = X.ptAction ℂ f (coeffEquiv _ b) := by
  induction b using _root_.TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]
  | tmul x u =>
    rw [Points.action, LinearMap.liftBaseChange_tmul, coeffEquiv_tmul]
    ext P
    exact (GS.ptAction_tmul_tmul f (endEquiv _ u) x 1 P).symm

end

lemma projRank_eq {K : Type} [Field K] (A : AV K) (b : A.spec.Coeff) :
    projRank A.spec b = A.projRank (coeffEquiv _ b) := by
  rw [projRank, action_eq]
  rfl

/-! ## Restrictions of equivariant representations -/

namespace Restricted
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {f : Module.End ℂ V}
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

lemma unique {ρ : G → Module.End ℂ V} {r s : Representation ℂ G (LinearMap.range f)}
    (hr : Restricted ρ r) (hs : Restricted ρ s) : r = s := by
  ext g x
  exact (hr g x).trans (hs g x).symm

lemma transfer {k : Module.End ℂ W} {s : Representation ℂ G (LinearMap.range k)}
    (hs : Restricted σ s) (e : ρ ≃ᵣ σ) (he : ∀ x, e (f x) = k (e x)) :
    ∃ r : Representation ℂ G (LinearMap.range f), Restricted ρ r ∧ Nonempty (r ≃ᵣ s) := by
  let i := rangeCongr e.toLinearEquiv he
  let r : Representation ℂ G (LinearMap.range f) :=
    (i.symm.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp s
  have h (g) (x) : i (r g x) = s g (i x) := i.apply_symm_apply _
  refine ⟨r, ?_, ⟨.ofLinearEquiv i h⟩⟩
  intro g x
  apply e.injective
  change _ = e (ρ g x)
  rw [e.comm]
  exact (congrArg Subtype.val (h g x)).trans (hs g _)

end Restricted

/-! ## H¹ -/

variable {K : Type} [Field K]

namespace H1

variable {X : Points K} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {H : H1 X ℓ}

lemma Pullback.tmul {p} (hp : H.Pullback p) (z : ℂ) (f : End X) :
    p (z ⊗ₜ f) = z • H.pull f := by
  rw [← hp, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma Pullback.unique {p q} (hp : H.Pullback p) (hq : H.Pullback q) : p = q := by
  apply LinearMap.ext
  intro b
  induction b using _root_.TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | tmul => rw [hp.tmul, hq.tmul]

variable [CharZero K] (A : AV K) (H : H1 A.spec ℓ)

/-- Comparison of pullback with the dual action. -/
lemma via_dual :
    ∃ p, H.Pullback p ∧
    ∃ e : H.ρ ≃ᵣ (A.dual.ρVC ℓ).twist (invCyc K ℓ), ∀ b x,
      e (p b x) = A.dual.actVpC ℓ (A.dualCoeff (coeffEquiv _ b)) (e x) := by
  obtain ⟨e, he⟩ := H.exists_iso A ℓ
  let p := e.symm.toLinearEquiv.conj.toLinearMap ∘ₗ (A.dual.actVpC ℓ).toLinearMap ∘ₗ
    A.dualCoeff ∘ₗ (coeffEquiv A.toGS).toLinearMap
  have hp b x : e (p b x) = A.dual.actVpC ℓ (A.dualCoeff (coeffEquiv _ b)) (e x) :=
    e.apply_symm_apply _

  refine ⟨p, ?_, e, hp⟩
  intro f
  ext x
  apply e.injective
  change e (p (1 ⊗ₜ f) x) = _
  rw [hp, coeffEquiv_tmul, AV.dualCoeff, endMap_tmul, AV.dualAddHom_apply, GS.actVpC_tmul,
    one_smul]
  exact (he (endEquiv _ f) x).symm

lemma exists_range (b : A.spec.Coeff) :
    ∃ p, H.Pullback p ∧
      ∃ r : Representation ℂ (Galois K) (LinearMap.range (p b)), Restricted H.ρ r ∧
        Nonempty (r ≃ᵣ (A.dual.projρVC ℓ (A.dualCoeff (coeffEquiv _ b))).twist (invCyc K ℓ)) := by
  obtain ⟨p,hp,e,he⟩ := H.via_dual A
  exact ⟨p,hp, Restricted.transfer (fun _ _ => rfl) e (he b)⟩

/-! ## Homology -/

/-- Evaluation pairing, on unextended endomorphisms. -/
lemma eval_aux :
    ∃ e : A.ρVC ℓ ≃ᵣ H.ρ.dual, ∀ f : End A.spec, ∀ x,
      e ((endEquiv _ f).onVpC ℓ x) = (H.pull f).dualMap (e x) := by
  obtain ⟨i,hi⟩ := H.exists_iso A ℓ
  obtain ⟨j,hj,hp⟩ := Weil.pairing A ℓ
  let e := Module.evalEquiv ℂ (A.VpC ℓ) ≪≫ₗ (i.toLinearEquiv ≪≫ₗ j ≪≫ₗ
    LinearMap.liftBaseChangeEquiv ℂ).dualMap
  have he z x y : e (z ⊗ₜ x) y = z • j (i y) x :=
    LinearMap.liftBaseChange_tmul ℂ _ _ _
  have he₁ σ x : e (A.ρVC ℓ σ x) = H.ρ.dual σ (e x) := by
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]
    | tmul z x =>
      ext y
      change _ = e (z ⊗ₜ x) (H.ρ (σ⁻¹) y)
      rw [GS.ρVC_tmul, he, he, i.comm, hj, inv_inv]
  refine ⟨.ofLinearEquiv e he₁, fun f x => ?_⟩
  change e _ = (H.pull f).dualMap (e x)
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]
  | tmul z x =>
    ext y
    have hi' := hi (endEquiv _ f) y
    change i (H.pull f y) = _ at hi'
    rw [LinearMap.dualMap_apply, GS.onVpC_tmul, he, he, hi', hp]

lemma dual_equiv {p} (hp : H.Pullback p) :
    ∃ e : H.ρ.dual ≃ᵣ A.ρVC ℓ, ∀ b x,
      e ((p b).dualMap x) = A.actVpC ℓ (coeffEquiv _ b) (e x) := by
  obtain ⟨e,he⟩ := H.eval_aux A
  have he' b x : e (A.actVpC ℓ (coeffEquiv _ b) x) = (p b).dualMap (e x) := by
    induction b using _root_.TensorProduct.inductionOn with
    | add c d h k =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, h, k, map_add]
      ext; simp [LinearMap.dualMap_apply]
    | tmul z f =>
      rw [coeffEquiv_tmul, GS.actVpC_tmul, LinearMap.smul_apply, map_smul, he, hp.tmul]
      ext; simp [LinearMap.dualMap_apply]
  refine ⟨e.symm, fun b x => e.injective ?_⟩
  change e _ = e _
  rw [e.apply_symm_apply, he', e.apply_symm_apply]

lemma exists_dual_range (b : A.spec.Coeff) :
    ∃ p, H.Pullback p ∧
      ∃ r : Representation ℂ (Galois K) (LinearMap.range (p b).dualMap),
        Restricted H.ρ.dual r ∧ Nonempty (r ≃ᵣ A.projρVC ℓ (coeffEquiv _ b)) := by
  obtain ⟨p,hp,-⟩ := H.via_dual A
  obtain ⟨e,he⟩ := H.dual_equiv A hp
  exact ⟨p, hp, Restricted.transfer (fun _ _ => rfl) e (he b)⟩

end H1

/-! ## Euler products -/

open BSD

variable [NumberField K] [Places K] (A : AV K)

lemma isProj_iff (b : A.spec.Coeff) (hb : IsIdempotentElem b) (D : EulerProduct K) :
    IsProj A.spec b D ↔ D = ofCovariant (A.projEuler (coeffEquiv _ b)) := by
  have hf := fun (v : FPlace K) => A.eulerCompatible.proj_eq_frobPoly (hb.map (coeffEquiv _)) v
  constructor
  · intro h
    funext v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    rw [show FPlace.equivPrime v = v.toPrime from rfl]
    obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
    let := padicComplex ℓ
    obtain ⟨H⟩ := H1.nonempty A ℓ
    obtain ⟨p,hp,r,hr,⟨e⟩⟩ := H.exists_dual_range A b
    obtain ⟨p',hp',r',P,hr',hP,hD⟩ := h _ _ (mt (dvd_q_iff v ℓ).mp hℓ) H
    obtain rfl := hp.unique hp'
    obtain rfl := hr.unique hr'
    rw [hD, ofCovariant_apply, hf v ℓ hℓ, Prolong.q_eq, (isFactor_iff ..).mp hP,
      frobPoly_equiv true e]
  · rintro rfl v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    intro ℓ _ hℓ H
    obtain ⟨p,hp,r,hr,⟨e⟩⟩ := H.exists_dual_range A b
    refine ⟨p,hp,r,_,hr,(isFactor_iff v r _).mpr rfl,?_⟩
    rw [show FPlace.equivPrime v = v.toPrime from rfl, ofCovariant_apply, Prolong.q_eq,
      hf v ℓ (mt (dvd_q_iff v ℓ).mpr hℓ), frobPoly_equiv true e]

lemma projectionOk (b : A.spec.Coeff) (hb : IsIdempotentElem b) :
    ProjectionOk A.spec b := by
  simp only [ProjectionOk, isProj_iff A b hb]
  refine ⟨A.spec_isAV.eulerOk, existsUnique_eq, ?_⟩
  rintro _ rfl
  exact converges_ofCovariant _ (A.eulerCompatible.proj_good (hb.map _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

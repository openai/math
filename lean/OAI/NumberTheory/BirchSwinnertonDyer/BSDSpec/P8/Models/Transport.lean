module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank

/-!
# Transporting projected spaces and multiplicities

For the Euler product we adapt `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Impl.map_tensor_frobPoly`
and `twistEuler_one_map`, now with the projector.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD BSD.Common
open scoped RepNotation TensorProduct

variable {K F : Type} [Field K] [NumberField K] [Places K]
variable [Field F] [NumberField F] [Algebra K F] [IsGalois K F]

@[expose] public def moveCoeff {L M : Type} [Field L] [Field M] {U : Type*} [Ring U]
    (σ : L →+* M) : L ⊗[ℤ] U →ₐ[ℤ] M ⊗[ℤ] U :=
  Algebra.TensorProduct.map σ.toIntAlgHom (.id _ _)

variable {G : Type} [Group G]
variable {L M : Type} [Field L] [Field M] [c : Algebra L M]

section

lemma move_range
    {X Y : Type} [AddCommGroup X] [Module L X] [AddCommGroup Y] [Module M Y]
    {ρ : Representation L G X} {τ : Representation M G Y}
    {f : Module.End L X} {g : Module.End M Y} {hf hg}
    (e : ρ.baseChange M ≃ᵣ τ)
    (h : ∀ b : M, ∀ x, g (e (b ⊗ₜ x)) = e (b ⊗ₜ f x)) :
    Nonempty ((rangeRep ρ f hf).baseChange M ≃ᵣ rangeRep τ g hg) := by
  let j := e.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.range f).subtype.baseChange M
  have hr : LinearMap.range j = LinearMap.range g := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      induction z with
      | add _ _ h h' => rw [map_add]; exact add_mem h h'
      | tmul b x =>
        obtain ⟨_,y,rfl⟩ := x
        exact ⟨_, h b y⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective y
      change g (e z) ∈ _
      induction z with
      | add _ _ h h' => rw [map_add, map_add]; exact add_mem h h'
      | tmul b x => exact ⟨b ⊗ₜ f.rangeRestrict x, (h b x).symm⟩
  have hi : Function.Injective j := e.toLinearEquiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.range f).subtype Subtype.val_injective)
  refine ⟨Representation.Equiv.ofLinearEquiv
    (LinearEquiv.ofInjective j hi ≪≫ₗ LinearEquiv.ofEq _ _ hr) (fun s z => ?_)⟩
  induction z with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul b x => exact Subtype.ext (e.comm s (b ⊗ₜ x.val))

variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
variable [a : Algebra R L] [b : Algebra R M]
variable {U : Type*} [Ring U]

variable (L) in
structure Action (ρ : Representation R G X) (t : U → X → X) where
  act : L ⊗[ℤ] U →ₗ[L] Module.End L (L ⊗[R] X)
  formula (a b : L) (u : U) (x : X) : act (a ⊗ₜ u) (b ⊗ₜ x) = (a * b) ⊗ₜ t u x
  comm (e g x) :
    act e ((ρ.baseChange L) g x) = (ρ.baseChange L) g (act e x)

variable {t : U → X → X}
variable {ρ : Representation R G X} (A : Action L ρ t) (B : Action M ρ t)

abbrev Action.space (e : L ⊗[ℤ] U) := LinearMap.range (A.act e)

def Action.rep (e : L ⊗[ℤ] U) : Representation L G (A.space e) :=
  rangeRep _ _ (A.comm e)

lemma move_rep [IsScalarTower R L M] (e : L ⊗[ℤ] U) :
    Nonempty ((A.rep e).baseChange M ≃ᵣ B.rep (moveCoeff (algebraMap L M) e)) := by
  apply move_range (ρ.baseChangeBaseChange L M)
  intro z x
  induction x with
  | add _ _ h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | tmul w x =>
    rw [Representation.baseChangeBaseChange_tmul]
    induction e with
    | add _ _ h h' =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, h, h']
    | tmul p u =>
      change B.act (algebraMap L M p ⊗ₜ u) _ = _
      rw [B.formula, A.formula, Representation.baseChangeBaseChange_tmul, mul_smul,
        ← Algebra.smul_def p (w • z)]

variable {T S : Type}
variable [AddCommGroup T] [Module L T] [FiniteDimensional L T]
variable [AddCommGroup S] [Module M S] [FiniteDimensional M S]

variable {V W : Type}
variable [AddCommGroup V] [Module L V] [FiniteDimensional L V]
variable [AddCommGroup W] [Module M W] [FiniteDimensional M W]

lemma move_mult_aux (α : Representation L G V) (β : Representation M G W)
    (ht : Nonempty (α.baseChange M ≃ᵣ β))
    [Finite G] [CharZero L] [CharZero M]
    (τ : Representation L G T) (σ : Representation M G S)
    (h : ∀ g, σ.character g = algebraMap L M (τ.character g)) :
    Module.finrank M (σ →ᵣ β) = Module.finrank L (τ →ᵣ α) := by
  let := Fintype.ofFinite G
  have he := Representation.character_eq_iff.mpr ht
  apply Nat.cast_injective (R := M)
  rw [← map_natCast (algebraMap L M) (Module.finrank L _), ← σ.character_hom_dim,
    ← τ.character_hom_dim, ← he]
  simp only [Representation.character_baseChange, h, map_mul, map_sum, map_inv₀, map_natCast]

variable (v : FPlace K) (π : GalAbs K →* G)
variable {δ : Representation R (GalAbs K) X}

def factor (α : Representation L (GalAbs K) V) (τ : Representation L G T) : Polynomial L :=
  frobPoly (V := V ⊗[L] T) true (α.tprod (τ.pull π)) v

lemma factor_aux (α : Representation L (GalAbs K) V) (β : Representation M (GalAbs K) W)
    (ht : Nonempty (α.baseChange M ≃ᵣ β)) [Finite G] [CharZero M]
    (τ : Representation L G T) (σ : Representation M G S)
    (h : ∀ g, σ.character g = algebraMap L M (τ.character g)) :
    (factor v π α τ).map (algebraMap L M) = factor v π β σ := by
  have he : (τ.baseChange M).character = σ.character := by
    ext g
    rw [Representation.character_baseChange, h]
  obtain ⟨e⟩ := Representation.character_eq_iff.mp he
  obtain ⟨i⟩ := ht
  unfold factor
  rw [← frobPoly_baseChange]
  refine frobPoly_equiv true ?_ v
  exact (Representation.baseChangeTprod M _ _).trans
    (i.tensorEquiv (e.pullEquiv π))

lemma move_mult (hc : ∀ x, algebraMap R M x = algebraMap L M (algebraMap R L x)) [Module.Finite R X]
    [Finite G] [CharZero L] [CharZero M]
    (τ : Representation L G T) (σ : Representation M G S)
    (h : ∀ g, σ.character g = algebraMap L M (τ.character g)) (e : L ⊗[ℤ] U) :
    Module.finrank M (σ →ᵣ B.rep (moveCoeff (algebraMap L M) e)) =
      Module.finrank L (τ →ᵣ A.rep e) := by
  have := IsScalarTower.of_algebraMap_eq hc
  exact move_mult_aux (V := A.space e) (W := B.space _) _ _ (move_rep A B e) τ σ h

def Action.factor (A : Action L δ t) (e : L ⊗[ℤ] U) (τ : Representation L G T) : Polynomial L :=
  Models.factor (V := A.space e) v π (A.rep e) τ

lemma move_factor (A : Action L δ t) (B : Action M δ t)
    (hc : ∀ x, algebraMap R M x = algebraMap L M (algebraMap R L x))
    [Module.Finite R X] [Finite G] [CharZero M]
    (τ : Representation L G T) (σ : Representation M G S)
    (h : ∀ g, σ.character g = algebraMap L M (τ.character g)) (e : L ⊗[ℤ] U) :
    (A.factor v π e τ).map (algebraMap L M) =
      B.factor v π (moveCoeff (algebraMap L M) e) σ := by
  have := IsScalarTower.of_algebraMap_eq hc
  exact factor_aux v π _ _ (move_rep A B e) τ σ h
end

variable (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS)
variable {T S : Type}
variable [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
variable [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
variable (τ : Representation ℂ Gal(F/K) T) (σ : Representation ℂ Gal(F/K) S)

variable (F) in
def points :
    Action ℂ (Representation.ofDistribMulAction ℤ Gal(F/K) (A.pts F))
      (fun u : End A.toGS => fun x => (forgetEnd u).app _ x) where
  act := (A.ptAction ℂ (algebraMap K F)).toLinearMap
  formula a b u x := GS.ptAction_tmul_tmul _ u a b x
  comm := A.ptAction_comm F

variable (p : ℂ →+* ℂ)
omit [Places K] [IsGalois K F] in
public theorem move_multiplicity (h : ∀ g, σ.character g = p (τ.character g)) :
    A.twistMultiplicity (moveCoeff p e) σ = A.twistMultiplicity e τ := by
  have : Module.Finite ℤ (A.pts F) := A.fg _
  refine move_mult (c := p.toAlgebra) (points F A) (points F A) ?_ τ σ h e
  intro x
  exact (map_intCast p x).symm

def localAct (ℓ : Nat.Primes) [i : Algebra ℚ_[ℓ] ℂ] :
    Action ℂ (A.dual.ρV ℓ)
      (fun u : End A.toGS => fun x => (A.dualAddHom A (forgetEnd u)).onVp ℓ x) where
  act := (A.dual.actVpC ℓ).toLinearMap ∘ₗ A.dualCoeff
  formula a b u x := by
    change A.dual.actVpC ℓ (A.dualCoeff (a ⊗ₜ u)) (b ⊗ₜ x) = _
    rw [AV.dualCoeff, endMap_tmul, GS.actVpC_tmul, LinearMap.smul_apply, GS.onVpC_tmul,
        TensorProduct.smul_tmul']
    rfl
  comm e := GS.actVpC_comm ℓ (A.dualCoeff e)

variable (v : FPlace K) (r : F →ₐ[K] AlgebraicClosure K)

lemma eq_factor (he : IsIdempotentElem e) [i : Algebra ℚ_[auxPrime v] ℂ] :
    A.twistEuler e (τ.pull (GalAbs.quotient r).toMonoidHom) v =
      (localAct A (auxPrime v)).factor v (GalAbs.quotient r).toMonoidHom e τ :=
  A.twistEuler_eq_frobPoly he (openKer_pull_quotient τ r) v _ (auxPrime_ne v)

public theorem move_euler (he : IsIdempotentElem e)
    (h : ∀ g, σ.character g = p (τ.character g)) :
    (A.twistEuler e (τ.pull (GalAbs.quotient r).toMonoidHom) v).map p =
      A.twistEuler (moveCoeff p e) (σ.pull (GalAbs.quotient r).toMonoidHom) v := by
  let a := padicComplex (auxPrime v)
  let b := (p.comp (algebraMap ℚ_[auxPrime v] ℂ)).toAlgebra
  rw [eq_factor A e τ v r he (i := a), eq_factor A _ σ v r (he.map _) (i := b)]
  exact move_factor (a := a) (b := b) (c := p.toAlgebra) v _
    (localAct A _ (i := a)) (localAct A _ (i := b)) (fun _ => rfl) τ σ h e

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models

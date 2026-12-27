module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv

/-!
# Transposing a projected equivalence

For the column trick over Tate modules. Working without trivializing the cyclotomic
line, take Hom into a representation `δ`. Also the restriction-of-duality lemma
used for the column trick on points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Column

open scoped RepNotation TensorProduct

variable {k V W D : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W] [AddCommGroup D] [Module k D]
variable {Γ : Type*} [Group Γ]

/-- Given adjoint projections, restrict duality to projected parts. -/
def pairing {e : Module.End k V} (he : IsIdempotentElem e)
    (e' : Module.End k W) (p : W ≃ₗ[k] (V →ₗ[k] D)) (hp : ∀ y x, p (e' y) x = p y (e x)) :
    LinearMap.range e' ≃ₗ[k] (LinearMap.range e →ₗ[k] D) :=
  splitRange (fun y => (p y).comp (LinearMap.range e).subtype)
    (p.symm.toLinearMap ∘ₗ e.rangeRestrict.lcomp k D)
    (by
      intro f
      ext x
      simp
      congr 1
      ext
      exact (LinearMap.IsIdempotentElem.mem_range_iff he).mp x.property)
    (by
      intro y
      apply p.injective
      ext x
      simp [hp])

variable (ρ : Representation k Γ V) (σ : Representation k Γ W) (δ : Representation k Γ D)

/-- Hom into `δ` is contravariant. -/
def pre (e : ρ ≃ᵣ σ) : σ.linHom δ ≃ᵣ ρ.linHom δ :=
  .ofLinearEquiv (e.symm.toLinearEquiv.arrowCongr (.refl k D)) fun g f =>
    LinearMap.ext fun x => congrArg (fun z => δ g (f z)) (e.comm g⁻¹ x).symm

def uncurry : ρ.linHom (σ.linHom δ) ≃ᵣ (ρ.tprod σ).linHom δ :=
  .ofLinearEquiv (TensorProduct.lift.equiv _ _ _ _) fun _ _ =>
    TensorProduct.ext' fun _ _ => rfl

variable [FiniteDimensional k V]

def bidual : ρ ≃ᵣ ρ.dual.dual :=
  .ofLinearEquiv (Module.evalEquiv k V) fun g x => LinearMap.ext fun y =>
    congrArg (fun h => y (ρ h x)) (inv_inv g).symm

/-- `φ ⊗ x` becomes postcomposition with `φ` followed by evaluation at `x`.
Via ordinary currying and the tensor-Hom identity, equivariantly. -/
def interchange : (σ.linHom δ).tprod ρ ≃ᵣ (ρ.linHom σ).linHom δ :=
  Representation.TensorProduct.comm _ _
    |>.trans ((bidual ρ).tensorEquiv (.refl _))
    |>.trans (.dualTensorHom ρ.dual _)
    |>.trans (uncurry ρ.dual σ δ)
    |>.trans (pre (V := Module.Dual k V ⊗[k] W) (ρ.dual.tprod σ) (ρ.linHom σ) δ
      (.dualTensorHom ρ σ)).symm

variable {W' Y Y' : Type*} [AddCommGroup W'] [Module k W']
  [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
  (σ' : Representation k Γ W') (π : Representation k Γ Y) (π' : Representation k Γ Y')

theorem transpose
    (u : Nonempty (σ' ≃ᵣ σ.linHom δ))
    (v : Nonempty (π' ≃ᵣ π.linHom δ))
    (w : Nonempty (π ≃ᵣ ρ.linHom σ)) :
    Nonempty (σ'.tprod ρ ≃ᵣ π') := by
  rcases u with ⟨u⟩
  rcases v with ⟨v⟩
  rcases w with ⟨w⟩
  exact ⟨u.tensorEquiv (.refl ρ)
    |>.trans (interchange ρ σ δ)
    |>.trans (pre (W := V →ₗ[k] W) π (ρ.linHom σ) δ w)
    |>.trans v.symm⟩

end Column
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

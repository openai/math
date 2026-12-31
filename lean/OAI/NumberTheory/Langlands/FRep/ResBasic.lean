module

public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.FRep.FRepOp
public import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Restriction calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
  (X Y : FRep k (AbsGal K)) (f : ClosureHom K L)

@[simp]
theorem galRes_id : X.galRes (.id K) = X := by
  have : (ClosureHom.id K).galMap.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext ClosureHom.id_galMap_apply
  rw [galRes, this]
  rfl

theorem galRes_galRes (g : ClosureHom L M) :
    (X.galRes f).galRes g = X.galRes (g.comp f) := by
  have : (g.comp f).galMap.toMonoidHom = f.galMap.toMonoidHom.comp g.galMap.toMonoidHom :=
    MonoidHom.ext (ClosureHom.comp_galMap_apply g f)
  rw [galRes, galRes, galRes, this]
  rfl

theorem galRes_prod : (X.prod Y).galRes f = (X.galRes f).prod (Y.galRes f) := rfl

theorem galRes_tensor : (X.tensor Y).galRes f = (X.galRes f).tensor (Y.galRes f) := rfl

theorem galRes_dual : X.dual.galRes f = (X.galRes f).dual := comp_dual ..

theorem Iso.galRes {X Y : FRep k (AbsGal K)} (e : X.Iso Y) :
    (X.galRes f).Iso (Y.galRes f) := e.comp _

theorem galRes_auto (σ : AbsGal K) : (X.galRes (.auto σ)).Iso X := by
  let e := LinearEquiv.ofBijective (X.ρ σ) ((Module.End.isUnit_iff _).mp
    ((Group.isUnit σ).map X.ρ))
  refine ⟨Equiv.mkOf _ _ e ?_⟩
  intro g x
  rw [ρ_galRes, ClosureHom.auto_galMap_apply]
  change X.ρ σ (X.ρ _ x) = X.ρ g (X.ρ σ x)
  rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
    map_mul, Module.End.mul_apply]

theorem galRes_iso_of_base {f g : ClosureHom K L} (h : f.base = g.base) :
    (X.galRes f).Iso (X.galRes g) := by
  obtain ⟨σ, rfl⟩ := f.exists_auto g h
  rw [← galRes_galRes]
  exact (X.galRes_auto σ).symm.galRes f

theorem galRes_iso_of_square {J : Type} [Field J]
    (f : ClosureHom K L) (g : ClosureHom K J)
    (f' : ClosureHom L M) (g' : ClosureHom J M)
    (h : f'.base.comp f.base = g'.base.comp g.base) :
    ((X.galRes f).galRes f').Iso ((X.galRes g).galRes g') := by
  rw [galRes_galRes, galRes_galRes]
  exact X.galRes_iso_of_base h

theorem IsContinuous.galRes [TopologicalSpace k] {X : FRep k (AbsGal K)}
    (h : X.IsContinuous) : (X.galRes f).IsContinuous :=
  h.comp _ f.galMap.continuous

end OAI.NumberTheory.Langlands.FRep

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Kunneth
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Deriv
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale
import all OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import all OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.AdicPurity

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable [EtLineLocalSurj] [EtLocalBC.{0}] [Finiteness]
variable {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]

public theorem smooth_cross (hl : (ℓ : k) ≠ 0)
    {X Y Z : SchFT k} {f : Z ⟶ X} {g : Z ⟶ Y} [Smooth X.π] [Smooth Y.π]
    (sq : IsPullback f.hom g.hom X.π Y.π) :
    Function.Bijective ((etaleQ k ℓ).cross f g) :=
  etaleQ.bijective_cross f g (smooth_kunneth hl sq.flip
    (Finiteness.smooth Y.π hl) (Finiteness.smooth X.π hl))


public theorem etTheory (hl : (ℓ : k) ≠ 0) : Hopf.Theory (etaleQ k ℓ) where
  toLaw := etaleQ.law ℓ _
  h0 := by
    intro A a
    have := a.geo
    have := a.smooth
    have := GeometricallyConnected.connectedSpace A.alg.π A.alg.π.isOpenMap
    exact etaleQ.h0 ℓ _
  neg := by intro A a i hi; exact negQ hi
  van_trivial := by
    intro i hi
    exact vanQ (X := Sp k) (fun _ =>
      Et.cohom_strict _ _ (isStrictCenter_field Classical.ofNonempty) hi.ne')
  kunneth := by
    intro A a
    have := a.smooth
    refine smooth_cross hl ?_
    rw [AGp.fst_alg, AGp.snd_alg]
    exact IsPullback.of_hasPullback A.alg.π A.alg.π

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

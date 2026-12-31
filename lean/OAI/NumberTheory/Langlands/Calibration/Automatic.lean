module

public import OAI.NumberTheory.Langlands.Calibration.Region
import all OAI.NumberTheory.Langlands.Calibration.Overlap

/-! The action condition on regions is usually automatic. -/

namespace OAI.NumberTheory.Langlands.Calibration

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [AllLengths A] {S : ActionA C.ac A} {p : C → Prop}

public lemma thick_act (reg : Regular S) (h : C.Thick p) (X : C.ac)
    (x : p (C.unpack X)) (a : A) : p (C.unpack (S X a)) := by
  have b : IsSupport (fun _ ↦ p) :=
    { mono := fun _ _ _ _ ↦ id
      zero := fun _ ↦ h.zero
      retract := fun _ _ _ f g e ↦ h.retract ⟨f, g, e⟩
      sum := fun _ _ _ ↦ h.mid (C.biprod_tri _ _).ext
      susp := fun _ _ _ e ↦ (h.toStable.susp e).symm
      ext := fun _ _ _ _ _ t ↦ h.mid t }
  exact b.act (k := 0) reg x a

@[expose] public def Region.ofThick (reg : Regular S) (h : C.Thick p) : Region S :=
  ⟨p, h, thick_act reg h⟩

end OAI.NumberTheory.Langlands.Calibration

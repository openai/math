module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PayrollLimit

/-!
# Calibrating a payroll
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas


open LatticeModifications Supply Emission
variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    [Serre.Available.{0}]
variable {L : Ac.{0}} [Tensor L]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {k : TFun N L} {R : RGov g K L}
    {m : Seal.Mode}

abbrev Gov.rail {W I : Type} {U : UFrame I} (H : Gov g W L)
    (h : H.year.Hum k) (m : Seal.Mode) (A : Face) (i : H.Pad U) :
    (H.hub (bareDepot L m) A i).Rail N :=
  Years.Hum.pad (fun _ => h) m A i

/-- Admission at all paying rooms. -/
structure Payroll.Admits {Ξ : Galaxy g K}
    (o : Payroll (bareDepot L m) R Ξ) (h : R.year.Hum k) : Prop where
  refund {v n x i d t} : R.PaidAt v n x i → v.Call d t → ∀ c hd,
    o.pay v c x i d hd (Ξ.refund d hd t) ∈ (R.rail h m x.shape i).ribbon
  clear {v n x i} : R.PaidAt v n x i → ∀ c hd,
    o.pay v c x i v.clear hd (Ξ.orbit v.clear hd).z ∈ (R.rail h m x.shape i).ribbon

end OAI.NumberTheory.Langlands.ArithmeticShtukas

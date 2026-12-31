module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Unary
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Dawn.Single
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RUnary
import OAI.NumberTheory.Langlands.ArithmeticShtukas.GUnary

/-!
# Nominal regular and generic campaigns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F}
variable [Serre.Available.{0}]

lemma Gov.Unary.radiant [Theme.GrowLaw] {W I : Type} {U : UFrame I}
    {H : Gov g W L} {d : District g W I} {D : Depot L} {q : Fuel}
    (l : D.BasicLaw) (m : H.Unary D U d) (h : H.Noon U q d) (a : d.HasPaint U) :
    H.Radiant D U d where
  hasPaint := a
  nominal := by
    intro x e t i p col hx he ok hp le cv paint
    have elig := hp.eligible
    have restrict : (H.bureau.patch d x).Up (H.bureau.patch d p.toRamp) U p.shape :=
      fun hd => (h.settled.ext elig hx le hd).mpr
    have sun := h.dawn hx
    have sc (j) := sun.from_narrow_nominal (i := j) l elig.nonempty le.sub restrict
      (fun _ hy => m hp hy paint)
    exact sun.last_nominal l elig.nonempty sc he ok cv

omit [Serre.Available] in
theorem rayLawProof [Theme.GrowLaw] [CableKit] [Lab.BookLaw] : RayLaw where
  regular l u days hc :=
    Gov.Unary.radiant l.toBasicLaw (regular_unary l days hc) (u.noon hc)
      (District.county_hasPaint hc)
  generic _ _ _ _ _ _ _ _ _ _ l u days _ _ :=
    Gov.Unary.radiant l.toBasicLaw (generic_unary l days) (u.noon _) District.generic_hasPaint

end OAI.NumberTheory.Langlands.ArithmeticShtukas

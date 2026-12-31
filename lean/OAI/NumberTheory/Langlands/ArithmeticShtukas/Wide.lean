module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll

/-!
# Wages on a wider campaign

We keep this very literal, pulling via a walk to one chosen
payroll station (a payroll exercise), with no eligibility
requirement in the definition. Later compare across exercises,
campaigns, movement in a campaign and growth of the seed palette,
through the Era method.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    [Serre.Available.{0}] {D : Depot L} {Ξ : Galaxy g K}

namespace Gov

abbrev plainPatch (R : RGov g K L) (v : Vista g K) (xy : Palette g.clock mainU) :=
  R.rPatch (County.absolute v.plain) xy.toRamp

abbrev line (R : RGov g K L) (D : Depot L) (v : Vista g K)
    (x xy : Palette g.clock mainU) (i j : R.Pad mainU) :=
  D.walk (R.years MainIdx) (R.plainPatch v xy) x.shape xy.shape i j

structure Exercise (R : RGov g K L) (v : Vista g K) (n : ℕ)
    (x xy : Palette g.clock mainU) (i j : R.Pad mainU) : Prop where
  paid : R.PaidAt v n x j
  le : x ≤ xy
  eligible : (County.absolute v.plain).district.Eligible mainU xy.toRamp
  apt : (R.plainPatch v xy).Apt x.shape xy.shape i
  tempo : i.tempo = mainTempo

end Gov

namespace Payroll

def wide (o : Payroll D R Ξ) (v : Vista g K) (c : Multiplier)
    (x xy : Palette g.clock mainU) (i j : R.Pad mainU)
    (d : Donor K) (hd : d.p ∉ g.S₀) :
    (Ξ.orbit d hd).V →ₗ[ℂ] ((R.hub D x.shape i).C.Obj → ℂ) where
  toFun A := (R.line D v x xy i j).pull (o.pay v c x j d hd A)
  map_add' a b := by rw [map_add]; rfl
  map_smul' a b := by rw [map_smul]; rfl

variable {o : Payroll D R Ξ} {v : Vista g K} {n : ℕ}
    {x xy : Palette g.clock mainU} {i j : R.Pad mainU}

lemma wide_charge (fair : o.Fair) (e : R.Exercise v n x xy i j) (c d hd A) :
    IsCharge (C := (R.hub D x.shape i).C.triCat) (o.wide v c x xy i j d hd A) :=
  (fair.charge e.paid c d hd A).pull (R.line D v x xy i j)

lemma wide_horizontal (hh : o.Horizontal) (e : R.Exercise v n x xy i j) (c d hd d' hd') :
    o.wide v c x xy i j d hd (Ξ.orbit d hd).z =
    o.wide v c x xy i j d' hd' (Ξ.orbit d' hd').z :=
  congrArg (R.line D v x xy i j).pull (hh e.paid c d hd d' hd')

end Payroll
end OAI.NumberTheory.Langlands.ArithmeticShtukas

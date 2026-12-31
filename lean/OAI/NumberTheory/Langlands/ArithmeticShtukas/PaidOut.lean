module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.Accolade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Recount
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole.Full.Bookings

/-!
# Paying out the accolades
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Pair Illum Supply Emission DG

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]


variable [Serre.Available.{0}] [Db.Law] [RecountLaw]
    {r : Windrose.Air g K} {Ξ : Galaxy g K}
    {o : Payroll r.D r.gov Ξ}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {κ : TFun N r.f.K}

theorem earned (h : Recognition r.f κ) (w : o.Accolade κ) :
    r.Earnings o := by
  intro v n i j x y hx p full c A
  let hum : (r.f.years MainIdx).Hum κ := fun _ => w.hum
  exact RecountLaw.valid (h := hum) (i := i) h (w.rings hx) hx.apt
    (w.reprise hx c p.d p.good A (full.invite A))

end OAI.NumberTheory.Langlands.ArithmeticShtukas

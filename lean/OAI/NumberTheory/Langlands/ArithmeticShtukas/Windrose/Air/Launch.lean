module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Outfit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Earnings

/-!
# Inputs and outputs for taking bookings

This is one half of the detection hardware. It does not use
redemption or other exchange/refund inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false

/-- Adequate weather for flying. -/
structure Drift (A : Air g K) : Prop where
  high : A.mode.up
  inert : A.f.W.Inert
  sky : ∃ fuel, RUp A.gov fuel ∧ ∀ ⦃v⦄, Vista.OK v → A.gov.Crosswind A.D fuel v

/-- Welcome wage package. -/
structure Feed.Loaded (Xf : A.Feed X) : Prop where
  fair : Xf.wages.Fair
  earns : A.Earnings Xf.wages

namespace Broker

variable (br : A.Broker b a M)
    (Yf : A.Feed Y) (Xf : A.Feed X) (s : Droit) (Ω : M)

/-- Inputs to operate the broker's fieldbook, besides broker accreditation. -/
structure Boarding : Prop where
  valid : a.Valid b
  full : a.Full Y X
  bal : Balance g
  drift : A.Drift
  y : Yf.Loaded
  x : Xf.Loaded
  dim : s.d = g.clock.totalDim
  vol : br.area Ω = s.vol

variable [GeneralizedBooleanAlgebra M]

/-- The broker has successfully launched the fieldbook. -/
structure Launch (e : A.Spool) : Prop extends Preflight Yf Xf b a where
  outfit ⦃w : Coord g⦄ ⦃P : Profile A.gov⦄ :
    P.Ready br.pr b a w → ∃ o : Outfit e P w, o.Racket b a
  allows : (br.book e).Allows b a
  heated : (br.book e).Heated Yf Xf b a s Ω
  clear : (br.book e).Clearance Yf Xf a

end Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

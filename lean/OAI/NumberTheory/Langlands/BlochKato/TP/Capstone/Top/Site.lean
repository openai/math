module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top.Assertion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Air
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.WidthClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.ConductClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.API

/-!
# From Air to Site
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone


namespace Top
open _root_.Filter Studio Gait Scale Solo Crown Launch

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
  [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.Wave K] {R : Rates K} [R.Valid]

/-! ## Delivering a `Site` -/

section
variable {d : Type} [Fintype d] {χ : Chime K d}

omit [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
  [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.Wave K] [R.Valid] in
public theorem charged (C : Craft R χ) {ℓ : LieQuotient K}
    {S : Finset (Place ℚ)} (tax : Pixel.Taxed ℓ S) : Charged R C.W ℓ S :=
  ⟨C.fixture, C.ok, C.face, tax⟩

end

-- Backing and Wire suffice given background Atmosphere and access
-- to Primer. No further arithmetic match at this site is required.
omit [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
  [R.Valid] in
public theorem license
    (prim : ∀ {D : Cadre K}, D.Equipped R → Primer.Warranty D R)
    (atm : Atmosphere R)
    {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
    (back : Backing R dye) (wire : Wire.Warranty B T) :
    Site R B T := by
  have b := back
  obtain ⟨_, _, _, _, _, W, fix, ok, face⟩ := back
  have pw := atm.toPowered
  refine ⟨prim fix.equipped, wire, ?_, ?_, b⟩
  · intro I _ _ Y hy
    refine ⟨hy.eventually_permit atm.tax, ?_⟩
    intro S perm
    obtain ⟨ℓ, le, tax⟩ := hy.lift perm
    have ch : Charged R W ℓ S := ⟨fix, ok, face, tax⟩
    have sa : Sailing (asRotor Y) ℓ := ⟨hy.sound, le⟩
    refine ⟨window_of_paid tax, fun d pl => ⟨?_, X.recovery pw ch sa pl B T,
                X.locks pw ch sa pl B T⟩,
            Width.law pw ch sa B T, Pendulum.curtain pw ch sa B T⟩
    exact Equation.warranty fix.equipped hy.sound le tax pl.toValid pl.b pl.seats
  · intro I J _ _ _ _ Y Z hy hz S perm perm'
    obtain ⟨ℓ, le, tax⟩ := hy.lift perm
    obtain ⟨ℓ', le', tax'⟩ := hz.lift perm'
    have ch : Charged R W (ℓ ⊔ ℓ') S := ⟨fix, ok, face, sup_paid tax tax'⟩
    have sa : Sailing (asRotor Y) (ℓ ⊔ ℓ') := ⟨hy.sound, le.mono le_sup_left⟩
    have sa' : Sailing (asRotor Z) (ℓ ⊔ ℓ') := ⟨hz.sound, le'.mono le_sup_right⟩
    exact MX.conduct pw ch sa sa' B T

public theorem site (prim : ∀ {D : Cadre K}, D.Equipped R → Primer.Warranty D R)
    (atm : Atmosphere R)
    {d : Type} [Fintype d] {χ : Chime K d} {C : Craft R χ}
    (air : Air C) (T : TanShift C.D.E) : Site R C.B T := by
  refine license prim atm ?_
    (Wire.warranty C.B T C.fixture.equipped C.ok air.extra.scalar C.scions C.all_sm)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    C.W, C.fixture, C.ok, C.face⟩

end

end Top
end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone

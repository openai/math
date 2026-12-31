module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Ambient ultrafilter of raw prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter

/-- Ambient choice of raw scaling filter. Use at most one such instance
in scope, as local assumption. An output parameter lets us write
`Shelf D`, `Spool`, etc. with the filter inferred, while only threading
it through statements which depend on it. -/
class RawFree (u : outParam (UFrame ℕ)) : Prop where
  free : u.f ≤ atTop

lemma defaultRaw : RawFree UFrame.omega := ⟨UFrame.omega_le_atTop⟩

def haze {rawFog : UFrame ℕ} [RawFree rawFog] : UFrame ℕ := rawFog

variable {rawFog : UFrame ℕ} [RawFree rawFog]

lemma haze_free : haze.f ≤ atTop := RawFree.free

instance : haze.CI := ⟨id, tendsto_id'.mpr haze_free⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

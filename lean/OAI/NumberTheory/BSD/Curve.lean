module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.ShaFiniteness.Green.Base
import OAI.NumberTheory.RankCircuits.EC.Standard

/- The rational curve model uses Mathlib. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

open WeierstrassCurve

variable (E : Geo)

/-- Mathlib Weierstrass curve with our chosen short integral coefficients. -/
def «over» (R : Type*) [CommRing R] : WeierstrassCurve R :=
  (shortCurve E.a E.b).map (Int.castRingHom R)

theorem admissible : Admissible (shortCurve E.a E.b) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [shortCurve_delta]
  exact mul_ne_zero (by decide) E.disc

instance (F : Type*) [Field F] [CharZero F] : (E.over F).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, «over», map_Δ]
  simpa using E.admissible.2.2.2

end OAI.NumberTheory.RankCircuits.EC.Geo

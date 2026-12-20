module
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Anechoic
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Crosstalk
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Quayside

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open Scenery

theorem sounding [Spectrum.WAPI] : Sounding := by
  intro z laws E T I _ _ s w hw c x hx p A X h v
  let := Fintype.ofFinite T
  let := Fintype.ofFinite I
  obtain ⟨d,y,hy,vol,baffled⟩ := anechoic (I := I) E s w
  obtain ⟨upper,lower⟩ := quayside h (baffled v)
  constructor
  · refine (compare_fee A X v hw hx hy).trans (add_le_add upper ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [taper_nonneg s I]) z.scanTime_nonneg
  · have t := mul_le_mul_of_nonneg_left vol z.scanTime_nonneg
    have nn := mul_nonneg z.scanTime_nonneg (taper_nonneg s I)
    linarith only [lower,t,nn,compare_fee A (A.sea I) v hw hx hy,
      compare_fee A X v hw hy hx]

end OAI.NumberTheory.EllipticRank.Casting

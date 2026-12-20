module
public import OAI.NumberTheory.EllipticRank.Apex.Relay.Crowd
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Rate
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Shine

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Ping ANG

variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {v : FinEmb E.K Beacon.two} {R : Arena E.C v}

theorem call [WAPI] (bank : Bank R) : Call E := by
  intro A P x h
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  obtain ⟨B,g,k⟩ := h.shine E.a
  apply le_of_mul_le_mul_left _ (div_pos beat_pos E.D_pos)
  refine le_trans ?_ (credit P g (Beacon.radar bank g))
  refine le_trans ?_ (div_le_div_of_nonneg_right k E.Z_pos.le)
  have hp := E.D_pos
  have hz := E.Z_pos
  exact le_of_eq (by field_simp)

end OAI.NumberTheory.EllipticRank.Apex

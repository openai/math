module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.OffBook

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable (z : Playhouse)

@[internal] def fader : ℝˢ := ℙᵖ((P.N : ℝ))
@[internal] def dialG : ℝˢ := ℙᵖ((P.dial.I.G : ℝ))
@[internal] def fold : ℝˢ := ℙᵖ(P.fold)
@[internal] def trim : ℝˢ := ℙᵖ(P.trim)
@[internal] def tix : ℝˢ := ℙᵖ(P.tix)
@[internal] def widthTape : ℝˢ := ℙᵖ(P.dial.width)
@[internal] def frost : ℝˢ := ℙᵖ(P.dial.s)

variable [z.OffBook]

theorem fader_eq : z.fader = Ej 75 := by
  rw [← EjN_cast]
  exact Eq.trans (by pstd; rfl) (congrArg hnatCast z.pitch.N)

theorem dialG_eq : z.dialG = Ej 55 := by
  rw [← EjN_cast]
  exact Eq.trans (by pstd; rfl) (congrArg hnatCast z.pitch.drum.2.2.1)

theorem tape : StageSize.rolls / 2 ≤ z.widthTape ∧ z.widthTape ≤ StageSize.rolls := by
  rw [show z.widthTape = Pitch.W from Eq.trans (by pstd; rfl) z.pitch.width]
  exact Pitch.offset

theorem weather :
    z.fader = Ej 75 ∧ z.dialG = Ej 55 ∧
    z.fold = z.fader⁻¹ ^ 10 ∧ z.trim = z.fader⁻¹ ^ 100 ∧
    z.tix = ((z.n : ℝˢ)+1)⁻¹^2 := by
  refine ⟨z.fader_eq, z.dialG_eq, ?_, ?_, ?_⟩
  · pstd; rfl
  · pstd; rfl
  · have hn : z.n = ℙᵖ(P.dial.n) := by pstd; rfl
    rw [hn]
    pstd
    rfl

theorem frost_small : 0 < z.frost ∧ z.frost ≤ z.fader⁻¹ ^ 1000 := by
  have a : z.frost = Pitch.s := by
    unfold Pitch.s
    have h := z.pitch.env
    pstd with h; exact congrArg Housing.Env.s h
  rw [a,z.fader_eq]
  refine ⟨Pitch.str.1,?_⟩
  have : 0 < Ej 75 ∧ 1000 * hlog (Ej 75) ≤ (Geo.N0 : ℝˢ)^40 := by trop
  lcash [Pitch.str]

theorem trim_covers : z.tix + z.frost^5 < z.trim := by
  trop [z.facts,z.weather,z.frost_small]

theorem fold_covers :
    z.tix + z.fader^10 ≤ z.n * z.fold := by
  trop [z.facts,z.weather]

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting

module

public import OAI.NumberTheory.EllipticRank.Ambient.Provisions
public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Retail
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096

@[trop_unfold] abbrev Ceiling := View.high.level

namespace Playhouse
variable (z : Playhouse)

/-- Working hypotheses for supply and most semantics arguments. -/
class OffBook : Prop where
  pitch : Pitch.On ℙᵖ(P.dial)
  score : ℙᵖ(Score P.theater.P P.K0)
  retail : ℙᵖ(P.toProgram.Retail)
  ink : ℙᵖ(P.Inked)

theorem off_book [Spectrum.WAPI] (h : Provisions z.p) (retail : ℙᵖ(P.toProgram.Retail)) :
    z.OffBook := by
  refine ⟨h.pitch, ?_, retail, h.ink⟩
  have a := h.privileges
  pstd with a; exact a.score

section
variable [z.OffBook]

theorem pitch : Pitch.On ℙᵖ(P.dial) := OffBook.pitch
theorem score : ℙᵖ(Score P.theater.P P.K0) := OffBook.score
theorem retail : ℙᵖ(P.toProgram.Retail) := OffBook.retail
theorem ink : ℙᵖ(P.Inked) := OffBook.ink

end

abbrev high := z.raw .high

/- Aliases to decouple view. -/
abbrev k := z.high.k
abbrev kit := z.high.kit
@[trop_unfold] abbrev n := z.high.n
@[trop_unfold] abbrev bar := z.high.bar
@[trop_unfold] abbrev K0 := z.high.K0
abbrev primes := z.high.primes
abbrev Col := z.high.branch

abbrev Pod := (z.showing .high).Pad

instance : HFinite z.Pod := by pstd; infer_instance

theorem pods : (hcard z.Pod : ℝˢ) = Ej 14 :=
  calc
    _ = (ℙᵖ((P.pad : ℝ))) := by pstd; rw [Nat.card_fin]
    _ = _ := by rw [← EjN_cast 14, ← z.pad]; pstd; rfl

instance pod_small (v : View) : v.level.Small z.Pod :=
  ⟨inferInstance, by trop [z.pods,v.range]⟩

instance pod_small_high : Ceiling.Small z.Pod := z.pod_small .high
instance pod_small_mid : View.mid.level.Small z.Pod := z.pod_small .mid

theorem facts :
    z.bar = StageSize.R.v ∧ (z.n : ℝˢ) = Q 1000000000 ∧
    (hcard z.sound.L : ℝˢ) ≤ Cloud 640000000 ∧
    10^12 ≤ z.K0 ∧ z.K0 ≼ 1 :=
  ⟨z.sound.facts.1,z.sound.facts.2.1,z.sound.facts.2.2.1,z.size.bound_K0⟩

/-- Master supply cap. -/
@[internal,trop_unfold] def master := z.bar^2

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting

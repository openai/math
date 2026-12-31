module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Solutions
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Independence

/-!
# Played columns by batch tests

For flying operators as in `Lift`, consider the induced columns at a
given tangent, given active axes, and given coefficients specifying
the label combinations to use. Assuming a replay criterion (see
`Echoes`, `SameTune`) at all epochs and auxiliary conditions
(Service; finite rank lamp), these columns land in the actual
solution space and are independent, so we actually play the
given coefficient specification (`Played`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open Filter Amp
open scoped NNReal ENNReal
attribute [local instance] ACloud.real

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment}
variable {B : Braid D dye} {desk : Desk K} {d : Type}

namespace Flight

variable (f : Flight B desk d) (T : TanShift D.E) (act : Finset ℕ)

variable {J : Type} [Fintype J] (r : Echo.Radar K J) {H : Type} [Fintype H] (y : H → Bard K d J)

theorem played (service : (desk.tactus B T r).Service)
    (ok : SameTune act (fun i => f.column T act r (y i)) (desk.tactus B T r))
    (fin : (lamp B T).rank ≠ ∞) :
    Palace.Played (lamp B T).tame (desk.chord B T r act) y := by
  have bound (i) := f.column_growth T act r (y i)
  let c (i) := (f.column T act r (y i)).codRestrict
    ((desk.orchestra B T r).auditorium act).tame (fun z => ok.solution service (bound i z))
  refine ⟨∑ i, c i ∘ₗ LinearMap.proj i, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z h
    refine ok.independent fin bound z ?_
    rw [LinearMap.sum_apply] at h
    have q := congrArg Subtype.val h
    rw [Submodule.coe_sum] at q
    exact q
  · refine Palace.wired_sum (fun s l => f.tone T act s.1 l s.2) c ?_
    intro i x s
    funext j
    apply Subtype.ext
    rw [Desk.chord_apply]
    unfold Palace.melody Palace.mix
    rw [Submodule.coe_sum]
    exact f.column_apply ..

end Flight
end OAI.NumberTheory.Langlands.BlochKato.TP.Banner

module

public import OAI.NumberTheory.Langlands.Digit.CatalystAPI

/-! Catalyst slits can be padded on either side. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    [CatalystAPI]
variable {a b h u w : ℝ} (d : D →+ DepthRing p (b*h))

lemma catalyst_pad (hs : w ≤ -Real.log b) (hs' : -Real.log a ≤ w + logP p)
    (fit : -Real.log b ≤ -Real.log a)
    (hu : u ∈ Set.Ioc w (w + logP p)) :
    catalyst a b h d u = catalystBand a b h d u := by
  by_cases hu₁ : -Real.log b < u
  · exact catalyst_eq _ ⟨hu₁, hu.2.trans (by gcongr)⟩
  have hn := not_lt.mp hu₁
  have hp : FPeriodic (catalyst a b h d) := fPeriodic_periodize _ _
  have f := hp 1 (u + logP p)
  have hv : -Real.log a < u + logP p := hs'.trans_lt (by gcongr; exact hu.1)
  have hbad : u ∉ Set.Ioc (-Real.log b) (-Real.log a) := fun h => hu₁ h.1
  have hbad' : u + logP p ∉ Set.Ioc (-Real.log b) (-Real.log a) := fun h => hv.not_ge h.2
  rw [one_smul, add_sub_cancel_right, catalyst_eq _ ⟨fit.trans_lt hv, by gcongr⟩] at f
  rw [f]
  unfold catalystBand; rw [Set.piecewise_eq_of_notMem _ _ _ hbad',
    Set.piecewise_eq_of_notMem _ _ _ hbad, frobRaw_std]

omit [CatalystAPI] in
lemma read_close {M : ℝ} {g : D →+ DepthRing p M} {x : DA p D}
    {r : unitBall (Cp p)}
    (e : DA.extend p g x = depthMk p M r) {s} (hs : s ≤ M) :
    inc p _ x ∈ readLat g s ↔ ‖r‖ ≤ Real.exp (-s) := by
  rw [inc_mem_readLat, e, depthMap_depthMk, depthMk_eq_zero, min_eq_left hs]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

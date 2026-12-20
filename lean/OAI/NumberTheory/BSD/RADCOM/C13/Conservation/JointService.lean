module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Defs

/-!
# Conservation service for joint constraints

From ambient and phase hypothesis: energy inequality, and conservation
for any joint constraint made of primary constraints (flat and already
conserved) as needed for amplification. Also with spectators.

The service for single constraints (calibration implies primary),
involving quaternionic tests, is separate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet

variable {T : Tower} {W : Coh} {d : ℕ}

structure Strong [W.Linear KB] (M : Marks d) (B : Pen T W.C)
    (ta tw : ℚ) (ν : ℝ) : Prop extends Ambient M B ta tw where
  energy : Amp.Energy M B ν
  joint {N} : Amp.Joint M B ta tw N →
    Amp.Conserved M ta tw (B.cutDeg N)

theorem Strong.background [W.Linear KB] {M : Marks d} {B : Pen T W.C} {ta tw ν ρ}
    (h : Strong M B ta tw ν) (hρ : 0 < ρ)
    (rank : ∀ {a w : Fin d → ℚ}, (∀ i, ta < a i) → (∀ i, tw < w i) →
      W.r (B.obj (M.diag a w)) = ρ * (∏ i, (a i : ℝ)) * (∏ i, (w i : ℝ))) :
    Amp.Background M B ta tw ν ρ where
  toEx := h.both.toEx
  marks := h.marks
  supp := h.both.supp
  dom_eq := h.both.dom
  ta_nonneg := h.ta_nonneg
  tw_nonneg := h.tw_nonneg
  bun := h.both.bun
  pos := hρ
  rank := rank
  put := h.put
  conserved := h.conserved
  energy := h.energy

structure JointReady [W.Linear KB] (M : Marks d) (B : Pen T W.C)
    (ta tw : ℚ) (ν : ℝ) : Prop extends Strong M B ta tw ν where
  spectator {S} : W.Neutral S → Strong M (B.tensR S) ta tw ν
  primary {S K X} : W.Neutral S → W.Reg S K → Amp.Primary M B ta tw X →
    Amp.Primary M (B.tensR S) ta tw
      (fun x => X x * (W.η.ob S).full ⊔ B.gen.full x * K)

class JointService : Prop where
  ready {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {d : ℕ} {M : Marks d} {A H B : Pen T W.C} {ta tw Q ν} :
    Base M A H B ta tw Q → Phase M A H B ta tw ν →
    JointReady M B ta tw ν

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

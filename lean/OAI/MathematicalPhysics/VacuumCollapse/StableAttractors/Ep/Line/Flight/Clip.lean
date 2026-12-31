module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting.CastEcho -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting.CastWave

-- internal

/-!
# Slot clipping and echo covariance

Estimates for propagation from packet launch to a slot.
Includes wave accuracy, Cauchy data, support, and comparison with
incoming beams.

The proofs are in `Casting`, `CastEcho`, `CastWave`; this file is the API to use them without
having to manage their assumptions (`Fitted` bundles these, available
generically).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false

public section
noncomputable section

open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise

/-- Additional hypotheses for clipping. -/
def CastExtras [Epoch] : Prop := /-impl-/ Casting.Equipment

/-- Equipment for clipping. -/
class Fitted [Epoch] : Prop extends Crew where
  extra : CastExtras

theorem fitted : Usually Fitted := /-impl-/
  Casting.equip.mono fun h => { toCrew := h.toCrew, extra := h }

variable [Epoch] [Fitted]

set_option linter.unusedSectionVars false -- uniform assumptions

private local instance rigged : Casting.Equipment := Fitted.extra -- internal

theorem blink_add :
    Ev (∀ b l q q', blink b l (q + q') = blink b l q + blink b l q') := /-impl-/
  Ev.all Casting.blink_add

theorem blink_smul :
    Ev (∀ b l (c : ℝ) q, blink b l (c • q) = c • blink b l q) := /-impl-/
  Ev.all Casting.blink_smul

theorem blink_supp :
    Ev (∀ b l q y, blink b l q y ≠ 0 → y 0 ∈ window b) := /-impl-/
  Ev.all Casting.blink_supp

variable {i : ℋ BID} (hi : Born i) {I : ℋ (Set ℝ)}
    {l : ℋ LF} {q : ℋ State} {r : ℝ}
include hi

theorem blink_box :
    Ev (∀ l q y, blink (birth i) l q y ≠ 0 → X.tail y ∈ (birth i).parcel.box) := /-impl-/
  (Casting.cast_box (sea_seg hi).shape).mono fun h _ _ _ hy => h _ _ hy

theorem blink_budget (hs : Sea (birth i) I) (hl : Bearing I l)
    (hq : Rollable (birth i) I q) (hg : Sized (birth i) I r q) :
    Budget (birth i) I (Source.m rates - 1) (r + 5*nine) (blink (birth i) l q) := /-impl-/
  Casting.blink_budget hs hl hq hg

theorem blink_plot (hs : Sea (birth i) I)
    {l : ℋ (ℝ → LF)} {q : ℋ (ℝ → State)} (hl : Trade I l)
    (hq : ∀ y : ℋ (X 4), Here (birth i) I y → K.Plot .arc (fun s => q s y))
    (y : ℋ (X 4)) (hy : Here (birth i) I y) :
    K.Plot .arc (fun s => blink (birth i) (l s) (q s) y) := /-impl-/
  Casting.blink_plot hs hl hq y hy

section
variable {t : ℋ ℝ} (ht : Start i t)
include ht

theorem put_fly (hl : Quiet i l) :
    SliceOK (birth i) t (put t l) 1 ∧ SliceOK (birth i) t (fly t l) 1 := /-impl-/
  Casting.put_fly hi ht hl

/-- Reconstruct and clip the wave (`swell`) and supply its mail (`post`) from
packed launch data. The `Docking` conclusion includes wave residual (with the mail
term) and Cauchy data. -/
theorem dock {f : ℋ Script} (hl : Quiet i l) (hr : r ≤ 1e8)
    (hf : Packed (birth i).parcel f (K.val ^ r)) :
    Docking i t l f ∧
    (Ev (∀ y, swell i t l f y ≠ 0 →
      X.tail y ∈ (birth i).parcel.cage ∧ y 0 ∈ seg (birth i))) ∧
    (∀ u : ℋ ℝ, Roll (birth i).parcel (swell i t l f) u fastT
      ((birth i).d u ^ Source.m rates * K.val ^ (r + 10*p))) ∧
    Mail i (r + 10*p) (post i t l f) := /-impl-/
  ⟨Casting.docking hi ht hl hr hf, Casting.dock_est hi ht hl hr hf⟩

theorem swell_plot {l : ℋ (ℝ → LF)} {f : ℋ (ℝ → Script)}
    (hl : ∀ s : ℋ ℝ, K.Bd 0 s → Quiet i (l s))
    (hf : ∀ s : ℋ ℝ, K.Bd 0 s → Initial i (f s)) (hlp : LFPlots i l)
    (hfp : ∀ y : ℋ (X 3), Ev (y ∈ (birth i).parcel.box) → K.Plot .arc (fun s => f s y))
    (y : ℋ (X 4)) :
    K.Plot .arc (fun s => swell i t (l s) (f s) y) := /-impl-/
  Casting.swell_plot hi ht hl hf hlp hfp y

/-- Comparing after an epoch shift, through intermediate times: only need
low-field agreement up to shortly after the observation time. -/
theorem swell_echo (j : ℋ ℤ) {l l' : ℋ LF} {f f' : ℋ Script}
    (hl : Quiet i l) (hl' : Quiet (i.shift j) l')
    (hf : Initial i f) (hf' : Initial (i.shift j) f')
    (he : ∀ z : ℋ (X 3), Ev (z ∈ (birth i).parcel.box) → K.Negl (f z - f' z))
    (y : ℋ (X 4)) (hy : Ev (t - 1 ≤ y 0))
    (hw : ∀ u : ℋ ℝ, Ev (u ∈ seg (birth i)) → Ev (u ≤ y 0 + 2) → ∀ x : ℋ (X 4), AxisBox u x →
      K.Negl (l (chart x) - l' (chart x + X.cons (mark j) 0))) :
    K.Negl (swell i t l f y -
      swell (i.shift j) (t + mark j) l' f' (y + X.cons (mark j) 0)) := /-impl-/
  Casting.swell_echo hi ht hl hl' hf hf' he y hy hw

theorem echo (j : ℋ ℤ) {l l' : ℋ LF} {f f' : ℋ Script} :
    Quiet i l → Quiet (i.shift j) l' → Initial i f → Initial (i.shift j) f' →
    LFEcho i j l l' →
    (∀ y : ℋ (X 3), Ev (y ∈ (birth i).parcel.box) → K.Negl (f y - f' y)) →
    Echo i j t l l' f f' := /-impl-/
  fun hl hl' hf hf' he ha => Casting.echo hi ht hl hl' hf hf' ha he

end

theorem home_echo (j : ℋ ℤ) (y : ℋ (X 3)) (hy : Ev (y ∈ (birth i).parcel.box)) :
    K.Negl (home i y - home (i.shift j) y) := /-impl-/
  Casting.home_echo hi j y hy

variable {u f : ℋ CLight} {r' : ℝ}

theorem recast_roll (hu : OnBoard (birth i) u r) :
    Rollable (birth i) (seg (birth i)) (recast (birth i) u) ∧
    Budget (birth i) (seg (birth i)) (Source.m rates) r (recast (birth i) u) := /-impl-/
  Casting.recast_roll hi hu

/-- Converting known beams into evolution data. -/
theorem known (hl : Quiet i l) (hu : OnBoard (birth i) u r)
    (hk : Known (birth i) l u f r') :
    let b : ℋ Birth := birth i
    let q : ℋ State := record b l u
    Roller b (seg b) (r + nine) q ∧
    Sized b (seg b) (r' + 2*p) (flow b l q) ∧
    Budget b (seg b) (Source.m rates - 1) (r' + 2*p) (blink b l q - f) := /-impl-/
  Casting.known hi hl hu hk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

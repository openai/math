module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Firm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.InkAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.TrackAPI

/-!
# Standard and fixed packages
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

variable {R} {p : Nat.Primes} {i j : ℕ} {w : Well}

variable (R)

/-- Standard package. -/
def painted : Pack R :=
  (fun _ _ => Paint R _,{f | Standard f})

abbrev Still (S : Set ℝ) (f : Word R) := Fixed R.axis (wordPerm R) S f

/-- Fixed package, not asked to have any support. -/
def stuck (S : Set ℝ) : Pack R :=
  (fun _ _ => pinned R S _,{f | Still R S f})

theorem firm_painted (w) : Firm w (painted R) where
  red i x h := by
    change (Paint R _).Good (graphRel _)
    rw [← graphRel_naturality _ (R.trans_red' _ x).symm]
    exact PPSystem.Descends.push (R.paint.descends_trans _) h
  acts h c j := by
    change (Paint R _).Good (picture _)
    rw [← c j]
    exact Standard.paint h _
  tracks h := Tracks.paint h
  shadows _ h := standard_of_shadows h
  hearth _ h := hut_paint h (fun _ hx => hx)
  test h := standard_of_shadows (screen_shadows w (fun _ _ hx => hx) (fun _ hx => hx) h)

theorem firm_stuck (w) (S) : Firm w (stuck R S) where
  red i x h := (PPSystem.fixed_mem ..).mpr fun γ hγ => by
    rw [← red_modAction,(PPSystem.fixed_mem ..).mp h γ hγ]
  acts h c j := by
    change (pinned R S _).Good (picture _)
    rw [← c j]
    intro γ hγ
    exact (move_snap γ _ _).trans (congrArg _ (h γ hγ))
  tracks h j := (PPSystem.fixed_mem ..).mpr fun γ hγ =>
    Tracks.fixed γ (h.mono fun _ _ ha => ha γ hγ) j
  shadows _ h γ hγ := Shadows.fixed γ (h.mono fun _ _ _ ha => ha γ hγ)
  hearth _ h γ hγ := arch_injective R (hut_fixed γ h fun _ hx => hx γ hγ)
  test h γ hγ := screen_fixed (t := (stuck R S).2) w γ
    (fun _ _ hx => (PPSystem.fixed_mem ..).mp hx γ hγ) (fun _ hx => hx γ hγ) h

lemma stuck_mono : Monotone (stuck R) :=
  fun _ _ h => ⟨fun _ _ => pinned_mono h,fun _ hx => Fixed.mono hx h⟩

lemma stuck_move (S : Set ℝ) (γ : R.Γ) :
    stuck R S ≤ look γ (stuck R (R.axis γ '' S)) :=
  ⟨fun _ _ _ _ _ hx => Fixed.image hx γ,fun _ hx => Fixed.image hx γ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

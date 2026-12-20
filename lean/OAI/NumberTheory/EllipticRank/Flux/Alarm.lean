module
public import OAI.NumberTheory.EllipticRank.Flux.Rated
public import OAI.NumberTheory.EllipticRank.Flux.Tiny

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

variable {G : Scale} {N : NSA.Obj.{0}} [Testable N]
open Classical

/-- Maximum together with base level. -/
def alarm (base : G.R) (f : N → G.R) :=
  if h : ∃ i, ∀ j, f j ≤ f i then max base (f h.choose) else base

theorem alarm_le {base e : G.R} {f : N → G.R} (l : Legal f := by legal) :
    alarm base f ≤ e ↔ base ≤ e ∧ ∀ i, f i ≤ e := by
  unfold alarm; split
  next h =>
    rw [max_le_iff]
    exact and_congr Iff.rfl ⟨fun b i => (h.choose_spec i).trans b,fun b => b _⟩
  next h =>
    exact ⟨fun k => ⟨k, fun i => letI : Nonempty N := ⟨i⟩; (h l.exists_max).elim⟩,And.left⟩

@[legal] theorem legal_alarm : Legal (alarm (G := G) (N := N)) := by
  legal_intro P b lb f lf
  cases isEmpty_or_nonempty N
  · simpa [alarm]
  obtain ⟨y,ly,t⟩ := lf.asLegal.choose_max (by legal)
  have e i : alarm (b i) (f i) = max (b i) (f i (y i)) := by
    have h := alarm_le (base := b i) (lf.legal i) (e := alarm (b i) (f i)) |>.mp le_rfl
    exact le_antisymm ((alarm_le (lf.legal i)).mpr
      ⟨le_max_left ..,fun _ => (t i _).trans (le_max_right ..)⟩) (max_le h.1 (h.2 _))
  simp only [e]
  legal

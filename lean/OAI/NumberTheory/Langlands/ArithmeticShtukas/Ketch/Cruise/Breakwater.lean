module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.HoistRun
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Starting a trajectory

At a crossed ramp any boarded landing record gives a usable
second stop, and the movement has all the required certificates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J}
variable {U : UFrame I} {V : UFrame J}

variable {x : Deck E S U} {y : Deck E T V}
variable {b : U.Branch V}

variable [Serre.Available.{0}] [BareLaw] [TicketKit]

namespace Cruise

variable (σ : Seal.Mode) (c : Cruise x b y)
  {f : Supply.Face} {r : Supply.Face → ℝ}
  {A : S.Patch} {B : T.Patch}
  {p : x.years.Buttons} {q : y.years.Buttons} {w : ℕ → ℕ}

theorem castOff (ho : c.Open)
    (h : c.shift.Crossing ⊤ ⊤ p q w A B f f r) (hr : r f = 1)
    {i : S.Pad U} (hi : A.Apt f f i) {n} (hn : c.shift.Boarded B i n) :
    B.Apt f f (i.roll b n) ∧
    (c.helix.reload i.data n).Hoist σ f ((c.reload i.data n).ferry σ f) := by
  have tv : i.tempo.Valid := hi.time _ (Finset.mem_singleton_self _)
  have h' : OnRamp b ⊤ ⊤ A f f i := ⟨hi, tv.play b.playback⟩
  have ha := h.air h' hn
  rw [hr] at ha
  exact ⟨hn.fits h', (c.reload i.data n).hoist ho ha⟩

end Cruise

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

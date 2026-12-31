module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading

/-!
# Offers at a variable fine step

Writing the step on a plate in advance allows synchronized diagrams across
placements. It suffices to use the factorial steps. A varying step divisible
through every standard step gives Firm. Conversely if the variable step is
affordable at some low intercept (and the fee can be made small by choosing
it sufficiently low), Firm gives the step itself.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}


open scoped NNRat

variable [Finite L] [∀ n, Finite (Ls n)]

/-- Varying factorial step indexed by m. -/
def Stage.varStep (D : Stage p N κ) (x : Book N) (Z : Raw p Ls) (b : ℝ) (m : Ω → ℕ) :
    D.Basket := fun n => D.step x Z b (fine (m n)) n

namespace World

variable {D : Stage p N κ} {w : World D} {a b d : ℝ} {m : Ω → ℕ}
variable {x : Book N} {Z : Raw p Ls}

theorem Open.legal_varStep (h : w.Open Z) : w.Legal (D.varStep x Z b m) :=
  Eventually.mono h fun _ h => h.legal_step

theorem Has.market_varStep (h : w.Has (D.varStep x Z b m)) :
    ∀ᶠ i in w.market, Available (D.c i.n) (D.bg i.n) i.k
      (.step (D.c i.n).frame x (Z i.n) b (fine (m i.n))) :=
  h.market

theorem Afford.varStep (h : w.Afford (D.full x Z b) a) (m) :
    w.Afford (D.varStep x Z b m) a :=
  h.subset fun _ => Set.singleton_subset_iff.mpr (step_mem_full ..)

/-- Find a speed realizing a cost bound that holds at each standard step. -/
theorem afford_varStep_slow
    (h : ∀ᶠ k in atTop, w.Afford (D.step x Z b (fine k)) a) :
    ∀ᶠ m in D.diagonal, w.Afford (D.varStep x Z b m) a := by
  filter_upwards [diag_afford h] with _ h
  rw [diag_const] at h
  exact h

variable [Process] [Helpers]

theorem Has.varStep_firm (h : w.Has (D.varStep x Z b m)) (hz : w.Open Z)
    (hm : Tendsto m D.U atTop) :
    w.Firm x Z b := by
  intro q
  apply has_step
  filter_upwards [h.market_varStep,hz.market,w.visit (hm.eventually (fine_dvd q))]
    with _ h hz hq
  obtain ⟨k,hk⟩ := hq
  rw [hk]
  exact h.multiple hz k

theorem Has.varStep_lower (h : w.Has (D.varStep x Z b m)) (hd : d ≤ b) :
    w.Has (D.varStep x Z d m) :=
  Afford.of_market (h.market_varStep.mono fun _ h => h.step_lower hd)

omit [Process] [Helpers] in
theorem Afford.follow {S T : D.Basket} (h : w.Afford S a)
    (h' : (w.add S h.legal).Has T) :
    w.Afford T a :=
  ((h.trans h').subset le_sup_right).mono (by simp)

theorem Firm.varStep (h : w.Firm x Z b) (hm : Tendsto m D.U atTop)
    (hl : w.Has (D.varStep x Z d m)) :
    w.Has (D.varStep x Z b m) := by
  rcases le_total b d with hd|hd
  · exact hl.varStep_lower hd
  refine Afford.of_gt fun r hr => ?_
  obtain ⟨q,hq,hqr⟩ := small_step (b-d) hr
  apply Afford.of_market
  filter_upwards [hl.market_varStep,(h q).market_step,w.visit (hm.eventually (fine_dvd q))]
    with _ hl h hdvd
  exact (Charge.recover_step hq hdvd hd hl h).mono hqr.le

theorem Firm.varStep_of_slow (h : w.Firm x Z b) (hm : Tendsto m D.U atTop)
    (hl : ∀ r : ℝ, 0 < r → ∃ d, w.Afford (D.varStep x Z d m) r) :
    w.Has (D.varStep x Z b m) := by
  refine Afford.of_gt fun r hr => ?_
  obtain ⟨d,hd⟩ := hl r hr
  exact hd.follow ((h.extend (le_add hd.legal)).varStep hm (has_add _))

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

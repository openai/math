module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSignal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport

/-!
Reflection of raw properties through world extensions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

variable [Process] [Helpers]

theorem Afford.reflect (h : v.Afford S b) (hc : u.Cost v a) (hs : u.Legal S) :
    u.Afford S (a+b) := by
  intro r hr
  obtain ⟨s, ha, hs'⟩ := exists_between (show a < r - b by linarith)
  filter_upwards [hc s ha, h (r-s) (by linarith),hs] with _ h₁ h₂ h₃
  exact (h₂.reflect h₃ h₁).mono (by linarith)

/-- It suffices to buy a basket after an extension with the given budget. -/
theorem Cost.afford (hc : u.Cost v a) (hs : u.Legal S) (h : v.Has S) :
    u.Afford S a :=
  (Afford.reflect h hc hs).mono (by simp)

/-- Reflection through arbitrarily small cost extensions. -/
theorem Has.of_small (hs : u.Legal S)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v, u.Cost v ε ∧ v.Has S) :
    u.Has S := by
  refine Afford.of_gt fun r hr => ?_
  obtain ⟨_,hc,hv⟩ := h r hr
  exact hc.afford hs hv

theorem Read.reflect (hz : u.Open Z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v, u.Cost v ε ∧ v.Read x Z b) :
    u.Read x Z b := by
  intro d hd q
  refine Has.of_small hz.legal_step fun ε hε => ?_
  obtain ⟨_,hc,hv⟩ := h ε hε
  exact ⟨_,hc,hv d hd q⟩

theorem Full.reflect (hz : u.Open Z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v, u.Cost v ε ∧ v.Full x Z b) :
    u.Full x Z b := by
  intro d hd
  refine Has.of_small hz.legal_full fun ε hε => ?_
  obtain ⟨_,hc,hv⟩ := h ε hε
  exact ⟨_,hc,hv d hd⟩

theorem Holds.reflect {e} (h : ∀ ε : ℝ, 0 < ε → ∃ v, u.Cost v ε ∧ v.Holds x e) :
    u.Holds x e :=
  Has.of_small legal_record h

theorem Read.of_free (h : v.Read x Z b) (hc : u.Free v) (hz : u.Open Z) :
    u.Read x Z b :=
  .reflect hz fun _ hε => ⟨_,hc.mono hε.le,h⟩

theorem Full.of_free (h : v.Full x Z b) (hc : u.Free v) (hz : u.Open Z) :
    u.Full x Z b :=
  .reflect hz fun _ hε => ⟨_,hc.mono hε.le,h⟩

theorem Holds.of_free {e} (h : v.Holds x e) (hc : u.Free v) :
    u.Holds x e :=
  .reflect fun _ hε => ⟨_,hc.mono hε.le,h⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

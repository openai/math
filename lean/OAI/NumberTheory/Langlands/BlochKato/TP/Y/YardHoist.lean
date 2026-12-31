module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Port.Fruit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Port.Reel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Consequence
import OAI.NumberTheory.Langlands.BlochKato.TP.RadTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Shimmer

/-!
# Hoisting turns

Slot tests on a widening ray. A common hypothesis using the lengths of
branch restrictions, for both pulse and high-band slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal


variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable {m M : ℕ}

structure Halves (P : Prism W.B) : Prop where
  left : P.first.Sound W.E
  right : P.second.Sound W.E

variable [NeZero m]

/-- Cast all depths and amounts of spare widening at once.
`V q` is the nominal volume at depth q. -/
structure Hoist (P : Prism W.B) (g : Turn V) (f : Fiber m M)
    (d a : Costs K) (v : Place ℚ) (vol : ℝ → ℝ) : Prop where
  nonneg {q : ℝ} : 0 < q → 0 ≤ vol q
  doubles : vol 2 ≤ 4*vol 1
  cast {q r s : ℝ} : 0 < q → 0 ≤ r → 0 < s → s ≤ 1+r →
    ∀ᶠ t : ℝ in atTop,
      let D := d + r • tack K g.z v + t • a
      (∀ n [NeZero n], Casting W.E (W.B.pulse (J n) D) (P.slot (J n) D q)
        (fun i => (flute W g f i).pulse (J n) D s)
        (vol q * Real.log (Nat.card (J n))) (1+r) s)
      ∧ ∀ I : Band, I.Pos →
        Casting W.E (W.B.ray I D) (P.band I D q)
          (fun i => (flute W g f i).cone I D s) (vol q * I.mass 0) (1+r) s

variable {W} {P : Prism W.B} {g : Turn V} {f : Fiber m M}
  {d a : Costs K} {v : Place ℚ} {vol : ℝ → ℝ}

namespace Hoist

variable (ho : Hoist W P g f d a v vol)
include ho

theorem reel : (stall W P g f).Reel W.E d a (tack K g.z v) vol :=
  fun _ _ _ hq hr hs lt =>
    (ho.cast (zero_lt_one.trans_le hq) hr hs lt.le).mono fun _ hh => hh.2

theorem yield_at (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q) :
    (stall W P g f).Yield W.E (J n) d a q := by
  refine ⟨_,mul_nonneg (ho.nonneg hq) (Real.log_nonneg
    (Nat.one_le_cast.mpr (Nat.card_pos (α := J n)))),fun s hs le => ?_⟩
  refine (ho.cast hq le_rfl hs (by rwa [add_zero])).mono fun t ht => ?_
  have := ht.1 n
  rw [zero_smul,add_zero,add_zero] at this
  exact this

theorem yield [NeZero M] {q : ℝ} (hq : 0 < q) :
    (stall W P g f).Yield W.E (J M) d a q :=
  ho.yield_at M hq

end Hoist

namespace Yard

variable [RadAPI]
variable (yard : Yard W c μ)
include yard

omit [NeZero m] in
theorem stall_sound (hp : Halves W P) (hit : Paint h m g.w) :
    (stall W P g f).Sound W.E := by
  have hr := W.excellent.radial
  have score := hp.left.triangle hr hp.right
  refine ⟨hp.left,hp.right,score.toRegular,fun i => yard.sound g hit.pos _, ?_⟩
  exact fun s hs i => ((score.change (Shape.rate_smul hs)).triangle hr
    (yard.sound g hit.pos _)).toRegular

theorem ripe [NeZero M] (hp : Halves W P) (hit : Paint h m g.w) (ha : 0 ≤ a)
    (ho : Hoist W P g f d a v vol) {q : ℝ} (hq : 0 < q)
    (stay : (stall W P g f).Stays W.E (J M) d a q) :
    Ripe ((stall W P g f).row W.E (J M) d a q) :=
  (ho.yield hq).ripe W.excellent.radial.closed
    (W.excellent.radial.pulse_tidy W.excellent.shimmers (J M))
    (yard.stall_sound hp hit) ha stay

end Yard

end OAI.NumberTheory.Langlands.BlochKato.TP.Y

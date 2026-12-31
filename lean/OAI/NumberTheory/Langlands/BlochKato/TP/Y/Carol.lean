module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Vocal

/-!
# Choices of solutions; formula for Y moves

Spare index z and single spare marker p are fixed. Besides the spare
sector and raw unary solution, keep a correction term (linear in
amplitude) using the active axis as spare. This correction, like the
spare term, is *global*: independent of the place and depth.

A θᵥ is `verse` (raw). Its recentring is `aria`. Lastly subtracting
the correction gives the Y move `Z`. Horizontality uses all three.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Module ℚ V] [Quartic] [Package] [ActorLaws]

def Singing (w : Widths) (z x : ℕ) : Prop := x ≠ z ∧ w.b x = 1

def whisper (M : ℕ) (u : V) := (M:ℚ)⁻¹ • u
def tone (M : ℕ) (u : V) (a : ℕ) := a • whisper M u

structure Carol (M z : ℕ) where
  spare : w.b z = 1
  p : V
  paint : Paint h M p
  base : stage W M
  floor : Stem W z p base
  bar : ℕ → V → stage W M
  correction {x} : Singing w z x → ∀ {u}, h u = 1 → Stem W x (whisper M u) (bar x u)
  verse : ℕ → V → Place ℚ → ℝ → stage W M
  vocal {x} : Singing w z x → ∀ u v {b}, 1 ≤ b → Vocal W z p x u v b (verse x u v b)

variable {W} {M z x : ℕ} (car : Carol W M z)

namespace Carol

def aria (x : ℕ) (u : V) (a : ℕ) (v : Place ℚ) (b : ℝ) : stage W M :=
  car.verse x (tone M u a) v b - car.base

def echo (x : ℕ) (u : V) (a : ℕ) : stage W M :=
  a • car.bar x u

def Z (x : ℕ) (u : V) (a : ℕ) (v : Place ℚ) (b : ℝ) : stage W M :=
  car.aria x u a v b - car.echo x u a

variable {b : ℝ}

theorem aria_mem (hx : Singing w z x) (hb : 1 ≤ b) (u a v l) :
    car.aria x u a v b l ∈ W.B.slot W.E _ (perch K x v b) :=
  sub_mem ((car.vocal hx _ v hb).mem l)
    (Budget.slot_mono W.excellent.radial.closed (perch_nonneg K _ _ hb) (car.floor.mem l))

theorem echo_mem (hx : Singing w z x) {u} (hu : h u = 1) (a l) :
    car.echo x u a l ∈ W.B.slot W.E _ 0 :=
  nsmul_mem ((car.correction hx hu).mem l) a

theorem Z_mem (hx : Singing w z x) {u} (hu : h u = 1) (hb : 1 ≤ b) (a v l) :
    car.Z x u a v b l ∈ W.B.slot W.E _ (perch K x v b) :=
  sub_mem (car.aria_mem hx hb u a v l)
    (Budget.slot_mono W.excellent.radial.closed (perch_nonneg K _ _ hb)
      (car.echo_mem hx hu a l))

theorem Z_compat (hx : Singing w z x) {b'} (hb : 1 ≤ b) (le : b ≤ b') (u a v l) :
    car.Z x u a v b' l - car.Z x u a v b l ∈ W.B.slot W.E _
      (perch K x v b' - b • tack K x v) := by
  simp only [Z,aria, LinearMap.sub_apply, sub_sub_sub_cancel_right]
  exact (car.vocal hx _ v hb).compat (car.vocal hx _ v (hb.trans le)) le l

end Carol

end OAI.NumberTheory.Langlands.BlochKato.TP.Y

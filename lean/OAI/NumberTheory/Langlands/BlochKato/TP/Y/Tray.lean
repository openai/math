module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Show
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fiber
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.J.Coeff

/-!
# The three-axis turn, used as a slot interpolation port

Includes tools for the dummy axes of the blank and unary turns.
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

structure Yard (c : Catalog S (Pole K)) (μ : Mix S V) : Prop extends
    Show (Chart.little K) w c μ W.B W.E h W.m where
  height_zero : h 0 = 0
  height (p) : 0 ≤ h p

variable {m M : ℕ}

def branchTip (f : Fiber m M) := (J.into M) ∘ f.point

abbrev flute (g : Turn V) (f : Fiber m M) :=
  (g.wall W.m).shape W.B ∘ branchTip f

def stall (P : Prism W.B) (g : Turn V) (f : Fiber m M) : Port W.B (J m) :=
  ⟨P, flute W g f⟩

/-- Flutes with zero, one, and two active marks. The location z is
the spare axis and p is its marker. -/
abbrev ch0 (z : ℕ) (p : V) (M : ℕ) :=
  (Wall.mk (Mark.zero W.R) (Mark.zero W.R) (W.m z p)).shape W.B ∘ J.into M

abbrev ch1 (z : ℕ) (p : V) (M : ℕ) (x : ℕ) (q : V) :=
  (Wall.mk (W.m x q) (Mark.zero W.R) (W.m z p)).shape W.B ∘ J.into M

abbrev ch2 (z : ℕ) (p : V) (M : ℕ) (x y : ℕ) (q r : V) :=
  (Wall.mk (W.m x q) (W.m y r) (W.m z p)).shape W.B ∘ J.into M

theorem ch1_zero (z p M x) : ch1 W z p M x 0 = ch0 W z p M := by
  rw [ch1,W.scroll.zero]

theorem ch2_root (z p M x y q) : ch2 W z p M x y q 0 = ch1 W z p M x q := by
  rw [ch2,W.scroll.zero]

theorem Yard.ch2_leaf (yard : Yard W c μ)
    {x y z : ℕ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (p r : V) :
    ch2 W z p M x y 0 r = ch1 W z p M y r := by
  rw [← ch2_root _ _ _ _ _ x]
  exact congrArg (· ∘ (J.into M)) (yard.swap ⟨x,y,z,0,r,p,xy,xz,yz⟩).symm

structure Paint (h : V → ℝ) (m : ℕ) (p : V) : Prop where
  many : 2 ≤ m
  norm : h p = 1/(m:ℝ)^2

omit [AddCommGroup V] [Division] [TorsionData] [Code.Phases]

theorem branchTip_injective [NeZero M] (f : Fiber m M) :
    Function.Injective (branchTip f) :=
  (J.into_injective M).comp f.inj

namespace Paint

variable {p : V} (hit : Paint h m p)
include hit

theorem large : 2 ≤ (m : ℝ) := by exact_mod_cast hit.many

theorem mpos : 0 < (m : ℝ) := lt_of_lt_of_le (by norm_num) hit.large

theorem pos : 0 < h p := hit.norm.symm ▸ one_div_pos.mpr (pow_pos hit.mpos _)

variable [NeZero m]

theorem count : 1 < (Fintype.card (J m) : ℝ) := by
  rw [← Nat.card_eq_fintype_card,J.nat_card,Nat.cast_pow]
  nlinarith only [hit.large]

theorem weight : (Fintype.card (J m) : ℝ) * h p = 1 := by
  rw [← Nat.card_eq_fintype_card,J.nat_card,Nat.cast_pow,hit.norm,
    mul_one_div_cancel (pow_pos hit.mpos _).ne']

end Paint

end OAI.NumberTheory.Langlands.BlochKato.TP.Y

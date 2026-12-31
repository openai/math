module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Length
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Output
import Mathlib.Tactic.LinearCombination

/-!
# Sector independence survives any base relation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open Fusion

variable {L Δ : Type} [CompleteLattice L]
variable (D : Length L)

/-- One rectangle with base relation and wall sectors. -/
structure Deck (L Δ : Type) where
  W : L
  Z : L
  wall : Δ → ℝ → L

namespace Deck
variable (d : Deck L Δ)

/-- Cost of base relation in W. -/
def area := D.d d.W - D.d d.Z

/-- Sector cut, modulo base relation. -/
def cut (η : Δ) (t : ℝ) := d.Z ⊔ d.wall η t

/-- Cost of sector after base relation. -/
def bill (η : Δ) (t : ℝ) := D.d d.W - D.d (d.cut η t)

/-- Lattice conditions. -/
structure Valid : Prop where
  w : D.ok d.W
  z : D.ok d.Z
  le : d.Z ≤ d.W
  wall (η t) : D.ok (d.wall η t)
  wall_le (η t) : d.wall η t ≤ d.W

variable {D d}

theorem Valid.cut_ok (h : d.Valid D) (η : Δ) (t : ℝ) :
    D.ok (d.cut η t) :=
  D.sup h.z (h.wall ..)

theorem Valid.cut_le (h : d.Valid D) (η : Δ) (t : ℝ) :
    d.cut η t ≤ d.W :=
  sup_le h.le (h.wall_le ..)

variable (D d)

/-- Through a validity range, the sector conditions are independent in W,
before taking base relation. -/
def Independent (ok : ℝ → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → Δ} {t : ι → ℝ},
    Function.Injective η → (∀ i, 0 ≤ t i) → ok (∑ i, t i) →
    D.d d.W - D.d (⨅ i, d.wall (η i) (t i)) =
      ∑ i, (D.d d.W - D.d (d.wall (η i) (t i)))

variable {D d} {ok : ℝ → Prop}
variable {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → Δ} {t : ι → ℝ}

namespace Independent
variable (h : d.Independent D ok) (v : d.Valid D)
include h v

theorem total (he : Function.Injective η) (ht : ∀ i, 0 ≤ t i) (ho : ok (∑ i, t i)) :
    D.d d.W - D.d (⨅ i, d.cut (η i) (t i)) = ∑ i, d.bill D (η i) (t i) :=
  D.relax v.w (fun _ => v.wall ..) (fun _ => v.cut_ok ..)
    (fun _ => le_sup_right) (fun _ => v.cut_le ..) (h he ht ho)

theorem sum_le (he : Function.Injective η) (ht : ∀ i, 0 ≤ t i) (ho : ok (∑ i, t i)) :
    ∑ i, d.bill D (η i) (t i) ≤ d.area D := by
  rw [← h.total v he ht ho]
  exact sub_le_sub le_rfl (D.mono v.z (D.iInf (fun _ => v.cut_ok ..)) (le_iInf (fun _ => le_sup_left)))

theorem pair_le {a b : Δ} (he : a ≠ b) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ho : ok (s+t)) :
    d.bill D a s + d.bill D b t ≤ d.area D := by
  simpa using h.sum_le v (η := fun i : Bool => if i then a else b)
    (t := fun i => if i then s else t)
    (by rintro (_|_) (_|_) <;> simp [he,he.symm])
    (by rintro (_|_) <;> assumption') (by simpa)

theorem marked (hm : ∀ {s t}, ok t → s ≤ t → ok s)
    {r : Rim} {x : ℝ} (ha : d.area D = r.full x)
    (hb : ∀ a t, 0 ≤ t → ok t → d.bill D a t = r.basic x t) :
    Marked D.d d.W d.Z d.wall r x ok where
  full := ha
  joint η s he hs ho := by
    refine (h.total v he hs ho).trans ?_
    simp only [Rim.basic, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hb _ _ (hs i) (hm ho
      (Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)))

end Independent
end Deck

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot

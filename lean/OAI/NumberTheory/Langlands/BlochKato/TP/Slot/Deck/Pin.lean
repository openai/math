module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck
import Mathlib.Tactic.LinearCombination

/-!
# Sector pin exactness

Given an increase over a smaller rectangle (in x), mark also
by the smaller wire (`pin`). Outside sectors, base quotient
pulls, so smaller injects larger. On individual sectors on both,
we want wall cost difference after pinning. The exact obstruction:
injection defect for mapping the wall cost itself.

Crucially:

* Using an extra wall sector bounds defect for any one sector.
  Only independence for raw wires is needed!
* Defect subadditive under rectangle expansions when two expanded
  costs jointly detect the original (meet of cuts).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck

open Fusion

variable {L Δ : Type} [CompleteLattice L]
variable (D : Length L) (d e : Deck L Δ)

/-- Between two rectangles. -/
structure Sub : Prop where
  w : d.W ≤ e.W
  z : d.Z ≤ e.Z
  wall (η t) : d.wall η t ≤ e.wall η t

theorem Sub.cut {d e : Deck L Δ} (h : d.Sub e) (η : Δ) (t : ℝ) :
    d.cut η t ≤ e.cut η t := sup_le_sup h.z (h.wall ..)

/-- On enlarging one axis, the base slot injects. -/
structure Link : Prop extends d.Sub e where
  lo : d.Valid D
  hi : e.Valid D
  pull : d.W ⊓ e.Z = d.Z

/-- Mark with an extra pin. -/
def pin : Deck L Δ := { e with Z := d.W ⊔ e.Z }

/-- Sector injection defect: kernel length for the piece. -/
def defect (η : Δ) (t : ℝ) :=
  D.cost (d.W ⊓ e.cut η t) (d.cut η t)

/-- Length difference expected for x-pin. `m` = spectator times base
area delta; `z` passive width, `c` its marker height. -/
structure Expect (ok : ℝ → Prop) (m z' c : ℝ) : Prop extends d.Link D e where
  indep : e.Independent D ok
  delta : e.area D - d.area D = m * z'
  delta_bill (η t) : 0 ≤ t → ok t → e.bill D η t - d.bill D η t = m * (t * c)
  anti {s t} : ok t → s ≤ t → ok s

namespace Link
variable {D d e} (h : d.Link D e)
include h

theorem valid : (d.pin e).Valid D where
  w := h.hi.w
  z := D.sup h.lo.w h.hi.z
  le := sup_le h.w h.hi.le
  wall := h.hi.wall
  wall_le := h.hi.wall_le

theorem area : (d.pin e).area D = e.area D - d.area D := by
  simp only [Deck.area, pin]
  have g := D.valuation h.lo.w h.hi.z
  rw [h.pull] at g
  linear_combination -g

theorem nonneg (η : Δ) (t : ℝ) : 0 ≤ d.defect D e η t :=
  D.cost_nonneg (D.inf h.lo.w (h.hi.cut_ok ..)) (h.lo.cut_ok ..)

theorem bill (η : Δ) (t : ℝ) :
    (d.pin e).bill D η t = e.bill D η t - d.bill D η t + d.defect D e η t := by
  rw [defect, D.cost_of_le (le_inf (h.lo.cut_le η t) (h.cut η t))]
  have v := D.valuation h.lo.w (h.hi.cut_ok η t)
  unfold Deck.bill
  have eq : (d.pin e).cut η t = d.W ⊔ e.cut η t := sup_assoc ..
  rw [eq]
  change D.d e.W - _ = _
  linear_combination - v

theorem expand {d₁ d₂ e₁ e₂ : Deck L Δ}
    (h₁ : d₁.Link D e₁) (h₂ : d₂.Link D e₂)
    (a₁ : d.Sub d₁) (a₂ : d.Sub d₂) (b₁ : e.Sub e₁) (b₂ : e.Sub e₂)
    {η : Δ} {t : ℝ}
    (hm : d.cut η t = d₁.cut η t ⊓ d₂.cut η t) :
    d.defect D e η t ≤ d₁.defect D e₁ η t + d₂.defect D e₂ η t := by
  let ok := D.inf h.lo.w (h.hi.cut_ok η t)
  rw [defect, hm]
  apply (D.cost_inf ok (h₁.lo.cut_ok ..) (h₂.lo.cut_ok ..)).trans
  exact add_le_add
    (D.cost_mono ok (D.inf h₁.lo.w (h₁.hi.cut_ok ..)) (h₁.lo.cut_ok ..)
      (inf_le_inf a₁.w (b₁.cut ..)))
    (D.cost_mono ok (D.inf h₂.lo.w (h₂.hi.cut_ok ..)) (h₂.lo.cut_ok ..)
      (inf_le_inf a₂.w (b₂.cut ..)))

end Link

namespace Expect
variable {D d e} {ok : ℝ → Prop} {m z c : ℝ} (h : d.Expect D e ok m z c)
include h

/-- Using an extra sector controls any defect. -/
theorem bound [Nontrivial Δ] (a : Δ) {s u : ℝ}
    (hs : 0 ≤ s) (hle : s ≤ u) (ho : ok u) :
    d.defect D e a s ≤ m * (z - u*c) := by
  obtain ⟨b,ne⟩ := exists_ne a
  have ht := sub_nonneg.mpr hle
  have i : (d.pin e).Independent D ok := h.indep
  have hl := i.pair_le h.toLink.valid ne ht hs (by rwa [sub_add_cancel])
  rw [h.toLink.bill, h.toLink.bill, h.toLink.area, h.delta,
    h.delta_bill b _ ht (h.anti ho (sub_le_self _ hs)),
    h.delta_bill a _ hs (h.anti ho hle)] at hl
  linear_combination hl + h.toLink.nonneg b (u-s)

end Expect

theorem Expect.marked {D : Length L} {d e : Deck L Δ} {ok : ℝ → Prop}
    {r : Rim} {x : ℝ} (h : d.Expect D e ok (r.f*x) r.z r.hz)
    (no_defect : ∀ a t, 0 ≤ t → ok t → d.defect D e a t = 0) :
    Marked D.d e.W (d.W ⊔ e.Z) e.wall r x ok := by
  have i : (d.pin e).Independent D ok := h.indep
  exact i.marked h.toLink.valid h.anti (h.toLink.area.trans h.delta) (fun a t ht ho => by
    rw [h.toLink.bill, no_defect a t ht ho, add_zero]
    exact h.delta_bill a t ht ho)

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck

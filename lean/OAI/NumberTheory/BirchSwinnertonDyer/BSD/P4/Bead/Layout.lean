module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.LayoutImpl

/-!
# Beads as dressed cells

This dress presents `B.word` in chosen gauges. In the implementation we
obtain it by capture at the hub, so captures there (and at extensions)
are strict; likewise for the local PMat description of the arrows on
these words.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory

variable {C : Context} (B : Bead C)

/-- Isomorphism specifying the gauge. -/
public noncomputable def dressIso (w) (τ) (L) :
    (B.cell w τ L).raw C {(B.x : ℝ)} ≅ B.word w τ L := by
  exact LayoutImpl.dressIso B w τ L

@[expose] public noncomputable section

/-- Cell presentation of the word. -/
@[instance_reducible]
def dress (w : Wrd Unit) (τ : ℕ := 1) (L : Leg := 0) : Dress C where
  cell := B.cell w τ L
  support := {(B.x : ℝ)}
  basis := Gauge.ofIso _ (B.dressIso w τ L)

theorem valid (w) (τ : ℕ := 1) (L : Leg := 0) : (B.dress w τ L).Valid := by
  exact LayoutImpl.valid B w τ L

@[simp] lemma dress_raw (w τ L) : (B.dress w τ L).raw = B.word w τ L := rfl
@[simp] lemma dress_cell (w τ L) : (B.dress w τ L).cell = B.cell w τ L := rfl
@[simp] lemma dress_support (w τ L) :
    (B.dress w τ L).support = {(B.x : ℝ)} := rfl

abbrev dressS (τ : ℕ := 1) := B.dress 1 τ
abbrev dressD (V) (τ : ℕ := 1) := B.dress (plus V B.hi) τ
abbrev dressL (V) (τ : ℕ := 1) := B.dress (plus V B.lo) τ
abbrev dressN (V) (τ : ℕ := 1) := B.dress (minus V B.hi) τ
abbrev dressH := B.dress 1 1 (-B.leg)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

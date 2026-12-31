module

public import OAI.NumberTheory.Langlands.Degree.DegreeEnergy
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Regular cuts for a supermodular degree

An endpoint is regular if its degree is finite and the resulting two
pieces both have finite energy. See Paper 9 S6–7 (grid finiteness).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Degree

open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D : Degree L) {x y : L}

open Classical in
/-- Nondependent choice of slice degree; matches `D.slice` on finite endpoints. -/
def slice' (h : x ≤ y) : Degree (RankIcc h) :=
  if hf : D x ≠ ⊥ ∧ D y ≠ ⊥ then D.slice h hf.1 hf.2 else 0

theorem slice'_eq (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    D.slice' h = D.slice h hx hy := dite_eq_left ⟨hx,hy⟩

theorem slice'_apply {h : x ≤ y} (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) (z : RankIcc h) :
    D.slice' h z = D z.val - D x := by
  rw [slice'_eq D h hx hy, slice_apply]

theorem total_slice' (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    (D.slice' h).total = (D y).toReal - (D x).toReal := by
  rw [slice'_eq D h hx hy, total_slice]

variable [RankCC L]

/-- A regular cut. -/
structure Regular (x : L) : Prop where
  finite : D x ≠ ⊥
  low : (D.slice' (bot_le : ⊥ ≤ x)).hn.L2
  high : (D.slice' (le_top : x ≤ ⊤)).hn.L2

open Classical in
/-- Energy on an interval; `∞` on invalid endpoints. -/
def sliceEnergy (h : x ≤ y) : ℝ≥0∞ :=
  if D x ≠ ⊥ ∧ D y ≠ ⊥ then (D.slice' h).energy else ∞

theorem sliceEnergy_eq (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    D.sliceEnergy h = (D.slice' h).energy :=
  ite_eq_left ⟨hx,hy⟩

theorem sliceEnergy_lt_top (h : x ≤ y) :
    D.sliceEnergy h < ⊤ ↔ D x ≠ ⊥ ∧ D y ≠ ⊥ ∧ (D.slice' h).hn.L2 := by
  rw [sliceEnergy, ← and_assoc]
  split
  next hf => rw [and_iff_right hf, energy_lt_top]
  next hf => rw [iff_of_false (lt_irrefl _) (mt And.left hf)]

theorem regular_iff : D.Regular x ↔
    D.sliceEnergy (bot_le : ⊥ ≤ x) < ⊤ ∧ D.sliceEnergy (le_top : x ≤ ⊤) < ⊤ := by
  rw [sliceEnergy_lt_top, sliceEnergy_lt_top]
  exact ⟨fun h => ⟨⟨D.bot_ne_bot,h.finite,h.low⟩,h.finite,D.top_ne_bot,h.high⟩,
    fun h => ⟨h.2.1,h.1.2.2,h.2.2.2⟩⟩

end Degree

end OAI.NumberTheory.Langlands

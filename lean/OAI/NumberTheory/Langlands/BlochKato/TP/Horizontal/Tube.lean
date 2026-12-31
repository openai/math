module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack

/-!
# A two-axis tube at finite scale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Y Pad

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Geometry of a finite horizontal docket. -/
structure Tube (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] where
  x : ℕ
  y : ℕ
  P : Pole K
  fee : Costs K
  α : ℝ
  β : ℝ
  /-- Budget for moment. -/
  M : ℝ

namespace Tube

variable (p : Tube K)

def bank : Costs K := poi p.x p.P + poi p.y p.P

def branch (v : Place ℚ) : Costs K :=
  p.bank + (4 * p.α) • wing K p.x v + (p.β + 4 * p.M) • wing K p.y v

def pin (v : Place ℚ) : Costs K := p.α • tack K p.x v

structure Adequate : Prop where
  ne : p.x ≠ p.y
  P : 0 ≤ p.P
  fee : 0 ≤ p.fee
  α : 1 ≤ p.α
  β : 1 ≤ p.β
  M : 0 ≤ p.M

/-- Every width increment nonnegative, x and y have the full
width of P. -/
structure Roomy (d : Costs K) : Prop where
  all (i) : 0 ≤ Pole.width (d.1 i)
  x : Pole.width p.P ≤ Pole.width (d.1 p.x)
  y : Pole.width p.P ≤ Pole.width (d.1 p.y)

variable {p}

lemma Roomy.add {d e} (h : p.Roomy d)
    (nn : ∀ i, 0 ≤ Pole.width (e.1 i)) : p.Roomy (d+e) :=
  ⟨fun i => by simpa using add_nonneg (h.all i) (nn i),
   by simpa using h.x.trans (le_add_of_nonneg_right (nn p.x)),
   by simpa using h.y.trans (le_add_of_nonneg_right (nn p.y))⟩

lemma Roomy.plus {d e} (h : p.Roomy d) (nn : 0 ≤ e) : p.Roomy (d+e) :=
  h.add (fun i => Pole.width_nonneg (nn.1 i))

variable (h : p.Adequate)
include h

lemma Adequate.α_nn : 0 ≤ p.α := zero_le_one.trans h.α

lemma Adequate.β_nn : 0 ≤ p.β := zero_le_one.trans h.β

lemma Adequate.bank_nn : 0 ≤ p.bank :=
  add_nonneg (poi_nonneg.mpr h.P) (poi_nonneg.mpr h.P)

lemma Adequate.pin_nn (v) : 0 ≤ p.pin v :=
  smul_nonneg h.α_nn (tack_nonneg ..)

lemma Adequate.bx_nn (v) : 0 ≤ (4 * p.α) • wing K p.x v :=
  smul_nonneg (by linarith [h.α]) (wing_nonneg ..)

lemma Adequate.by_nn (v) : 0 ≤ (p.β + 4 * p.M) • wing K p.y v :=
  smul_nonneg (by linarith [h.β,h.M]) (wing_nonneg ..)

lemma Adequate.grows (v) : p.bank ≤ p.branch v :=
  (le_add_of_nonneg_right (h.bx_nn v)).trans (le_add_of_nonneg_right (h.by_nn v))

lemma Adequate.branch_nn (v) : 0 ≤ p.branch v :=
  h.bank_nn.trans (h.grows v)

lemma Adequate.covers (v) {m} (nn : 0 ≤ m) (le : m ≤ p.M) :
    let d := p.bank + (4 * p.α) • wing K p.x v + (p.β + 4 * m) • wing K p.y v
    0 ≤ d ∧ d ≤ p.branch v :=
  ⟨add_nonneg (add_nonneg h.bank_nn (h.bx_nn v))
      (smul_nonneg (by linarith [h.β]) (wing_nonneg ..)),
   add_le_add le_rfl (smul_le_smul_of_nonneg_right (by linarith) (wing_nonneg ..))⟩

lemma Adequate.x_le (v) :
    (p.α-1) • wing K p.x v ≤ p.branch v := by
  refine le_add_of_le_of_nonneg ?_ (h.by_nn v)
  apply le_add_of_nonneg_of_le h.bank_nn
  exact smul_le_smul_of_nonneg_right (by linarith [h.α]) (wing_nonneg ..)

lemma Adequate.y_le (v) :
    (p.β-1) • wing K p.y v ≤ p.branch v := by
  apply le_add_of_nonneg_of_le (add_nonneg h.bank_nn (h.bx_nn v))
  exact smul_le_smul_of_nonneg_right (by linarith [h.M]) (wing_nonneg ..)

lemma Adequate.core : p.Roomy p.bank :=
  ⟨fun i => Pole.width_nonneg (h.bank_nn.1 i),
   by simp [bank,h.ne],
   by simp [bank,h.ne.symm]⟩

lemma Adequate.ray (v) : p.Roomy (p.branch v) :=
  (h.core.plus (h.bx_nn v)).plus (h.by_nn v)

lemma Adequate.signed (v) : p.Roomy (p.branch v - p.pin v) := by
  rw [branch,add_sub_right_comm, add_sub_assoc]
  refine (h.core.add ?_).plus (h.by_nn v)
  intro i
  rw [pin, wing, ← poi_badge, ← poi_badge]
  by_cases eq : p.x = i
  · subst i
    simp [width_badge]
    linarith [h.α]
  · simp [Ne.symm eq]

end Tube

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

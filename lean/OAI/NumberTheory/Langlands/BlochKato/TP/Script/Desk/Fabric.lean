module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Thread

/-!
# Algebra of filed modules with fees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V] [Module Torsion.P V]

/-- Point-actor pairs embedding into a finite product of spans. -/
def Listed (D : Desk b) (i : α) (M : Submodule K0 D.Double) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (s : J → Set D.Double), (∀ j, D.Filed i (s j)) ∧
    M ≤ ∏ j, Submodule.span K0 (s j)

def affordable (D : Desk b) (i : α) (w : ℝ) : Submodule K0 D.Double where
  carrier := {x | D.Shift (axial i (strip w)) x.2 ∧ D.Fine (axial i (w, 0)) x.2}
  zero_mem' := ⟨.zero, .zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' c _ ha := ⟨ha.1.smul c, ha.2.smul c⟩

structure Cloth (D : Desk b) (i : α) (w : ℝ) (M : Submodule K0 D.Double) : Prop where
  listed : D.Listed i M
  paid : M ≤ D.affordable i w

variable {i : α} {w w' : ℝ} {M M' : Submodule K0 D.Double}

namespace Listed

theorem unit (h : M ≤ 1) : D.Listed i M :=
  ⟨Empty, inferInstance, fun _ => ∅, fun j => j.elim, by simpa⟩

theorem span {s} (hs : D.Filed i s) : D.Listed i (Submodule.span K0 s) :=
  ⟨Unit, inferInstance, fun _ => s, fun _ => hs, by simp⟩

theorem mul (h : D.Listed i M) (h' : D.Listed i M') : D.Listed i (M * M') := by
  obtain ⟨J, _, s, hs, h⟩ := h
  obtain ⟨J', _, t, ht, h'⟩ := h'
  refine ⟨J ⊕ J', inferInstance, Sum.elim s t, ?_, ?_⟩
  · rintro (j|j)
    · exact hs _
    · exact ht _
  · rw [Fintype.prod_sum_type]
    exact Submodule.mul_le.mpr fun _ ha _ hb => Submodule.mul_mem_mul (h ha) (h' hb)

theorem reflects [Measured C] {h} (hb : b.Valid h)
    (hm : D.Listed i M) : D.Reflects i M :=
  let ⟨_, _, _, hs, hm⟩ := hm
  let hr := reflects_filed hb hs
  ⟨fun hz => hr.vanish (hm hz),
    fun hl z hz => hr.hit hl z (fun t => hm (hz t))⟩

end Listed
namespace Cloth

theorem zero : D.Cloth i w 0 := ⟨.unit bot_le, bot_le⟩

theorem one [IsOrderedAddMonoid P] : D.Cloth i 0 1 := by
  refine ⟨.unit le_rfl, fun z hz => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hz
  refine ⟨?_, ?_⟩
  · rw [map_zero, map_zero]
    exact Shift.scalar c
  · change D.Fine (axial i 0) _
    rw [map_zero]
    exact Fine.of_neutral (Shift.scalar c)

theorem mul (hm : D.Cloth i w M) (hm' : D.Cloth i w' M') :
    D.Cloth i (w + w') (M * M') := by
  refine ⟨hm.listed.mul hm'.listed, Submodule.mul_le.mpr fun a ha b hb => ⟨?_, ?_⟩⟩
  · rw [map_add, map_add]
    exact (hm.paid ha).1.mul (hm'.paid hb).1
  · rw [show (w + w', (0:ℝ)) = (w,0) + (w',0) by ext <;> simp, map_add]
    exact (hm.paid ha).2.mul (hm'.paid hb).2

theorem pow [IsOrderedAddMonoid P] (hm : D.Cloth i w M) (m : ℕ) :
    D.Cloth i (m * w) (M ^ m) := by
  induction m with
  | zero => simpa using (one (D := D) (i := i))
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hm

end Cloth

theorem Thread.cloth {v s} (h : D.Thread i v w s) :
    D.Cloth i w (Submodule.span K0 s) :=
  ⟨.span h.filed, Submodule.span_le.mpr fun x hx => ⟨h.shift x hx, h.fine x hx⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

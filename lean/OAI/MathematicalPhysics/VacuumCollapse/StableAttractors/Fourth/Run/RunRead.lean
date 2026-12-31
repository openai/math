module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Reading the solution

Helpers for applications of the Run API. Extract that the seam book
is valid at *every* reached atom (including the input atom); count
solution pieces and terminals while specializing the fits, provenance,
and payment claims at every index under a finite sum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false
public section
noncomputable section

open Ep (K)

variable [Epoch] {R : Region} {k : Shape}
  {c : Clock} {reach : ℋ Reach} {x : ℝ} {I : ℋ (Input R k)}
  {C : ℋ (Coupler k)} {B : ℋ (Book R k)}

namespace Input.Valid

variable (h : Input.Valid c reach x I) (p : ℋ Point) (hp : Ev (I.Reaches c.d reach p))
include h hp

theorem range {m : ℝ} (hm : K.Mag m p.node.freq) : m ∈ Set.Icc (R.base/2) x :=
  ⟨(h.freq p hp).1.le hm.bd, hm.lo.le (h.freq p hp).2⟩

theorem scale : ∃ m ∈ Set.Icc (R.base/2) x, K.Mag m p.node.freq := by
  obtain ⟨lo, hi⟩ := h.freq p hp
  obtain ⟨m, hm⟩ := hi.modt.mag lo.not_negl
  exact ⟨m, h.range p hp hm, hm⟩

end Input.Valid

namespace Book.Works

variable (w : Book.Works c C x B) (g : c.Good R) {a : ℋ (Atom R k)} {m : ℝ}
include w g

theorem at_atom (hs : Ev (R.safeAt c.δ a.pt)) (hm : K.Mag m a.M)
    (hr : m ∈ Set.Icc (R.base/2) x) : Book.WorksAt c C B a m := by
  refine w a ?_ _ ?_ hm
  · evt [hs, g.scope.margin.pos] with hs pos
    exact hs.mono (by linarith only [pos])
  · constructor <;> linarith only [hr.1, hr.2, R.base_pos]

theorem reached (h : Input.Valid c reach x I) {n l : ℋ ℕ}
    (hp : Ev (I.Reaches c.d reach ⟨n, l, a.node⟩)) (hm : K.Mag m a.M) :
    Book.WorksAt c C B a m := by
  refine w.at_atom g ?_ hm (h.range _ hp hm)
  evt [h.safe, hp] with hs hp
  exact hs ⟨n, l, a.node⟩ hp

end Book.Works

theorem spill_pos : 0 < spillGain := mul_pos Ep.a_pos (Epoch.tiny_pos _)

/-- Spill factor charged using only a *lower* bound on the number l of spills. -/
theorem spill_bd (b : ℝ) {l : ℋ ℕ} {n : ℝ} (h : Ev (n ≤ l)) :
    K.Bd (b - spillGain*n) (K.val ^ (b - spillGain*l)) := by
  apply Scale.Bd.of_le
  evt [h]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h spill_pos.le) _)

/-- The per-term weight envelope in scalable form. -/
theorem weight_dom {d : ℋ ℝ} {j : ℋ (Term R k)} (h : Ev (j.Paid d reach x I)) :
    K.g.Dom j.weight
      (Real.exp (k.rate R * (j.atom.s - I.start.s)) *
        K.val ^ (fee * (Ep.a+x) - spillGain*j.l)) :=
  Gauge.Dom.of_le (h.mono fun p => p.cost.trans (le_abs_self _))

namespace Solution.Good
variable {S : ℋ (Solution R k)} (s : Solution.Good c reach x C B I S) {i : ℋ ℕ}
include s

theorem card :
    K.Bd (fee * (Ep.a + x)) ((Finset.range S.pieces).card : ℋ ℝ) ∧
    K.Bd (fee * (Ep.a + x)) ((Finset.range S.stops).card : ℋ ℝ) := by
  simp only [Finset.card_range]
  constructor <;> apply Scale.Bd.of_le <;> evt [s.size] with h <;>
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  · exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) h
  · exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) h

theorem piece_info (hi : Ev (i ∈ Finset.range S.pieces)) :
    Ev (i < S.pieces) ∧ Ev ((S.piece i).Paid c.d reach x I) ∧
      Ev ((S.piece i).Fits c.d B) := by
  rw [← Ev.and_iff, ← Ev.and_iff]
  evt [s.piece, hi] with h hi
  have lt := Finset.mem_range.mp hi
  exact ⟨lt, (h i lt).1, (h i lt).2.2⟩

theorem stop_info (hi : Ev (i ∈ Finset.range S.stops)) :
    Ev ((S.stop i).Paid c.d reach x I) ∧ Ev (¬ I.Can (S.stop i).point) := by
  rw [← Ev.and_iff]
  evt [s.stop, hi] with h hi
  exact h i (Finset.mem_range.mp hi)

end Solution.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

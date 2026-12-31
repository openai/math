module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.TrialTile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Opens

/-!
# Tiles fly with the pilot

Taking wire samples piecewise rather than just in total is needed by the
Laurent compiler. We express identities on one-coordinate slices by the
linear `scan` maps.

Opening a constraint requires taking new tiles in a *reduced* budget,
mapping forward by an opening column, and realizing this request together
with the original tiles. If the column leaves an axis unchanged, the
slices are consistent along that axis since the column commutes with the
projection there. Then divide out the column, at actor level.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b}

omit [Scalar C] [Division] [TorsionData] in
theorem Board.within_of_wire [IsOrderedAddMonoid P] {p} {x : b.Sample}
    (hx : ∀ ε, x ε ∈ b.grid.wire p) : Board.Within p x := by
  intro ε
  exact b.grid.wire_mono (le_add_of_nonneg_right
    (fun _ => (strip_nonneg _).mpr ε.property.le)) (hx ε)

namespace Desk

def Steers (D : Desk b) {J : Type} (line : (J → b.grid.Space) → Prop) : Prop :=
  ∀ {p} {x : J → b.Sample}, (∀ j, Board.Within p (x j)) →
    (∀ ε, line (fun j => x j ε)) →
      ∀ᶠ F in D.pilot, ∀ v, line (fun j => D.act (F (x j)) v)

theorem steers_true {J : Type} : D.Steers (fun _ : J → _ => True) :=
  fun _ _ => Eventually.of_forall fun _ _ => trivial

theorem steers_line {l : Lens V} (hl : l.Valid) (i) : D.Steers (b.line i l) :=
  fun hw hy => D.ev_line hl hw hy

variable [Fintype α] [Measured C] [IsOrderedAddMonoid P]
  (R : b.grid.Rect) {ρ : Rate} {d : Ruler} {p : α → P}

/-- Ordinary tiles. -/
theorem fly {x : b.Sample} (hg : d.Good ρ p) (hx : ρ.Within p x) :
    ∀ᶠ F in D.pilot, ∃ y : d.foot p → D.R,
      (∀ z, D.Shift (d.cube z.val) (y z)) ∧
      (∑ z, y z) = F x ∧
      ∀ i k, (∑ z, if z.val i = k then y z else 0) = F (R.scan d i k x) := by
  obtain ⟨y, hy, e, he⟩ := R.decompose d hg hx
  refine (eventually_all.mpr (fun z => D.ev_shift (Board.within_of_wire (hy z)))).mono ?_
  intro F hF
  refine ⟨fun z => F (y z), hF, by rw [← map_sum, e], fun i k => ?_⟩
  rw [← he, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

/-- Competing tiles, opening a constraint. Input samples `x` have budget
`p + s`, column `c` shifts by `s`; output tiles on footprint of `p`. -/
theorem Opens.fly {J : Type} [Finite J] {line : (J → _) → Prop} {c s}
    (hc : D.Opens line s c) (hs : D.Steers line)
    (hg : d.Good ρ p)
    {x : J → b.Sample} (hx : ∀ j, ρ.Within (p + s) (x j))
    (hl : ∀ ε, line (fun j => x j ε)) :
    ∀ᶠ F in D.pilot, ∃ y : d.foot p → D.R,
      (∀ z, D.Shift (d.cube z.val) (y z)) ∧
      ∀ j i k, s i = 0 →
        c j * (∑ z, if z.val i = k then y z else 0) = F (R.scan d i k (x j)) := by
  -- Open on samples.
  choose v hv e using fun ε => hc.fills _ _ (fun j => hx j ε) (hl ε)
  have hv' : ρ.Within p v := by
    intro ε
    simpa only [add_right_comm p s, add_sub_cancel_right] using hv ε
  obtain ⟨y, hy, _, he⟩ := R.decompose d hg hv'
  -- Map the new pieces forward before realizing.
  let z (t : d.foot p) (j : J) : b.Sample := fun ε => D.act (c j) (y t ε)
  have hz (t : d.foot p) j : Board.Within (d.cube t.val + s) (z t j) :=
    Board.within_of_wire fun ε => hc.shift j _ (hy t ε)
  have hzslice j i k (hi : s i = 0) :
      (∑ t, if t.val i = k then z t j else 0) = R.scan d i k (x j) := by
    funext ε
    rw [Finset.sum_apply, Grid.Rect.scan_apply, ← e]
    rw [Grid.Rect.bar, R.cell_actor (hc.shift j) hi, ← Grid.Rect.bar,
        ← Grid.Rect.scan_apply, ← he, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split
    · rfl
    · simp
  -- Divide at actor level.
  have hf (t : d.foot p) :
      ∀ᶠ F in D.pilot, ∃ u, D.Shift (d.cube t.val) u ∧ ∀ j, c j * u = F (z t j) := by
    filter_upwards [eventually_all.mpr (fun j => D.ev_shift (hz t j)),
      hs (hz t) (fun ε => hc.hit _)] with F hF hL
    simpa only [add_sub_cancel_right] using hc.factor hF hL
  refine (eventually_all.mpr hf).mono fun F hF => ?_
  choose u hu hu' using hF
  refine ⟨u, hu, fun j i k hi => ?_⟩
  rw [← hzslice _ _ _ hi, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split
  · exact hu' _ _
  · simp

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Script

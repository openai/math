module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Opening column constraints

An actor column "opens" a constraint if it successively fills it, in
each budget; other actor columns meeting the constraint are then divisible
by this one in the desk. Joint injectivity with the right shift suffices,
by length.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b}
  {J : Type}

structure Opens (D : Desk b) (line : (J → b.grid.Space) → Prop)
    (s : α → P) (c : J → D.R) : Prop where
  shift (j) : D.Shift s (c j)
  hit (x) : line (fun j => D.act (c j) x)
  joint : Grid.Joint (D.act ∘ c)
  fills (p) (y : J → b.grid.Space) : (∀ j, y j ∈ b.grid.wire p) → line y →
    ∃ x ∈ b.grid.wire (p - s), ∀ j, D.act (c j) x = y j

namespace Opens

variable {s t : α → P} {c : J → D.R} {line : (J → b.grid.Space) → Prop}

theorem one [Unique J] : D.Opens (fun _ : J → b.grid.Space => True) 0 (fun _ => 1) := by
  refine ⟨fun _ => Shift.one, fun _ => trivial, Grid.Joint.of_one default ?_, ?_⟩
  · intro x y e
    simpa using e
  · intro p y hy _
    exact ⟨y default, by simpa using hy default, fun j => by rw [Unique.eq_default j]; simp⟩

theorem translate (hc : D.Opens line s c) (u : D.Rˣ)
    (hu : D.Shift t u) (hi : D.Shift (-t) ↑(u⁻¹)) :
    D.Opens line (s + t) (fun j => c j * ↑u) := by
  refine ⟨fun j => (hc.shift j).mul hu, ?_, ?_, ?_⟩
  · intro x
    simp only [map_mul, Grid.Actor.mul_apply]
    exact hc.hit _
  · intro x y e
    have : D.act u x = D.act u y :=
      hc.joint fun j => by simpa using e j
    simpa only [← Grid.Actor.mul_apply, ← map_mul, Units.inv_mul, map_one,
      Grid.Actor.one_apply] using congrArg (D.act ↑(u⁻¹)) this
  · intro p y hy hl
    obtain ⟨x, hx, e⟩ := hc.fills p y hy hl
    refine ⟨D.act ↑(u⁻¹) x, ?_, fun j => ?_⟩
    · rw [← sub_sub, sub_eq_add_neg _ t]
      exact hi _ hx
    · rw [← Grid.Actor.mul_apply, ← map_mul, mul_assoc, Units.mul_inv, mul_one, e]

theorem factor [Finite J] (hc : D.Opens line s c) {a : J → D.R}
    (ha : ∀ j, D.Shift t (a j))
    (hl : ∀ x, line (fun j => D.act (a j) x)) :
    ∃ z, D.Shift (t - s) z ∧ ∀ j, c j * z = a j := by
  obtain ⟨v, e, hv⟩ := hc.joint.factor hc.shift (D.act ∘ a) (t - s) (fun p x hx => by
    rw [← add_sub_assoc]
    exact hc.fills _ _ (fun j => ha j _ hx) (hl x))
  obtain ⟨z, rfl⟩ := D.saturated c hc.joint v _ hv (fun j => ⟨a j, (e j).symm⟩)
  exact ⟨z, hv, fun j => D.injective (by rw [map_mul]; exact e j)⟩

end Opens

variable [Measured C] [AddCommGroup V] [Module Torsion.P V] {h : V → ℝ}
  {l : Lens V} {i : α}

/-- Length criterion for opening a column constraint. -/
theorem opens (hb : b.Valid h) (hl : l.Valid) {c : l.Index → D.R}
    (hs : ∀ j, D.Shift (axial i (strip (l.cost h))) (c j))
    (hc : D.OnLine i l c) (hj : Grid.Joint (D.act ∘ c)) :
    D.Opens (b.line i l) (axial i (strip (l.cost h))) c := by
  refine ⟨hs, hc, hj, ?_⟩
  intro p y hy hyn
  let q := p - axial i (strip (l.cost h))
  have hm j : (D.act (c j)).Sends q p := by simpa [q] using hs j q
  have le : (Grid.bundle hm).range ≤ b.lane i l p := by
    rintro _ ⟨x, rfl⟩
    rw [Grid.bundle, bipro.lift_apply]
    apply (hb.line_incl hl).mp
    simp only [Grid.Actor.Sends.incl_mor]
    exact hc _
  have eq : (Grid.bundle hm).range = b.lane i l p := by
    apply (len_faithful C).sb_eq le
    rw [hb.rank _ _ hl, ← hb.rect.length]
    exact (len C).rk_monic (hj.monic hm)
  obtain ⟨z, hz, e⟩ := (hb.mem_lineAt_iff hl).mpr ⟨hy, hyn⟩
  rw [Board.col, ← eq] at hz
  obtain ⟨x, hx⟩ := hz
  exact ⟨b.grid.incl q x, b.grid.incl_mem _ _, fun j =>
    by rw [← Grid.incl_bundle hm, hx, bipro.proj_tuple, e]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

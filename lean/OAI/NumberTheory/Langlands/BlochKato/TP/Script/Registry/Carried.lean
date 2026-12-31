module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Coach
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Race
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Drivers
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardBasic

/-! # Fill a coach using competing stencils -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open Spike ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V]
  {h : V → ℝ} {n : ℕ}

variable (m : Motor D h n) (e : Bool ↪ α)

private def line (b : Board C α P V) (i : α) :
    (col : Option (Lens V)) → (Block.Coord col → b.grid.Space) → Prop
  | none => fun _ => True
  | some l => b.line i l

omit [AddCommGroup V] [Scalar C] [Division] [TorsionData] in
private theorem mem {ε} {a : Block P V} {y}
    (hy : y ∈ liftAllowed b e ε a) :
    (∀ j, y j ∈ b.grid.wire (flat e a.pole + fun _ => strip ε)) ∧
      line b (e a.axis) a.col y := by
  rcases a with ⟨k,p,w,_|l⟩
  · exact ⟨fun ⟨⟩ => hy, trivial⟩
  · exact ⟨b.wire_of_mem_lineAt hy, _, hy⟩

private def jump (h : V → ℝ) (a : Block P V) : α → P :=
  axial (e a.axis) (strip (tax h a.col) + offset a.p)

private theorem driver_opens {a : Block P V} (ha : a.Valid) :
    D.Opens (line b (e a.axis) a.col) (jump e h a) (m.driver e a) := by
  rcases a with ⟨k,p,w,_|l⟩
  · let c := m.mv (e k)
    have hs := (Desk.Opens.one (D:=D) (J:=Unit)).translate (c.u p)
      (c.shift p) (c.shift_inverse p)
    simp only [jump, tax, map_zero, zero_add]
    simp only [zero_add, one_mul] at hs
    exact hs
  · let c := m.mv (e k)
    rw [jump, map_add]
    exact ((m.ev (e k)).opens l (ha l rfl)).translate (c.u p)
      (c.shift p) (c.shift_inverse p)

omit [AddCommGroup V] in
private theorem steers {a : Block P V} (ha : a.Valid) :
    D.Steers (line b (e a.axis) a.col) := by
  rcases a with ⟨k,p,w,_|l⟩
  · exact Desk.steers_true
  · exact Desk.steers_line (ha l rfl) _

section
omit [AddCommGroup V] [Division] [TorsionData]

private theorem flat_x (a : Block P V) :
    flat e (xFee a) = cover ∘ flat e a.pole := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨_,rfl⟩ := hi
    simp [xFee]
  · simp [flat_of_notMem _ _ hi]

private theorem flat_z (h : V → ℝ) (a : Block P V) :
    flat e (zFee h a) = cover ∘ (flat e a.pole - jump e h a) := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rcases eq_or_ne j a.axis with rfl|hj
    · have : a.p - (strip (tax h a.col) + offset a.p) =
          strip (width a.p - tax h a.col) := by rw [offset_eq, map_sub]; abel
      simp [jump, zFee, this, -map_sub]
    · simp [jump, zFee, Block.pole, e.injective.ne hj, hj]
  · have hi' : i ≠ e a.axis := fun him => hi ⟨_,him.symm⟩
    simp [jump, flat_of_notMem _ _ hi, hi']

private theorem neutral {c : Champ P V} {a : Block P V}
    (ha : a.pole = fun i => Poles.point (c.t i)) :
    (∀ i, width (flat e a.pole i) = 0) ∧
    flat e (invFee c) = cover ∘ (-flat e a.pole) := by
  rw [ha]
  constructor
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨_,rfl⟩ := hi; simp
    · simp [flat_of_notMem _ _ hi]
  · funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨_,rfl⟩ := hi; simp [invFee, ← map_neg]
    · simp [flat_of_notMem _ _ hi]

end

theorem carries [Fintype α] [IsOrderedAddMonoid P] [Measured C] [Module Torsion.P V]
    (hb : b.Valid h) (d : Ruler) {c} (hc : Bookable b e c) :
    ∃ w, Carries m e d c w := by
  obtain ⟨X, Z, hX, hZ, hlin, hblock, hs, hi⟩ := Desk.race (D := D) hb.rect d
    (fun j => line b (e (c.block j).axis) (c.block j).col)
    (fun j => flat e (c.block j).pole) (fun j => jump e h (c.block j))
    (fun j => m.driver e (c.block j)) c.eqn c.sel
    (fun j => driver_opens m e (hc.1.block j))
    (fun j => steers e (hc.1.block j))
    (fun ε hε =>
      let ⟨x, hx, hn⟩ := hc.2 ε hε
      ⟨x, fun t => (mem e (hx.mem t.1)).1 t.2,
        fun j => (mem e (hx.mem j)).2, hx.eqn, hn⟩)
  obtain ⟨hw, hp⟩ := neutral e hc.1.pole
  obtain ⟨u, he, hu⟩ := Desk.exists_unit hb hs hi hw
  obtain ⟨I, hI, ht⟩ := (Desk.fine_of_width_zero hb hu (by simp [hw])).hem d
  refine ⟨⟨X, Z, I⟩, fun j => ?_, fun j => ?_, ?_, ?_, hlin,
    fun j t r k hr => hblock j t r k (by simp [jump,hr])⟩
  · rw [flat_x]; exact hX j
  · rw [flat_z]; exact hZ j
  · rw [hp]; exact hI
  · change (X c.sel).total * I.total = 1
    rw [← he, ht, Units.mul_inv]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

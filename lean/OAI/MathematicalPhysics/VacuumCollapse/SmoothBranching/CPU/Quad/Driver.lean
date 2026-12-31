module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket

/-!
# Polynomial driver for gate emissions

See Cn, Cs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
@[expose] public section

noncomputable section

open Ultra Stab Code EAlg
open scoped FastInstances

abbrev P := Tagged.P Vars
abbrev Cell := SymIx → P

/-- Abstract gate driver. Arguments:
gate, cycle, wavelength, harmonic slope, normalized reader field,
leaf amplitudes. Returns the source amplitude (stripped). -/
class Driver where
  drive : Hy (Gate → ℤ → ℝ → V 2 → Fld → (Fin 4 → Cell) → Cell)

export Driver (drive)

variable [Bench] [Colors] [UIdx] (st : Station) (g : Gate) (c : ℤ)

/-- Gate Taylor surrogate of chamber field; input absolute,
output relative to mark (not scaled). -/
def cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) : V 4 → E :=
  Taylor.cut quadOrder (fun x => f (Colors.mark st g c + x))

def canvas : Canvas where
  write := g.kind = .write
  mark := Colors.mark st g c
  U i := cut st g c (Colors.face st (.arm (.into ⟨g, i⟩)) c).phase
  V := if g.kind = .write then cut st g c (Colors.red st g c).V else 0
  B := if g.kind = .write then cut st g c (Colors.red st g c).B else 0
  Y := if g.kind = .write then cut st g c (Colors.red st g c).Y else 0
  a := if g.kind = .write then (Colors.red st g c).a else 0

theorem isPoly_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 4 → E) :
    Taylor.IsPoly quadOrder (cut st g c f) :=
  Taylor.isPoly_cut

structure Canvas.Shape (w : Canvas) : Prop where
  U (i) : Taylor.IsPoly quadOrder (w.U i)
  V : Taylor.IsPoly quadOrder w.V
  B : Taylor.IsPoly quadOrder w.B
  Y : Taylor.IsPoly quadOrder w.Y

omit [Bench] [Colors] in
theorem Canvas.Shape.T {w : Canvas} (h : w.Shape) :
    Taylor.IsPoly (2 * quadOrder) w.T := by
  unfold Canvas.T
  by_cases e : w.write
  · simp only [e, ↓reduceIte, two_mul]
    exact ((h.U 0).mono (Nat.le_add_right _ _)).add (h.V.mul h.B)
  · simp only [ite_eq_right e]
    exact .const _

omit [Bench] [Colors] in
theorem Canvas.Shape.arg {w : Canvas} (h : w.Shape) (i : Fin 4) :
    Taylor.IsPoly (2 * quadOrder) (w.arg i) := by
  unfold Canvas.arg
  split
  · exact h.T
  · exact (h.U i).mono (by omega)

theorem canvas_shape : (canvas st g c).Shape := by
  refine ⟨fun _ => isPoly_cut .., ?_, ?_, ?_⟩
  all_goals
    dsimp only [canvas]
    split
    · exact isPoly_cut ..
    · exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

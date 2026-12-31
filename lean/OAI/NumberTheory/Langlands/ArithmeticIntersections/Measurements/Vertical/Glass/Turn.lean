module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Insert
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Feed

/-!
The gate for translating an endpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

inductive End where
 | row
 | power

namespace End

def low : End → Port → Bool
  | row, r => r.rowFirst
  | power, r => !r.rowFirst

def time : End → Port → ℝ
  | row, r => r.row
  | power, r => r.power

def b : End → Port → ℝ
  | row, r => r.bRow
  | power, r => r.bPower

def cost : End → Port → ℝ
  | row, r => -r.bRow
  | power, r => r.bPower

theorem time_eq (k : End) (r : Port) : r.time (k.low r) = k.time r := by
  by_cases h : r.row ≤ r.power
  · cases k <;> simp [Port.time,Port.lo,Port.hi,Port.rowFirst,h,time,low]
  have h' := le_of_not_ge h
  cases k <;> simp [Port.time,Port.lo,Port.hi,Port.rowFirst,h,h',time,low]

set_option backward.isDefEq.respectTransparency.types false in
theorem score_eq (k : End) (r : Port) : r.score none (k.low r) = fun x ↦ k.cost r * x := by
  cases k <;> simp only [Port.score,low,Port.inScore,Port.outScore]
  all_goals cases r.rowFirst <;> rfl

def transVal : End → Var → Poly p Var → Poly p Var → Poly p Var
  | row, o, D, Q => shearPoly o D Q
  | power, _, _, Q => Q

abbrev transPanel (k : End) (o : Var) (D : Signal p L) (G : Panel s p L) : Panel s p L :=
  { G with val := fun l i y x => k.transVal o (D l) (G.val l i y x) }

abbrev transStamp (k : End) (o : Var) (D : Signal p L) (T : Stamp s p N L) :
    Stamp s p N L :=
  ⟨T.tag, (fun l t i ↦ k.transVal o (D l) (T.val l t i)), T.rack.map (k.transPanel o D)⟩

theorem trans_tile (k : End) (o : Var) (D : Signal p L) (T : Stamp s p N L)
    (l t i y x) :
    (k.transStamp o D T).tile l t i y x = k.transVal o (D l) (T.tile l t i y x) := by
  cases k
  · rw [Stamp.tile,Stamp.tile,transVal,map_mul,Rack.val,Rack.val]
    refine congrArg₂ (· * ·) rfl ?_
    exact ((shearPoly o (D l)).toMonoidHom.map_finprod (Set.toFinite _)).symm
  · rfl

theorem fixed (k : End) (o : Var) (D : Signal p L) (T : Stamp s p N L)
    (h : ∀ l t i, Free o (T.val l t i))
    (hr : ∀ j l i y x, Free o ((T.rack.cell j).val l i y x)) :
    k.transStamp o D T = T := by
  cases k
  · refine congrArg₂ (Stamp.mk T.tag) (funext fun l ↦ funext fun t ↦
      funext fun i ↦ free_fix (h l t i) _) ?_
    refine congrArg (Rack.mk T.rack.board) (funext fun j => ?_)
    exact congrArg (fun v => { T.rack.cell j with val := v }) (funext fun l => funext fun i =>
      funext fun y => funext fun x => free_fix (hr j l i y x) _)
  · rfl

def jump {R : Type} [Semiring R] : End → ℕ → ℕ → R → R
  | row, a,b => binom b a
  | power, a,b => binom a b

end End

structure Turn where
  k : End
  o : Var
  r : Port
  n : ℕ

namespace Turn

variable (u : Turn)

def pane : Pane := ⟨u.k.low u.r,{u.o},u.n⟩

def time := u.k.time u.r
def rate := u.k.b u.r

abbrev one : Gate s p L := .one u.time

def jump {G : Gate s p L} {i} (x : Path G i) {J} : Poly p J → Poly p J :=
  u.k.jump (x.a u.o) (x.b u.o)

def patch (D : Signal p L) : Patch (s := s) (p := p) (L := L) u.one :=
  fun l _ _ x ↦ u.jump x (D l)

variable (f : Frame s) (M : Osc p L) (d : Penalty) (q : Caps) (D : Signal p L)

def gate : Gate s p L :=
  (u.pane.plug f M d q u.one).make (u.patch D)

def script : Script (u.gate f M d q D) Unit :=
  fun _ _ i y x ↦ u.jump ((u.pane.plug f M d q u.one).path i y x) (.X ())

end Turn
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

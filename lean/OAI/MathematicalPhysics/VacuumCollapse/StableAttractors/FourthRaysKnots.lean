module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Lens
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysRedshift -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene

-- internal

/-!
# Knot itineraries from the ray scanner
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Scan Kit Ep

theorem Ep.mem_bends [Epoch] [Cur] {b : Bend} :
    b ∈ bends ↔ ∃ l : Kit.Lens, l.Ok ∧ l.bend = b := /-impl-/
  Iff.rfl

namespace Scan

class Knots [Epoch] : Prop where
  /-- A gate-to-gate connection has to follow an intended wire. -/
  gates {x y : ℋ Node} {a b : ℋ Addr} {i j : ℋ ℤ}
      (h : PReach Region.interior.scene x y)
      (ha : Ev (a ∈ board.gates)) (hb : Ev (b ∈ board.gates))
      (ne : Ev ((a, i) ≠ (b, j)))
      (hx : ¬ K.Lo 0 (x.pt - gatePt a i)) (hy : ¬ K.Lo 0 (y.pt - gatePt b j)) :
    K.Mag 0 (y.freq / x.freq) ∧ ∃ p : ℋ Port,
      Ev (board.IsWire p ∧ p.gate = a ∧
        (board.dst p).gate = b ∧ i + board.shift p = j) ∧
      (¬ K.Lo 0 (x.dir - (gateZ p).2)) ∧
      ¬ K.Lo 0 (y.dir - (gateZ (board.dst p)).2)

  /-- Launch in a gate direction, reach a bend:
  the port begins a wire and the bend belongs to that wire. -/
  launch {x y : ℋ Node} {p : ℋ Port} {i : ℋ ℤ} {l : ℋ Kit.Lens}
      (h : PReach Region.interior.scene x y)
      (hp : Ev (board.HasPort p)) (hl : Ev l.Ok)
      (hx : ¬ K.Lo 0 (x.pt - gatePt p.gate i)) (hy : ¬ K.Lo 0 (y.pt - l.pt))
      (ang : ¬ K.Lo 0 (x.dir - (gateZ p).2)) :
    Ev (board.IsWire p ∧ l.track = p ∧ l.epoch = i)

  /-- No fast connection from printing to a gate. -/
  print_gate {x y : ℋ Node} {t : ℋ ℝ} {a : ℋ Addr} {i : ℋ ℤ}
      (h : PReach Region.interior.scene x y)
      (ha : Ev (a ∈ board.gates))
      (hx : ¬ K.Lo 0 (x.pt - station.mark.x t))
      (hy : ¬ K.Lo 0 (y.pt - gatePt a i)) :
    ¬ K.Mag 0 (Real.exp (y.t - x.t))

theorem knots : Usually Knots := /-impl-/ by
  refine Usually.mono AtlasDay.usually ?_
  intro _ h
  exact {
    gates := by
      intro x y a b i j path ha hb ne hx hy
      have m : Meets x (.gate a i) := ⟨ha, hx⟩
      exact ⟨AtlasDay.travel_freq path m, AtlasDay.gates path m ⟨hb, hy⟩ ne⟩
    launch := AtlasDay.launch
    print_gate := by
      intro x y t a i path ha hx hy
      exact AtlasDay.print_block path hx (k := .gate a i) ⟨ha, hy⟩
  }

end Scan

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

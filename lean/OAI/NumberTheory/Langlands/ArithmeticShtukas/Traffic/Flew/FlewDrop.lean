module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Flew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionEndShelter
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Farm.Ride

/-!
# Arc under retreat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Traffic

variable {u : Traffic R G s} {q : Fuel}
variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K}
    {δ : g.d.Leg → ℝ} {c : LongPlan g K J}

variable {p : Spark g} {d d' : J → g.d.Leg → ℝ} {t : Tempo V}
    {i : G.Pad U} {j j' : R.Pad V}

open _root_.CategoryTheory

namespace Flew

variable {e : LongPlan g K J} (f : Flew R S b t p h c d j) (drop : c.Cuts e)
include f drop

omit [Serre.Available] in
lemma retreat (r : RUp R q) : Flew R S b t p h e d j where
  flight :=
    ⟨f.flight.stabilizes, fun _ hv => f.flight.visits _ (drop.sub.subset hv)⟩
  ok := drop.lng.ok (U := V) f.ok
  twine := f.twine
  endpt := ⟨r.at_retreat drop.lng f.endpt.toAt, f.endpt.time⟩


lemma arc_drop [Theme.GrowLaw] [CableKit] (a : Runway G b p i t) (w : u.Transit D q S) :
    u.arc D b p i h c d j = u.arc D b p i h e d j := by
  obtain ⟨_, left⟩ := f.delivers a w
  obtain ⟨_, right⟩ := (f.retreat drop w.drive.toRUp).delivers a w
  let n := (u.fly b h).board (R.rPatch (.long c) (p.spin V d).toRamp) i
  obtain ⟨γ, q⟩ := left.wall
  have hx : (County.long c).Eligible V (p.spin V d).toRamp :=
    ⟨f.endpt.pal.eligible, f.ok⟩
  have apt : R.RApt (.long c) (p.spin V d).toRamp (i.roll b n) :=
    (Theme.Farm.zone_sub (β := γ) le_top).apt (left.fits left.board q)
  have apt' := w.drive.retreat hx apt drop.lng
  unfold arc
  rw [left.eq w.law left.board, right.eq w.law (n := n) ⟨apt'.works, left.board.links⟩]
  have e' := w.drive.walk_retreat w.law.toBasicLaw hx hx.nonempty (by exact le_rfl)
    apt f.endpt.apt q.le drop.lng
  exact congrArg (_ ≫ ·) e'

end Flew
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas

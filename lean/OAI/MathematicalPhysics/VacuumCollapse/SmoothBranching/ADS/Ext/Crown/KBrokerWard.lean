module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair

/-!
# Agreement through a stack of pens

In an unpaid installation, with bare veils and no riders,
indistinguishability in the terminal ground grammar pulls up
the stack at twin data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Score Pen ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [Press]
variable {p : Plan} {σ β ρ : Type}

namespace Agency

/-- Unpaid stack with twins at a point. -/
structure Twins (a : Agency p σ β ρ) (b c : Cases β ρ) (x : K4) : Prop where
  visits : ¬ p.visits
  rings : ¬ p.rings
  noPay (i) : a.noPay i
  twin (i) : (a.snap i b).Twin (a.snap i c) x
  mast (i) : ((a.terrain.soil i).mast b).Afloat x → ((a.terrain.soil i).mast c).Afloat x →
    ∀ k, (a.terrain.gear a.m a.t i).Freq k →
      ((a.terrain.soil i).mast b).tile k x = ((a.terrain.soil i).mast c).tile k x

end Agency

namespace User

variable [Chief] [Finite σ] {a : Agency p σ β ρ} {u : User a}
variable {b c : Cases β ρ} {x : K4} {d : MI σ}
variable {G : a.board.Stack} {s : Set p.tune.Packet}

/-- Twin agreement for stacks installed with the pen bonuses. -/
theorem Installed.ward
    (h : u.Installed (fun f g i => (a.rig f i).Bonus (a.setup g i) a.board) 0 G)
    (t : a.Twins b c x) (hd : d ∈ a.D)
    (start : ∀ ⦃f⦄, a.read u.root d f → f b.1 (b.2, x) = f c.1 (c.2, x))
    (hs : IsLowerSet s) :
    Agree (a.board.cuts G s d) b c x := by
  refine cutBackward (P := fun s => Agree (a.board.cuts G s d) b c x) hs ?_ ?_
  · rw [Board.cuts, h.last, Agency.read_last]
    rintro _ ⟨_, hf, rfl⟩ θ
    exact start hf
  · intro j
    cases j using p.packetCases with
    | pen i =>
      have ht : ((a.rig 0 i).snap b).Twin ((a.rig 0 i).snap c) x := by
        rw [← Snap.twin_free, Agency.rig_free, Agency.rig_free, Snap.twin_free]
        exact t.twin i
      exact (h.pen i).agree (t.noPay i) rfl ht (t.mast i) hd
    | guest g => exact (t.visits g).elim
    | tone g => exact (t.rings g).elim

end User

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStudio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationRouting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageApprox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Record

/-!
# Recipe advice

Elementary recipes and settings used in the actual factory (Vp).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

noncomputable section

open Ultra

structure Entry.Simple [Page.Alphabet] (e : Entry) : Prop where
  tape : Page.Simple e.1
  slots (n i) : ∃ q : ℚ, e.2.1 n i = q
  knobs (k) : ∃ q : ℚ, e.2.2 k = q

structure Recipe.Simple [Page.Alphabet] (c : Recipe) (B : Finset Meter) (n : ℕ) : Prop where
  seed : c.seed.Simple
  wires (i : Fin n) : Page.Simple (c.wires i)
  rods (i : B) : (c.rods i).Simple
  band : ∃ K > 0, c.Tapes B n (Page.Band K)

variable {θ : Turf}

structure Console.Preset [Ha.Recorder] (s : Console θ) : Prop where
  west : Ha.Recordable s.P s.setup
  east : Ha.Recordable s.P s.east
  presets (k) : k ∈ s.cmd.job.presets → ∃ q : ℚ, s.cmd.knobs k = q

class MasterSimple [Studio] [Page.Alphabet] [Ha.Recorder] : Prop where
  simple : Ev (∀ n, (press.series n).Simple press.desk.B press.desk.n)
  preset : Ev press.base.Preset

open scoped FastInstances Weyl.Fast

lemma Recipe.Tapes.band_play {K} {c : Recipe} {B} {n}
    (h : c.Tapes B n (Page.Band K)) (z : Volts B) (a : V n) :
    Page.Band K (c.play z a).1 := by
  let M : Submodule ℝ Page :=
    { carrier := {p | Page.Band K p}
      zero_mem' := Page.band_zero K
      add_mem' := Page.Band.add
      smul_mem' := fun r _ hp => Page.Band.smul hp r }
  exact h.play_mem M z a

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

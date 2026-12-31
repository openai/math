module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CabinSolver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ForgeSolver
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Hangar
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Feedback

/-! # Chamber solvers fixed during calibration

Paper IV §GM. Pin movement solvers, i.e., `Grimoire`; the choices
can stay fixed through calibration and actual use.

```
                             Entry     Forge     Exit
Minus (phase late):          Door      Forge     Cape
Main  (phase early):         Arch      Forge     Writing
```

Writing handled separately; the rest fit in a `Cabinet`.
We also define the basic raw operations on that cabinet, in
`Slate`. In particular a call for the Forge report at fixed
weather and proxy also uses Entry, to provide profile shapes.
Weather is clipped for each movement it is used on.
We also call Forge *ignition*, or *restoration* (digital).
Entry = *entrance*; Exit (Minus) = *exposure*.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField Cabin MemoryGeometry
open ResponseSwitch (Phase)

structure Cabinet (d : Dim) where
  door : Door d
  arch : Arch d
  forge (a : Phase) : Forge.Solver d a
  cape : Cape d

structure Licensed {d : Dim} (T : Studio d) (b : Cabinet d) : Prop where
  door : Door.Charter T b.door
  arch : Arch.Charter T b.arch
  forge (a) : T.Forged (b.forge a)
  cape : Cape.Charter T b.cape

/-- The pinned solvers. -/
class Grimoire [Width] where
  desk (i : ℕ) : Cabinet (Width.table i)

namespace Grimoire
variable [Width] [Grimoire]

abbrev door (i) := (desk i).door
abbrev arch (i) := (desk i).arch
abbrev forge (i) (a) := (desk i).forge a
abbrev cape (i) := (desk i).cape

class Sound [Scale] [Params] [Rental] [Roster] [Fleet] : Prop where
  sound : Ev i, Licensed (Studio.current i) (desk i)

end Grimoire

-- Only to totalize the choice in `pin`.
local instance {d : Dim} : Nonempty (Cabinet d) := by
  refine ⟨default, default, fun a => ?_, default⟩
  let c : ResponseSwitch.Bill d.toDim a := ⟨⟨0, 0, 0, 0⟩, 0, 0⟩
  exact ⟨⟨⟨0, 0, 0⟩, 0⟩,
    fun _ => .plus, fun _ _ _ _ => ⟨0, c, 0, 0⟩⟩

theorem pin : WStep (Cabin.Granted Forge.Granted) (Grimoire : Grimoire.Sound) := by
  filter_upwards
  intros
  let book : Grimoire := ⟨fun i => Classical.epsilon (Licensed (Studio.current i))⟩
  refine ⟨book, ⟨?_⟩⟩
  filter_upwards [Granted.door, Granted.arch, Granted.cape,
    Forge.Granted.forge]
  rintro i ⟨d, hd⟩ ⟨a, ha⟩ ⟨c, hc⟩ h
  choose f hf using h
  exact Classical.epsilon_spec ⟨⟨d, a, f, c⟩, hd, ha, hf, hc⟩

/-! ## Calls on the pinned solvers -/

open LocalizedVorticity SDK Concert
open scoped FastVector

namespace Slate

variable {d : Dim} (T : Studio d) (D : Cabinet d)

abbrev score (p : Phase) : MotionSchedule :=
  match p with
  | .late => D.door.score
  | .early => D.arch.score

/-- Clipped environments for the movement. (Last Main movement
further divided.) -/
def clip (p : Phase) (m : Movement) (e : Env) : Env :=
  (T.caps p).clip (m.slot p) e

/-- Entrance result: profiles for the ignition. -/
def profile (p : Phase) (e : Env) : d.Cargo p → VF :=
  match p with
  | .late => D.door.profile (clip T .late .entry e)
  | .early => D.arch.profile (clip T .early .entry e)

/-- Entrance measurements. -/
def survey (p : Phase) (e : Env) : Tape → Bridge.Survey (d.Cargo p) :=
  match p with
  | .late => D.door.survey (clip T .late .entry e)
  | .early => D.arch.survey (clip T .early .entry e)

/-- Ignition; optionally plugging a proxy for emissions. -/
def report (p : Phase) (e : Env) :=
  (D.forge p).run (clip T p .forge e) (profile T D p e)

/-- Ignition result: profiles for the exit (exposure or writing). -/
def tip (p : Phase) (e : Env) : d.Exit p → VF :=
  (D.forge p).profile (clip T p .forge e)

/-- Minus exposure (calls with possibly fictitious visibility β). -/
def unveil (e : Env) :=
  D.cape.launch (clip T .late .exit e) (tip T D .late e)

/-- Pilot at exposure. -/
def pilot (e : Env) :=
  D.cape.pilot (clip T .late .exit e) (tip T D .late e)

abbrev busyIn (d : Dim) (p : Phase) := d.cell (Crew.busy p) → VF

/-- Interaction with the incoming sign/seed carriers.
β used only for Minus. -/
def greet (p : Phase) (e : Env) (β : ℂ) : busyIn d p → Tape :=
  match p with
  | .late => fun g => D.door.emission (clip T .late .entry e) g β
  | .early => fun g => D.arch.emission (clip T .early .entry e) (g ())

def busylevel (e : Env) (g : busyIn d .early) :=
  D.arch.busy (clip T .early .entry e) () (g ())

/-! ## Qualifications -/

abbrev fuse : Set ℝ := Ico 0.130 0.153

/-- Weather bar (both entrances, ignition and Minus exit).
Main: through prefix only. -/
def Suit : Phase → Env → Prop
  | .late => fun e =>
    Hangar.MinusSeal (T.caps .late) T.x.Em e ∧ Hangar.MinusSeal (T.caps .late) T.x.Ei e
  | .early => Hangar.Fits (T.caps .early) fuse T.x.Eo

/-- Entry credential for Forge, given optional feedback proxy.
Also need `Forge.Ready` (qualification at working commands). -/
abbrev Pass (p : Phase) (e : Env) :=
  PacketExpression.Pass (T.caps p) (T.active p)
    (D.forge p).score (clip T p .forge e) (profile T D p e)

variable {T D} {p : Phase} {e : Env}

lemma Suit.entry (h : Suit T p e) :
    Hangar.Ambient (T.caps p) univ (T.active p) (clip T p .entry e) := by
  cases p
  · exact h.1.fits _ _ (subset_univ _)
  · exact h (Movement.start .early .entry) (Movement.finish .early .entry)
      (Ico_subset_Ico le_rfl (by norm_num [Movement.finish, Movement.start]))

lemma Suit.ignition (h : Suit T p e) :
    Hangar.Ambient (T.caps p) univ (T.active p) (clip T p .forge e) := by
  cases p
  · exact h.1.fits _ _ (subset_univ _)
  · exact h (Movement.start .early .forge) (Movement.finish .early .forge)
      (Ico_subset_Ico (by norm_num [Movement.start]) le_rfl)

lemma Suit.mild (h : Suit T .late e) :
    (T.caps .late).Mild T.x.Ei univ (clip T .late .entry e) :=
  (h.2.fits _ _ (subset_univ _)).mild

lemma Suit.exit (h : Suit T .late e) :
    Hangar.Ambient (T.caps .late) univ T.x.Em (clip T .late .exit e) :=
  h.1.fits _ _ (subset_univ _)

lemma Suit.pass (h : Suit T p e) (b : Licensed T D) {q}
    (hq : PacketExpression.Accept (T.caps p) (D.forge p).score.I q) :
    Pass T D p e q := by
  refine ⟨(h.ignition.mono (subset_univ _)).mild, ?_, hq⟩
  cases p
  · exact b.door.polished.profiles (h.entry.mono (subset_univ _)).mild
  · exact b.arch.profiles (h.entry.mono (subset_univ _)).mild

lemma Suit.closed (h : Suit T p e) (b : Licensed T D) :
    Pass T D p e none :=
  h.pass b trivial

lemma Suit.arranged (h : Suit T .late e) (b : Licensed T D) :
    Cape.Arranged T D.cape.score (clip T .late .exit e) (tip T D .late e) :=
  ⟨(h.exit.mono (subset_univ _)).mild,
    (b.forge .late).profiles (h.ignition.mono (subset_univ _)).mild⟩

end Slate
end StableCascade.CapsuleExposure

namespace StableCascade.Aura

open Analysis.AsymptoticField CapsuleExposure MemoryGeometry

/-- Emission notes for the emitting gates: for qualified inputs,
with given representatives of the incoming velocities, get
representatives of the proxy outputs with `Aura.Paid` witnesses,
using these solver scores. (Writing handled separately.) -/
class Ear [Scale] [Params] [Width] [Rental] [Grimoire] [Gates] : Prop where
  door : Enters .late (fun i => (Grimoire.door i).score)
  arch : Enters .early (fun i => (Grimoire.arch i).score)
  cape : Exposes (fun i => (Grimoire.cape i).score)
  forge (p) : Forges p (fun i => (Grimoire.forge i p).score)

end StableCascade.Aura

end

end

end OAI.MathematicalPhysics.NavierStokes

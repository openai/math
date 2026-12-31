module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Wires
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantControls

/-!
# The secant challenge on the mesh

We set up the internal protocol for proving slot sensitivity (§11).
We'll use the input tests both on triples of *sessions* and (for using
the sensitivity result) on triples of *rows* (primary inputs).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.PhysicalCascade
  StableCascade.CapsuleExposure StableCascade.Mesh StableCascade.Calendar Set
open scoped Analysis.VectorCalculus.FastVector

/-!
## Secant bills for arrays and càdlàg histories
-/

namespace Sec.Bill

variable {P : Sec} {A : ℝ}

section

variable {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, SMul ℝ (E i)]
variable {f : Fork → ∀ i, E i}

theorem dim (h : P.Bill A f) (i) : P.Bill A (fun b => f b i) :=
  ⟨fun l => (norm_le_pi_norm (chg l f) i).trans (h.diff l),
   (norm_le_pi_norm (bend P.t f) i).trans h.defect⟩

theorem pi [Nonempty I] (h : ∀ i, P.Bill A (fun b => f b i)) : P.Bill A f :=
  ⟨fun l => (pi_norm_le_iff_of_nonempty _).mpr fun i => (h i).diff l,
   (pi_norm_le_iff_of_nonempty _).mpr fun i => (h i).defect⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fork → Cad E}

theorem time (h : P.Bill A f) (t) : P.Bill A (fun b => f b t) :=
  ⟨fun l => Cad.norm_le_iff.mp (h.diff l) t, Cad.norm_le_iff.mp h.defect t⟩

theorem cad (h : ∀ t, P.Bill A (fun b => f b t)) : P.Bill A f :=
  ⟨fun l => Cad.norm_le fun t => (h t).diff l, Cad.norm_le fun t => (h t).defect⟩

end

variable {k : ℕ} {L : ℝ} {f : Fork → SmTime k L}

theorem atTime (h : P.Bill A f) (t) : P.Bill A (fun b => f b t) :=
  ⟨fun l => SmTime.norm_le_iff.mp (h.diff l) t, SmTime.norm_le_iff.mp h.defect t⟩

theorem smTime (h : ∀ t, P.Bill A (fun b => f b t)) : P.Bill A f :=
  ⟨fun l => SmTime.norm_le_iff.mpr fun t => (h t).diff l,
   SmTime.norm_le_iff.mpr fun t => (h t).defect⟩

end Sec.Bill

variable [Params] [Scale] [Width]

/-!
## Cargo

For a packed cargo at any dock, open the cargo by port and measure
at any derivative order. Order `m` recovers the built-in norm. For
secant estimates we retain that order for the defect and can use
higher orders for the base and changes, in the **same** packet type.

Arguments `p` (phase) and `d` (dock) are explicit: the data on
a wire may be given by another type expression, like `SideQ`.
-/

namespace Sec

open StableCascade.CascadeTransport
open StableCascade.ResponseSwitch (Phase)

variable {i : ℕ}

/-- Secant bill for a packed cargo; absolute base at `kb`,
differences at `kd`, defect at order `m`. -/
def Cargo (P : Sec) (p : ResponseSwitch.Phase) (d : Dock) (kb kd : ℕ) (A M : ℝ)
    (x : Fork → (Boarding p d).raw i) : Prop :=
  ∀ j, P.Jets kb kd m A M (fun b => (Boarding.ship p d i).symm (x b) j) univ

variable {p : ResponseSwitch.Phase} {d : Dock} {P : Sec} {kb kd : ℕ} {A M B N : ℝ}
  {x : Fork → (Boarding p d).raw i}

private theorem hold (z : (Boarding p d).raw i) {c} :
    ‖z‖ ≤ c ↔ ∀ j, JetBoundOn m 1 1 ((Boarding.ship p d i).symm z j) univ c := by
  rw [← (Boarding.ship p d i).symm.norm_map z, pi_norm_le_iff_of_nonempty]
  exact forall_congr' fun _ => Sm.norm_le_iff _

theorem unpack_read (p : ResponseSwitch.Phase) (d : Dock) (g : Grade) (x : Fork → (Boarding p d).raw i) (j) :
    ((Boarding.ship p d i).symm (g.read P x) j : R3 → R3) =
      g.read P (fun b => ((Boarding.ship p d i).symm (x b) j : R3 → R3)) := by
  cases g <;> simp only [Grade.read, chg, bend, map_sub, map_smul] <;> rfl

theorem Cargo.bill (h : P.Cargo p d kb kd A M x) (hk : m ≤ kd) : P.Bill M x := by
  refine .of_read fun g hg => (hold _).mpr fun j => ?_
  rw [unpack_read]
  exact ((h j).variation hg).order (by cases g; contradiction; exact hk; exact le_rfl)

theorem Bill.cargo (h : P.Bill M x)
    (base : ∀ j, ‖(Boarding.ship p d i).symm (x .base) j‖ ≤ A) :
    P.Cargo p d m m A M x := by
  have ha := (hold _).mpr fun l => (Sm.norm_le_iff _).mp (base l)
  refine fun j => .of_read fun g => ?_
  rw [← unpack_read, Grade.pick_self]
  exact (hold _).mp (h.read_all ha g) j

theorem Cargo.relax {Q : Sec} (h : P.Cargo p d kb kd A M x)
    (h₀ : A ≤ B) (r : P.Relax M Q N) : Q.Cargo p d kb kd B N x :=
  fun j => (h j).relax h₀ r

theorem Cargo.mono (h : P.Cargo p d kb kd A M x)
    (h₀ : A ≤ B) (hM : M ≤ N) : P.Cargo p d kb kd B N x :=
  h.relax h₀ (.mono hM)

end Sec

/-!
## Challenge

* The three sessions are **trials**, so wall tie is available.
* The primary warranties are on the *effective* inputs.
* The full flag requires/provides higher jets even on incoming
  cargo and in arrival. Regardless of this flag we'll earn higher
  jets on outgoing cargo, via reset in Minus. That's how the full
  warranty can propagate at a cost independent of cascade length.
* Extra hypothesis: secant price on the wall velocity fed back
  from issue to Main. This is what we must bootstrap to use the
  result. No such hypothesis on local feedback within trips.
-/

def kb (full : Bool) : ℕ := if full then m + 2 else m
def kd (full : Bool) : ℕ := if full then m + 1 else m

/-- Price after allowing controller gain. -/
abbrev Sec.late (P : Sec) (i : ℕ) := P.scale (high 945 i) (scalePower_pos _ _)

variable [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command]

structure Challenge (i : ℕ) where
  s : Fork → SlotSession.Session i
  trial (b) : Swept.Trial (s b)
  P : Sec
  small : P.Small (high 951 i)⁻¹
  full : Bool
  ctrl (a) : a ≤ maxAge → ∀ j, P.Cabling i a j (fun b => Command.ctrl (s b) a j)
  k : P.Bill 1 (fun b => Intake.k (s b))
  j : P.Bill 1 (fun b => Intake.j (s b))
  d : P.Bill 1 (fun b => Intake.d (s b))
  w : P.Bill 1 (fun b => Intake.w (s b))
  packet : P.Bill (E := (CascadeTransport.Boarding .late .issue).raw i) 1 (fun b => Intake.packet (s b))
  packetFull : full = true →
    P.Cargo .late .issue (m + 2) (m + 1) (high 929.8 i) 1
      (fun b => Intake.packet (s b))
  wall : (P.late i).Bill 1 (fun b => Intake.wall (s b))

variable {i : ℕ}

abbrev Challenge.kb (c : Challenge i) := Locking.kb c.full
abbrev Challenge.kd (c : Challenge i) := Locking.kd c.full
abbrev Challenge.P' (c : Challenge i) := c.P.late i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Azimuth
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Stamper

/-!
# URI year pledges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Notary
open scoped _root_.Topology

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape} {I : Type} {W : I → WireSys B.N}

variable (z : Origin l a) (f : Pose l) (x : ℕ)

/-- Request one CM receipt across the mission. -/
def notice {W : WireSys B.N} (m : Mission W o l (fun _ => a)) : Notice S W :=
  m.wax (j := x) (z.blot f) (fun i => some (z.center f ((m.terrain i).venue.tag x))) f.price

/-- Joint stamp, used for comparing two appointments of one URI pose. -/
def double {W : WireSys B.N} (m n : Mission W o l (fun _ => a))
    (w : Sigils) : B.Cuts S W w :=
  twin (z.notice f x m) (z.notice f x n) w

/-- Longitudinal URI receipt. This is **year-level**, static under
resampling and face enlargement when the mission stays fixed. -/
def pledge {W : WireSys B.N} (m : Mission W o l (fun _ => a))
    (w : Sigils) : B.Cuts S W w :=
  z.double f x m m w

/-- The actual signet requested by that notice. -/
def signet (t : Terrain l (fun _ => a)) (w : Sigils) : o.Cuts S w :=
  Terrain.signet (j := x) o t (z.blot f) (some (z.center f (t.venue.tag x))) f.price w

/-- Cost to miss the signet, measured in unit prices. -/
def miss (t : Terrain l (fun _ => a)) (w : Sigils) (Y : o.Cuts S w) : ℝ :=
  rdist Y (z.signet f x t w) / t.unit B.gears w

/-- URI receipt grade in an Era. -/
def Grade (r : Mission.Run W o l (fun _ => a)) (U : UFrame I) (w : I → Sigils)
    (p : ∀ i, B.Cuts S (W i) (w i)) : Prop :=
  Tendsto (fun j => z.miss f x (r.site j) (w j.1) (r.lifted p j))
    (r.during U).f (𝓝 0)

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

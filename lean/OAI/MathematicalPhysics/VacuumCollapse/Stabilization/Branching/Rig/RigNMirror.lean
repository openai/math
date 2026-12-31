module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVRenderCut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.BaseRaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dials
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Names

open_stabilization_methods

/-!
# Mirror construction API

We construct the prescribed optical machinery in the shrinking chamber,
with rank for the optical readings there and the opposite red rates.
As in SB (Na, Xl and Xg there), this uses two stages of placement.
It starts here from a raw vacuum host (rather than an access crossing).
This is before spectral steering.

* `Armed`: calibration with a joint rank disk, given particular dials.
* `Disk`: availability of such a setup.
* `MirrorAPI`: the construction.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig
open Cal SmoothBranching.Cyl SmoothBranching.Hb

/-- Common footprint for mark readings in chamber I. -/
def gatehouse : Set (V 4) := {z | rad (sp z) < 0.112}

theorem isOpen_gatehouse : IsOpen gatehouse :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

structure Armed (φ : Farm) (r : ℝ) (h : ℕ) (j : Job) (s : Site)
    (d : Dials) (x : Dials.X j) (a : Dials.A j) (seed : Bichar.Phase) : Prop where
  period : j.P = s.P
  works : d.kit.Works j φ.θ.S
  mounted : d.Mounted j gatehouse s.g x a s.program
  safe : Frame.Safe j.P s.shell.rev.i seed (s.shell.rev.red 0) gatehouse
  disc : Probe.Disc (cutAll r) s.p h (fun g => d.eval j (Dials.revRates j seed) g x) s.g a

def Disk (φ : Farm) (r : ℝ) (h : ℕ) (j : Job) (s : Site) : Prop :=
  ∃ d x a seed, Armed φ r h j s d x a seed

open SmoothBranching.Ultra in
class MirrorAPI [SiteCore] [SiteData] : Prop where
  install :
    Ev (∀ φ : Farm, φ.θ = Param.turf → Stabilization.RawHost φ (giant 500) →
      ∀ π : Plan, π.design.J = φ.θ.J → π.design.Good π.circuit φ.θ.Λ →
      ∀ n : ℕ, ∃ safety s,
        let e : Env := ⟨φ, π, safety, false, n, default⟩
        SiteGood e false s ∧ s.shell.rev.dirty = ∅ ∧
        Disk φ (cap false) (97 * φ.θ.S / 100) (e.job s.P) s)

/-! ## Consequences for the center -/

namespace Probe.Disc
open SmoothBranching.Rig.Probe
variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ} {p h : ℕ} {f : Fabric → A → Y} {g : Fabric} {a : A}

lemma center_reg (d : Disc α p h f g a) : Render.Reg α p g :=
  let ⟨_, e, _, _, hs⟩ := d
  e ▸ hs.self_of_nhds.2

lemma center_cd (d : Disc α p h f g a) : IsCd h g := by
  obtain ⟨w, rfl, -⟩ := d
  exact (w 0).1.isCd

end Probe.Disc

variable {φ : Farm} {r : ℝ} {h : ℕ} {j : Job} {s : Site}
    {d : Dials} {x : Dials.X j} {a : Dials.A j} {seed : Bichar.Phase}

lemma Armed.disk (g : Armed φ r h j s d x a seed) : Disk φ r h j s :=
  ⟨_, _, _, _, g⟩

lemma Disk.isCd (g : Disk φ r h j s) : IsCd h s.g :=
  let ⟨_, _, _, _, arm⟩ := g
  arm.disc.center_cd

lemma Disk.reg (g : Disk φ r h j s) : Render.Reg (cutAll r) s.p s.g :=
  let ⟨_, _, _, _, arm⟩ := g
  arm.disc.center_reg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

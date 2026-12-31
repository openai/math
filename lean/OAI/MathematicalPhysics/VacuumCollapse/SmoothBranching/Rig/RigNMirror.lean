module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Dials

/-!
# Mirror construction API

Cf. Na, Xl and Xg. This is where we get the optical machinery for an
arbitrary finite design. Input is a raw crossing, output a rig (in
particular, calibrated at top tier) with disk. It's before further work
on stabilization. Includes the cap margin, access, regularity through
restored orders for the actual metric, and a lower-order auxiliary
filled-hole metric. Works in either geometry (creased or uncreased).

* `Armed`: calibration with a joint rank disk, given particular dials.
* `Disk`: availability of such a setup.
* `MirrorAPI`: the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cal Cyl Hb

/-- Common footprint for mark readings in chamber I. -/
def gatehouse : Set (V 4) := {z | rad (sp z) < 0.112}

theorem isOpen_gatehouse : IsOpen gatehouse :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

structure Armed (φ : Farm) (r : ℝ) (h : ℕ) (j : Job) (s : Site)
    (d : Dials) (x : Dials.X j) (a : Dials.A j) : Prop where
  period : j.P = s.P
  works : d.kit.Works j φ.θ.S
  mounted : d.Mounted j gatehouse (Pin.cage φ.K) s.g x a s.program
    (d.pin.state s.e s.P)
  tangent : φ.pinned = true → Pin.Tangency s.e s.P φ.K (d.pin.state s.e s.P)
  disc : Probe.Disc (cut r) s.p h (fun g => d.eval j g x) s.g a

def Disk (φ : Farm) (r : ℝ) (h : ℕ) (j : Job) (s : Site) : Prop :=
  ∃ d x a, Armed φ r h j s d x a

open Ultra in
class MirrorAPI [SiteCore] [SiteData] : Prop where
  install :
    Ev (∀ φ : Farm, φ.θ = Param.turf → Sphere.Crossing (giant 500) φ →
      ∀ π : Plan, π.design.J = φ.θ.J → π.design.Good π.circuit φ.θ.Λ →
      ∃ safety s, SiteGood ⟨φ, π, safety⟩ false s ∧
        Disk φ (cap false) (97 * φ.θ.S / 100) ((Env.mk φ π safety).job s.P) s)

/-! ## Consequences for the center -/

namespace Probe.Disc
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
    {d : Dials} {x : Dials.X j} {a : Dials.A j}

lemma Armed.disk (g : Armed φ r h j s d x a) : Disk φ r h j s := ⟨_, _, _, g⟩

lemma Disk.isCd (g : Disk φ r h j s) : IsCd h s.g :=
  let ⟨_, _, _, arm⟩ := g
  arm.disc.center_cd

lemma Disk.reg (g : Disk φ r h j s) : Render.Reg (cut r) s.p s.g :=
  let ⟨_, _, _, arm⟩ := g
  arm.disc.center_reg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

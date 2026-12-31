module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Actor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Debut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fanfare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Light

/-!
# A successful EH design

This is the contract between the EH part of the era engine and
its clients. It includes properties of the common design at a
jar and properties available at all sound (or all valid) shows.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

/-! ## The lightbox and roles -/

namespace Vignette
open scoped Matrix Classical
open Weather

variable (v : Vignette j)

/-- The optics on all hard E labels. We index on the whole code lattice.
The illuminated cells are exactly where some sound show can use the label. -/
def lightbox : Lightbox b (Code b.page K) where
  grid := {e | CartInt e}
  vue X e := e ≠ 0 ∧ ∃ s : Show j, s.Sound ∧
    ∃ d c job y, s.Entry d c job e y ∧ d.2.2 = X
  grad := v.grad

def hushHop (F : Air → KV 4 → Code b.page K → KC) : Hop b.page where
  back d _ := d
  mul d l := if l.1 = 0 then 0 else F d.1 d.2.2 l.1

structure Focus : Prop where
  exposure : Exposure j.a v.lightbox
  grad ⦃s : Show j⦄ : s.Sound → ∀ ⦃d c job e y q⦄, s.Entry d c job e y → e ≠ 0 →
    j.Point c d q → v.grad d.2.2 e = (2 * K.pi)⁻¹ • Anchor.pitch j c e.1 q
  rotate (φ : Rotate.Map) : (∃ t z, φ.iso = .az t z) → ∀ ⦃X e⦄, v.lightbox.vue X e →
    v.lightbox.vue (φ.iso.pos X) (bif φ.star then -e else e) ∧
    v.grad (φ.iso.pos X) (bif φ.star then -e else e) =
      φ.iso.m *ᵥ (bif φ.star then -v.grad X e else v.grad X e)

variable [Size] [Socket]

structure Flash (s : Show j) : Prop where
  hush {F} : Hush j.a v.lightbox F → Role s (.mac none) (hushHop (b := b) F)
  seat (l : Label b.page) : CartInt l → l.1 ≠ 0 → ∀ f, s.canvas.Holds f → ∀ a θ,
    FreshEH v.lightbox l.1 (fun X => seat f (a, θ, X) l)
  mode (k) : CartInt k → eh k ≠ 0 → ∀ f, s.canvas.Holds f → ∀ a,
    FreshEH v.lightbox (eh k) (Clock.mode (fun z => f (a, z)) k)

end Vignette

/-! ## The aperture and local rotations -/

variable (j)

structure Lens : Prop where
  geometry : j.Geometry
  wide ⦃X Y⦄ : b.Lit X → High (2.15*b.d) (Y-X) → b.Lit Y
  boxlet ⦃X Y⦄ : b.Boxlet X Y → b.Lit Y
  yaw : ∃ F : Air × KV 4 × K → KC, LiftsOn F {p | IntK p.2.2} ∧
    ∀ a x η, IntK η → (η = 0 ∨ b.Lit x) → F (a,x,η) = KC.wave (-η * j.yaw a x)
  jitter : ∃ v, ∀ ⦃h⦄, Price v h → j.Jitter h

structure Closeup (s : Show j) : Prop where
  toll : s.program.stage = .idle →
    ∃ F : PixelSite × Code b.page K → KC, LiftsOn F {p | CartInt p.2} ∧
      ∀ a ξ x l, CartInt l → s.Admits (j.ring a ξ x) l →
        F ((a, ξ, x), l.1) = s.dyeE (j.ring a ξ x) l.1
  slip : ∃ v, ∀ ⦃h⦄, Price v h → s.Slips h
  vivid ⦃d l⦄ : s.Admits d l → j.dyeG d l.2 ≠ 0

/-! ## Full EH payload -/

variable [Size] [Socket]

structure ReelBox.Presents {j : Jar b} (w : ReelBox j)
    (v : Vignette j) (seed : Rollout j) (d : Dock (Loft b)) : Prop where
  valid : w.Valid v
  calibrated : w.Calibrated d
  sensitive ⦃s : Show j⦄ : s.Valid → w.Sensitive s
  debut ⦃s : Show j⦄ : s.Valid → ∀ ⦃F⦄, s.Contract F → w.Debut v d s F (seed F)

structure Fireworks (s : Show j) (v : Vignette j) (seed : Rollout j) : Prop where
  party (f : Fuse b.page) : f.Ready s → (f.party s).Valid s
  lit (f : Fuse b.page) : f.Ready s → f.Lit s v
  scored (f : Fuse b.page) : f.Ready s →
    ∀ (F : K → Kick j.a), (∀ t ∈ f.rail.set, s.Contract (F t)) →
      (∀ k u i, f.rail.ok fun t => F t (f.stem t k) u i) →
      (f.party s).matrix (fun t => seed (F t))

structure Authentic (v : Vignette j) (seed : Rollout j)
    (d : Dock (Loft b)) : Prop where
  lens : Lens j
  fanfare : j.Fanfare
  admission ⦃s : Show j⦄ : s.Sound → s.Admission
  hall ⦃s : Show j⦄ : s.Sound → s.Hall
  drizzle ⦃s : Show j⦄ : s.Sound → s.Drizzle
  proscenium : Proscenium d
  focus : v.Focus
  linear : IsLinearMap KC seed
  presents : ∃ w : ReelBox j, w.Presents v seed d
  closeup ⦃s : Show j⦄ : s.Valid → Closeup j s
  illuminated ⦃s : Show j⦄ : s.Valid → Illuminated d s
  flash ⦃s : Show j⦄ : s.Valid → v.Flash s
  troupe ⦃s : Show j⦄ : s.Valid → Troupe s d
  assembles ⦃s : Show j⦄ : s.Valid → seed.Assembles s
  fireworks ⦃s : Show j⦄ : s.Valid → Fireworks j s v seed

namespace Authentic
variable {j} {v : Vignette j} {seed : Rollout j} {d : Dock (Loft b)}
variable (h : Authentic j v seed d)
include h

def camera : ReelBox j := h.presents.choose

theorem camera_spec : h.camera.Presents v seed d := h.presents.choose_spec

theorem valid : h.camera.Valid v := h.camera_spec.valid

theorem calibrated : h.camera.Calibrated d := h.camera_spec.calibrated

variable ⦃s : Show j⦄

theorem sensitive : s.Valid → h.camera.Sensitive s := h.camera_spec.sensitive (s := s)

theorem debut (hs : s.Valid) {F} (hf : s.Contract F) :
    h.camera.Debut v d s F (seed F) :=
  h.camera_spec.debut hs hf

end Authentic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

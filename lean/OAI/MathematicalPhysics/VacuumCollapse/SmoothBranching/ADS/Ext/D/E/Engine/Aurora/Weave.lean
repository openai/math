module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fresnel

/-!
# EH frequency plan

Our plan for vacuum WKB inversion covers all shows. On top of
softness through all windows we impose an extra annealing condition
in secular windows, for propagation via rail or socket.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Axis Weather

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

def face (j : Jar b) (e : Code b.page K) : Set (KV 4) :=
  {X | ∃ c job, Anchor j c job e ∧ X ∈ j.a.screen c '' Anchor.seats j c e}

variable [Size] [Socket]

def radius (j : Jar b) : Set (Spool b.page) := {k | eh k ≠ 0 ∧ k ∈ glow j}

variable (f : Fresnel j) (v : Vignette j)

def Fresnel.plan : Plan (Loft b) where
  Λ := {(b.lam : KC)}
  range := radius j
  face k := face j (eh k)
  windows k := {w | ∃ c job, Anchor j c job (eh k) ∧ w = f.box.window c (stub k)}
  extra y := ∀ ⦃k⦄, CartInt k → k ∈ radius j → (eh k).Single →
    ∀ ⦃c job⦄, Anchor j c job (eh k) → f.Annealed c (stub k) (Clock.mode y k)

/-- Local optics holdings. -/
structure Display : Prop where
  locator : j.Locator
  prelude : Prelude j
  fanfare : j.Fanfare
  ready : f.Ready
  valid : f.box.Valid v
  focus : v.Focus
  off_face (e) {X} : X ∉ face j e → NearZ X (face j e)ᶜ
  wide ⦃c job e⦄ : Anchor j c job e →
    ∀ q ∈ Anchor.seats j c e, disc 0 q ⊆ Anchor.seats j c e
  closed ⦃c job l⦄ : Anchor j c job l.1 → let w := f.box.window c l; w.Closed w.S

/-- Further estimates through paid fields. -/
structure Weave : Prop where
  bounded : Clock.Bounded f.plan.range
  neg {k} : f.plan.Has k → f.plan.Has (-k)
  extra_void (y) : (∀ k, f.plan.Has k → Clock.mode y k = 0) → f.plan.extra y
  extra_sub {y z} : f.plan.extra y → f.plan.extra z → f.plan.extra (y - z)
  extra_smul (c : KC) {y} : f.plan.extra y → f.plan.extra (c • y)
  tracks {y : MP (Loft b)} : Lifts y → (∀ a b, f.plan.extra (fun s => y s a b)) →
    ∀ k, f.plan.Has k → ∀ w ∈ f.plan.windows k, ∀ D, D ⊆ w.S →
      (∀ z ∈ D, disc 0 z ⊆ D) → w.Closed D → ∀ p,
        w.Weight D p (Clock.mode y k) → w.Tracks D p (Clock.mode y k)
  drizzle ⦃s : Show j⦄ : s.Sound → s.Drizzle
  sensitive ⦃s : Show j⦄ : s.Valid → f.box.Sensitive s
  illuminated ⦃s : Show j⦄ : s.Valid → ∀ horn buzz, Illuminated ⟨f.plan,horn,buzz⟩ s
  seat ⦃s : Show j⦄ : s.Valid → ∀ (l : Label b.page), CartInt l → l.1 ≠ 0 →
    ∀ y, s.canvas.Holds y → ∀ a θ, FreshEH v.lightbox l.1 (fun X => seat y (a, θ, X) l)
  mode ⦃s : Show j⦄ : s.Valid → ∀ k, CartInt k → eh k ≠ 0 →
    ∀ y, s.canvas.Holds y → ∀ a,
      FreshEH v.lightbox (eh k) (Clock.mode (fun z => y (a, z)) k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

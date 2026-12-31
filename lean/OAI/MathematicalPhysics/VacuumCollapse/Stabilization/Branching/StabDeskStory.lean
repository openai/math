module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Repeat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Mantle
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPolicyLicense
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Station geometry and the calibration invariant

Cf. Xm1, Xo, Xa2. The invariant carried through stabilization
has geometric, analytic and rank components. Here we isolate its
geometric part, and expose information and repetition properties
of the invariant.

`Story` is the geometry of a station through both chambers, also
used at steps without all the marks (such as detuned solutions).
We always extend to the larger cap on the chamber side, irrespective
of whether the site requirement is for that cap itself.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra
open SmoothBranching

/-- A regularity request for the full physical representative,
inexpensive in the playback construction. -/
@[upar_def] def Turf.display (θ : Turf) := θ.xt / 100

namespace Stab
open SmoothBranching.Stab

open Cal SmoothBranching.Bichar Set

/-- Numerical and programming suitability. -/
structure Legit [SiteCore] (e : Env) : Prop where
  farm : e.farm.Valid
  design : e.design.Good e.circuit e.θ.Λ
  depth : e.design.J = e.θ.J
  license : PolicyLicense e

structure Story [SiteCore] [SiteData] (e : Env) (laser : Bool) (s : Show e.θ) : Prop where
  legit : Legit e
  cap : s.cap = 0.196
  period : s.P = s.site.P
  posture : Posture e laser s.site.shell
  display : Cyl.IsCd e.θ.display s.site.g
  mantle : Ha.Mantle s.cap s.site.g s.u s.v
  seam : Frame.seam (fun t => (s.slots t).1) = s.site.shell.red 0
  rates : s.rates = s.site.shell.rates e.θ.a
  aligned : Frame.Aligned s.P s.site.i s.rates (fun t => (s.slots t).1)

/-- Cable clearances. -/
structure Laid (e : Env) (laser : Bool) (s : Site) (west east : Ha.Setup) : Prop where
  inside : ∀ z ∈ west.locus, s.shell.sheet.gap z < 0
  rails : laser = false → ∀ z ∈ west.locus, sp z ∉ e.safety.rails
  east : ∀ z ∈ east.locus, s.shell.rev.sheet.gap (Cyl.revT z) < 0

/-- Also reserve the freedom to insert a detuning damper at the bridges. -/
structure Hem (e : Env) (laser : Bool) (s : Show e.θ) : Prop where
  laid : Laid e laser s.site s.setup s.east
  rational : ∃ q : ℚ, s.cut = q
  tube : ∀ n ∈ e.circuit.nodes, ∀ t y, ‖y‖ ≤ s.cut →
    (pRay s.site.i 0 (s.site.program.bridge n) t).1 ≠ Frame.Slot.X (s.slots t).1 y

/-! ## Alignment criterion

The tip bound here is open. Checking it for a playback frame forces
that this is actually the red ray of the site.
-/

def Take.Tip {θ : Turf} (s : Take θ) : Prop :=
  ∀ t, rad (Frame.Slot.X (s.slots t).1 0) ∈ Ioo 0.095 0.112 ∧
    0 < Frame.Slot.X (s.slots t).1 0 0

class TipAPI [SiteCore] [SiteData] : Prop where
  tip {e : Env} {laser : Bool} {s : Show e.θ} :
    Story e laser s → s.Tip
  make {e : Env} {laser : Bool} {s : Show e.θ}
      (hl : Legit e)
      (hc : s.cap = 0.196)
      (hp : s.P = s.site.P)
      (ho : Posture e laser s.site.shell)
      (hd : Cyl.IsCd e.θ.display s.site.g)
      (hm : Ha.Mantle s.cap s.site.g s.u s.v)
      (ha : Frame.Aligned s.P (fun z => EAlg.Reduced.decode (s.u.uncurry z)) s.rates
        (fun t => (s.slots t).1))
      (ht : s.Tip) :
    Story e laser s

namespace Story

export TipAPI (tip make)
end Story

/-! ## Station invariant interface -/

class StoryAPI [SiteCore] [SiteData] [Stage] : Prop where
  story {e : Env} {laser : Bool} {s : Show e.θ} :
    Bare e laser s → Story e laser s
  hem {e : Env} {laser : Bool} {s : Show e.θ} :
    Bare e laser s → Hem e laser s
  good {e : Env} {laser : Bool} {s : Show e.θ} :
    Bare e laser s → SiteGood e laser s.site
  k {e : Env} {laser : Bool} {s : Show e.θ} :
    Bare e laser s → s.k = 0
  rendered {e : Env} {laser : Bool} {s : Show e.θ} :
    Rendered e laser s ↔ Bare e laser s ∧ Page.Built e.θ s.tape
  post {e : Env} {s : Show e.θ} :
    Bare e false s → Bare e true s
  rep {e : Env} {laser : Bool} {s : Show e.θ} {n : ℕ} :
    Bare e laser s → 0 < n → Bare e laser (s.rep n)
  rep_rendered {e : Env} {laser : Bool} {s : Show e.θ} {n : ℕ} :
    Rendered e laser s → 0 < n → Rendered e laser (s.rep n)

variable [SiteCore] [SiteData] [Stage] [StoryAPI]
  {e : Env} {laser : Bool} {s : Show e.θ}

namespace Stage.Bare

export StoryAPI (story hem good k post rep)

lemma rendered (h : Bare e laser s) (hb : Page.Built e.θ s.tape) :
    Rendered e laser s :=
  StoryAPI.rendered.mpr ⟨h, hb⟩

end Stage.Bare

namespace Stage.Rendered

lemma bare (h : Rendered e laser s) : Bare e laser s :=
  (StoryAPI.rendered.mp h).1

lemma built (h : Rendered e laser s) : Page.Built e.θ s.tape :=
  (StoryAPI.rendered.mp h).2

lemma post (h : Rendered e false s) : Rendered e true s :=
  h.bare.post.rendered h.built

lemma rep {n : ℕ} (h : Rendered e laser s) (hn : 0 < n) : Rendered e laser (s.rep n) :=
  StoryAPI.rep_rendered h hn

end Stage.Rendered

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

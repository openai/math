module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.ApertureClear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Press
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

/-!
# Exterior profile metadata

Here are persistent outputs from the exterior laser expansion in Hl. They
describe the actual field on the wedge after the interaction diamonds have
been filled. The additional red-ray information is useful for outflow,
the upper-buffer argument, and tests through the band.

* `x`: reference Eulerian coordinates.
* `y`: current Eulerian coordinates. The representative, and its nil
  responses, live here.
* `z`: chart coordinates (in the band we zoom here).
* `p`: path parameter.

Away from the red ray we give joint estimates in parameter and spacetime,
including joint negligibility of the deleted and eikonal errors. We also
give corresponding estimates on nil responses (spacetime only).

`Metadata` has arguments: campaign, exterior board, geometric reference
and base phase. See the API module for the specialization, and the
upper-buffer certificate.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Keys]

/-- Exterior WKB representative, registration and auxiliary slow field.
The nil responses are a pair of real components. -/
class Data where
  rep (e : Cal.Env) : Hy (Cue e → Rep)
  drep (e : Cal.Env) (p : Hy (Cue e)) (ζ : Hy ℂ) (i : OKey e) : Hy (Duo Rep)
  Y (e : Cal.Env) : Hy (Cue e → Sp → Sp)
  Z (e : Cal.Env) : Hy (Cue e → Sp → Sp)
  under (e : Cal.Env) : Hy (Cue e → TenField)

export Data (rep drep Y Z under)

/-! ## Notation -/

variable [Album.Base] [Aperture.Data] [Data]
variable (e : Cal.Env) (B : Board e.θ)

def u : Hy (Cue e → TenField) :=
  fun p => ((Aperture.band e).fn p).u.uncurry

def slots : Hy (Cue e → ℝ → Cusp.Slots e.θ) :=
  fun p => ((Aperture.band e).fn p).slots

def frame : Hy (Cue e → ℝ → Frame.Slot e.θ.a) :=
  fun p t => (slots e p t).frame

def X : Hy (Cue e → Sp → Sp) :=
  fun p => Frame.chart (frame e p)

def guideU : Hy (Cue e → TenField) :=
  fun p => ((Album.guide e).fn p).band.u.uncurry

def guideSlots : Hy (Cue e → ℝ → Cusp.Slots e.θ) :=
  fun p => ((Album.guide e).fn p).band.slots

def D : Hy (Cue e → Set Sp) :=
  fun p => B.M.D (Aperture.view e p) 1 1

def outside : Hy (Cue e → Set Sp) :=
  fun p => D e B p ∩ B.fleet.clear

def OffTip (y : Hy Sp) :=
  ¬‖B.tag.coord y‖ ≺ 1

def param : Hy (Cue e → Sp → Reduced.Param) :=
  fun p => (B.τ.scene.env ((Aperture.band e).fn p).u).uncurry

def metric : Hy (Cue e → Sp → Mat 4 4) :=
  fun p y => Reduced.decode (u e p y)

def fast : Hy (Cue e → TenField) :=
  fun p => pulse.K⁻¹ • ((rep e p).amp ∘ WJ.angle (rep e p).φ pulse.K⁻¹)

def defect : Hy (Cue e → Defect) :=
  fun p => (rep e p).defect Reduced.qform pulse.K (param e B p)

section Nil

variable (p : Hy (Cue e)) (ζ : Hy ℂ) (i : OKey e) (b : Bool)

def du : Hy TenField :=
  ((Aperture.band e).grad p (.nil ζ i b)).u.uncurry

def dparam : Hy (Sp → Reduced.Param) :=
  (B.τ.scene.denv ((Aperture.band e).fn p).u
    ((Aperture.band e).grad p (.nil ζ i b)).u).uncurry

def deval : Hy TenField :=
  Exterior.dEval pulse.K (rep e p) (drep e p ζ i b)

def ddefect : Hy Defect :=
  (Exterior.dDel pulse.K⁻¹ (param e B p) (dparam e B p ζ i b) (rep e p) (drep e p ζ i b),
    Exterior.dEik (rep e p) (drep e p ζ i b))

end Nil

section Jets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Small (n : ℕ) (A : Hy ℝ) (f : Hy (E → F)) (y : Hy E) : Prop :=
  Ev (ContDiffAt ℝ n f y) ∧ jnorm n f y ≺ A

def AllSmall (A : Hy ℝ) (f : Hy (E → F)) (y : Hy E) : Prop :=
  ∀ n, Small n A f y

def Tiny (n : ℕ) (A : Hy ℝ) (f : Hy (E → F)) (y : Hy E) : Prop :=
  Ev (ContDiffAt ℝ n f y) ∧ jnorm n f y ≺[pulse.poly] A

end Jets

/-! ## Geometry -/

variable (R : Ref e.θ.a) (β : Scalar) (p : Hy (Cue e))

/-- Registration between reference and current coordinates. -/
structure Registration : Prop where
  left : Ev (Function.LeftInverse (Z e p) (Y e p))
  right : Ev (Function.RightInverse (Z e p) (Y e p))
  time (x : Hy Sp) : Ev (Y e p x 0 = x 0)
  shift (x : Hy Sp) : Ev (Y e p (x + tx B.P 0) = Y e p x + tx B.P 0)
  off : Ev (Set.EqOn (Y e p) id B.chipᶜ)
  forward (x : Hy Sp) :
    AllJetAt .base pulse.σ (fun a => Y e a.1 a.2 - a.2) (p, x)
  backward (y : Hy Sp) :
    AllJetAt .base pulse.σ (fun a => Z e a.1 a.2 - a.2) (p, y)
  coord : Ev ((Aperture.view e p).coord = B.tag.coord ∘ Z e p)
  rates : Ev ((Aperture.view e p).r = B.tag.r)
  coord_periodic : Ev (Function.Periodic (Aperture.view e p).coord (tx B.P 0))
  domain (x : Hy Sp) : Ev (Y e p x ∈ D e B p ↔ x ∈ B.D)
  clear (x : Hy Sp) : Ev (Y e p x ∈ B.fleet.clear ↔ x ∈ B.fleet.clear)
  sector : Ev (Set.EqOn (Y e p ∘ B.X) (X e p) B.S.domain)
  close : Close R (Aperture.view e p)
  close_slots : CloseSlots R (Aperture.view e p).r (frame e p)
  frame_ok : Ev (∀ t, (frame e p t).OK)
  tends_slots (t : ℝ) : TendsCAt ∞ uf (fun _ => slots e p) B.τ.slots t
  tends_frame (t : ℝ) : TendsCAt ∞ uf (fun _ => frame e p) B.frame t
  slot (t : Hy ℝ) :
    AllSmall pulse.σ (fun a => slots e a.1 a.2 - guideSlots e a.1 a.2) (p, t)

/-! ## Away and general estimates -/

/-- Away from the red ray; estimates on the nil channels are stated separately. -/
structure Away (y : Hy Sp) : Prop where
  slow : AllSmall pulse.σ (fun a => (rep e a.1).g a.2 - guideU e a.1 a.2) (p, y)
  amp (θ : Hy ℝ) :
    AllSmall (Real.sqrt pulse.σ) (fun a => (rep e a.1).amp a.2) (p, y, θ)
  phase : AllSmall (Real.sqrt pulse.σ) (fun a => (rep e a.1).φ a.2 - β a.2) (p, y)
  del (θ : Hy ℝ) :
    Far.FadesAt pulse (fun a => (defect e B a.1).1 a.2) (p, y, θ)
  eik : Ev (Z e p y ∈ B.rays 9) →
    Far.FadesAt pulse (fun a => (defect e B a.1).2 a.2) (p, y)
  eval : Far.FadesAt pulse (fun a => u e a.1 a.2 - (rep e a.1).eval pulse.K a.2) (p, y)

/-- Exterior amplitudes nonzero only at lanes with infinitesimal label. -/
def Here (x : Hy Sp) :=
  Ev (x ∈ B.fleet.lanes) ∧ Near (𝓝 0) (B.fleet.label x)

/-- Estimates throughout the exterior including at infinitesimal
distance to the red ray. -/
structure General (y : Hy Sp) : Prop where
  away : OffTip e B y → Away e B β p y
  circular : Ev (Far.Circular (fun θ => (rep e p).amp (y, θ)))
  support (θ : Hy ℝ) : Ev ((rep e p).amp (y, θ) ≠ 0) → Here e B (Z e p y)
  slow : Small (e.θ.S / 2) pulse.σ (fun a => (rep e a.1).g a.2 - guideU e a.1 a.2) (p, y)
  eval : Tiny (e.θ.S / 2) 1 (fun a => u e a.1 a.2 - (rep e a.1).eval pulse.K a.2) (p, y)
  fast_joint (n : ℕ) :
    Ev (ContDiffAt ℝ n (fun a => fast e a.1 a.2) (p, y))
  fast_zoom : JetAt pulse.sub 11000 (pulse.K⁻¹ * pulse.a)
    (fun z => fast e p (y + pulse.K⁻¹ • z)) 0
  fast_small : ‖B.tag.coord y‖ ≲ pulse.a →
    JetAt .base (e.θ.S / 80) (pulse.a ^ (e.θ.S / 10)) (fun a => fast e a.1 a.2) (p, y)
  del_joint (θ : Hy ℝ) (n : ℕ) :
    Ev (ContDiffAt ℝ n (fun a => (defect e B a.1).1 a.2) (p, y, θ))

/-! ## Nil -/

section Nil
variable (ζ : Hy ℂ) (i : OKey e)

/-- Linearized profile estimates away from the red ray. -/
structure NilAway (y : Hy Sp) (b : Bool) : Prop where
  slow : AllSmall pulse.σ
    ((drep e p ζ i b).g - ((Album.guide e).grad p (.nil ζ i b)).band.u.uncurry) y
  amp (θ : Hy ℝ) :
    AllSmall (Real.sqrt pulse.σ) (drep e p ζ i b).amp (y, θ)
  phase : AllSmall (Real.sqrt pulse.σ) (drep e p ζ i b).φ y
  del (θ : Hy ℝ) : Far.FadesAt pulse (ddefect e B p ζ i b).1 (y, θ)
  eik : Ev (Z e p y ∈ B.rays 9) → Far.FadesAt pulse (ddefect e B p ζ i b).2 y
  eval : Far.FadesAt pulse (du e p ζ i b - deval e p ζ i b) y

/-- Nil profile. -/
structure Nil : Prop where
  slot (b : Bool) (t : Hy ℝ) : AllSmall pulse.σ
    (((Aperture.band e).grad p (.nil ζ i b)).slots -
      ((Album.guide e).grad p (.nil ζ i b)).band.slots) t
  away (y : Hy Sp) : Ev (y ∈ outside e B p) → OffTip e B y → ∀ b, NilAway e B p ζ i y b
  circular (y : Hy Sp) (b : Bool) : Ev (y ∈ outside e B p) →
    Ev (Far.Circular (fun θ => (drep e p ζ i b).amp (y, θ)))
  support (y : Hy Sp) (θ : Hy ℝ) (b : Bool) : Ev (y ∈ outside e B p) →
    Ev ((drep e p ζ i b).amp (y, θ) ≠ 0) → Here e B (Z e p y)
  shift_g : Ev (Repeats ζ (tx B.P 0) (outside e B p) (fun b => (drep e p ζ i b).g))
  shift_amp : Ev (Repeats ζ (tx B.P 0, 0) (padded (outside e B p))
    (fun b => (drep e p ζ i b).amp))
  shift_phase : Ev (Repeats ζ (tx B.P 0) (outside e B p) (fun b => (drep e p ζ i b).φ))

end Nil

/-! ## Red band -/

def aligned : Hy (Cue e → Sp → Mat 4 4) :=
  fun p z =>
    let y := X e p z
    let J := jacmat (Frame.unchart (frame e p)) y
    J * Reduced.qform.a (param e B p y, (rep e p).g y) * Jᵀ

/-- Orders in red estimates. -/
def weight (d : ℝ) : ℝ := d ^ (e.θ.S / 2)

def zoom : Hy (Cue e → Sp → Sp → Sp) := fun p z => X e p ∘ B.S.zoom z

/-- Scaled estimates in the red band. -/
structure Stripe (z : Hy Sp) (d : Hy ℝ) : Prop where
  principal (i j : Fin 4) :
    AllJetAt .base (B.S.r.scale4 d i * B.S.r.scale4 d j / d)
      (fun w => aligned e B p (B.S.zoom z w) i j) 0
  slow : AllJetAt .base (weight e d) (((rep e p).g - under e p) ∘ zoom e B p z) 0
  amp (θ : Hy ℝ) : AllJetAt pulse.sub (pulse.a * weight e d)
    (fun a => (rep e p).amp (zoom e B p z a.1, a.2)) (0, θ)
  phase : AllJetAt .base 1 ((rep e p).φ ∘ zoom e B p z) 0
  phase_base :
    AllSmall (Real.sqrt pulse.σ) ((((rep e p).φ ∘ X e p) - β ∘ B.X) ∘ B.S.zoom z) 0
  angle (θ : Hy ℝ) (n : ℕ) : Tiny n (weight e d / d)
    (fun a => WJ.dTheta (defect e B p).1 (zoom e B p z a.1, a.2)) (0, θ)
  eik : Ev (B.X z ∈ B.rays 9) →
    ∀ n, Tiny n (1 / d) ((defect e B p).2 ∘ zoom e B p z) 0
  long : Ev (B.X z ∈ B.rays 9) → 1 ≲ d * pd 1 ((rep e p).φ ∘ X e p) z

/-! ## Consolidation -/

/-- Conclusions at one parameter. -/
structure Pose : Prop where
  reg : Registration e B R p
  tends_param (x : Sp) : TendsCAt ∞ uf (fun _ => param e B p) B.key.param x
  shift : Ev ((rep e p).Periodic (outside e B p) B.P)
  general (y : Hy Sp) : Ev (y ∈ outside e B p) → General e B β p y
  nil (ζ : Hy ℂ) : Ev (‖ζ‖ = 1) → ∀ i, Nil e B p ζ i
  stripe (z : Hy Sp) : Ev (z ∈ B.S.band) → ‖sp z‖ ≺ 1 →
    Stripe e B β p z (B.S.ρ (sp z))
  sector : Ev (Set.MapsTo (X e p) B.S.domain (outside e B p))
  lower : Ev (∀ z ∈ B.S.lower,
    (rep e p).g (X e p z) = under e p (X e p z) ∧
    u e p (X e p z) = under e p (X e p z) ∧
    ∀ θ : ℝ, (rep e p).amp (X e p z, θ) = 0)
  under_periodic : Ev (Function.Periodic (under e p) (tx B.P 0))
  wide : ∃ f : Hy TenField, Ev (Set.EqOn f (rep e p).g (outside e B p)) ∧
    ∀ t, ∀ᶠ x in 𝓝 (B.X (tx t 0)), TendsCAt 2 uf (@f) B.key.base x
  honed (y : Hy Sp) : Ev (y ∈ closure (D e B p)) →
    Honed R (Aperture.view e p) (metric e p) y
  regular (y : Sp) : y ∈ B.D → y ∈ B.fleet.clear →
    Far.Regular B.key Reduced.qform (param e B p) (u e p) (rep e p) y

/-- Exterior metadata at the aperture stage. -/
structure Metadata : Prop where
  pose (p : Hy (Cue e)) : Ev (‖p‖ < 6) → Pose e B R β p
  origin : Ev (Y e 0 = id ∧ ∀ x ∈ outside e B 0,
    (rep e 0).g x = B.key.base x ∧ (rep e 0).φ x = β x ∧ ∀ θ, (rep e 0).amp (x, θ) = 0)
  align : ∃ δ > 0, ∀ p : Hy (Cue e), Ev (‖p‖ < 6) →
    Ev (∀ z, ‖sp z‖ < δ → Y e p (B.X z) = X e p z)
  shadow : ∃ f : TenField,
    Function.Periodic f (tx B.P 0) ∧
    Set.EqOn (f ∘ B.X) (B.key.base ∘ B.X) (closure B.S.lower) ∧
    ∀ p : Hy (Cue e), Ev (‖p‖ < 6) →
      ∀ x, TendsCAt ∞ uf (fun _ => under e p) f x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

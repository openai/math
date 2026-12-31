module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk.Cert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.KnitWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardRough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold.Relay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bearing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactCoreScribe

/-!
# Exact inversion interface

Towards the branching route of PRS. After WKB construction and energy
approximation, we can solve exactly at the station, for two purposes:

* testing the spectrum (pinned operator), even with border;
* exact correction, continuation and obtaining an intrinsic condition
  along the route (controlled operator).

This interface highlights which right inverse constructions from WKB
suffice. For control we only request those responses at an initial metric
(and can even change a little depending on request), not throughout the
neighborhood of corrected solutions.
The interface also includes preparation of comparison estimates
(`House.Knit.API`, separate from the final solver `Exact.API`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
## Smooth requests for pinned and controlled inversions

`Ticket` is the kind of force for which we call upon the WKB construction.
In the pinned test `SoftPin`, there can also be a one-dimensional border.
WKB only needs to solve up to negligible errors.

`SharpPin` describes what we get after peeling: test for absence of poles
when not bordering; exact solution and preservation of any predicted
scalar response when bordering.
-/

section
namespace Outward.Exact

open WJ Ultra Storm Ground Set
open scoped ContDiff

variable {I : Type} [Fintype I]

structure Ticket (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (S : Hy (Ground (I → ℂ))) : Prop
    extends Player r P z S where
  smooth : Ev (ContDiff ℝ ∞ S.uncurry)
  slow (s : ℕ) : S ≲g[Budget.subpow 0 K, Iso s (Icc 0 P)] 1

/-- Approximate response to `S` and (in bordered case) readout target `σ`. -/
structure ReplyPin (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (L : Hy (Ground (LC I ℝ)))
    (active : Bool) (col : Hy (Ground (I → ℂ))) (ψ : Hy (Ground (I → ℝ)))
    (S : Hy (Ground (I → ℂ))) (σ α : Hy ℂ) (u : Hy (Ground (I → ℂ))) : Prop
    extends Player r P z u where
  bound (s : ℕ) : u ≲g[Budget.poly 0 K, Iso s (Icc 0 P)] 1
  cheap : ‖α‖ ≲[Budget.poly 0 K] 1
  read : active = true → ‖Cold.read P ψ u - σ‖ ≺₀[Budget.poly 0 K] 1
  residual (t : Hy ℝ) (x : Hy (V 3)) : Ev (t ∈ Icc 0 P) →
    ‖(wcC L u - S - α • col) t x‖ ≺₀[Budget.poly 0 K] 1

structure SoftPin (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (L : Hy (Ground (LC I ℝ)))
    (active : Bool) (col : Hy (Ground (I → ℂ))) (ψ : Hy (Ground (I → ℝ))) : Prop where
  player : Player r P z col
  bound (s : ℕ) : col ≲g[Budget.poly 0 K, Iso s (Icc 0 P)] 1
  blank : active = false → Ev (col = 0)
  cont : Ev (ContinuousOn ψ.uncurry (cell P))
  cost (x : Hy (V 4)) : Ev (x ∈ cell P) → ‖ψ.uncurry x‖ ≲[Budget.poly 0 K] 1
  reply (S : Hy (Ground (I → ℂ))) (σ : Hy ℂ) :
    Ticket K P z r S → Ev (‖σ‖ ≤ 1) → ∃ α u, ReplyPin K P z r L active col ψ S σ α u

structure SharpPin (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (L L' : Hy (Ground (LC I ℝ)))
    (active : Bool) (col : Hy (Ground (I → ℂ))) (ψ : Hy (Ground (I → ℝ))) : Prop where
  surj : active = false → Ev (Cold.CleanForceTest L' r P 100000000 z)
  preserve : active = true → ∀ (α : Hy ℂ) (u : Hy (Ground (I → ℂ))),
    ReplyPin K P z r L active col ψ 0 1 α u →
    ∃ β : Hy ℂ, ‖β - α‖ ≺₀[Budget.poly 0 K] 1 ∧
      Ev (∃ v, Cold.Probe r P z 100 v ∧ Cold.read P ψ v = 1 ∧ op L' .off v = β • col)

theorem Ticket.zero {K P : Hy ℝ} {z : Hy ℂ} {r : ℝ} : Ticket (I := I) K P z r 0 where
  cd _ := .of_forall Class.zero
  per := .of_forall fun _ _ _ _ => rfl
  twist := .of_forall Twist.zero
  ball := .of_forall InBall.zero
  smooth := .of_forall contDiff_const
  slow _ := EvValid.zero (.of_forall Iso_valid)

end Outward.Exact
end

/-!
## Controlled responses and the joint interface

In `SoftCtrl` the incident forcing is again a `Ticket`. However the solution
is a physical one: Cartesian fields, radius-normalized as in `House.Base`,
including a gauge-error slot vanishing (mod negligible) at the rim. We allow
a small change in the force (to `p` in Cartesian stress normalization).
-/

section
namespace Outward.Exact
open scoped VacuumCollapse.Extensions.Matrix

open Ultra hiding Box
open EAlg Cyl Storm House Boiler
open Render (VField grav gravLin)
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

structure ReplyCtrl (D : Desk) (B : Hy Box) (H : Hy Fabric)
    (b : Bool) (z : Hy Circle) (S : Hy (Ground (Ten ℂ)))
    (h : Hy (Fin 2 → Fabric)) (c : Hy (Fin 2 → VField)) (p : Hy (Fin 2 → Fabric)) : Prop where
  h_twists : Ev (Twists D.p z h)
  c_twists : Ev (Twists D.p z c)
  p_twists : Ev (Twists D.p z p)
  h_poly (i : Fin 2) : CdPoly D.K (h i)
  c_poly (i : Fin 2) : CdPoly D.K (c i)
  p_poly (i : Fin 2) : CdPoly D.K (p i)
  p_support : Ev (∀ i, Function.support (p i) ⊆ zone b 0.13)
  rim (i : Fin 2) : Brick.RimNegl D.K b 0.13 (c i)
  stress (i : Fin 2) : CdNegl D.K (gravLin H (h i) + B.addCut D.d H (c i) - p i)
  close (x : Hy (V 4)) : Ev (x ∈ cell D.P) →
    ‖(feed b H p).uncurry x - S.uncurry x‖ ≺[Budget.subpow 0 D.K] 1

def SoftCtrl (D : Desk) (B : Hy Box) (G : Hy Fabric) : Prop :=
  ∀ (b : Bool) (z : Hy Circle) (S : Hy (Ground (Ten ℂ))),
    Ticket D.K D.P z 0.13 S →
    ∃ H : Hy Fabric, ∃ h c p, Ev (Echo D.p H) ∧ CdNegl D.K (H - G) ∧
      ReplyCtrl D B H b z S h c p

class API : Prop where
  /-- Pin test at `H` with WKB responses computed at `G`. -/
  pin {D : Desk} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)} {G H : Hy Fabric}
    {b : Bool} {z : Hy ℂ} {active : Bool}
    {col : Hy (Ground (Ten ℂ))} {ψ : Hy (Ground (Ten ℝ))}
    (hc : D.Cert B) (hr : D.WeightOK R)
    (hg : D.Gust G R) (hh : D.Gust H R) (hd : D.Dew H) (hΔ : CdNegl D.K (H - G))
    (hz : Ev (1 ≤ ‖z‖)) (hp : ‖z‖ ≲[Budget.poly 0 D.K] 1)
    (rough : Rough D.K D.P z 0.12 (R b) (Ground.curry (Pof b H D.d)))
    (soft : SoftPin D.K D.P z 0.12 (Ground.curry (Pof b G D.d)) active col ψ) :
    SharpPin D.K D.P z 0.12
      (Ground.curry (Pof b G D.d)) (Ground.curry (Pof b H D.d)) active col ψ
  /-- Correct and continue vacuum solutions. -/
  safe {D : Desk} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)} {G : Hy Fabric}
    (hc : D.Cert B) (hr : D.WeightOK R)
    (hg : D.Gust G R) (hd : D.Dew G) (hf : Brick.Cuff B R)
    (hv : CdNegl D.K (grav G)) (hw : Ev (Bog.SeamWitness D.raw))
    (hγ : ∀ H : Hy Fabric, D.Gust H R → ∀ x : Hy (V 4), Ev (x ∈ Bog.seam) →
      ‖Bog.gamma H x - Bog.gamma D.raw x‖ ≺[Budget.level 1] 1)
    (rough : ∀ H : Hy Fabric, CdNegl D.K (H - G) → D.Gust H R → D.Dew H →
      ∀ (b : Bool) (z : Hy Circle),
        Rough D.K D.P z 0.13 (R b) (Ground.curry (Pof b H D.d)))
    (soft : SoftCtrl D B G) :
    Safe D.K D.p G

end Outward.Exact
end

/-!
## Comparison estimates for peeling

For the controlled solve with two chambers. We conjugate the operator
to chamber spaces, where we have access to the stable wave inverse and
the rough resolution. We also need comparison solvers in Cartesian
variables in the nonlinear correction (`Scribe`).
-/

open Ultra hiding Box
open EAlg Cyl Storm House Boiler
open Render (VField)
open scoped FastInstances

namespace Outward.Exact

structure Couple {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (β : Budget) (p : Hy (Gauge E)) (q : Hy (Gauge F))
    (L : Hy (E →ₗ[ℝ] F)) (R : Hy (F →ₗ[ℝ] E)) : Prop where
  forward : Runs β p q L
  back : Runs β q p R
  left : Ev (∀ x, p.mem x → R (L x) = x)
  right : Ev (∀ y, q.mem y → L (R y) = y)

/-- Chamber operator. -/
def plate (B : Box) (d : VField) (b : Bool) (G : Fabric)
    (u : Ground (Ten ℂ)) : Ground (Ten ℂ) :=
  feed b G (fun i => B.addBand d G (uncoat b G u i))

/-- For the controlled inversion: both changes of spaces preserve high
Sobolev costs up to powers, we have a stable leading part, and
the auxiliary modification is silent on energy trials. -/
structure Hud (D : Desk) (B : Hy Box) (R : Bool → Hy (V 4 → ℝ)) (G : Hy Fabric) : Prop where
  feed (b : Bool) (z : Hy Circle) (s : ℕ) (hs : 8 ≤ s) : Couple (.poly 0 D.K)
    (rooms D.p z (zone b 0.13) s) (shaped D.P z 0.13 s) (feed b G) (unfeed b G)
  coat (b : Bool) (z : Hy Circle) (s : ℕ) (hs : 8 ≤ s) : Couple (.poly 0 D.K)
    (rooms D.p z (zone b 0.13) s) (shaped D.P z 0.13 s) (coat b G) (uncoat b G)
  plating (b : Bool) (z : Hy Circle) : Bearing D.K D.P z 0.13 (plate B D.d b G)
  hush (b : Bool) (z : Hy Circle) (u : Hy (Ground (Ten ℂ))) :
    (∀ s : ℕ, Ev ((shaped D.P z 0.13 s).mem u)) →
    xn (cell D.P) (R b) u.uncurry ≺[Budget.level 1] 1 →
    dn (cell D.P) (R b)
      (plate B D.d b G u - wcC (Ground.curry (Pof b G D.d)) u).uncurry ≺₀[Budget.base] 1

def FeedNear (D : Desk) (G H : Hy Fabric) : Prop :=
  ∀ (b : Bool) (p : Hy (Fin 2 → Fabric)),
    Ev (∀ i, Function.support (p i) ⊆ zone b 0.13) →
    (∀ i : Fin 2, CdPoly D.K (p i)) →
    ∀ x : Hy (V 4), Ev (x ∈ cell D.P) →
      ‖(feed b G p).uncurry x - (feed b H p).uncurry x‖ ≺₀[Budget.poly 0 D.K] 1

end Outward.Exact

namespace House.Knit

open Outward.Exact

class API : Prop where
  get {D : Desk} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)} {G : Hy Fabric}
    (hc : D.Cert B) (hr : D.WeightOK R) (hg : D.Gust G R) (hd : D.Dew G) (hf : Brick.Cuff B R) :
    Scribe (.poly 0 D.K) D.p D.d G ∧ Hud D B R G ∧
    ∀ H : Hy Fabric, D.Gust H R → CdNegl D.K (G - H) → FeedNear D G H

end House.Knit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

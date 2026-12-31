module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxMarks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pose
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra

/-!
# Replay: changing widths and anchored response

For the reflecting proof, ADS qscreen (reciprocity, width independence)
and iprice (prepayment).

Compare fillings at different strip widths. The **drive** doesn't change,
by a Green argument. We also need to compare **variations**, to activate
a pencil marker whose width isn't allowed at the original filling!
Here we use a rerun of the solver at narrower widths, anchored at the
original filling, and another Green argument. This gives a metric
variation on the correct background, attaining the drive variation
computed using narrower widths.

We also include the basic reciprocity results themselves (Green identity,
Ward identity, insertion), for use in the finite-dimensional pricing
problem.

The API here is proved separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Echo Ext Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

/-- Tangent to a curve of wall fields. -/
def dFace (p : K → WallTen) : WallTen := fun θ x => difZ (fun t => p t θ x) 0 1

/-- Drive for the regular filling. -/
def tidyDrive [Tidy] (w : Strip) (σ : Speed) (p : WallTen) : WallTen :=
  drive σ (regular w σ p)

/-- Drive for the screen filling. -/
def growDrive [Portal] (q : Pilot) (w : Strip) (σ : Speed) (p : WallTen)
    (M : Option Marks) (χ : Signal) : WallTen :=
  drive σ (grow q w σ p M χ)

/-- Ward identities for drive `D`, momentum `p`. -/
structure Ward (σ : Speed) (p D : WallTen) : Prop where
  phase (b) : pairW D (dPhase b p) = 0
  time : pairW D (wTime p) = 0
  axle (b) : cross3 b σ.Ω = 0 → pairW D (wAxle b p) = 0

/-- Same plan except possibly strip and extension mode. -/
structure Retune (P Q : Plan) : Prop where
  grid : Q.g = P.g
  tray : Q.c = P.c
  tier : Q.p = P.p
  heat : Q.heat = P.heat

/-- Hypotheses to compare at two widths through intervening widths. -/
structure Across (k : ℝ) (P Q : Plan) (H : Plan → Prop) : Prop where
  left : P.Valid k
  right : Q.Valid k
  retune : Retune P Q
  all (R : Plan) :
    R.Valid k → Retune P R → R.s.Between P.s Q.s →
    (R.ext = P.ext ∨ R.ext = Q.ext) → H R

/-- Widths needed for launching. -/
structure ReachPose (w : ℝ) (Q : KMat 3 3) (ν : Phase) (h : LabTen) : Prop where
  regular : RegularZ (s 840) (stamp ν h 0) (shell gate 1)
  around : Pose.Around w Q (stamp ν h 0)

omit [Loom] in
theorem Pose.Around.add {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {w : ℝ} {Q : KMat 3 3} {f g : KV 4 → A}
    (hf : Around w Q f) (hg : Around w Q g) : Around w Q (f + g) :=
  fun x hx => (hf x hx).add (hg x hx)

theorem ReachPose.add {w : ℝ} {Q : KMat 3 3} {ν : Phase} {g h : LabTen}
    (hg : ReachPose w Q ν g) (hh : ReachPose w Q ν h) : ReachPose w Q ν (g + h) :=
  ⟨hg.regular.add hh.regular, hg.around.add hh.around⟩

variable [Tidy] [Portal]

class ReplayTheory : Prop where
  /- Regular filling. -/

  tidy_ward {k v P σ p} :
    OpenDoor k v P σ p → Ward σ p (tidyDrive P.s σ p)

  tidy_across {k v P Q σ p} :
    Across k P Q (fun R => OpenDoor k v R σ p) →
    tidyDrive P.s σ p = tidyDrive Q.s σ p

  /-- Transfer other observables. Assume the observable lifts along
  liftable curves of fillings and has vanishing variation along
  analytic arcs of fillings at fixed momentum. -/
  tidy_pass {k v P Q σ p}
      (h : Across k P Q (fun R => OpenDoor k v R σ p)) (f : LabTen → K)
      (hl : ∀ (B : K → Plan),
        (∀ t, Retune P (B t) ∧ ((B t).ext = P.ext ∨ (B t).ext = Q.ext) ∧
          OpenDoor k v (B t) σ p) →
        JointT (fun t => regular (B t).s σ p) Set.univ kTube →
        Lifts (fun t => f (regular (B t).s σ p)))
      (hd : ∀ (R : Plan) (g : K → LabTen),
        Retune P R → (R.ext = P.ext ∨ R.ext = Q.ext) → OpenDoor k v R σ p →
        (∀ z ∈ delta, RegularFill k v R σ p (g z)) →
        (∀ θ x, x ∈ kTube → Arc (fun z => g z θ x)) →
        Arc (fun z => f (g z)) ∧ difZ (fun z => f (g z)) 0 1 = 0) :
    f (regular P.s σ p) = f (regular Q.s σ p)

  tidy_green {k v P σ} {p₁ p₂ : K → WallTen} :
    (∀ z ∈ delta, OpenDoor k v P σ (p₁ z)) →
    (∀ z ∈ delta, OpenDoor k v P σ (p₂ z)) →
    (∀ θ x, Arc (fun z => p₁ z θ x)) →
    (∀ θ x, Arc (fun z => p₂ z θ x)) →
    p₁ 0 = p₂ 0 →
    pairW (dFace (fun z => tidyDrive P.s σ (p₁ z))) (dFace p₂) =
      pairW (dFace (fun z => tidyDrive P.s σ (p₂ z))) (dFace p₁)

  /- Screen filling. -/

  grow_pose {q k P σ p M χ} :
    Enabled q k P σ p M χ →
    ReachPose q.width (getQ (centerConn (regular P.s σ p))) σ.ν (grow q P.s σ p M χ)

  grow_ward {q k P σ p M χ} :
    Enabled q k P σ p M χ → Ward σ p (growDrive q P.s σ p M χ)

  grow_across {q k P Q σ p M χ} :
    Across k P Q (fun R => Enabled q k R σ p M χ) →
    growDrive q P.s σ p M χ = growDrive q Q.s σ p M χ

  grow_green {q k P σ M χ} {p₁ p₂ : K → WallTen} :
    (∀ z ∈ delta, Enabled q k P σ (p₁ z) M χ) →
    (∀ z ∈ delta, Enabled q k P σ (p₂ z) M χ) →
    (∀ θ x, Arc (fun z => p₁ z θ x)) →
    (∀ θ x, Arc (fun z => p₂ z θ x)) →
    p₁ 0 = p₂ 0 →
    pairW (dFace (fun z => growDrive q P.s σ (p₁ z) M χ)) (dFace p₂) =
      pairW (dFace (fun z => growDrive q P.s σ (p₂ z) M χ)) (dFace p₁)

  insertion {q k P σ μ κ} {p : K → WallTen} :
    (∀ z ∈ delta, Enabled q k P σ (p z) (some μ) 0) →
    (∀ θ x, Arc (fun z => p z θ x)) →
    μ.Sync P κ → (∀ t, Price PierceCost (κ t)) →
    pairW (dFace (fun z => growDrive q P.s σ (p 0) (some μ) (z • κ))) (dFace p) =
      difZ (fun z => reading q P.s σ (p z) μ 0 κ) 0 1

  /-- Variation on the original background realizing the drive variation
  of a perturbation computed at narrower widths (quadratic remainder estimate). -/
  anchor {q k P X σ p μ χ} {δp : WallTen} {δχ : Signal} {v : ℝ} :
    Across k P X (fun R => Enabled q k R σ p (some μ) χ) →
    X.Refines P →
    (s 821 : ℝ) ≤ v →
    X.Face k δp → SignalW δp → (∀ θ x, Price v (δp θ x)) →
    μ.Sync X δχ → (∀ t, Price v (δχ t)) →
    let g := grow q P.s σ p (some μ) χ
    ∃ h : LabTen,
      FitH σ gate h ∧
      ReachPose q.width (getQ (centerConn (regular P.s σ p))) σ.ν h ∧
      (∀ θ x, x ∈ shell gate 1 → Price (v - s 820) (h θ x)) ∧
      (∀ θ x, x ∈ shell (Pose.edge q.width 6) 1 → dB σ.ν g h θ x = 0) ∧
      dmom σ g h = δp ∧
      (∀ θ x, Price (2 * v - s 822)
        (growDrive q X.s σ (p + δp) (some μ) (χ + δχ) θ x -
         growDrive q P.s σ p (some μ) χ θ x - dDrive σ h θ x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

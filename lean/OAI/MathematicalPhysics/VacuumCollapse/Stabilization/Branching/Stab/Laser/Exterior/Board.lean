module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Turns
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# The fixed board for the exterior WKB expansion

Reference data including the wedge mold and a small patch (the chip) in
which coordinate corrections for moving the red ray are supported. The
chip avoids the interaction diamonds; coordinate corrections do not
interfere with interior–exterior matching.

Also basic screens for the slow field. We keep a shadow field, a surrogate
near the red with ordinary (unscaled) bounds; the difference satisfies
strong symbol estimates.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances

open SmoothBranching.Wedge GlobalK

set_option genSizeOf false
set_option genInjectivity false

structure Board (θ : Turf) where
  τ : Take θ
  count : ℕ
  fleet : Ray.Fleet count
  «ω» : Scale
  M : Mold
  /-- Venue for primitive slow pages. -/
  venue : ℝ
  /-- Cutoff for coordinate changes. -/
  lamp : V 4 → ℝ
  chip : Set (V 4)
  /-- Actuator columns for the bordered pole test. -/
  nCols : ℕ

variable {θ : Turf}

namespace Board

variable (B : Board θ)

abbrev P := B.τ.P

def frame : ℝ → Frame.Slot θ.a := fun t => (B.τ.slots t).frame

def X : V 4 → V 4 := Frame.chart B.frame

def unX : V 4 → V 4 := Frame.unchart B.frame

def tag : Wedge.View := Wedge.View.slot B.τ.rates B.frame

def S : Sector := B.M.core B.tag 1

def D : Set (V 4) := B.M.D B.tag 1 1

def E : Set (V 4) := B.D ∩ B.fleet.exterior

def key : Key where
  count := B.count
  fleet := B.fleet
  zone := B.D
  base := B.τ.u.uncurry
  param := (B.τ.scene.env B.τ.u).uncurry
  «ω» := B.ω

def rays (w : ℝ) : Set (V 4) := B.E ∩ Far.rays B.key w

/-- Core sector in reference spacetime. -/
def sector : Set (V 4) := B.X '' B.S.domain

def band : Set (V 4) := B.X '' B.S.band

/-- Points of the exterior requiring unscaled bounds. -/
def flat : Set (V 4) := B.E \ B.band

structure Basic : Prop where
  period : B.fleet.P = B.P
  core : B.key.Core
  frame_ok (t) : (B.frame t).OK
  frame_cd : ContDiff ℝ ∞ B.frame
  frame_per : Function.Periodic B.frame B.P
  sector_valid : B.S.Valid
  sector_sub : B.sector ⊆ B.E
  lamp_cd : ContDiff ℝ ∞ B.lamp
  lamp_per : Function.Periodic B.lamp (tx B.P 0)
  lamp_off {x} : x ∉ B.chip → B.lamp x = 0
  lamp_on {x} : x ∈ closure B.sector → B.lamp =ᶠ[𝓝 x] fun _ => 1
  closed : IsClosed B.chip
  chip_per (x) : x + tx B.P 0 ∈ B.chip ↔ x ∈ B.chip
  chip_sub : B.chip ⊆ B.M.cap (-2) ∩ B.fleet.exterior
  chip_clear (i) : Disjoint B.chip (closure (B.fleet.diamond i (16 * B.fleet.L)))

end Board

/-- The two slow fields (actual and shadow), in reference coordinates. -/
abbrev Soft := MeanFn × MeanFn

namespace Board

variable (B : Board θ)

def fee (z : ℂ) (x : V 4) := fare B.P z (x 0)

/-- Band zooms, testing a field expressed in reference coordinates. -/
def lens (z : ℂ) (d : ℝ) : Window (V 4) (V 4) :=
  (fun x => ⟨B.X ∘ B.S.zoom x, 0, B.fee z x * B.S.ρ (sp x) ^ d⟩) '' B.S.band

/-- Bounds on both slow fields; `d` is a sector order, `U` is the shadow domain. -/
def soft (z : Hy ℂ) (d : Hy ℝ) (U : Set (V 4)) : Screen Soft :=
  let away := Screen.window (.flat B.flat (B.fee z))
  let stem := Screen.window (.flat U (B.fee z))
  let plume := Screen.window (B.lens z d)
  let lower := Screen.require (fun f : Soft => Set.EqOn (f.1 ∘ B.X) (f.2 ∘ B.X) B.S.lower)
  (away.prod stem).and ((plume.pull (fun f => f.1 - f.2)).and lower)

theorem soft_valid (z : Hy ℂ) (d : Hy ℝ) (U : Set (V 4)) : (B.soft z d U).Valid := by
  refine .and (.prod .window .window) (.and (.pull .window ?_) (.require ?_))
  · exact .of_forall
      ⟨fun x y => add_sub_add_comm _ _ _ _, fun c x => (smul_sub c x.1 x.2).symm⟩
  · exact .of_forall ⟨fun _ _ => rfl,
      fun h k _ hx => congrArg₂ (· + ·) (h hx) (k hx),
      fun c _ h _ hx => congrArg (c • ·) (h hx)⟩

variable {z : Hy ℂ} {d A : Hy ℝ} {b : Budget} {U : Set (V 4)}

theorem soft_test {f : Hy Soft} :
    (B.soft z d U).test b A f ↔
      (∀ x : Hy (V 4), Ev (x ∈ B.flat) → AllJetAt b (A * B.fee z x) f.1 x) ∧
      (∀ x : Hy (V 4), Ev (x ∈ U) → AllJetAt b (A * B.fee z x) f.2 x) ∧
      (∀ x : Hy (V 4), Ev (x ∈ B.S.band) →
        AllJetAt b (A * (B.fee z x * B.S.ρ (sp x) ^ d))
          ((f.1 - f.2) ∘ B.X ∘ B.S.zoom x) 0) ∧
      Ev (Set.EqOn (f.1 ∘ B.X) (f.2 ∘ B.X) B.S.lower) :=
  (and_congr (and_congr tests_flat tests_flat) (and_congr tests_image Iff.rfl)).trans and_assoc

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem soft_family {R : Hy (Set X)} {f : Hy (X → Soft)} :
    (B.soft z d U).family b A R f ↔
      (∀ p : Hy X, Ev (p ∈ R) → ∀ x : Hy (V 4), Ev (x ∈ B.flat) →
        AllJetAt b (A * B.fee z x) (fun y => (f y.1).1 y.2) (p, x)) ∧
      (∀ p : Hy X, Ev (p ∈ R) → ∀ x : Hy (V 4), Ev (x ∈ U) →
        AllJetAt b (A * B.fee z x) (fun y => (f y.1).2 y.2) (p, x)) ∧
      (∀ p : Hy X, Ev (p ∈ R) → ∀ x : Hy (V 4), Ev (x ∈ B.S.band) →
        AllJetAt b (A * (B.fee z x * B.S.ρ (sp x) ^ d))
          (fun y => ((f y.1).1 - (f y.1).2) (B.X (B.S.zoom x y.2))) (p, 0)) ∧
      Ev (∀ p ∈ R, Set.EqOn ((f p).1 ∘ B.X) ((f p).2 ∘ B.X) B.S.lower) := by
  refine Iff.trans ?_ and_assoc
  refine and_congr (and_congr ?_ ?_) (and_congr ?_ Iff.rfl)
  · exact family_flat (f := fun p => (f p).1)
  · exact family_flat (f := fun p => (f p).2)
  · exact family_image (f := fun p => (f p).1 - (f p).2)

/- At ordinary inputs the standard test is definitionally just the test
at `.base` with amplitude 1; thus in `.Ok`, `.lo` says exactly that the
ordinary test holds eventually. Use e.g.
`(show Ev (B.SoftStd z d U f) from h.lo)`.
-/

abbrev SoftStd (z : ℂ) (d : ℝ) (U : Set (V 4)) (f : Soft) :=
  (B.soft z d U).test .base 1 f

abbrev SoftFamilyStd (z : ℂ) (d : ℝ) (U : Set (V 4)) (R : Set X) (f : X → Soft) :=
  (B.soft z d U).family .base 1 R f

theorem soft_ok {f : Hy Soft} :
    (B.soft z d U).Ok b A f ↔
      (B.soft z d U).test b A f ∧ Ev (B.SoftStd z d U f) :=
  ⟨fun h => ⟨h.hi, h.lo⟩, fun h => ⟨h.1, h.2⟩⟩

theorem soft_familyOk {f : Hy (X → Soft)} {R : Hy (Set X)} :
    (B.soft z d U).FamilyOk b A R f ↔
      (B.soft z d U).family b A R f ∧ Ev (B.SoftFamilyStd z d U R f) :=
  ⟨fun h => ⟨h.hi, h.lo⟩, fun h => ⟨h.1, h.2⟩⟩

end Board

variable {X R : Type} [Add X] [AddCommGroup R] [Module ℝ R]

def Repeats (z : ℂ) (v : X) (U : Set X) (f : Duo (X → R)) : Prop :=
  ∀ x ∈ U, Turns z (fun i => f i x) (fun i => f i (x + v))

theorem Repeats.stable (z : ℂ) (v : X) (U : Set X) :
    Screen.Stable (Repeats (R := R) z v U) where
  zero _ _ := .zero
  add h k x hx := (h x hx).add (k x hx)
  smul t _ h x hx := (h x hx).smul t

namespace Board

variable (B : Board θ)

def SoftEcho (z : ℂ) (U : Set (V 4)) (f : Duo Soft) : Prop :=
  Repeats z (tx B.P 0) B.E (fun i => (f i).1) ∧ Repeats z (tx B.P 0) U (fun i => (f i).2)

def softPair (z : Hy ℂ) (d : Hy ℝ) (U : Set (V 4)) : Screen (Duo Soft) :=
  ((B.soft z d U).tup Bool).and (Screen.require (B.SoftEcho z U))

theorem softEcho_stable (z : ℂ) (U : Set (V 4)) :
    Screen.Stable (B.SoftEcho z U) := by
  have h := Repeats.stable (R := EAlg.Ten ℝ) z (tx B.P 0 : V 4)
  exact ⟨⟨(h _).zero, (h _).zero⟩,
    fun x y => ⟨(h _).add x.1 y.1, (h _).add x.2 y.2⟩,
    fun t _ x => ⟨(h _).smul t x.1, (h _).smul t x.2⟩⟩

theorem softPair_valid (z : Hy ℂ) (d : Hy ℝ) (U : Set (V 4)) :
    (B.softPair z d U).Valid :=
  .and ((B.soft_valid _ _ _).tup) (.require (.of_forall (B.softEcho_stable _ _)))

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

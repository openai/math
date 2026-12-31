module

public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.SitesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim
public import OAI.MathematicalPhysics.NewtonianGravity.Test

/-!
# Geometry interface for matching (Paper I §§ZB, M)

Normalized action, speed and ray data from the layout. The matching proof
sees no details of masses or site algebra except through this interface.

Order of choices:

* First a collinear profile. Used for fixing compact positive ranges, picking
  limiting and prefix tests for the passages (also reflection), and forming
  the ideal discrepancy.
* Then a transverse family, over a prescribed segment of admissible second
  rows. All estimates for a *fixed* segment; no derivatives needed. Use `u`
  for the segment parameter.
* The latter profile needs a numerical extension to nearby masses. In this
  extension the flight matching relations need **not** hold exactly, but it
  is important that the small ray tilt in the axes of each half (rather
  than common axes) retain its smallness uniformly, including Lipschitz.

Positive constants (bounds, rates, etc.) may depend on all the profile
choices (palette, knobs, masses, and for transverse estimates the row path),
but must be uniform as central size increases and schedule varies.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Three (Dim)
open NC Set Filter
open scoped RealInnerProductSpace

abbrev Row (p : ℕ) := SiteRow (Fin p)

variable {r p : ℕ}

/-- All-default tape, used for the ideal discrepancy. -/
def plain (t : Theme r) : Tape r := fun s _ => t.pal.start s

/-- Collinear data on default-prefix flights are unchanged. -/
def FixedPrefix {X : Type} (t : Theme r) (f : Tape r → Edge → Side → X) : Prop :=
  ∀ w J, w.Prefix t.pal J → ∀ e s, e.i < J * t.K → f w e s = f (plain t) e s

def SitePeriod {X : Type} (P : ℕ) (f : ℤ → X) : Prop :=
  ∀ (s : Side) i, f (s.enc i) = f (s.enc (i % P))

/-- Coefficient of the binary contribution in the ideal sum:
near slope minus far slope. -/
def jump (f : Edge → Side → (Row p →L[ℝ] ℝ)) (e : Edge) : Row p →L[ℝ] ℝ :=
  f e e.side - f e e.side.flip

/-- Two independent ways of varying slopes of the central rays (§ZB.4).
Also, admissible row paths `frame y v`: can choose center `y` densely,
then a direction `v` detected by a given functional. -/
def FrameFreedom (slope : Edge → Side → (Row p →L[ℝ] ℝ))
    (frame : Row p → Row p → Prop) : Prop :=
  ∃ H : Submodule ℝ (Row p),
    (∀ a : Side → ℝ, ∃ y ∈ H, ∀ s, jump slope ⟨s,0⟩ y = a s) ∧
    ∀ S : Set (Row p), IsOpen S → (∃ y ∈ H, y ∈ S) →
      ∃ y ∈ S, ∀ F : Row p →L[ℝ] ℝ, (∃ w ∈ H, F w ≠ 0) →
        ∃ v, frame y v ∧ F v ≠ 0

/-- Request at a terminal. -/
abbrev Wish := ℝ × ℝ × ℝ

/-- Normalized relative speed for the triple end. -/
def Wish.speed (w : Wish) := w.1
/-- Action unit for the triple. -/
def Wish.action (w : Wish) := w.2.1
/-- Circular action for the binary. -/
def Wish.circ (w : Wish) := w.2.2

structure Wish.Box (w : Wish) (B : ℝ) : Prop where
  speed : w.speed ∈ Icc B⁻¹ B
  action : w.action ∈ Icc B⁻¹ B
  circ : w.circ ∈ Icc B⁻¹ B

/-- Collinear profile, including requests at the periodic comparison data. -/
structure Col (r p : ℕ) where
  site : ℤ → Option (Fin p)
  wish : Tape r → Edge → Side → Wish
  speed : Side → Fin (r+1) → ℕ → Side → ℝ
  slope : Tape r → Edge → Side → (Row p →L[ℝ] ℝ)
  frame : Row p → Row p → Prop
  B : ℝ
  rate : ℝ
  deriving Inhabited

def Col.comparison (g : Col r p) (t : Theme r) (w : Tape r) (e : Edge) (s : Side) : ℝ :=
  g.speed e.side (Song.entry ⟨t,0,w,fun _ => []⟩ e) (e.i % t.P) s

structure Col.Valid (g : Col r p) (t : Theme r) : Prop where
  site : SitePeriod t.P g.site
  pos : 0 < g.B
  box (w e s) : (g.wish w e s).Box g.B
  speed (b a i s) : i < t.P → g.speed b a i s ∈ Icc g.B⁻¹ g.B
  wish : FixedPrefix t g.wish
  slope : FixedPrefix t g.slope
  slopeBound : ∃ C, ∀ w e s, ‖g.slope w e s‖ ≤ C
  rate : g.rate ∈ Ioo 0 1
  cmp : ∃ C, ∀ w e s,
    |(g.wish w e s).speed - g.comparison t w e s| ≤ C * g.rate ^ e.i
  freedom : FrameFreedom (g.slope (plain t)) g.frame

/-- Full profile at one central size and schedule. `half x b` maps
common coordinates to coordinates in the frame for half `b`. -/
structure Scene (D : Dim) where
  h : ℝ
  wish : Mass D.Body × ℝ → Edge → Side → Wish
  ray : Mass D.Body × ℝ → Edge → Side → V D.d
  half : Mass D.Body × ℝ → Side → (V D.d →L[ℝ] V D.d)
  deriving Inhabited

abbrev Profile (r : ℕ) (D : Dim) := Song r → Scene D

/-- Uniform bound, also on Lipschitz constant. -/
structure Cost {E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (C : ℝ) (S : Set E) (f : E → F) : Prop where
  bound : ∀ x ∈ S, ‖f x‖ ≤ C
  lip : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖

def box {ι : Type} [Fintype ι] (m : Mass ι) (δ : ℝ) : Set (Mass ι × ℝ) :=
  Metric.closedBall m δ ×ˢ Icc (-1) 1

variable {D : Dim}

def Scene.tilt (R : Scene D) (x : Mass D.Body × ℝ) (e : Edge) (s : Side) : V D.d :=
  R.half x e.side (R.ray x e s) - axis D.d 0

def Scene.divided (R : Scene D) (x : Mass D.Body × ℝ) (e : Edge) (s : Side) : V D.d :=
  let v := R.ray x e s
  R.h⁻¹ • ((v 0)⁻¹ • v - axis D.d 0)

/-- Accuracy demanded of the layout geometry. `A` is the small positive
exponent in the terminal precision budgets; the lower bound on `h` allows
division in a discrepancy read even on approximate data. -/
structure Scene.Valid (R : Scene D) (g : Col r D.p) (y v : Row D.p)
    (m : Mass D.Body) (A C δ : ℝ) (song : Song r) : Prop where
  width : (song.L 0) ^ (-(A / 1000)) ≤ R.h ∧ R.h ≤ g.rate ^ song.c
  wish (e s) : Cost C (box m δ) (fun x => R.wish x e s)
  half (b) : Cost (C * g.rate ^ song.c) (box m δ) (fun x => R.half x b - 1)
  isRot : ∀ x ∈ box m δ, ∀ b, IsRot (R.half x b)
  unit : ∀ x ∈ box m δ, ∀ e s, ‖R.ray x e s‖ = 1
  tilt (e s) : Cost (C * g.rate ^ (song.c + e.i)) (box m δ) (fun x => R.tilt x e s)
  speed (e s) : Cost (C * g.rate ^ (song.c + e.i)) (Icc (-1) 1)
    (fun u => (R.wish (m, u) e s).speed - (g.wish song.tape e s).speed)
  close (e s) : Cost (C * g.rate ^ song.c) (Icc (-1) 1)
    (fun u => R.wish (m, u) e s - g.wish song.tape e s)
  divided (e s) : Cost (C * g.rate ^ song.c) (Icc (-1) 1)
    (fun u => R.divided (m, u) e s - g.slope song.tape e s (y + u • v) • axis D.d 1)
  action : ∀ u ∈ Icc (-1) 1, ∀ k s s',
    (R.wish (m, u) (edgeAt k s) s).action = (R.wish (m, u) (edgeAt k s') s').action
  circ : ∀ u ∈ Icc (-1) 1, ∀ e,
    (R.wish (m, u) e e.side.flip).circ = (song.out e).2 * (R.wish (m, u) e e.side).circ

/-- Numerical access to profiles, also for the supplied rounded masses. -/
def Profile.Playable (f : Profile r D) (t : Theme r) (m : Mass D.Body) (δ : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃s : α → Song r⦄ ⦃x : α → Mass D.Body × ℝ⦄ ⦃e : α → Edge⦄,
    (∀ᶠ a in C.l, (s a).toTheme = t) →
    Tendsto (fun a => (s a).c) C.l atTop →
    (∀ᶠ a in C.l, x a ∈ box m δ) →
    Song.Known .nc C s (fun a => (e a).i + 1) →
    RunsR .nc C x → Runs .nc C e →
      RunsR .nc C (fun a => (f (s a)).h) ∧
      RunsR .nc C (fun a => (f (s a)).half (x a) (e a).side) ∧
      RunsR .nc C (fun a => (f (s a)).wish (x a) (e a)) ∧
      RunsR .nc C (fun a => (f (s a)).ray (x a) (e a))

def Profile.Valid (f : Profile r D) (t : Theme r) (g : Col r D.p) (y v : Row D.p)
    (m : Mass D.Body) (A : ℝ) : Prop :=
  ∃ δ > 0, f.Playable t m δ ∧
    ∃ C > 0, ∀ᶠ c in atTop, ∀ s : Song r, s.toTheme = t → s.c = c →
      (f s).Valid g y v m A C δ s

end OAI.MathematicalPhysics.NewtonianGravity.One.Match

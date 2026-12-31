module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Battery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Film
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Arena
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField Set
open scoped FastCol
open MovingDomain
open scoped Matrix.Norms.Elementwise

variable [Scale]

structure Scan (X : Type) where
  point : 𝓡 → X
  /-- Times with spatial disc test. -/
  clear : Set 𝓡
  /-- Include angle shifts. -/
  dirs : Set 𝓡
  /-- Optional hue tests for this line. -/
  hue : ∀ a b, Hue a b → Prop

structure View (X : Type) extends Span where
  dom : Set X
  line : Set (Scan X)
  arc : 𝓡 → Set 𝓡

variable {X : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

structure Scan.Sees (l : Scan X) (f : X → Cloth E) : Prop where
  disc : ∀ t ∈ l.clear, Sifts l.dirs (fun z => f (l.point z) t)
  glow {a b H} : l.hue a b H → ∀ y, ∀ v ∈ l.dirs,
    Glow H (fun p => f (l.point p.2) p.1 (y + p.2 * v))

namespace View
variable {X₀ : ℕ → Type} [Model X X₀] {E₀ : ℕ → Type} [Model E E₀]

variable (w : View X)

/-- Charge for a family. -/
structure Rate (f : X → Cloth E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  joint : Joint w.dom w.I f
  loops : ∀ x ∈ w.dom, ∀ t ∈ w.I, Function.Periodic (f x t) 1
  bound : ∀ x ∈ w.dom, Within w.I (f x) C
  lines : ∀ l ∈ w.line, l.Sees f
  fare : ∀ x ∈ w.dom, ∀ t ∈ w.I, ∀ d ∈ w.arc t, ∀ y,
    Fare (fun z => f x (t + z * d) y) C

variable [p : Params]

/-- Slide from a late time to `start`: disc test on a tail,
optionally preceded by the winding (`Hue`) test. -/
structure ValidScan (l : Scan X) : Prop where
  stays : ∀ z, ‖z‖ < 1 → l.point z ∈ w.dom
  dirs : ∀ v ∈ l.dirs, ‖v‖ ≤ (cap 750)⁻¹
  zero : 0 ∈ l.dirs
  ord : l.clear.OrdConnected
  sub : l.clear ⊆ w.I
  late : w.late ⊆ l.clear
  reach : l.clear = w.I ∨ ∃ a b H, l.hue a b H
  prefix_ok {a b H} : l.hue a b H → a = w.start ∧ b ∈ l.clear ∧ Icc a b ⊆ w.early

structure Valid : Prop where
  lines : ∀ l ∈ w.line, w.ValidScan l
  arc : ∀ t ∈ w.I, ∀ d ∈ w.arc t,
    ‖d‖ ≤ ‖sp (-1.084)‖ ∧ ∀ z ∈ MovingDomain.slit, t + z * d ∈ w.I

structure Glides (l : Scan X) (f : X → Focus) (s : X → Path) : Prop where
  focus : Disc (f ∘ l.point)
  time : ∀ z, ‖z‖ < 1 → (f (l.point z)).time = (f (l.point 0)).time
  temper : ∀ z, ‖z‖ < 1 → Tempered (f (l.point 0)) (f (l.point z))
  sees : l.Sees (fun x t _ => Sharp.Packed (s x t))
  close : ∀ t ∈ l.clear, ∀ z, ‖z‖ < 1 →
    let r := s (l.point 0) t
    let r' := s (l.point z) t
    Sharp.Likes r r' 1 ∧
      ‖r'.T - r.T‖ ≤ ‖B‖ ^ 2 / cap 749 ∧
      (t ∈ w.late → Sharp.Likes r r' (cap 749)⁻¹)
  sunk {a b H} : l.hue a b H → ∀ t ∈ Icc a b, ∀ z, ‖z‖ < 1 →
    let v := s (l.point z) t
    ‖(v.r, v.T, v.η - α₂⁻¹)‖ ≤ (cap 800)⁻¹

/-- Focus and path data at explicit spatial and temporal rates.
Support disc arguments all the way through the scalar solution. -/
structure Guided (f : X → Focus) (s : X → Path) : Prop where
  valid : w.Valid
  family : Familial w.dom w.toSpan f s
  run : ∀ x ∈ w.dom, Run w.toSpan (full (f x)) (s x)
  clock : ∀ x ∈ w.dom, ∀ t ∈ w.I, ‖(s x t).T‖ ≤ ‖B‖ ^ 2 * cap 732
  glides : ∀ l ∈ w.line, w.Glides l f s
  arcing : ∀ x ∈ w.dom, ∀ t ∈ w.I, ∀ d ∈ w.arc t, Sharp.Arcing (s x) t d

/-- `Guided`, plus velocity setup data and rates. -/
structure Mounted (f : X → Focus) (s : X → Path) (c : X → Scene) : Prop
    extends w.Guided f s where
  rig : ∀ x ∈ w.dom, (c x).toRig = battery.rig w.toSpan (full (f x)) (s x)
  direction : w.Rate (fun x _ _ => (c x).e) (cap 812.1)
  spin : w.Rate (fun x _ _ => (c x).spin) (cap 812.1)
  frame : w.Rate (fun x => (c x).film.F) (cap 812.1)

open SeedResponse

/-- Rates for spot data, needed to measure the load. -/
structure Charges (f : X → Focus) (s : X → Path) : Prop where
  clip (h) : w.Rate (fun x t _ => clip (f x).time h t) (cap 812.2)
  spot (h) : w.Rate
    (fun x t => spot (full (f x)).bed (s x t) (battery.mode (f x) (s x) h t))
    (cap 812.2)

/-- Rates for full velocity waves and response. -/
structure Pays (c : X → Scene) : Prop where
  amp : w.Rate (fun x _ _ => (c x).amp) (cap 812.3)
  ray (h) : w.Rate (fun x => ((c x).ray h).z) (cap 812.3)
  seat (h) : w.Rate (fun x _ => ((c x).ray h).m) (cap 812.3)
  take {n g M} : 1 ≤ n → w.Rate g M → w.Rate (fun x => (c x).take n (g x)) (cap 812.3 * M)

end View

class FamilyTheory : Prop where
  charges [Scale] [p : Params] [Separated p]
      {X : Type} {X₀ : ℕ → Type} [Model X X₀] {w : View X} {f s} :
    w.Guided f s → w.Charges f s
  pays [Scale] [p : Params] [Separated p]
      {X : Type} {X₀ : ℕ → Type} [Model X X₀] {w : View X} {f s c} :
    w.Mounted f s c → w.Pays c

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes

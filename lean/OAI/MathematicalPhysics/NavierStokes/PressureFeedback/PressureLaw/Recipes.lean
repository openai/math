module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.GateAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ClearedAndSmoothPressureDayData


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick
set_option autoImplicit false

variable [Scale]

namespace Scatter

/-- Station and level. -/
structure Terminal where
  station : Station
  level : ℕ

def Terminal.flip (p : Terminal) : Terminal := ⟨p.station, 8 - p.level⟩

/-- Standard endpoint, self-dual. -/
def hub : Terminal := ⟨0, 4⟩

/-- A single scalar gate; the coefficient type is parametric to allow families. -/
structure Edge (α : Type) where
  src : Terminal
  dst : Terminal
  degree : ℕ
  axis : AsymptoticVector3
  pre : α
  post : α

abbrev Wire := Edge (AsymptoticVector3 → Duo)

variable {α β : Type}

namespace Edge

def turn (e : Edge α) : Edge α := ⟨e.dst.flip, e.src.flip, e.degree, -e.axis, e.post, e.pre⟩

def map (f : α → β) (e : Edge α) : Edge β :=
  ⟨e.src, e.dst, e.degree, e.axis, f e.pre, f e.post⟩

/-- Execute with given scalar input, for a fixed shot (single time). -/
def run (e : Wire) (s : Shot) (Ω : Set AsymptoticVector3) :=
  s.gate Ω (fun _ => fixed e.src.station) (fun _ => fixed e.dst.station)
    e.pre e.post e.axis e.degree

/-- Acceptable with respect to given coefficient budget predicate. -/
structure OK (D : α → Prop) (e : Edge α) : Prop where
  lower : e.src.level ∈ Icc 2 6
  upper : e.dst.level ∈ Icc 2 6
  degree : e.degree ≤ 4
  gain : e.dst.level + 2 ≤ e.src.level + e.degree
  axis : ‖e.axis‖ ≤ 1
  pre : D e.pre
  post : D e.post

end Edge

/-- List in execution order. -/
abbrev Way (α : Type) := List (Edge α)

namespace Way

/-- Volume adjoint. Levels flip as well, preserving gains. -/
def turn (w : Way α) : Way α := w.reverse.map Edge.turn

def mapCols (w : Way α) (f : α → β) : Way β := w.map (Edge.map f)

def run (w : Way (AsymptoticVector3 → Duo)) (s : Shot) (Ω : Set AsymptoticVector3)
    (f : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → 𝓡 :=
  w.foldl (fun f e => e.run s Ω f) f

/-- Threads from p to q with prescribed coefficient condition. -/
def OK (D : α → Prop) (p q : Terminal) : Way α → Prop
  | [] => p = q
  | e :: w => p = e.src ∧ e.OK D ∧ OK D e.dst q w

end Way

abbrev Family (ι : Type) := ι → AsymptoticVector3 → Duo

variable {ι : Type}

/-- Specialize a family-valued path. -/
def Way.pick (w : Way (Family ι)) (i : ι) : Way (AsymptoticVector3 → Duo) := w.mapCols (· i)

/-- A budget for edge coefficients. -/
structure Cheap [Index ι] (b : Box AsymptoticVector3) (Q : Set AsymptoticVector3) (B : ℝ)
    (f : Family ι) : Prop where
  bill : Bill b f B
  inside : ∀ i, Inside b.U Q (f i)

end Scatter

/-! ## Composition and reciprocity of paths -/

namespace Scatter
variable {α β ι : Type}
variable {D : α → Prop} {F : β → Prop}
variable {p q : Terminal}

omit [Scale] in
@[simp] theorem flip_hub : hub.flip = hub := rfl

namespace Edge.OK

theorem turn {e : Edge α} (h : e.OK D) : e.turn.OK D := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, j, g, n, l, r⟩
  unfold Edge.turn Terminal.flip
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, j, ?_, by simpa using n, r, l⟩ <;> dsimp <;> omega

theorem map {e : Edge α} (h : e.OK D) {f : α → β} (hf : ∀ x, D x → F (f x)) :
    (e.map f).OK F :=
  ⟨h.lower, h.upper, h.degree, h.gain, h.axis, hf _ h.pre, hf _ h.post⟩

end Edge.OK

namespace Way

@[simp] theorem turn_nil : turn ([] : Way α) = [] := rfl

@[simp] theorem turn_cons (e : Edge α) (w : Way α) :
    turn (e :: w) = turn w ++ [e.turn] := by simp [turn]

@[simp] theorem length_turn (w : Way α) : (turn w).length = w.length := by simp [turn]

namespace OK

variable {w : Way α}

theorem append (h : w.OK D p q) {r : Terminal} {z : Way α} (g : z.OK D q r) :
    OK D p r (w ++ z) := by
  induction w generalizing p with
  | nil => simpa [show p = q from h] using g
  | cons e w ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem turn (h : w.OK D p q) : w.turn.OK D q.flip p.flip := by
  induction w generalizing p with
  | nil => exact congrArg Terminal.flip (show p = q from h).symm
  | cons e w ih =>
    obtain ⟨rfl, he, h⟩ := h
    rw [turn_cons]
    exact (ih h).append ⟨rfl, he.turn, rfl⟩

theorem mapCols (h : w.OK D p q) {f : α → β} (hf : ∀ x, D x → F (f x)) :
    (w.mapCols f).OK F p q := by
  induction w generalizing p with
  | nil => exact h
  | cons e w ih => exact ⟨h.1, h.2.1.map hf, ih h.2.2⟩

theorem mono (h : w.OK D p q) {F : α → Prop} (hf : ∀ x, D x → F x) :
    w.OK F p q := by
  have g := h.mapCols (f := id) hf
  simpa [Way.mapCols, show Edge.map id = (id : Edge α → Edge α) from rfl] using g

end OK

section
variable (s : Shot) (Ω : Set AsymptoticVector3) (f : AsymptoticVector3 → 𝓡)

@[simp] theorem run_nil : run [] s Ω f = f := rfl

@[simp] theorem run_cons (e : Wire) (w : Way (AsymptoticVector3 → Duo)) :
    run (e :: w) s Ω f = w.run s Ω (e.run s Ω f) := rfl

@[simp] theorem run_append (w z : Way (AsymptoticVector3 → Duo)) :
    run (w ++ z) s Ω f = z.run s Ω (w.run s Ω f) := List.foldl_append

end

end Way

variable {s : Shot} {Ω : Set AsymptoticVector3}

theorem Edge.OK.runs [Projection] {e : Wire}
    (h : e.OK (Source Ω)) (hs : s.OK Ω) (ho : OpenRep Ω) :
    Kernel.Runs s Ω (fun _ => fixed e.src.station) (fun _ => fixed e.dst.station)
      e.pre e.post e.axis e.degree :=
  hs.runs ho (RegularOn.const _) (RegularOn.const _) h.pre h.post _ _

namespace Way.OK

variable {w : Way (AsymptoticVector3 → Duo)}

theorem act [Projection] (h : w.OK (Source Ω) p q)
    (hs : s.OK Ω) (ho : OpenRep Ω) :
    Act Ω (fun f => RegularOn f Ω) (w.run s Ω) := by
  induction w generalizing p with
  | nil => exact ⟨.reg, fun g => g, fun g => g, fun _ _ _ _ _ _ => rfl⟩
  | cons e w ih =>
    have a := h.2.1.runs hs ho
    exact (ih h.2.2).comp a.toAct a.reg

theorem adjoint [Projection] (h : w.OK (Source Ω) p q)
    (hs : s.OK Ω) (ho : OpenRep Ω)
    {f g} (hf : RegularOn f Ω) (hg : RegularOn g Ω) :
    s.vol Ω (fun x => w.run s Ω f x * g x) =
      s.vol Ω (fun x => f x * w.turn.run s Ω g x) := by
  induction w generalizing f p with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨-, he, hw⟩ := h
    have hr := he.runs hs ho
    simp only [run_cons, turn_cons, run_append, run_nil]
    refine (ih hw (f := e.run s Ω f) (hr.reg hf)).trans ?_
    exact hr.adjoint hf ((hw.turn.act hs ho).reg hg)

variable [Index ι]

theorem pick {w : Way (Family ι)} {b : Box AsymptoticVector3} {Q B}
    (h : w.OK (Cheap b Q B) p q) (hq : KSet Q) (hs : Q ⊆ b.U) (i : ι) :
    (w.pick i).OK (Source b.U) p q :=
  h.mapCols fun _ a => ⟨(a.bill.tab i).reg, Q, hq, hs, a.inside i⟩

end Way.OK
end Scatter

/-! ## Spatial synthesis specification -/

/-- Moment vector at a station. -/
def Scatter.tag (d : Station) : AsymptoticVector3 := ![1, d.val, (d.val : 𝓡) ^ 2]

/-- Newton potential in labels. -/
def Shot.pot (s : Shot) (Ω : Set AsymptoticVector3)
    (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :=
  NearlyInternal.cNewton (s.push Ω f) (s.Y x)

namespace Scatter

variable [p : Params] {ι : Type} [Index ι]

/-- Budget for returned families. -/
abbrev cap (v : Venue) : Family ι → Prop :=
  Cheap (Box.jet v.b.Ω (ball (cost 560))) v.Q (cost 560)

def Priced (v : Venue) (q : Terminal) (w : Way (Family ι)) : Prop :=
  w.OK (cap v) hub q ∧ w.length ∈ Icc 1 4

abbrev Op (ι : Type) := ι → (AsymptoticVector3 → 𝓡) → AsymptoticVector3 → 𝓡

variable (v : Venue) (D : Set AsymptoticVector3) (s : ι → Shot)

/-- Hub recipe, ending at the hub. -/
def Inward (T : Op ι) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → Way (Family ι), (∀ a, Priced v hub (w a)) ∧
    ∀ i f, RegularOn f v.b.Ω → Inside v.b.Ω D f → ∀ x ∈ D,
      T i f x = ∑ a, ((w a).pick i).run (s i) v.b.Ω f x

/-- Scatter recipe: sums over the five stations, with prescribed
three low moments. Useful because emitted stresses depend quadratically
on station abscissa; see `Lamp.OK.engrave`. -/
def Outward (T : Op ι) : Prop :=
  ∀ k : Fin 3,
  ∃ n : ℕ, ∃ w : Fin n → Way (Family ι), ∃ d : Fin n → Station,
    (∀ a, Priced v ⟨d a, 5⟩ (w a)) ∧
    ∀ i f, RegularOn f v.b.Ω → Inside v.b.Ω D f → ∀ x ∈ D,
      T i f x • asymptoticUnitVec k = ∑ a, ((w a).pick i).run (s i) v.b.Ω f x • tag (d a)

/-- Targets needed for smooth synthesis. -/
structure Recipes : Prop where
  vol_in : Inward v D s fun i f _ => (s i).vol v.b.Ω f
  vol_out : Outward v D s fun i f _ => (s i).vol v.b.Ω f
  newt_in (j : Fin 3) : Inward v D s fun i => (s i).newt v.b.Ω j
  newt_out (j : Fin 3) : Outward v D s fun i => (s i).newt v.b.Ω j
  newt_d_in (j k : Fin 3) (h : k ≠ 2) :
    Inward v D s fun i f => dirDerivWithin univ (asymptoticUnitVec k) ((s i).newt v.b.Ω j f)

/-- A cutoff at the ordinary collar rate. -/
def Nib (D L : Set AsymptoticVector3) : Prop :=
  ∃ u : AsymptoticVector3 → 𝓡,
    Tab (Box.jet v.b.Ω (ball (cost 548))) u (cost 548) ∧
    Inside v.b.Ω L u ∧
    ∀ x ∈ D, u x = 1

/-- Core and spare embedded inside two cutoffs. -/
def Margin : Prop :=
  ∃ S L : Set AsymptoticVector3, D ⊆ S ∧ S ⊆ L ∧ L ⊆ v.Q ∧
    Nib v S L ∧ Nib v L v.Q ∧
    ∃ y : AsymptoticVector3, (∀ z, ‖z - y‖ ≤ (cost 548)⁻¹ → z ∈ S) ∧
      ∀ i, ∀ x ∈ D, (cost 548)⁻¹ ≤ ‖(s i).Y x - (s i).Y y‖

end Scatter

variable [Params]

open Scatter

/-- The exact path identities needed downstream: for mass, gradient
potential and its horizontal label derivatives. Equations on `D`, for
input supported on `D`; intermediates may use a margin around `D`. -/
class ScatterTheory : Prop where
  recipes {v : Venue} {g : Vie} (h : Day v g)
      {ι : Type} [Index ι] {t : ι → 𝓡} (ht : Varies t) (hw : ∀ i, t i ∈ wide)
      {D : Set AsymptoticVector3} (hm : Margin v D (g.shot ∘ t)) :
    Recipes v D (g.shot ∘ t)

namespace Day
export ScatterTheory (recipes)
end Day

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.PlaceSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Test
public import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Green
public import OAI.MathematicalPhysics.NewtonianGravity.Core
public import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Cell
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Predict

open Filter Set NC
open Three (Dim Knobs Header Setting)

/-! ## Input -/

section

abbrev Wide (D : Dim) := Three.Side → Fin D.d → ℝ

/-- Inputs for a flight: masses, wide placements at near and far encounters;
pose and state at far encounter. -/
abbrev Local (D : Dim) := (Mass D.Body × Wide D × Wide D) × (Duo × Duo)

/-- Inputs to read the discrepancy: masses, pose and both halves' center states. -/
abbrev Central (D : Dim) := Mass D.Body × Duo × (Side → Duo)

variable {r : ℕ} {D : Dim}

/-- The argument for a local map given the placement function. -/
def arg (e : Edge) (m : Mass D.Body) (W : ℤ → Wide D) (p x : Duo) : Local D :=
  ((m, W e.near, W e.far), p, x)

/-- Schedules with this prefix, as central size tends to infinity. -/
def songs (t : Theme r) (J : ℕ) : Filter (Song r) :=
  atTop.bind fun c =>
    principal {w | w.toTheme = t ∧ w.Prefix J ∧ w.c = c}

lemma eventually_songs (t : Theme r) (J : ℕ) (F : Song r → Prop) :
    (∀ᶠ w in songs t J, F w) ↔
    ∀ᶠ c in atTop, ∀ w, w.toTheme = t ∧ w.Prefix J ∧ w.c = c → F w :=
  Iff.rfl

-- Work via the API above; avoid defeq unfolding nested filters.
attribute [irreducible] songs

section
local instance : Inhabited (Three.CK.Rule D) := ⟨⟨0, 0⟩⟩

/-- All data for the predictor, including the installation rules at each
site and local discrete choices determining how we will set the header. -/
structure Model (D : Dim) (r : ℕ) where
  triple : Option D.Ext → Fin 3 → D.Body
  designated : Option D.Ext → Three.Side → Fin D.d → Fin D.d → ℝ
  rule : Option D.Ext → Three.CK.Rule D
  microcode : Option D.Ext → ℕ
  site : Song r → ℤ → Option D.Ext
  inAxis : Song r → ℤ → Fin D.d
  outAxis : Song r → ℤ → Fin D.d
  hint : Song r → ℤ → ℕ
  U : Song r → Side → ℕ → ℝ
  inc : Song r → Edge → Local D → Duo
  /-- Required longitude in level coordinates, at each terminal. -/
  longitude : Song r → Edge → Local D → Side → ℝ
  /-- Local discrepancy calculation at the center. -/
  center : Song r → Central D → Duo
  deriving Inhabited
end

namespace Model

variable (M : Model D r) (w : Song r)

def target (i : ℤ) : Wide D :=
  fun b => M.designated (M.site w i) b (bif b then M.outAxis w i else M.inAxis w i)

def increments (m : Mass D.Body) (W : ℤ → Wide D) (p : Duo)
    (s : Side) (i : ℕ) (x : Duo) : Duo :=
  M.inc w ⟨s, i⟩ (arg ⟨s, i⟩ m W p x)

/-- Exact states on a half (used only at true masses). -/
def states (m : Mass D.Body) (W : ℤ → Wide D) (p : Duo) (s : Side) : ℕ → Duo :=
  Green.sol (M.U w s) (M.increments w m W p s)

/-- Center discrepancy map using the exact half solutions. -/
def discrepancy (m : Mass D.Body) (W : ℤ → Wide D) (p : Duo) : Duo :=
  M.center w (m, p, fun s => M.states w m W p s 0)

/-- Local maps are to use clamping in state inputs if needed. -/
structure Admits (m : Mass D.Body) (δ : ℝ) (e : Edge) (x : Local D) : Prop where
  mass : ‖x.1.1 - m‖ ≤ δ
  pose : ‖x.2.1‖ ≤ 1
  near : ‖x.1.2.1 - M.target w e.near‖ ≤ δ
  far : ‖x.1.2.2 - M.target w e.far‖ ≤ δ

structure AtCenter (m : Mass D.Body) (δ : ℝ) (x : Central D) : Prop where
  mass : ‖x.1 - m‖ ≤ δ
  pose : ‖x.2.1‖ ≤ 1

def readCost (k : Knobs) (i : ℤ) : ℝ := w.L i ^ (0.005 * k.A)

/-- Estimates required of the model on each schedule. -/
structure Bounds (m : Mass D.Body) (k : Knobs) (δ C ρ C₀ ρ₀ : ℝ) : Prop where
  positive (s i) : 0 < M.U w s i
  mono (s) : Monotone (M.U w s)
  decay (e x) : M.Admits w m δ e x → x.1.1 = m →
    ‖M.inc w e x‖ ≤ C * ρ ^ e.i
  small (e x y) : M.Admits w m δ e x → M.Admits w m δ e y →
    x.1.1 = m → x.1 = y.1 →
    ‖M.inc w e x - M.inc w e y‖ ≤ C * ρ ^ (w.c + e.i) * ‖x - y‖
  lip (e x y) : M.Admits w m δ e x → M.Admits w m δ e y →
    ‖M.inc w e x - M.inc w e y‖ ≤ C * ‖x - y‖
  long (e x y) : M.Admits w m δ e x → M.Admits w m δ e y →
    ‖M.longitude w e x - M.longitude w e y‖ ≤ readCost w k e.near * ‖x - y‖
  center (x y) : AtCenter m δ x → AtCenter m δ y →
    ‖M.center w x - M.center w y‖ ≤ readCost w k 0 * ‖x - y‖
  regular (W) : (∀ i, ‖W i - M.target w i‖ ≤ δ) →
    Tri.Regular (M.discrepancy w m W) (C₀ * ρ₀ ^ w.c) C₀

def command (i : ℤ) := (M.site w i, M.inAxis w i, M.outAxis w i, M.hint w i)

/-- Numerical evaluation on a context with tape prefix available through
block number `b`. -/
structure CanPlay (m : Mass D.Body) (δ : ℝ) {α : Type} (C : Ctx α)
    (s : α → Song r) (b : α → ℕ) : Prop where
  command {i : α → ℤ} :
    Runs .nc C i → (∀ᶠ a in C.l, (i a).natAbs ≤ b a) →
    Runs .nc C (fun a => M.command (s a) (i a))
  ratio {e : α → Edge} {j : α → ℕ} :
    Runs .nc C e → Runs .nc C j →
    (∀ᶠ a in C.l, (e a).i ≤ j a ∧ j a + 1 ≤ b a) →
    RunsR .nc C (fun a => M.U (s a) (e a).side (e a).i / M.U (s a) (e a).side (j a))
  step {e : α → Edge} {x : α → Local D} :
    Runs .nc C e → RunsR .nc C x →
    (∀ᶠ a in C.l, (e a).i + 1 ≤ b a) →
    (∀ᶠ a in C.l, M.Admits (s a) m δ (e a) (x a)) →
    RunsR .nc C (fun a => M.inc (s a) (e a) (x a)) ∧
    RunsR .nc C (fun a => M.longitude (s a) (e a) (x a))
  center {x : α → Central D} :
    RunsR .nc C x → (∀ᶠ a in C.l, 1 ≤ b a) →
    (∀ᶠ a in C.l, AtCenter m δ (x a)) →
    RunsR .nc C (fun a => M.center (s a) (x a))

def Playable (m : Mass D.Body) (t : Theme r) (J : ℕ) (δ : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃s : α → Song r⦄ ⦃b : α → ℕ⦄,
    Tendsto s C.l (songs t J) → Song.Known .nc C s b → M.CanPlay m δ C s b

structure Valid (m : Mass D.Body) (t : Theme r) (J : ℕ) (k : Knobs) : Prop where
  place (site) : Three.CK.PlaceSpec k (M.designated site) (M.rule site)
  hint : ∃ H, ∀ᶠ s in songs t J, ∀ i, M.hint s i ≤ H
  solver : ∃ δ > 0, M.Playable m t J δ ∧
    ∃ C > 0, ∃ ρ ∈ Ioo 0 1, ∃ C₀ > 0, ∃ ρ₀ ∈ Ioo 0 1,
      ∀ᶠ s in songs t J, M.Bounds s m k δ C ρ C₀ ρ₀

end Model

end

/-! ## Output -/

variable {D : Dim} {r : ℕ}

namespace Model
variable (M : Model D r) (w : Song r)

/-- Wide placement from a setting. -/
def place (i : ℤ) (s : Setting D) : Wide D :=
  (M.rule (M.site w i)).full (w.n i) s

def header (i : ℤ) (prog seed : ℕ) : Header D :=
  { inAxis := M.inAxis w i
    outAxis := M.outAxis w i
    prog := prog
    microcode := M.microcode (M.site w i)
    tag := code (w.msg i.natAbs, w.c, i, seed, M.site w i, M.hint w i) }

/-- Mass ratios the setting is to approximate. -/
def ratios (i : ℤ) (m : Mass D.Body) : Duo :=
  let f : Mass (Fin 3) := fun j => m (M.triple (M.site w i) j)
  (f 0 / f.total, f 1 / f.total)

/-- Strong accuracy conditions for use in reference matching. -/
structure Tracks (m : Mass D.Body) (W : ℤ → Wide D) (p : Duo) (far : Edge → Duo) : Prop where
  box : ‖p‖ ≤ 1
  center : ‖M.discrepancy w m W p‖ ≤ (w.L 0 ^ 2)⁻¹
  state (e : Edge) : ‖M.states w m W p e.side (e.i + 1) - far e‖ ≤ (w.L e.near ^ 2)⁻¹

/-- Required yaw (in radians) at an encounter, given the local data
used for its references. -/
def yaw (m : Mass D.Body) (W : ℤ → Wide D) (p : Duo) (far : Edge → Duo) (i : ℤ) : ℝ :=
  let lam (s : Side) :=
    let e := edgeAt i s
    M.longitude w e (arg e m W p (far e)) s
  lam .future - lam .past

end Model

def unpose (a : RWord) : Duo :=
  let x := unword Duo a
  (Tri.clamp x.1, Tri.clamp x.2)

/-- Prediction stamp of one encounter (includes state to use for flight with
that encounter as its source in physical time). -/
abbrev Stamp (D : Dim) := Setting D × RWord

structure Cast (D : Dim) where
  poseWord : RWord
  seed : ℕ
  cuts : ℤ → Finset ℝ
  stamp : ℤ → ℝ → Stamp D
  deriving Inhabited

namespace Cast

variable (A : Cast D) (M : Model D r) (w : Song r)

def pose : Duo := unpose A.poseWord

def setting (i : ℤ) (ζ : ℝ) := (A.stamp i ζ).1

def far (ζ : ℝ) (e : Edge) : Duo := unword Duo (A.stamp e.src ζ).2

def wide (ζ : ℝ) (i : ℤ) : Wide D := M.place w i (A.setting i ζ)

structure Good (m : Mass D.Body) (k : Knobs) (prog : ℕ) : Prop where
  box : ‖A.pose‖ ≤ 1
  tracks (ζ) : M.Tracks w m (A.wide M w ζ) A.pose (A.far ζ)
  header (i ζ) : (A.setting i ζ).head = M.header w i prog A.seed
  fits (i ζ) : (A.setting i ζ).Fits k (w.n i)
  mass (i ζ) : dist ((A.setting i ζ).mass k (w.n i)) (M.ratios w i m) ≤
    w.L i ^ (-1.0399 * k.A)
  yaw (i ζ) : ∃ j : ℤ,
    |M.yaw w m (A.wide M w ζ) A.pose (A.far ζ) i -
      2 * Real.pi * ((A.setting i ζ).turns k (w.n i) + j)| ≤ 20 * w.L i ^ (-k.A)
  count (i) : (A.cuts i).card ≤ w.n i ^ 2
  empty : A.cuts 0 = ∅

/-- Same local data, even across dithers in the same cell. -/
structure Matches (A' : Cast D) (i : ℤ) : Prop where
  pose : A.pose = A'.pose
  seed : A.seed = A'.seed
  cuts : A.cuts i = A'.cuts i
  stamp {j ζ ζ'} : (i - j).natAbs ≤ 8 → cell (A.cuts i) ζ = cell (A.cuts i) ζ' →
    A.stamp j ζ = A'.stamp j ζ'

end Cast

/-- A fixed sufficient power of precision for observations. -/
def microscope : ℝ := 10 ^ 14

abbrev Predictor (D : Dim) (r : ℕ) := Song r → ℕ → Cast D

namespace Predictor

/-- Recovery of pose from observations; also, when guarded only at focus `i`,
recovery of the stamp there and at neighbors. -/
structure Readable {α : Type} (M : Mode) (C : Ctx α) (A : α → Cast D)
    (w : α → Song r) (i : α → ℤ) : Prop where
  pose : Runs M C fun a => (A a).poseWord
  stamp {j : α → ℤ} {ζ : α → ℝ} :
    Runs M C j → Approx M C microscope ζ →
    (∀ᶠ a in C.l, (i a - j a).natAbs ≤ 8 ∧ |ζ a| ≤ 10 ∧
      Clear ((A a).cuts (i a)) (ζ a) ((w a).L (i a))⁻¹) →
    Runs M C (fun a => (A a).stamp (j a) (ζ a))

def Recover (P : Predictor D r) (m : Mass D.Body) (t : Theme r) (J B : ℕ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃M : Mode⦄ ⦃C : Ctx α⦄ ⦃w : α → Song r⦄ ⦃i : α → ℤ⦄ ⦃g : α → ℕ⦄,
    Tendsto w C.l (songs t J) →
    (∀ᶠ a in C.l, g a ≤ (w a).c ∧ (w a).n (i a) ≤ 2 * C.n a) →
    Song.Known M C w (fun a => B * (w a).n (i a)) →
    Runs M C i → Runs M C g → Runs M C (fun a => (P (w a) (g a)).seed) →
    Approx M C microscope (fun _ => m) →
    Readable M C (fun a => P (w a) (g a)) w i

/-- Using information through the stated depth. -/
structure Access (P : Predictor D r) (m : Mass D.Body) (t : Theme r) (J B : ℕ) : Prop where
  pos : 0 < B
  recover : P.Recover m t J B
  locality : ∀ᶠ w in songs t J, ∀ g ≤ w.c, ∀ i (w' : Song r), w'.Prefix J →
    w.Same w' (B * w.n i) → (P w g).Matches (P w' g) i

structure Valid (P : Predictor D r) (M : Model D r) (m : Mass D.Body)
    (t : Theme r) (J : ℕ) (k : Knobs) : Prop where
  good : ∀ᶠ w in songs t J, ∀ g ≤ w.c, (P w g).Good M w m k g
  close (ε : ℝ) (hε : 0 < ε) : ∀ᶠ w in songs t J, ∀ g ≤ w.c, ∀ ζ i,
    ‖(P w g).wide M w ζ i - M.target w i‖ ≤ ε
  access : ∃ B, P.Access m t J B

end Predictor

/-- Predictor theorem. -/
def Spec : Prop :=
  ∀ {D r} (M : Model D r) (m : Mass D.Body) (t : Theme r) (J : ℕ) (k : Knobs),
    m.Pos → m.total = 1 → 0 < t.l → k.A ≤ 1 / 100 → M.Valid m t J k →
    ∃ P : Predictor D r, P.Valid M m t J k

end OAI.MathematicalPhysics.NewtonianGravity.One.Predict

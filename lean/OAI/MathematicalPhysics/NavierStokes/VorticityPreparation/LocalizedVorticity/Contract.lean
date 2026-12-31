module

public import OAI.Analysis.VectorCalculus.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cable
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ControlHypothesesForLensEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Register
public import OAI.Analysis.VectorCalculus.CyclicSums
import OAI.Analysis.VectorCalculus.Complex

/-! # Contracts for cable programs

Pre- and postconditions for a packet computation with cuts. With
`Effect` we specify the results per output wire: the exact ink, and
a target scalar signal multiplying the canonical profile.

Then three contracts with their construction APIs:

* `SlotMove`: short-range pose and placement;
* `LargeSlide`: longer-range moves of dim packets;
* `Quad`: quadratic interaction on horizontal slices.

In each case, `spec` is the contract itself, while `Builder` says
how we get a one-group executable between suitable placements of
wires in the pocket that satisfies it. The register describes the
signal encoding. See also the wash API, for canonical registers and
the contract of a wash.

Each `build` holds for large scales in the sense of `ForPockets`.
Thus once in a good scale regime, we can build with any suitable
parameters (e.g., layout, duration, register).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set Lens

section

variable {ι : Type}

def Near (r : Register) (W : VF) (z : ℂ) (ε : ℝ) : Prop :=
  SupLe (W - z • r.profile) ε

def Wire.read (r : Register) (w : Wire ι) (i : ι) : ℂ := r.read (w.f i)

/-- Output with exact weights and normalized profiles close to the
predicted multiples of the canonical profile. -/
structure Effect (p : Cell) (r : Register) (w : Wire ι)
    (wt : Bool → ι → ℂ) (z : ι → ℂ) (ε : ℝ) : Prop where
  packet (i) : IsPacket (p.N ^ (0.09 : ℝ)) (w.f i)
  ink (b i) : w.ink b i = wt b i
  near (i) : Near r (w.f i) (z i) ε

structure Contract (X Y : Type*) where
  pre : X → Prop
  post : X → Y → Prop

namespace Contract

variable {X Y Z : Type*}

/-- Weakest precondition for this postcondition. -/
def wp (A : Contract X Y) (x : X) (Q : Y → Prop) : Prop :=
  A.pre x ∧ ∀ y, A.post x y → Q y

def Refines (A B : Contract X Y) : Prop :=
  ∀ x, B.pre x → A.wp x (B.post x)

def seq (A : Contract X Y) (B : Contract Y Z) : Contract X Z where
  pre x := A.wp x B.pre
  post x z := ∃ y, A.post x y ∧ B.post y z

theorem wp_seq (A : Contract X Y) (B : Contract Y Z) (x : X) (Q : Z → Prop) :
    (A.seq B).wp x Q ↔ A.wp x (fun y => B.wp y Q) :=
  ⟨fun h => ⟨h.1.1, fun y hy => ⟨h.1.2 y hy, fun z hz => h.2 z ⟨y, hy, hz⟩⟩⟩,
   fun h => ⟨⟨h.1, fun y hy => (h.2 y hy).1⟩,
     fun z ⟨y, hy, hz⟩ => (h.2 y hy).2 z hz⟩⟩

/-- Forward verification of one step in a chain. -/
theorem step {A : Contract X Y} {B : Contract Y Z} {x : X} {Q : Z → Prop}
    (hx : A.pre x) (next : ∀ y, A.post x y → B.wp y Q) :
    (A.seq B).wp x Q :=
  (wp_seq ..).mpr ⟨hx, next⟩

end Contract

abbrev WireSpec (ι κ : Type) := Contract (Wire ι) (Wire κ)

variable {κ : Type} [Fintype ι] [Fintype κ]

/-- Minimum duration in one-group builder APIs. -/
abbrev Cell.tick (p : Cell) (r : Lens.Rig) := (p.N * r.speed) ^ (-1000 : ℝ)

/-- There is a single cable working for all allowed environments
and all valid inputs, realizing the contract. -/
def Executable (p : Cell) (P : ControlBudget) (R : ℝ) (a b : ℝ) (B : Budget)
    (u : ι → Port) (v : κ → Port) (A : WireSpec ι κ) : Prop :=
  ∃ M : Cable ι κ,
    M.score.a = a ∧ M.score.b = b ∧
    M.Works p P R B u v A.pre ∧
    ∀ e x, Env.Allowed p M.score.I e → A.pre x → A.post x (M.out e x)

/-- One-group executable on centers, e.g. a single wash/pose/interaction. -/
abbrev Prints (p : Cell) (r : Lens.Rig) (a b : ℝ)
    (u : ι → R3) (v : κ → R3) (A : WireSpec ι κ) : Prop :=
  Executable p r.pay r.work a b p.groupBudget (p.port ∘ u) (p.port ∘ v) A

end

/-! ## Pose of a packet -/

namespace Terminal

open scoped FastVector

/-- Translate and/or rotate packets. Aim at triaxial probes. -/
structure Look where
  offset : R3
  turn : Fin 3

def cycle (j : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 :=
  ![.refl ℝ R3, cyc3.symm, cyc3] j
-- Thus turn = j sends axis 0 to axis j.

def Look.map (p : Look) (f : VF) : VF :=
  let C := cycle p.turn
  fun x => ofRealMat ℂ (C : Mat 3 3) (f (C.symm (x - p.offset)))

theorem cycle_axis (j : Fin 3) : cycle j (unitVec 0) = unitVec j := by
  fin_cases j
  · rfl
  · exact cyc3_symm_unitVec 0
  · exact cyc3_unitVec 0

theorem cycle_det (j : Fin 3) : (cycle j : Mat 3 3).det = 1 := by
  fin_cases j
  · exact LinearMap.det_id
  · exact det_cyc3_symm
  · exact det_cyc3

namespace Look

theorem map_no_turn (u : R3) (f : VF) :
    map ⟨u, 0⟩ f = shift u f := by
  funext x
  change ofRealMat ℂ (1 : R3 →L[ℝ] R3) (f (x - u)) = _
  rw [ofRealMat_one, one_apply_eq_self]
  rfl

end Look
end Terminal

/-! ## Slot move

Move from one slot placement to another; pose the packets via lane-specific
translations and rotations. See Paper I "Moving a packet". Local,
parallel; no site-to-site transport or export.
-/

section

/-- A collection of lanes within the pitch box, measured in cells. -/
structure LaneBox (p : Cell) (H : ℝ) {κ : Type} (u : κ → R3) : Prop where
  edge (i) (j : Fin 3) : |u i j| ≤ 0.39 * H
  apart (i j) (hne : i ≠ j) : p.N ^ (0.95 : ℝ) ≤ dist (u i) (u j)

/-- All transfers are periodic copies of lane transfers. -/
inductive LaneChart (p : Cell) {ι Z : Type} (ok : Z → Prop)
    (d d' : ι → R3) (z : ι → Z) : Prop
  | mk {κ : Type} [Fintype κ] (H : ℝ) (u v : κ → R3) (s : κ → Z)
      (pick : ι → κ) (c : ι → R3)
      (few : (Fintype.card κ : ℝ) ≤ p.N ^ (0.01 : ℝ))
      (width : H ∈ Icc (100 * p.N) (p.N ^ 3))
      (left : LaneBox p H u) (right : LaneBox p H v)
      (small : ∀ i, ok (s i))
      (grid : ∀ i j, ∃ k : ℤ, c i j = H * p.h * k)
      (start : ∀ i, d i = c i + p.h • u (pick i))
      (stop : ∀ i, d' i = c i + p.h • v (pick i))
      (value : ∀ i, z i = s (pick i))

abbrev Routed (p : Cell) {ι : Type} (d d' : ι → R3) (z : ι → ℝ) :=
  LaneChart p (fun t => |t| ≤ 1) d d' z

open Terminal

abbrev PoseChart (p : Cell) {ι : Type} (d d' : ι → R3) (z : ι → Look) :=
  LaneChart p (fun t => ‖t.offset‖ ≤ 1) d d' z

namespace Routed

variable {p : Cell} {ι : Type} {d d' : ι → R3} {z : ι → ℝ}

theorem stay (h : Routed p d d' z) : Routed p d d z := by
  obtain ⟨H, u, v, s, m, c, n, w, l, _, b, g, i, _, val⟩ := h
  exact ⟨H, u, u, s, m, c, n, w, l, l, b, g, i, i, val⟩

theorem symm (h : Routed p d d' z) : Routed p d' d z := by
  obtain ⟨H, u, v, s, m, c, n, w, l, r, b, g, i, o, val⟩ := h
  exact ⟨H, v, u, s, m, c, n, w, r, l, b, g, o, i, val⟩

abbrev vertical (t : ℝ) : Look := ⟨t • unitVec 2, 0⟩

theorem pose (h : Routed p d d' z) : PoseChart p d d' (vertical ∘ z) := by
  obtain ⟨H, u, v, s, m, c, n, w, l, r, b, g, i, o, val⟩ := h
  refine ⟨H, u, v, vertical ∘ s, m, c, n, w, l, r, ?_, g, i, o, fun j => congrArg _ (val j)⟩
  intro j
  change ‖s j • unitVec 2‖ ≤ 1
  rw [norm_smul, norm_unitVec, mul_one]
  exact b j

theorem vertical_zero_map (f : VF) : (vertical 0).map f = f := by
  rw [vertical, zero_smul, Look.map_no_turn]
  funext x
  exact congrArg f (sub_zero x)

end Routed

namespace SlotMove

variable {ι : Type}

abbrev window (p : Cell) := p.N ^ (0.14 : ℝ)
abbrev cost (p : Cell) := p.E ^ (0.0000001 : ℝ)

abbrev Valid (p : Cell) (w : Wire ι) :=
  Wire.Valid p p.regRad (cost p) w

/-- Accuracy statement per wire, for all input amplitudes
to which the packet/profile proximity applies. `U` is output radius. -/
structure Outcome (p : Cell) (reg : Register) (U : ℝ) (z : ι → Look) (x y : Wire ι) : Prop where
  ink : y.ink = x.ink
  packet (i) : IsPacket U (y.f i)
  close {i} {t : ℂ} {δ : ℝ} :
    ‖t‖ ≤ cost p → p.E ^ (-2.925 : ℝ) ≤ δ →
    SupLe (x.f i - t • reg.profile) δ →
    SupLe (y.f i - (z i).map (t • reg.profile)) (p.E ^ (0.003 : ℝ) * δ)

def spec (p : Cell) (reg : Register) (U : ℝ) (z : ι → Look) : WireSpec ι ι :=
  ⟨Valid p, Outcome p reg U z⟩

def Builder (p : Cell) (r : Rig) (R : ℝ) : Prop :=
  ∀ {reg : Register}, reg.Good p.N →
  ∀ {ι : Type} [Fintype ι] {d d' : ι → R3} {z : ι → Look},
    PoseChart p d d' z → Seated p R d → Seated p R d' →
    ∀ {a b}, b - a ∈ Icc (p.tick r) 1 →
      Prints p r a b d d' (spec p reg (window p) z)

class API : Prop where
  build : ForPockets Builder

end SlotMove
end

/-! ## A larger slide

Think of coordinates i, j. Shift in j, by an amount depending
on i on a periodic grid with spacing 128 N cells.
-/

namespace LargeSlide

def Addressed (p : Cell) {ι : Type} (d d' : ι → R3) : Prop :=
  ∃ (i j : Fin 3) (m : ℕ) (tag : ι → ℤ),
    i ≠ j ∧ 0 < m ∧ (m : ℝ) ≤ p.N ^ (1.5 : ℝ) ∧
    (∀ x, d x i = 128 * p.N * p.h * tag x) ∧
    (∀ x k, k ≠ j → d x k = d' x k) ∧
    ∀ x y, tag x % m = tag y % m → d' x j - d x j = d' y j - d y j

/-- Strong attenuation of physical packet weights; we need an essentially
interaction-free move, not a multiplication here. -/
def Dim (p : Cell) {ι : Type} (w : Wire ι) : Prop :=
  ∀ i, ‖w.c i‖ ≤ p.V ^ (-1e9 : ℝ)

def Valid (p : Cell) {ι : Type} (w : Wire ι) : Prop :=
  SlotMove.Valid p w ∧ Dim p w

def spec (p : Cell) (reg : Register) {ι : Type} : WireSpec ι ι :=
  { SlotMove.spec p reg (p.N ^ (0.3 : ℝ)) (fun _ => Routed.vertical 0) with pre := Valid p }

def Builder (p : Cell) (r : Rig) (R : ℝ) : Prop :=
  ∀ {reg : Register}, reg.Good p.N →
  ∀ {ι : Type} [Fintype ι] {d d' : ι → R3},
    Addressed p d d' → Seated p R d → Seated p R d' →
    ∀ {a b}, b - a ∈ Icc (p.tick r) 1 →
      Prints p r a b d d' (spec p reg)

class API : Prop where
  build : ForPockets Builder

end LargeSlide

/-! ## Quadratic interaction

A stroke to record a small bilinear signal on a packet in the form of
a change to its readout, in parallel throughout the packet array.

There are heavy sources and attenuated receptors; arrange the wanted
source a horizontal distance `P` (cell units) in the negative first
direction from a receptor, while other sources are separated vertically
or distant. The signal is then modeled as a gain times the product
of the receptor's scalar and source's scalar (including relative source
strength), to accuracy beyond the gain scale. Diffusion
contributes to a common baseline factor. Baseline and signal gains are
calibrated before choosing the layout or signals.

See Paper I "A quadratic interaction on horizontal slices". Here we
only need the interaction of a receptor with at most one source,
and at horizontal distance much bigger than packet radius. We include
here the readout calibration spec used in the packet product construction.
-/

namespace Quad
variable {ι : Type}

/-- Distant or at a different height (enough to decouple sources). -/
def Apart (p : Cell) (x y : R3) : Prop :=
  p.h * p.E ^ 22 ≤ dist x y ∨ p.h * p.N / 100 ≤ |x 2 - y 2|

/-- Each receptor (index outside `heavy`) can have a designated source. -/
structure Plan (p : Cell) (P : ℝ) (c : ι → R3) (heavy : Set ι)
    (src : ι → Option ι) : Prop where
  separate : ∀ i ∈ heavy, ∀ j ∈ heavy, i ≠ j → Apart p (c i) (c j)
  source : ∀ i ∉ heavy, ∀ j, src i = some j →
    j ∈ heavy ∧ c i = c j + (p.h * P) • unitVec 0
  isolate : ∀ i ∉ heavy, ∀ j ∈ heavy, src i ≠ some j → Apart p (c i) (c j)

def signal (p : Cell) (z : ι → ℂ) (w : Wire ι) : Option ι → ℂ
  | some j => (w.c j / p.unit) * z j
  | none => 0

structure Calibration where
  base : ℝ
  gain : ℝ

structure Calibration.Good (p : Cell) (k : Calibration) : Prop where
  close : |k.base - 1| ≤ p.E ^ (-2 : ℝ)
  size : k.gain ∈ Icc (p.E ^ (-2.86 : ℝ)) (p.E ^ (-2.84 : ℝ))

abbrev Valid (p : Cell) (w : Wire ι) :=
  Wire.Valid p p.regRad (p.E ^ (0.000000001 : ℝ)) w

structure Input (p : Cell) (reg : Register) (heavy : Set ι)
    (z : ι → ℂ) (w : Wire ι) : Prop where
  valid : Valid p w
  bounded (i) : ‖z i‖ ≤ p.E ^ (0.000000001 : ℝ)
  close (i) : SupLe (w.f i - z i • reg.profile) (p.E ^ (-2.91 : ℝ))
  low : ∀ i ∉ heavy, ‖w.c i‖ ≤ p.E ^ (-2 : ℝ) * p.unit

structure Output (p : Cell) (reg : Register) (k : Calibration) (heavy : Set ι)
    (src : ι → Option ι) (z : ι → ℂ) (w v : Wire ι) : Prop where
  valid : v.Valid p (p.N ^ (0.5 : ℝ)) (p.E ^ (0.00000001 : ℝ))
  ink : v.ink = w.ink
  rough (i) : ‖reg.read (v.f i) - z i‖ ≤ p.E ^ (-2 : ℝ)
  receptor : ∀ i ∉ heavy,
    ‖reg.read (v.f i) - z i * (k.base + k.gain * signal p z w (src i))‖ ≤
      p.E ^ (-2.90 : ℝ)

def spec (p : Cell) (reg : Register) (k : Calibration) (heavy : Set ι)
    (src : ι → Option ι) : WireSpec ι ι where
  pre := Valid p
  post x y := ∀ z, Input p reg heavy z x → Output p reg k heavy src z x y

def Builder (p : Cell) (r : Rig) (R : ℝ) : Prop :=
  ∀ {reg : Register}, reg.Good p.N →
  ∀ P ∈ Icc p.N (p.N ^ 3), ∀ a b, b - a ∈ Icc (p.tick r) 1 →
    ∃ k : Calibration, k.Good p ∧
    ∀ {ι : Type} [Fintype ι] {c : ι → R3}, Seated p R c →
      ∀ {heavy src}, Plan p P c heavy src → Prints p r a b c c (spec p reg k heavy src)

class API : Prop where
  build : ForPockets Builder

end Quad
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes

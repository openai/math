module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonSheet

/-!
# The incidence criterion at a station

This file defines `Scene.Clear`, the optical general position condition
we need at a station for the CPU (Ce).

Connector condition: rank at least one at every regular rational cut
unless marked; rank two if encountered by tracing. Labels produced by
tracing through unmarked connectors are never marked, and two traced
unmarked connectors cannot collide in the label they produce.

Incidence condition at target rays with up to four inputs: except
possibly at reservations with the four gate inputs, their covectors
cannot span the target. Include stability of this assertion in the
precise sense needed for a *cluster* of rays converging to a single one
(even at caustics), C³ perturbations, and possibly large combination
coefficients.

For echoes and traces use **lifted** labels (in cycles). Thus distinct
copies of one connector are still required to have distinct labels in
the collision test.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

open Hb hiding Phase
open Code Filter Topology Bichar

/-- Opposite side. -/
def flipEnd : End → End
  | .stable => .unstable
  | .unstable => .stable

@[simp] lemma flipEnd_flipEnd (s : End) : flipEnd (flipEnd s) = s := by cases s <;> rfl

/-- Data on which to test general position. Offset is in cycles. -/
@[ext] structure Scene where
  c : Circuit
  p : Program
  g : Met
  H : Geometry.Sheet
  P : ℝ
  cell : Node → Cell
  offset : Node → End → ℝ
  deriving Inhabited

@[ext] structure Shot where
  node : Node
  a : Address
  deriving Inhabited

def Shot.time (x : Shot) := x.a.x.1
def Shot.wing (x : Shot) := x.a.x.2

namespace Scene

variable (d : Scene)

def dir (s : End) (x : Shot) : Phase :=
  x.a.direction (d.cell x.node) d.P d.g s

def event (s : End) (x : Shot) : V 4 :=
  tx x.time (d.dir s x).1

def label (s : End) (x : Shot) : ℝ :=
  x.a.value (d.cell x.node) d.P s 0 / d.P + d.offset x.node s

/-- Valid shots, including the central leaf. -/
structure Peels (s : End) (x : Shot) : Prop where
  mem : x.node ∈ d.c.nodes
  stays : x.a.Stays (d.cell x.node) d.P d.g s
  inside : rad (d.dir s x).1 ≤ 0.136

/-- Far in the sense of a noncentral slot. -/
structure Far (s : End) (x : Shot) : Prop where
  mem : x.node ∈ d.c.nodes
  valid : x.a.Valid (d.cell x.node) d.P d.g s
  inside : rad (d.dir s x).1 ≤ 0.136

/-- A connector with witnesses for both shots. Sheets can meet at
any common time, not necessarily a regular cut. -/
structure Join (s : End) (x y : Shot) : Prop where
  left : d.Far s x
  right : d.Far (flipEnd s) y
  time : x.time = y.time
  dir : d.dir s x = d.dir (flipEnd s) y

/-- The ray is a marked link. -/
def Marked (t : ℝ) (q : Phase) : Prop :=
  ∃ e ∈ d.c.links, ∃ i : ℤ,
    Lives d.g t q (d.p.linkTime e + i * d.P) ∧
    pRay d.g t q (d.p.linkTime e + i * d.P) = d.p.ray (.link e)

/-- Witness an unmarked connector at a regular rational cut. -/
structure Step (s : End) (x y : Shot) : Prop where
  join : d.Join s x y
  unmarked : ¬ d.Marked x.time (d.dir s x)
  rational : ∃ q : ℚ, x.time = q * d.P
  left : x.a.Visible (d.cell x.node) d.P d.g s
  right : y.a.Visible (d.cell y.node) d.P d.g (flipEnd s)

/-- Label traced from a mark. Trace forward with `s = unstable` and
backward with `s = stable`. We needn't follow marked links here:
can always reset to the integer labels. -/
inductive Trace (s : End) : Node → ℝ → Prop
  | mark (n : Node) (i : ℤ) : Trace s n i
  | via {x y : Shot} (h : d.Step s x y) (hx : Trace s x.node (d.label s x)) (i : ℤ) :
      Trace s y.node (d.label (flipEnd s) y + i)

structure Launched (s : End) (x : Shot) : Prop where
  peels : d.Peels s x
  traced : x.wing.1 ≠ 0 → d.Trace s x.node (d.label s x)

/-- A slot phase on a spatial slice (near a visible address), with
arbitrary positive scale and origin. -/
def PhaseAt (s : End) (x : Shot) (f : V 3 → ℝ) : Prop :=
  ∃ (U : V 4 → ℝ), x.a.Reads (d.cell x.node) d.P d.g s 0 U ∧
    ∃ r b : ℝ, 0 < r ∧ f =ᶠ[𝓝 (d.dir s x).1] (fun y => r * U (tx x.time y) + b)

/-- Test the transverse Hessian using any transverse coordinates
and phase units, on the level of the first phase. -/
def RankTest (s : End) (x y : Shot) (full : Prop) : Prop :=
  ∀ f g : V 3 → ℝ, d.PhaseAt s x f → d.PhaseAt (flipEnd s) y g →
  ∀ (χ : V 2 → V 3) (z : V 2), ContDiffAt ℝ 2 χ z →
    Function.Injective (fderiv ℝ χ z) → χ z = (d.dir s x).1 →
    (∀ᶠ w in 𝓝 z, f (χ w) = f (χ z)) →
    let H := fderiv ℝ (fderiv ℝ (g ∘ χ)) z
    H ≠ 0 ∧ (full → Function.Bijective H)

/-- Ce2 connector tests. -/
structure Tracing : Prop where
  rank {s : End} {x y : Shot} (h : d.Step s x y) :
    d.RankTest s x y (d.Trace s x.node (d.label s x)) ∧
      d.RankTest (flipEnd s) y x (d.Trace s x.node (d.label s x))
  new {s : End} {x y : Shot} (h : d.Step s x y)
      (hx : d.Trace s x.node (d.label s x)) :
    ∀ i : ℤ, d.label (flipEnd s) y ≠ i
  unique {s : End} {x y x' y' : Shot} (h : d.Step s x y) (h' : d.Step s x' y')
      (hx : d.Trace s x.node (d.label s x)) (hx' : d.Trace s x'.node (d.label s x'))
      (same : y.node = y'.node) (i : ℤ)
      (eq : d.label (flipEnd s) y = d.label (flipEnd s) y' + i) :
    Lives d.g x.time (d.dir s x) (x'.time + i * d.P) ∧
    pRay d.g x.time (d.dir s x) (x'.time + i * d.P) = d.dir s x'

/-! ## Clusters at incidences -/

def Target (t : ℝ) (q : Phase) : Option Node → Prop
  | none => ∃ v : V 3, d.H.phase t v = q
  | some n => ∃ y, d.Launched .stable y ∧ y.node = n ∧ y.time = t ∧ d.dir .stable y = q

/-- Use one representative shot per input direction; repetition is
allowed. -/
structure Incidence (t : ℝ) (q : Phase) (z : Option Node)
    (I : Finset ℕ) (x : ℕ → Shot) : Prop where
  card : I.card ≤ 4
  target : d.Target t q z
  input : ∀ i ∈ I, d.Launched .unstable (x i)
  time : ∀ i ∈ I, (x i).time = t
  pos : ∀ i ∈ I, (d.dir .unstable (x i)).1 = q.1
  unreached : ∀ i ∈ I, ∀ n, z = some n → ¬ d.c.Reaches (x i).node n
  agree : ∀ i ∈ I, ∀ j ∈ I, d.dir .unstable (x i) = d.dir .unstable (x j) → x i = x j

/-- At an explicit reservation. -/
def Reserved (t : ℝ) (q : Phase) (z : Option Node) (I : Finset ℕ) (x : ℕ → Shot) : Prop :=
  ∃ g ∈ d.c.gates, ∃ (n : ℤ) (slot : ℕ → Fin 4),
    t = d.p.gateTime g + n * d.P ∧
    I.card = 4 ∧ Set.BijOn slot I Set.univ ∧
    (∀ i ∈ I, (x i).node = d.c.tip ⟨g, slot i⟩ ∧
      d.dir .unstable (x i) = d.p.ray (.arm (.into ⟨g, slot i⟩))) ∧
    (g.Emits → z = some g.start ∧ q = d.p.ray (.arm (.away g))) ∧
    (g.kind = .write → z = none)

/-- The sheet displayed at a fixed time, as position + covector (Euclidean
spatial normalization). -/
def film (x : Shot) (w : Wing) : V 3 × V 4 :=
  let q := d.dir .unstable ⟨x.node, ⟨x.a.i, x.time, w⟩⟩
  (q.1, cov d.g x.time q)

/-- C³ perturbation of the sheet. -/
def NearFilm (x : Shot) (f : Wing → V 3 × V 4) (r δ : ℝ) : Prop :=
  ∀ w, dist w x.wing ≤ r → ContDiffAt ℝ 3 f w ∧
    ∀ k : ℕ, k ≤ 3 →
      dist (iteratedFDeriv ℝ k f w) (iteratedFDeriv ℝ k (d.film x) w) ≤ δ

/-- Robustness for up to four inputs, even with repetitions and
large combination coefficients. The *same* perturbed sheet must be
used within each cluster. -/
def Separated (t : ℝ) (q : Phase) (I : Finset ℕ) (x : ℕ → Shot) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : Shot → Wing → V 3 × V 4) (w : ℕ → Wing) (c : ℕ → ℝ) (ε : ℝ),
    0 ≤ ε →
    (∀ i ∈ I, d.NearFilm (x i) (F (x i)) r δ) →
    (∀ i ∈ I, dist (w i) (x i).wing ≤ δ) →
    (∀ i ∈ I, ∀ j ∈ I, dist (F (x i) (w i)).1 (F (x j) (w j)).1 ≤ ε) →
    (∀ i ∈ I, |c i| * ε ≤ δ) →
    δ < dist (∑ i ∈ I, c i • (F (x i) (w i)).2) (cov d.g t q)

/-- General position of the optics. -/
structure Clear : Prop extends Tracing d where
  cluster {t : ℝ} {q : Phase} {z : Option Node} {I : Finset ℕ} {x : ℕ → Shot}
    (h : d.Incidence t q z I x) : d.Reserved t q z I x ∨ d.Separated t q I x

/-! ## Simple consequences -/

variable {d} {s : End} {x y : Shot}

lemma Far.peels (h : d.Far s x) : d.Peels s x :=
  ⟨h.mem, ⟨h.valid.good, h.valid.sign.le⟩, h.inside⟩

lemma Peels.far (h : d.Peels s x) (hx : x.wing.1 ≠ 0) : d.Far s x := by
  refine ⟨h.mem, ⟨h.stays.good, lt_of_le_of_ne h.stays.sign ?_⟩, h.inside⟩
  apply Ne.symm
  cases s
  · exact hx
  · exact neg_ne_zero.mpr hx

lemma Join.flip (h : d.Join s x y) : d.Join (flipEnd s) y x :=
  ⟨h.right, by rw [flipEnd_flipEnd]; exact h.left, h.time.symm, by
    rw [flipEnd_flipEnd, h.dir]⟩

lemma Step.flip (h : d.Step s x y) : d.Step (flipEnd s) y x :=
  ⟨h.join.flip, by rw [← h.join.time, ← h.join.dir]; exact h.unmarked,
    by rw [← h.join.time]; exact h.rational, h.right,
    by rw [flipEnd_flipEnd]; exact h.left⟩

lemma Trace.add {n : Node} {l : ℝ} (h : d.Trace s n l) (i : ℤ) :
    d.Trace s n (l + i) := by
  cases h with
  | mark _ j => rw [← Int.cast_add]; exact .mark ..
  | via t hx j => rw [add_assoc, ← Int.cast_add]; exact .via t hx _

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition


open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic.Wind.Fold

variable [Scale]

/-- Periodic saturation of the folded region. -/
def Sat (F : AsymptoticVector3 → AsymptoticVector3)
    (s : Set AsymptoticVector3) : Set AsymptoticVector3 :=
  {p | ∃ q ∈ s, Same (F q) p}

/-- Lift data from a label region, by a fold into a periodic spool.
For use with values agreeing where sheets overlap. -/
def load (E : AsymptoticVector3 → AsymptoticVector3) (s : Set AsymptoticVector3) {Y : Type*} [Zero Y]
    (f : AsymptoticVector3 → Y) (p : AsymptoticVector3) : Y := by
  classical
  exact if h : ∃ q ∈ s, Same (E q) p then f h.choose else 0

end VorticityPreparation.Asymptotic.Wind.Fold

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Passage -/

/-- Fixed fold between successive comparison nodes. -/
structure Pass where
  src : Single
  branch : Hyper (List Ang)

namespace Pass

variable (p : Pass)

/-- Placement in the child spool. -/
def E := p.src.fold p.branch

/-- Axial multiplier. -/
def m := p.src.len p.branch.length

/-- Multiplier on horizontal slices. -/
def h := p.src.wid p.branch.length

/-- Square root of sharp longitudinal expansion. -/
def factor : ℝ := ‖p.h‖⁻¹

/-- Reducing the nonlinear stress disc with depth. -/
def squeeze : 𝓡 := p.h ^ 2

structure OK (e : EvalParams) (p : Pass) : Prop where
  law : p.src.Law
  fits : p.src.fits p.branch.length
  steps : 0 < p.branch.length
  ge : 1 ≤ p.factor
  le : p.factor ≤ e.L

/-- Carry data by this passage (intended for support within radius 3/4). -/
def load {Y : Type*} [Zero Y] (f : AsymptoticVector3 → Y) :
    AsymptoticVector3 → Y := Fold.load p.E (tube (17 / 20)) f

/-- Change-of-coordinates matrix for one-forms. -/
def cov (q : AsymptoticVector3) : AsymptoticMatrix3 := (jacobianWithin univ p.E q)⁻¹ᵀ

/-- Change of evaluation scales in a passage. -/
structure Along (e e' : EvalParams) (p : Pass) : Prop where
  ok : p.OK e
  L_eq : e'.L = e.L
  R_eq : e'.R = e.R * p.factor

end Pass

/-- Rechart into the child spool after folding. Parcel placements are
conjugated; displacements and one-forms remain supported inside.

Since label coordinates are lifted with integer periods, the formula
is for *displacement*, not absolute final position.
-/
def State.carried (p : Pass) (w : State) : State := fun b =>
  p.load fun q =>
    (p.E (w.X b q) - p.E q, p.cov q *ᵥ w.N b q)

/-- Carry reference tangent unchanged; the factor h gets absorbed
in the weight. (Used for planar launches; W horizontal.) -/
def Force.carried (p : Pass) (v : Force) : Force where
  a b := p.load fun q => p.h * v.a b q
  W b := p.load (v.W b)
  d b := p.load (v.d b - 1) + 1

/-! ## Spool data -/

/-- State and (fixed-in-time) forcing seed. -/
structure Spool where
  w : State
  F : Force

namespace Spool

def carried (p : Pass) (s : Spool) : Spool :=
  ⟨s.w.carried p, s.F.carried p⟩

/-- Reading a snapshot of the trajectory. -/
def during (s : Spool) (T : Tape) (e : EvalParams) (u : 𝓡)
    (t : Slot) : Spool :=
  ⟨T.solve e s.F s.w u t, s.F⟩

/-- Run and read the finish. The clock u is arbitrary in norm ≤1. -/
def run (s : Spool) (T : Tape) (e : EvalParams) (u : 𝓡) : Spool :=
  ⟨T.finish e s.F s.w u, s.F⟩

/-- Amplitude budgets during evaluation. δ scales like the reciprocal
of cumulative factor; one expects x,N of size δ²,
dx and curl N of size δ, with a uniformly small prefactor. Related
to frequency R which will itself grow like δ⁻¹, but R may be very
large even at the starting node. -/
structure Fit (e : EvalParams) (δ : ℝ) (s : Spool) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  floor : e.R⁻¹ ≤ δ

  state : s.w.OK e
  force : s.F.OK e

  x b q : ‖s.w.x b q‖ ≤ e.L⁻¹ ^ 32 * δ ^ 2
  dx b q : ‖jacobianWithin univ (s.w.x b) q‖ ≤ e.L⁻¹ ^ 32 * δ
  N b q : ‖s.w.N b q‖ ≤ e.L⁻¹ ^ 48 * δ ^ 2
  curl b q : ‖ccurl univ (s.w.N b) q‖ ≤ e.L⁻¹ ^ 48 * δ
  tiny b q : ‖s.F.a b q‖ ≤ e.L⁻¹ ^ 64 * e.R⁻¹ ^ 3

  supp_N b : InTube (s.w.N b) (1 / 2)
  supp_a b : InTube (s.F.a b) (1 / 2)
  supp_W b : InTube (s.F.W b) (1 / 2)
  supp_d b : InTube (s.F.d b - 1) (1 / 2)
  safe b q : s.F.a b q ≠ 0 → s.F.d b q = 0
  transverse b q : s.F.W b q 2 = 0

/-- Correspondence on the inner spool.
On a child launch copied in the parent page, the states should
correspond this way at every time. Outside the inner spool,
placement need not be matched due to the trajectory cutoff χ. -/
structure Match (p : Pass) (s t : Spool) : Prop where
  carried_F : t.F = s.F.carried p
  N (b) {q} : q ∈ tube (3 / 5) → t.w.N b (p.E q) = p.cov q *ᵥ s.w.N b q
  N_off (b) {q} : q ∉ Fold.Sat p.E (tube (3 / 5)) → t.w.N b q = 0
  X (b) {q} : q ∈ tube (3 / 5) → t.w.X b (p.E q) = p.E (s.w.X b q)

/-- Analyticity on the open tension disc, at each label. -/
def Plot (f : 𝓡 → Spool) : Prop :=
  State.Plot (fun z => (f z).w) ∧ Force.Plot (fun z => (f z).F)

/-- Leafwise conormality here (only required for the correction at
successive launches, *not* for every partial path). -/
structure Leafy (T : Bool → Leaf) (s : Spool) : Prop where
  state (b) : (T b).On (s.w b)
  a (b) : (T b).On (s.F.a b)
  W (b) : (T b).On (s.F.W b)
  d (b) : (T b).On (s.F.d b)

/-- Vertical impulse, horizontal shift, through first order.
Also zero center displacement. -/
structure Planar (f : 𝓡 → Spool) : Prop where
  x : (f 0).w.x = 0
  zero : (f 0).w.Planar
  tangent (j : Reader.Test) : j.off → deriv (fun z => j.eval (f z).w) 0 = 0

/-- Data suitable at launch. Requires a periodic leaf family
for which conormality holds, not a specified one. -/
structure Launch (e : EvalParams) (δ : ℝ) (f : 𝓡 → Spool) : Prop where
  plot : Plot f
  fit {z} : ‖z‖ < 1 → (f z).Fit e δ
  stress : (f 0).F.a = 0
  planar : Planar f
  leaf : ∃ T, (∀ b, (T b : Leaf).Periodic) ∧ ∀ z, ‖z‖ < 1 → (f z).Leafy T

/-! ### Weak bounds -/

/-- Banded field on a disc, supported horizontally. -/
structure Pad (e : EvalParams) (M : ℝ) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  band {z : 𝓡} : ‖z‖ < 1 → Band e.R⁻¹ (f z) M
  tube {z : 𝓡} : ‖z‖ < 1 → InTube (f z) (1 / 2)
  disc (q) : Disc (fun z => f z q)

/-- A small one-form modulo a transverse divergence.

Both coefficients and the smallness witness are required on the
whole tension disc; this condition can also be used for moment
bounds beyond first order.
-/
def Negative (e : EvalParams) (M : ℝ) (N : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∃ g h k : 𝓡 → AsymptoticVector3 → AsymptoticVector3,
    Pad e M g ∧ Pad e M h ∧ Pad e M k ∧
    ∀ z, ‖z‖ < 1 → ∀ q,
      N z q = g z q + dirDerivWithin univ (asymptoticUnitVec 0)
        (h z) q + dirDerivWithin univ (asymptoticUnitVec 1) (k z) q

/-- Stress moments. The idea behind `neg`: over the tension disc
the order δ² impulse estimate improves to order δ³ for variation
from center against slow tests (up to fixed costs). Thus one
still has order δ after charging inverse square for differentiation
in the original tension parameter. The divergence condition
facilitates propagating this along a tape. -/
structure Weak (e : EvalParams) (δ K : ℝ) (f : 𝓡 → Spool) : Prop where
  ample : 1 ≤ K
  div {z} : ‖z‖ < 1 → ∀ b,
    cdiv univ (fun q => (f z).F.a b q • (f z).F.W b q) = 0
  neg (b) : Negative e (K * δ ^ 3) (fun z => (f z).w.N b - (f 0).w.N b)

end Spool

/-! ## Comparisons -/

/-- A page of a comparison. The reader evaluates schedules in these
coordinates. Here `short` is the launch loop and `graft` a copy
of the child launch loop (so `graft ++ join` is opened). -/
structure Page where
  reader : Reader Excursion.Spot
  short : Excursion.Schedule Excursion.Spot
  graft : Excursion.Schedule Excursion.Spot
  join : Excursion.Schedule Excursion.Spot

namespace Page

def correction (P : Page) : Excursion.Schedule Excursion.Spot :=
  P.short ++ (P.graft ++ P.join).back

/-- To correct the input, do the short loop then undo the opened path. -/
def correct (P : Page) (s : Spool) (e : EvalParams) (u : 𝓡) : Spool :=
  s.run (P.reader.tape P.correction) e u

/-- Target point of any launch here. -/
def mark (P : Page) (s : Spool) (e : EvalParams) (u : 𝓡) : Spool :=
  s.run (P.reader.tape P.short) e u

/-- At the beginning of the join piece. -/
def latch (P : Page) (s : Spool) (e : EvalParams) (u : 𝓡) : Spool :=
  (P.correct s e u).run (P.reader.tape P.graft) e u

structure OK (e : EvalParams) (P : Page) : Prop extends safe : P.reader.Safe e true where
  short : P.reader.Fits P.short

/-- Corresponding slots on either side of a comparison seam,
joining nominal charts exactly through the fold. -/
structure Align (e e' : EvalParams) (p : Pass) (T T' : Tape) : Prop where
  length : T.n = T'.n
  gain {i} : i < T.n → T.gain i = T'.gain i
  compat {q} : q ∈ T.slots →
    ∃ Y Y', (T.scene q).FitsChart e Y ∧ (T'.scene q).FitsChart e' Y' ∧
      ∀ b, ∀ x ∈ tube (17 / 20), Y' b (p.E x) = Y b x

/-- Geometric seam compatibility. -/
structure Above (e e' : EvalParams) (p : Pass) (P P' : Page) : Prop
    extends along : Pass.Along e e' p where
  graft : P.reader.Fits P.graft
  join : P.reader.Fits P.join
  align : Align e e' p (P.reader.tape P.graft) (P'.reader.tape P'.short)

/-- The peel property needed at each step.

Correction preserves launches (even for full-size clocks); it
fixes their center state. -/
def Peels (e : EvalParams) (P : Page) : Prop :=
  P.OK e → P.reader.Fits P.correction → ∀ {δ} {u : 𝓡} {f}, ‖u‖ ≤ 1 →
    Spool.Launch e δ f →
    Spool.Launch e δ (fun z => P.correct (f z) e u) ∧ P.correct (f 0) e u = f 0

end Page

/-- A standard finite chain of comparisons.
Index convention: node 0 is the deepest; node `top` the shallowest. -/
structure Skein where
  top : ℕ
  page : ℕ → Page
  pass : Pass

namespace Skein

structure OK (e : ℕ → EvalParams) (s : Skein) : Prop where
  page {i} : i ≤ s.top → (s.page i).OK (e i)
  above {i} : i < s.top → (s.page (i + 1)).Above (e (i + 1)) (e i) s.pass (s.page i)
  peel {i} : i < s.top → (s.page (i + 1)).Peels (e (i + 1))

variable (s : Skein)

/-- Amplitude depth unit from the top node. -/
def delta (lo : ℕ) : ℝ := s.pass.factor⁻¹ ^ (s.top - lo)

/-- Radius multiplier from the top node. -/
def squeeze (lo : ℕ) : 𝓡 := s.pass.squeeze ^ (s.top - lo)

/-- Step down the chain from page i + 1 to page i. -/
def advance (e : ℕ → EvalParams) (u : 𝓡) (i : ℕ) (f : Spool) : Spool :=
  ((s.page (i + 1)).correct f (e (i + 1)) u).carried s.pass

end Skein

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes

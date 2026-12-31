module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TraceDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PathBasic
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.Growth


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity
open scoped FastVector

/-- A score with a relation to model passive transport. For the uncut chamber
equation. -/
structure Block where
  score : MotionSchedule
  Reach : VF → VF → Prop

namespace Block

instance : Nonempty Block := ⟨⟨⟨0, 0, 0⟩, Eq⟩⟩

-- Use scheduled endpoints in the score. In applications a block in the
-- sequence already fits its slot, i.e. `slot t B i = B i`.
def slot (t : ℕ → ℝ) (B : ℕ → Block) (i : ℕ) : Block :=
  { B i with score := { (B i).score with a := t i, b := t (i + 1) } }

def seqScore (t : ℕ → ℝ) (B : ℕ → Block) : ℕ → MotionSchedule
  | 0 => ⟨t 0, t 0, 0⟩
  | n + 1 =>
    ({ seqScore t B n with a := t 0, b := t n } : MotionSchedule).seq (slot t B n).score

/-- Schedule blocks one after another and compose their relations on
smooth periodic solenoidal fields. Endpoints `t 0, t n`. -/
def fold (p : Cell) (t : ℕ → ℝ) (B : ℕ → Block) (n : ℕ) : Block where
  score := { seqScore t B n with a := t 0, b := t n }
  Reach f g := ∃ z : ℕ → VF, z 0 = f ∧ z n = g ∧
    (∀ i ≤ n, WellField p.L (z i)) ∧
    (∀ i < n, (B i).Reach (z i) (z (i + 1)))

/-- Sup stability for the passive model, over every string of
consecutive blocks in the sequence. -/
def Stable (L Q : ℝ) (B : ℕ → Block) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → ∀ f : ℕ → VF,
    (∀ k ∈ Icc i j, WellField L (f k)) →
    (∀ k ∈ Ico i j, (B k).Reach (f k) (f (k + 1))) →
    ∀ M, SupLe (f i) M → SupLe (f j) (Q * M)

end Block

/-! ## Activation inputs -/

namespace Cell
variable (p : Cell)

/-- Input packet radius (physical). -/
def startRad : ℝ := p.h * p.E ^ (0.0001 : ℝ)

/-- Output packet radius (coarse localization; not a packet-cut radius here). -/
def tailRad : ℝ := p.h * p.E ^ (0.0003 : ℝ)

def tailFee : ℝ := Real.exp (-(p.E ^ (0.00001 : ℝ)))

/-- Allowance for activation (block cost, and input sup norm). -/
def allowance : ℝ := p.E ^ (0.000001 : ℝ)

def Supported (z : R3) (f : VF) : Prop :=
  ∀ x, p.startRad < perDist p.L z x → f x = 0

/-- Suitable seat for a packet if the active region is `A`. -/
structure SeatedIn (A : Set R3) (z : R3) : Prop where
  loc : ‖z‖ ≤ p.L / 8
  buffer : closedBall z (p.E ^ (-strokeTiny)) ⊆ A

variable {ι : Type} [Fintype ι]

open scoped Finset

/-- Sparse centers and source strengths. There can still be many more
packets than any of the cost budgets for blocks. -/
structure LayoutOK (seat : R3 → Prop) (z : ι → R3) (c : ι → ℂ) : Prop where
  region (i) : seat (z i)
  card : (Fintype.card ι : ℝ) ≤ p.V ^ 4
  sparse (x : R3) :
    (#{i | dist (z i) x ≤ p.h * p.E ^ 14} : ℝ) ≤ p.E ^ (0.001 : ℝ)
  strength (i) : ‖c i‖ ≤ p.E ^ (0.0001 : ℝ) * p.unit

/-- Input to activation. Physical fields (i.e., *after* packing).
The source coefficient turns normalized vorticity into actual vorticity. -/
structure ReadyOn (seat : R3 → Prop) (z : ι → R3) (w : Wire ι) : Prop
    extends p.LayoutOK seat z w.c where
  well (i) : WellField p.L (w.f i)
  bound (i) : SupLe (w.f i) p.allowance
  supp (i) : p.Supported (z i) (w.f i)

/-- Input suitable for a given active region. -/
abbrev Ready (A : Set R3) (z : ι → R3) (w : Wire ι) : Prop :=
  p.ReadyOn (p.SeatedIn A) z w

/-- Volume condition for sharp emission bounds. -/
def SmallVolume (ι : Type) [Fintype ι] : Prop :=
  (Fintype.card ι : ℝ) * p.h ^ 3 ≤ p.E ^ (-89.996 : ℝ)

end Cell

namespace Block

variable {ι : Type} [Fintype ι]

/-- Guarantees for activation of a block. The guard says that the vorticity
of each packet stays in a specified workspace up to tiny error. -/
structure Success (p : Cell) (R : ℝ) (B : Block) (e : Env) (w : Wire ι) : Prop where
  session : ArrayRun p.toRoom B.score e w (p.V ^ (1000 : ℝ))
  /-- When the number of sites is small enough, also provide sharp
  emission estimates through the block. -/
  thru : p.SmallVolume ι →
    ∀ t ∈ B.score.I, p.Thru (run p.toRoom B.score e w.total t)
  gain : Gain p.L e.ν (wind p.toRoom B.score e w.total)
    B.score.a B.score.b (p.V ^ (1000 : ℝ))
  guard (i) : ∀ t ∈ B.score.I, ∀ x, R < perDist p.L 0 x →
    ‖tested p.toRoom B.score e w i t x‖ ≤ p.tailFee
  reach {f} : WellField p.L f →
    B.Reach f (probe p.toRoom B.score e w.total f B.score.b)

end Block

/-! ## Internal reliability certificate

Two reserves — for sup amplification, and for many small
degradations of packet support. The tails at an intermediate stage are
tiny (`exp (-E^δ)` up to smaller exponential costs) outside an intermediate
radius. We also keep the passive gain for arbitrary subintervals, charging
extra if a test starts or ends within a stroke.
-/

namespace Block
namespace Cert

/-- Budget for (cost × amplitude) and for the erosion meter. -/
def fuel (p : Cell) : ℝ := p.E ^ (0.00001 : ℝ)

def radius (p : Cell) (r : ℝ) : ℝ := (2 + r) * p.startRad

def penalty (p : Cell) (r : ℝ) : ℝ :=
  Real.exp (-(p.E ^ (0.00003 : ℝ)) + fuel p * r)

/-- Tail estimate with erosion `r`. -/
def Tight (p : Cell) (z : R3) (f : VF) (r : ℝ) : Prop :=
  ∀ x, radius p r ≤ perDist p.L z x → ‖f x‖ ≤ penalty p r

/-- Condition at a junction, with reserves to handle a block of cost `Q`.
Erosion so far is measured by `r`. -/
structure Launch (p : Cell) (z : R3) (f : VF) (r Q : ℝ) : Prop where
  nonneg : 0 ≤ r
  margin : r + Q ≤ fuel p
  bound : SupLe f (fuel p / Q)
  tight : Tight p z f r

/-- Extra cost factor when we have to start (or stop) *inside* a block.
Here `a` and `b` are the desired and block endpoints on one side, in chronological order. -/
structure Edge (p : Cell) (a b X : ℝ) : Prop where
  le : a ≤ b
  one : 1 ≤ X
  high : a < b → p.V ≤ X

/-- An array and its auxiliary data. Its trajectories are in physical coordinates. -/
structure Bundle (ι : Type) where
  e : Env
  z : ι → R3
  c : ι → ℂ
  w : ι → ℝ → VF
  J : ℝ → VF
  v : ℝ → VF

variable {ι : Type}

/-- Launch condition on an array. -/
def Starts (p : Cell) (a Q : ℝ) (D : Bundle ι) : Prop :=
  ∀ i, ∃ r, Launch p (D.z i) (D.w i a) r Q

/-- Full-block guarantees: passive relation, gain including within the block. -/
structure Finish (p : Cell) (Q : ℝ) (B : Block) (D : Bundle ι) : Prop where
  reach {u} : Advects p.L D.e.ν D.v u B.score.I → B.Reach (u B.score.a) (u B.score.b)
  gain {s t X Y u M} : Edge p B.score.a s X → s ≤ t → Edge p t B.score.b Y →
    Advects p.L D.e.ν D.v u (Icc s t) → SupLe (u s) M → SupLe (u t) (Y * (Q * (X * M)))

variable [Fintype ι]

/-- Solution and tests up to some time in the block. -/
structure Live (p : Cell) (seat : R3 → Prop) (S : MotionSchedule) (t : ℝ) (D : Bundle ι) : Prop where
  time : t ∈ S.I
  env : D.e.Allowed p (Icc S.a t)
  layout : p.LayoutOK seat D.z D.c
  fields (i) : Advects p.L D.e.ν D.v (D.w i) (Icc S.a t)
  sumTest : Advects p.L D.e.ν D.v D.J (Icc S.a t)
  eqn : ∀ s ∈ Icc S.a t, D.v s = induced p.L (S.drift D.e) D.J s
  total : ∀ s ∈ Icc S.a t, D.J s = ∑ i, D.c i • D.w i s
  reg : CxRPer ∞ p.L D.v (Icc S.a t)
  sol : ∀ s ∈ Icc S.a t, coordDivergence (D.v s) = 0

/-- Guarantees for such a solution. -/
structure Covered (p : Cell) (R Q : ℝ) (B : Block) (t : ℝ) (D : Bundle ι) : Prop where
  bound : SupLe (D.J t) (p.V ^ 8)
  thru : B.score.a < t → p.SmallVolume ι → p.Thru (D.J t)
  guard (i) : ∀ x, R < perDist p.L 0 x → ‖D.w i t x‖ ≤ p.tailFee
  finish : t = B.score.b → Finish p Q B D

end Cert
open Cert

section
variable {ι : Type} [Fintype ι]

/-- Bundle for following actual inputs. -/
def actual (p : Cell) (S : MotionSchedule) (e : Env) (z : ι → R3) (w : Wire ι) : Bundle ι where
  e := e
  z := z
  c := w.c
  w := tested p.toRoom S e w
  J := run p.toRoom S e w.total
  v := wind p.toRoom S e w.total

end

/-- For the imposed velocities of a block: regularity, costs, seams. -/
structure Steady (p : Cell) (S : MotionSchedule) : Prop where
  le : S.a ≤ S.b
  H : CxRPer ∞ p.L S.H S.I
  div : ∀ t ∈ S.I, coordDivergence (S.H t) = 0
  speed : ∀ t ∈ S.I, JetBoundOn 1 1 1 (S.H t) univ (p.V ^ 2)
  rest : S.H S.a = 0 ∧ S.H S.b = 0

/-- Full certificate used in our calculus. In addition to estimates for
the modeled passive propagation (`Reach`) we need guarantees for the
coupled evolution — importantly, guarantees on *prefixes*, to be used
for continuation. The `seat` predicate controls permitted packet centers. -/
structure ReliableOn (p : Cell) (seat : R3 → Prop) (R Q : ℝ) (B : Block) : Prop
    extends Steady p B.score where
  one_le : 1 ≤ Q
  stable {f g M} : B.Reach f g → SupLe f M → SupLe g (Q * M)
  tails {z f g r} : seat z → B.Reach f g →
    Launch p z f r Q → Tight p z g (r + Q)
  covers {ι : Type} [Fintype ι] {t} {D : Bundle ι} :
    Live p seat B.score t D → Starts p B.score.a Q D → Covered p R Q B t D

/-- Block is reliable at cost `Q`, with active region `A` and guard radius `R`. -/
abbrev Reliable (p : Cell) (A : Set R3) (R Q : ℝ) (B : Block) : Prop :=
  ReliableOn p (p.SeatedIn A) R Q B

/-! ## Interface -/

/-- Compilation rules and activation on a single choice of parameters. -/
structure Law (p : Cell) : Prop where
  mono {A A' : Set R3} {R R' Q Q' B} (h : Reliable p A R Q B) :
    A' ⊆ A → R ≤ R' → Q ≤ Q' → Reliable p A' R' Q' B
  /-- Combining n blocks doesn't multiply all costs. We use stability of
  *full* consecutive chains; two extra powers cover partial blocks at
  either end of an interval. `t` is an array of times at junctions. -/
  fold {A R Q} {B : ℕ → Block} {n : ℕ} {t : ℕ → ℝ} :
    0 < n → (∀ i < n, Reliable p A R Q (B i)) →
    (∀ i < n, (B i).score.a = t i) → (∀ i < n, (B i).score.b = t (i + 1)) →
    Stable p.L Q B n →
    Reliable p A R ((n + 1 : ℝ) * Q ^ 3) (.fold p t B n)
  /-- Coarse output localization for a single packet. -/
  tail {A R Q B} :
    Reliable p A R Q B → Q ≤ p.allowance →
    ∀ {z f g}, p.SeatedIn A z → B.Reach f g →
      p.Supported z f → SupLe f p.allowance →
      ∀ x, p.tailRad ≤ perDist p.L z x → ‖g x‖ ≤ p.tailFee
  /-- Solution and probes on the whole block. -/
  activate {ι : Type} [Fintype ι] {A R Q B} :
    Reliable p A R Q B → Q ≤ p.allowance →
    B.score.b - B.score.a ∈ Icc (p.V ^ (-5 : ℝ)) 1 →
    ∀ {e z} {w : Wire ι}, Env.Allowed p B.score.I e → p.Ready A z w →
      Success p R B e w

open Analysis.AsymptoticField

class Theory : Prop where
  eventual [Scale] (p : RepresentativeSequence Cell) : StrokeScale p → Ev i, Law (p i)

end Block

/-!
## Paying costs at the scale of a stroke

`open scoped StrokePay`: with `[StrokeCash p]`, the `pay` (or `trop`)
tactic knows stroke-size inequalities, as well as a log-cost bound
and that even small powers of E are large. Definitions such as `p.a`
unfold regardless of this hypothesis.
-/

open Analysis.AsymptoticField Filter

abbrev strokeCent : ℝ := 1e-14

class StrokeCash (p : Cell) : Prop extends StrokeSize p where
  big : 2 ≤ p.E ^ strokeCent
  logV : Real.log p.V ≤ p.E ^ strokeCent

theorem StrokeScale.cash [Scale] {p : RepresentativeSequence Cell} (h : StrokeScale p) :
    Ev i, StrokeCash (p i) := by
  have hc : 0 < strokeCent := by unfold strokeCent; positivity
  filter_upwards [h.size, h.large.huge 2 hc,
    h.large.log h.poly (h.size.mono fun _ hi => hi.V_one) hc]
    with i hs hb hl using ⟨hs, hb, hl⟩

namespace StrokePay
variable (p : Cell)

section Parameters
variable [w : StrokeCash p]

@[scoped trop_rule]
theorem E : Trop.Trigger p.E
    (1 ≤ p.E ∧ 2 ≤ p.E ^ strokeCent) :=
  ⟨w.E_one, w.big⟩

@[scoped trop_rule]
theorem V : Trop.Trigger p.V
    (1 ≤ p.V ∧ p.E ^ (10000 : ℝ) ≤ p.V) :=
  ⟨w.V_one, w.V_min⟩

@[scoped trop_rule]
theorem L : Trop.Trigger p.L
    (0 < p.L ∧ p.L ≤ p.E ^ strokeTiny ∧ 1 / p.L ≤ p.E ^ strokeTiny) :=
  ⟨w.L_pos, w.L_max, w.L_min⟩

@[scoped trop_rule]
theorem h : Trop.Trigger p.h
    (0 < p.h ∧ p.h ≤ p.V ^ (-(2/3) : ℝ) * p.E ^ (1 + strokeTiny) ∧
      p.V ^ (-(2/3) : ℝ) * p.E ^ (1 - strokeTiny) ≤ p.h) :=
  ⟨w.h_pos, w.h_max, w.h_min⟩

@[scoped trop_rule]
theorem logV : Trop.Trigger (Real.log p.V)
    (0 ≤ Real.log p.V ∧ Real.log p.V ≤ p.E ^ strokeCent) :=
  ⟨Real.log_nonneg w.V_one, w.logV⟩

end Parameters

attribute [scoped trop_rule]
  Cell.a.eq_def Cell.unit.eq_def Cell.δ.eq_def
  Cell.allowance.eq_def Cell.startRad.eq_def Cell.tailRad.eq_def
  Block.Cert.fuel.eq_def Block.Cert.radius.eq_def

@[scoped trop_rule]
theorem tailFee [StrokeCash p] :
    Trop.Trigger p.tailFee
      (0 < p.tailFee ∧ p.tailFee ≤ p.V ^ (-1000000000 : ℝ)) := by
  constructor
  · exact Real.exp_pos _
  · unfold Cell.tailFee
    have hl : 1000000000 * Real.log p.V ≤ p.E ^ (0.00001 : ℝ) := by pay
    pay [lin% hl, Real.exp_log (by pay : 0 < p.V)]

end StrokePay

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes

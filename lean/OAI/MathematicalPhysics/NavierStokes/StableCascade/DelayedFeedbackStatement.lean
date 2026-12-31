module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Wire


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField
open scoped FastCol
open Real (exp)

/-- Exponents in the criterion. -/
structure Params where
  /-- Basic operator and weight equivalence cost. -/
  B : ℝ
  /-- Tiny local power gain (can depend even on age cutoff). -/
  a : ℝ
  /-- Sensor log sensitivity required in probe test. -/
  D : ℝ
  /-- Power gain in probe test. -/
  η : ℝ
  B_pos : 0 < B
  a_pos : 0 < a
  a_le : a ≤ B
  D_ge : B ≤ D
  η_pos : 0 < η

namespace Params

variable (g : Params) (W : ℕ)

/-- Final budget: cost of finite law, closed stability. -/
def cost := 100 * g.D

/-- Open inverse decay rate. -/
def rate := g.a / (2 * (W + 1 : ℝ))

/-- Required probe horizon. -/
def horizon := ⌈100 * g.D / g.rate W⌉₊

/-- Pre-truncation controller decay rate. -/
def slow := min (g.rate W / 2) (g.η / (4 * (g.horizon W + 1 : ℝ)))

/-- Truncation depth of finite law; before implementation/storage. -/
def depth := ⌈1000 * g.D / g.slow W⌉₊

lemma D_pos : 0 < g.D := g.B_pos.trans_le g.D_ge

end Params

/-! ## Port data model -/

variable [Scale]

/-- Hyperfinite sup norm space. -/
abbrev Box (d : RepresentativeSequence ℕ) := DCol (fun i => Fin (d i) → ℝ)

/-- Sizes and port spaces shared between plant and rerun. -/
structure Setup where
  /-- Last parent interface index; slot reached through age `W+1`. -/
  W : ℕ
  nx : RepresentativeSequence ℕ
  [nx_pos : ∀ i, NeZero (nx i)]
  nx_poly : PolyGrowth (fun i => (nx i : ℝ))
  nu : RepresentativeSequence ℕ
  [nu_pos : ∀ i, NeZero (nu i)]
  nu_poly : PolyGrowth (fun i => (nu i : ℝ))
  ny : RepresentativeSequence ℕ
  /-- Regular-history port. -/
  regular : RegularStages.VS
  /-- Child-history (and clock) port. -/
  child : RegularStages.VS
  /-- Packet port. -/
  packet : RegularStages.VS

namespace Setup

attribute [instance] nx_pos nu_pos

variable (S : Setup)

abbrev K := S.regular.X
abbrev J := S.child.X
abbrev B := S.packet.X

/-- Weighted clamp input. -/
abbrev X := Box S.nx
/-- Actuator input. -/
abbrev U := Box S.nu
/-- Observation. -/
abbrev Y := Box S.ny
abbrev V := S.X × S.U

/-- All ports, for one slot (or one epoch). -/
abbrev Z := ZPort S.W S.K S.J S.B

end Setup

namespace FastGL

variable {d : RepresentativeSequence ℕ} {S : Setup}

fast_space 𝓡 (Box d)
fast_space 𝓡 S.V
fast_space 𝓡 S.Z
fast_space 𝓡 (S.V × S.Z)

end FastGL
open scoped FastGL

/-- Local clamped plant. -/
structure Plant (S : Setup) where
  /-- One-slot port dynamics, from slot inputs to slot supplies. -/
  dyn : S.V × S.Z →L[𝓡] S.Z
  /-- Extraction from incoming regular port, to U units. -/
  extract : S.K →L[𝓡] S.U
  /-- Weight conversion of extraction to clamp units. Not assumed injective. -/
  embed : S.U →L[𝓡] S.X

abbrev Sensor (S : Setup) := S.K × S.B →L[𝓡] S.Y

-- No parent interface after age `W`;
-- in the wiring convention a slot is still tracked through age `W+1`.
abbrev Setup.Edge (S : Setup) := Fin (S.W + 1)
abbrev Setup.Age (S : Setup) := Fin (S.W + 1 + 1)

variable {S : Setup}

/-- Extraction at a state (only needs incoming K at age 0). -/
def Plant.pull (P : Plant S) : S.Z →L[𝓡] S.U :=
  P.extract.comp ((ContinuousLinearMap.proj (0 : Fin (S.W + 1))).comp
    (ContinuousLinearMap.fst _ _ _))

theorem Plant.pull_apply (P : Plant S) (z : S.Z) : P.pull z = P.extract (z.1 0) := rfl

/-- Reading at a state (only needs incoming K at age 0 and B). -/
def tap (T : Sensor S) : S.Z →L[𝓡] S.Y :=
  T.comp <| ((ContinuousLinearMap.proj (0 : Fin (S.W + 1))).comp
    (ContinuousLinearMap.fst _ _ _)).prod <|
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)

theorem tap_apply (T : Sensor S) (z : S.Z) : tap T z = T (z.1 0, z.2.2) := rfl

section
variable {E : Type*}

def SeqBd [Norm E] (v : ℤ → E) : Prop := ∃ M : ℝ, ∀ i, ‖v i‖ ≤ M

def spike [Zero E] (i : ℤ) (v : E) : ℤ → E := fun j => if j = i then v else 0
end

namespace Plant
variable (P : Plant S)

/-- Port matching for adjacent sites, each with an input row. -/
structure Adj (l r : S.V × S.Z) : Prop where
  k : r.2.1 = (P.dyn l).1
  j : l.2.2.1 = (P.dyn r).2.1
  b : r.2.2.2 = (P.dyn l).2.2

/-- Bounded matched clamped trajectory. -/
structure Trace (v : ℤ → S.V) (z : ℤ → S.Z) : Prop where
  bd : SeqBd z
  adj (i : ℤ) : P.Adj (v i, z i) (v (i + 1), z (i + 1))

/-- Solution for bounded two-sided input, when defined. -/
def resp (v : ℤ → S.V) : ℤ → S.Z := Classical.epsilon (P.Trace v)

end Plant

/-- Extracted clamp, reading. -/
def readout (P : Plant S) (T : Sensor S) : S.Z →L[𝓡] S.X × S.Y :=
  (P.embed.comp P.pull).prod (tap T)

theorem readout_apply (P : Plant S) (T : Sensor S) (z : S.Z) :
    readout P T z = (P.embed (P.pull z), tap T z) := rfl

/-- Replay condition to transfer reduced closed stability. -/
def Same (P : Plant S) (T : Sensor S) (P' : Plant S) (T' : Sensor S) : Prop :=
  ∀ i v, readout P T (P.resp (spike i v) 0) = readout P' T' (P'.resp (spike i v) 0)

/-- Controller memory FIR. Entries indexed by lag; second input already delayed. -/
abbrev Law (S : Setup) (d : ℕ) := (Fin (d + 1) → S.Y × S.U) →L[𝓡] S.U

/-! ## Stability predicates and criterion hypotheses -/

/-- Epoch-level causality. Through age `i` in the slot,
*K* inputs available through index `i`, *J* inputs through index `i-1`, and
initial packets, clamp and actuator must suffice. -/
def Plant.Causal (P : Plant S) : Prop :=
  ∀ (i : S.Age) (v : S.V) (z z' : S.Z),
    (∀ a : S.Edge, a.val ≤ i.val → z.1 a = z'.1 a) →
    (∀ a : S.Edge, a.val < i.val → z.2.1 a = z'.2.1 a) →
    z.2.2 = z'.2.2 →
    let r := P.dyn (v, z)
    let r' := P.dyn (v, z')
    (∀ a : S.Edge, a.val < i.val → r.1 a = r'.1 a) ∧
    (∀ a : S.Edge, a.val ≤ i.val → r.2.1 a = r'.2.1 a) ∧
    (1 ≤ i.val → r.2.2 = r'.2.2)

/-- State weights must be a direct product over all edges and directions. -/
structure Weights (S : Setup) where
  k : S.Edge → ℝ → S.K → Prop
  j : S.Edge → ℝ → S.J → Prop
  b : ℝ → S.B → Prop

def Weights.mem (w : Weights S) (t : ℝ) (z : S.Z) : Prop :=
  (∀ a, w.k a t (z.1 a)) ∧ (∀ a, w.j a t (z.2.1 a)) ∧ w.b t z.2.2

/-- Clamping criterion, all tests on individual slots. `contract` is a one-step
estimate; the balls may change weights by age to allow a finite transient in
the response to child exterior data. `actuate` tests near-complete actuation
one step down, *without* the potentially expensive embedding. -/
structure Clamp (g : Params) (P : Plant S) where
  dyn_bound : ‖P.dyn‖ ≤ exp g.B
  embed_bound : ‖P.embed‖ ≤ exp g.B
  extract_bound : ‖P.extract‖ ≤ exp g.B
  dyn_ni : NearlyInternal P.dyn
  embed_ni : NearlyInternal P.embed
  extract_ni : NearlyInternal P.extract
  causal : P.Causal
  w : Weights S
  mono {t t' : ℝ} {z} : t ≤ t' → w.mem t z → w.mem t' z
  inner {t : ℝ} {z} : ‖z‖ ≤ exp (t - g.B) → w.mem t z
  outer {t : ℝ} {z} : w.mem t z → ‖z‖ ≤ exp (t + g.B)
  closed (t : ℝ) : IsClosed {z | w.mem t z}
  add {t : ℝ} {z z'} : w.mem t z → w.mem t z' → w.mem t (z + z')
  contract {t : ℝ} {v z} :
    ‖v‖ ≤ exp t → w.mem t z → w.mem (t - g.a) (P.dyn (v, z))
  actuate {t : ℝ} {v z} :
    ‖v‖ ≤ exp t → w.mem t z → ‖P.pull (P.dyn (v, z)) - v.2‖ ≤ exp (t - g.a)

namespace Clamp

variable {g : Params} {P : Plant S} (c : Clamp g P)

def ball (z : S.Z) := c.w.mem 0 z

lemma ball_bound {z} (hz : c.ball z) : ‖z‖ ≤ exp g.B := by simpa using c.outer hz

lemma zero : c.ball 0 := c.inner (by simp only [norm_zero]; positivity)

end Clamp

namespace Plant

/-- Current state supply assembled from an epoch window. -/
def epoch (P : Plant S) (v : S.Age → S.V) (z : S.Age → S.Z) : S.Z :=
  ZPort.give fun i => P.dyn (v i, ZPort.take i z)

/-- Assemble with zero past. -/
def instant (P : Plant S) (v : S.V) (z : S.Z) : S.Z :=
  P.epoch (fun i => if i = 0 then v else 0) (fun i => if i = 0 then z else 0)

/-- Inputs at a slot from the supplies of two neighbors. -/
def join (P : Plant S) (l r : S.V × S.Z) : S.Z :=
  ((P.dyn l).1, (P.dyn r).2.1, (P.dyn l).2.2)

end Plant

/-- Estimates for the open (no controller) plant. -/
structure Open (g : Params) (P : Plant S) (T : Sensor S) : Prop where
  clamp : Nonempty (Clamp g P)
  sensor_ni : NearlyInternal T
  sensor_bound : ‖T‖ ≤ exp g.B
  immediate (v z) : ‖v‖ ≤ 1 → z = P.instant v z →
    tap T z = 0 ∧ ‖P.embed (P.pull z)‖ ≤ exp (-g.a)

/-- Short probe condition (GL9). -/
def Observe (g : Params) (P : Plant S) (T : Sensor S) : Prop :=
  ∀ v : ℤ → S.V,
    (∀ i, ‖v i‖ ≤ 1) →
    (∀ i, i ∉ Set.Icc (-(g.horizon S.W : ℤ)) 0 → v i = 0) →
    ‖tap T (P.resp v 1)‖ ≤ exp (-g.D) →
    ‖P.embed (P.pull (P.resp v 0))‖ ≤ exp (-g.η)

/-- Implementation budget (for any finite depth). -/
def Allowed (g : Params) {d : ℕ} (L : Law S d) : Prop :=
  ‖L‖ ≤ exp g.cost ∧ NearlyInternal L

end StableCascade.DelayedFeedback


namespace StableCascade.Budget

open Analysis.AsymptoticField

variable [p : Params]

abbrev vp (q : ℚ) := Expo.visc * p.B q
abbrev fee (q : ℚ) := Real.exp (vp q)

theorem one_le_B (q : ℚ) : 1 ≤ p.B q := Nat.one_le_cast.mpr (p.K_pos q)

theorem one_le_vp (q : ℚ) : 1 ≤ vp q :=
  one_le_mul_of_one_le_of_one_le (one_le_B _) (one_le_B _)

theorem one_le_fee (q : ℚ) : 1 ≤ fee q :=
  Real.one_le_exp (zero_le_one.trans (one_le_vp q))

abbrev glp : DelayedFeedback.Params where
  B := vp 931
  a := p.S 1121
  D := vp 931 + vp 938.5
  η := p.S 1090
  B_pos := zero_lt_one.trans_le (one_le_vp _)
  a_pos := p.S_pos _
  a_le := le_trans (inv_le_one_of_one_le₀ (one_le_B _)) (one_le_vp _)
  D_ge := le_add_of_nonneg_right (zero_le_one.trans (one_le_vp _))
  η_pos := p.S_pos _

/-- Edge ages indexed 0 through width; slot ages 0 through width+1. -/
abbrev width : ℕ := Expo.portWidth
abbrev edge := Fin (width + 1)
abbrev depth := glp.depth width

end StableCascade.Budget

end

end OAI.MathematicalPhysics.NavierStokes

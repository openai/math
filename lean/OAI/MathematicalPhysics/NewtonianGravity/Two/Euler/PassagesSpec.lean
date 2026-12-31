module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.EjectionSpec

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Set Filter
open scoped Topology Real

/-!
## Collinear escapes: interface

Qualitative tail behavior for global collinear trajectories.
`m.Direct D z t` requires that after time `t` (exclusive) there are
no contacts with the other wall and that outer velocity is nonnegative.
This implies escape of the D outer body with well-defined limiting
speed. `Hyper` means hyperbolic escape there **with bound binary**,
equivalently (on an escape) that limiting speed is positive with square
strictly greater than twice energy.

Results only apply to valid initial states. Properties `Direct`, `Hyper`
are independent of the initial choice of scale; `m.speed D ρ z` uses
initial square root radius `ρ`.
-/

namespace Wedge
variable (m : Wedge)

/-- No opposite contacts after the cut. -/
def Clear (D : Wall) (z : State) (t : ℝ) : Prop :=
  ∀ s, t < s → ¬ m.Contact D.other (m.flow z s)

/-- Direct escape after the cut. -/
structure Direct (D : Wall) (z : State) (t : ℝ) : Prop where
  clear : m.Clear D z t
  nonneg (s : ℝ) (ht : t < s) : 0 ≤ m.X' D 1 z s

def Escape (D : Wall) (z : State) : Prop := ∃ t, m.Direct D z t

def speed (D : Wall) (ρ : ℝ) (z : State) : ℝ :=
  limUnder atTop (m.X' D 1 z) / ρ

structure Hyper (D : Wall) (z : State) : Prop where
  escape : m.Escape D z
  pos : 0 < m.speed D 1 z
  sq : 2 * z.q < m.speed D 1 z ^ 2

/-- Consequences on any escape. -/
structure EscapesTo (D : Wall) (ρ : ℝ) (z : State) : Prop where
  nonneg : 0 ≤ m.speed D ρ z
  tendsto_clock : Tendsto (m.clock ρ z) atTop atTop
  tendsto_X : Tendsto (m.X D ρ z) atTop atTop
  tendsto_X' : Tendsto (m.X' D ρ z) atTop (𝓝 (m.speed D ρ z))

/-- Bound-binary conclusion. -/
structure BoundBinary (D : Wall) (ρ : ℝ) (z : State) : Prop where
  bounded : ∃ C, ∀ᶠ t in atTop, m.Y D ρ z t ≤ C
  contacts : ∃ᶠ t in atTop, m.Contact D (m.flow z t)
  apo : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    (∀ i, m.Interior (m.flow z (t i)) ∧ m.Y' D ρ z (t i) = 0) ∧
    Tendsto (fun i => m.Y D ρ z (t i)) atTop
      (𝓝 (m.K0 D / (m.speed D ρ z ^ 2 / 2 - z.q / ρ^2)))

/-- Threshold conclusion in physical units of energy 1/2. -/
structure Threshold (D : Wall) (ρ : ℝ) (z : State) : Prop where
  interior : ∀ᶠ t in atTop, m.Interior (m.flow z t)
  asymptotic : ∃ μ : ℝ → ℝ, Tendsto μ atTop (𝓝[>] 0) ∧
    Tendsto (fun t => μ t ^ 3 * m.X D ρ z t) atTop (𝓝 (m.K0 D / 6)) ∧
    Tendsto (fun t => μ t ^ 2 * m.Y D ρ z t) atTop (𝓝 (m.K0 D / 2)) ∧
    Tendsto (fun t => m.Y' D ρ z t / μ t) atTop (𝓝 2)

variable {m} {z : State} {D : Wall} {ρ t s : ℝ}

lemma Clear.mono (hc : m.Clear D z t) (h : t ≤ s) : m.Clear D z s :=
  fun _ hs => hc _ (h.trans_lt hs)

lemma Direct.mono (hd : m.Direct D z t) (h : t ≤ s) : m.Direct D z s :=
  ⟨hd.clear.mono h, fun _ hs => hd.nonneg _ (h.trans_lt hs)⟩

lemma Direct.escape (hd : m.Direct D z t) : m.Escape D z := ⟨_, hd⟩

lemma speed_eq (m : Wedge) (D : Wall) (ρ : ℝ) (z : State) :
    m.speed D ρ z = m.speed D 1 z / ρ := by
  simp only [speed, div_one]

lemma speed_pos_iff (m : Wedge) (D : Wall) (z : State) (hρ : 0 < ρ) :
    0 < m.speed D ρ z ↔ 0 < m.speed D 1 z := by
  rw [speed_eq, lt_div_iff₀ hρ, zero_mul]

lemma lt_speed_sq_iff (m : Wedge) (D : Wall) (z : State) (hρ : 0 < ρ) :
    2 * (z.q / ρ^2) < m.speed D ρ z ^ 2 ↔ 2 * z.q < m.speed D 1 z ^ 2 := by
  rw [speed_eq, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right (sq_pos_of_pos hρ)]

end Wedge

structure TailSpec : Prop where
  limits {m : Wedge} {z : State} {D : Wall} {ρ : ℝ}
    (hz : m.Valid z) (he : m.Escape D z) (hρ : 0 < ρ) : m.EscapesTo D ρ z

  binary {m : Wedge} {z : State} {D : Wall} {ρ : ℝ}
    (hz : m.Valid z) (he : m.Escape D z)
    (hb : 2 * z.q < m.speed D 1 z ^ 2) (hρ : 0 < ρ) : m.BoundBinary D ρ z

  threshold {m : Wedge} {z : State} {D : Wall} {ρ : ℝ}
    (hz : m.Valid z) (he : m.Escape D z) (hρ : 0 < ρ) (hq : z.q / ρ^2 = 1/2)
    (hs : m.speed D ρ z = 1) : m.Threshold D ρ z

  strictAnti {m : Wedge} {z : State} {D : Wall} {t ρ : ℝ}
    (hz : m.Valid z) (hc : m.Clear D z t) (hρ : 0 < ρ) :
    StrictAntiOn (m.X' D ρ z) (Ioi t)

  strictMono {m : Wedge} {z : State} {D : Wall} {t ρ : ℝ}
    (hz : m.Valid z) (hd : m.Direct D z t) (hρ : 0 < ρ) :
    StrictMonoOn (m.X D ρ z) (Ici t)

  /-- Direct tail detected by unbounded X along a sequence. -/
  of_unbounded {m : Wedge} {z : State} {D : Wall} {t ρ : ℝ}
    (hz : m.Valid z) (hc : m.Clear D z t) (hρ : 0 < ρ)
    (h : ∀ C, ∃ᶠ s in atTop, C < m.X D ρ z s) : m.Direct D z t

  isClosed_direct (m : Wedge) (D : Wall) :
    IsClosed {p : State × ℝ | m.Valid p.1 ∧ m.Direct D p.1 p.2}

  open_hyper {m : Wedge} {z : State} {D : Wall}
    (hz : m.Valid z) (hh : m.Hyper D z) :
    ∀ᶠ y in 𝓝 z, m.Valid y → m.Hyper D y

  /-- Stability when there is no opposite contact at the cut. -/
  open_direct {m : Wedge} {z : State} {D : Wall} {t : ℝ}
    (hz : m.Valid z) (hh : m.Hyper D z) (hc : m.Clear D z t)
    (hn : ¬ m.Contact D.other (m.flow z t)) :
    ∀ᶠ y in 𝓝 z, m.Valid y → m.Direct D y t

  continuous_speed {m : Wedge} {z : State} {D : Wall}
    (hz : m.Valid z) (hh : m.Hyper D z) :
    ContinuousWithinAt (m.speed D 1) {y | m.Valid y} z

  continuous_direct {m : Wedge} {z : State} {D : Wall} {t : ℝ}
    (hz : m.Valid z) (hd : m.Direct D z t) (hq : z.q ≤ 0) :
    ContinuousWithinAt (m.speed D 1) {y | m.Valid y ∧ m.Direct D y t} z

  /-- On zero energy with v large enough to prevent Euler crossing. -/
  zero_exit {m : Wedge} {z : State} {D : Wall}
    (hz : m.Valid z) (hq : z.q = 0) (hv : 1 ≤ z.v)
    (hs : m.ang D z.theta < m.theta D) :
    m.Hyper D z ∧ m.Direct D z 0

namespace Wedge
variable (m : Wedge)

/-- Positive and weakly increasing masses. -/
structure Ordered : Prop where
  pos : m.Pos
  ab : m 0 ≤ m 1
  bc : m 1 ≤ m 2

/-- State crossing the Euler ray towards D (when `-1 < u < 1`). -/
def cross (D : Wall) (u : ℝ) : State :=
  (0, m.theta .A, u, -D.sgn * (m.reg (m.theta .A) * √(1 - u^2)))

/-- Inbound: strictly between Euler and D, heading towards D. -/
structure Inbound (D : Wall) (z : State) : Prop where
  interior : m.Interior z
  side : m.ang D z.theta < m.theta D
  heading : D.sgn * z.n < 0

/-- Incoming from the collapsing Euler state. -/
def FromMinus (z : State) : Prop :=
  Tendsto (m.flow z) atBot (𝓝 (m.euler (-1)))

/-- Inbound leg to D contact, with given Euler velocity `u` and contact
velocity `v`. Lower endpoint `u = -1` indicates Euler asymptotic. -/
def Leg (D : Wall) (u v : ℝ) : Prop :=
  let z := m.launch D 0 v
  (u = -1 ∧ m.FromMinus z ∧ ∀ t, t < 0 → m.Inbound D (m.flow z t)) ∨
  (u ∈ Ioo (-1) 1 ∧ ∃ s, s < 0 ∧ m.flow z s = m.cross D u ∧
    ∀ t ∈ Ioo s 0, m.Inbound D (m.flow z t))

/-- Euler to contact velocity map. -/
@[no_expose] def inp (D : Wall) (u : ℝ) : ℝ :=
  Classical.epsilon (m.Leg D u)

/-- Contact to Euler velocity map (leg in reverse). -/
@[no_expose] def outp (D : Wall) (v : ℝ) : ℝ :=
  -Classical.epsilon fun u => m.Leg D u (-v)

lemma inp_spec {D : Wall} {u : ℝ} (h : ∃ v, m.Leg D u v) :
    m.Leg D u (m.inp D u) := Classical.epsilon_spec h

lemma outp_spec {D : Wall} {v : ℝ} (h : ∃ u, m.Leg D u (-v)) :
    m.Leg D (-(m.outp D v)) (-v) := by
  rw [outp, neg_neg]
  exact Classical.epsilon_spec h

/-- Passage return velocity, in the completing range. -/
def pass (D : Wall) (u : ℝ) : ℝ := m.outp D (m.inp D u)

/-- First return velocity on the branch starting toward D. -/
def first (D : Wall) : ℝ := m.pass D (-1)

/-- Second return velocity on the same branch. -/
def second (D : Wall) : ℝ := m.pass D.other (m.first D)

/-- State at the second return. -/
def post (D : Wall) : State := m.cross D (m.second D)

/-- Itinerary up to `m.post D`: walls at times `a,c`, first return at `b`. -/
structure Itinerary (D : Wall) (a b c : ℝ) : Prop where
  ab : a < b
  bc : b < c
  c0 : c < 0
  contact_a : m.Contact D (m.flow (m.post D) a)
  cross_b : m.flow (m.post D) b = m.cross D.other (m.first D)
  contact_c : m.Contact D.other (m.flow (m.post D) c)
  in_a (t : ℝ) (ht : t < a) : m.Inbound D (m.flow (m.post D) t)
  out_a (t : ℝ) (ht : t ∈ Ioo a b) : m.Inbound D (m.flow (m.post D) t).rev
  in_c (t : ℝ) (ht : t ∈ Ioo b c) : m.Inbound D.other (m.flow (m.post D) t)
  out_c (t : ℝ) (ht : t ∈ Ioo c 0) : m.Inbound D.other (m.flow (m.post D) t).rev

/-- Delay on an incoming half, normalized to unit mass radius at `z`. -/
def InDelay (z : State) (d : ℝ) : Prop :=
  Tendsto (fun t => -m.T z t - 2 / (3 * m.bStar) * m.R z t ^ 3) atBot (𝓝 d)

/-- Exceptional: neither branch exits. -/
def Exceptional : Prop :=
  ∀ z, m.Valid z → z.q = 0 → m.FromMinus z →
    BddAbove (range (fun t => (m.flow z t).v))

end Wedge

/-- Interface for §V. -/
structure PassageSpec : Prop where
  first_mem {m : Wedge} (hm : m.Pos) (D : Wall) : m.first D ∈ Ioo (-1) 1
  second_mem {m : Wedge} (hm : m.Pos) (D : Wall) : m.second D ∈ Ioo (-1) 1
  valid {m : Wedge} (hm : m.Pos) (D : Wall) : m.Valid (m.post D)
  itinerary {m : Wedge} (hm : m.Pos) (D : Wall) : ∃ a b c, m.Itinerary D a b c
  v_mem {m : Wedge} (hm : m.Pos) (D : Wall) {t : ℝ} (ht : t ≤ 0) :
    (m.flow (m.post D) t).v ∈ Ioo (-1) 1
  fromMinus {m : Wedge} (hm : m.Pos) (D : Wall) : m.FromMinus (m.post D)
  R_limit {m : Wedge} (hm : m.Pos) (D : Wall) : Tendsto (m.R (m.post D)) atBot atTop
  arm {m : Wedge} (hm : m.Pos) (D : Wall) :
    ∃ C : ℝ, 0 < D.sgn * C ∧ ∀ᶠ t in atBot,
      let B := C * (m.R (m.post D) t) ^ (-m.p)
      arms.Small .far m 0 B ∧ m.flow (m.post D) t = arms.arm .far m 0 B
  analytic_first {m : Wedge} (hm : m.Pos) (D : Wall) :
    AnalyticAt ℝ (fun x : Wedge => x.first D) m
  analytic_second {m : Wedge} (hm : m.Pos) (D : Wall) :
    AnalyticAt ℝ (fun x : Wedge => x.second D) m
  sum_pos {m : Wedge} (hm : m.Ordered)
      (h : 5 * m 0 ≤ m 1 ∨ m 2 ≤ 5 * m 0 ∨ π < 4 * m.theta .A + m.theta .B) :
    0 < m.second .A + m.second .B

namespace Wedge
variable (m : Wedge)

/-- Marked contact (the one from which we require direct escape). -/
structure Mark (D M : Wall) (z : State) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  zero_iff : t = 0 ↔ M ≠ D
  contact : m.Contact D.other (m.flow z t)
  gap (s : ℝ) (hs : s ∈ Ioo 0 t) : m.Interior (m.flow z s)

def HalfGate (D M : Wall) (q v : ℝ) : Prop :=
  ∃ t, m.Mark D M (m.launch M q v) t ∧ m.Direct D (m.launch M q v) t

structure Gate (D M : Wall) (q v : ℝ) : Prop where
  forward : m.HalfGate D M q v
  backward : m.HalfGate D M q (-v)

lemma Gate.neg {m : Wedge} {D M : Wall} {q v : ℝ} (h : m.Gate D M q v) :
    m.Gate D M q (-v) :=
  ⟨h.backward, by rw [neg_neg]; exact h.forward⟩

lemma HalfGate.escape {m : Wedge} {D M : Wall} {q v : ℝ} (h : m.HalfGate D M q v) :
    m.Escape D (m.launch M q v) := by
  obtain ⟨_, _, hd⟩ := h
  exact hd.escape

/-- Forward approach at a nonzero endpoint launch, with half-delay. -/
structure Approach (D : Wall) (z : State) (d : ℝ) : Prop where
  limit : Tendsto (m.flow z) atTop (𝓝 (m.euler 1))
  R : Tendsto (m.R z) atTop atTop
  delay : Tendsto (fun t => m.T z t - 2 / (3 * m.bStar) * m.R z t ^ 3) atTop (𝓝 d)
  v_mem (t : ℝ) (ht : 0 ≤ t) : (m.flow z t).v ∈ Ioo (-1) 1
  v_rate : Tendsto (fun t => m.R z t ^ 3 * ((m.flow z t).v - 1)) atTop (𝓝 0)
  w_rate : Tendsto (fun t => m.R z t ^ 3 * m.w (m.flow z t)) atTop (𝓝 0)
  sign : ∀ᶠ t in atTop, z.v * D.sgn * m.w (m.flow z t) < 0

/-- Zero arc data with chosen endpoint `e` and its forward delay `d`. -/
structure GateArc (D M : Wall) (e d : ℝ) : Prop where
  ne : e ≠ 0
  gate {v : ℝ} (hv : |v| ≤ |e|) : m.Gate D M 0 v
  hyper {v : ℝ} (hv : |v| < |e|) : m.Hyper D (m.launch M 0 v)
  endpoint : m.Approach D (m.launch M 0 e) d
  ordinary : ¬ m.Exceptional → m.Hyper D (m.launch M 0 (-e))
  exceptional : m.Exceptional → 0 < e ∧
    ∃ d', m.Approach D (m.launch M 0 (-e)) d' ∧ 0 < d + d'
  classify {v : ℝ} (hg : m.Gate D M 0 v)
      (hf : ¬ m.Hyper D (m.launch M 0 v))
      (hb : ¬ m.Hyper D (m.launch M 0 (-v))) :
    m.Exceptional ∧ (v = e ∨ v = -e)

end Wedge

structure GateSpec : Prop where
  compact {m : Wedge} (hm : m.Pos) (D M : Wall) :
    IsCompact {p : ℝ × ℝ | p.1 ≤ 0 ∧ m.Gate D M p.1 p.2}

  /-- After the marked contact, the only remaining test locally is
  direct escape (can be tested from any fixed later time). -/
  local_test {m : Wedge} (hm : m.Pos) {D M : Wall} {q v t s : ℝ}
      (ht : m.Mark D M (m.launch M q v) t)
      (hd : m.Direct D (m.launch M q v) t) (hs : t < s) :
    ∀ᶠ p in 𝓝 (q, v), (m.HalfGate D M p.1 p.2 ↔ m.Direct D (m.launch M p.1 p.2) s)

  mark_persists {m : Wedge} (hm : m.Pos) {D M : Wall} {q v t : ℝ}
      (ht : m.Mark D M (m.launch M q v) t) {I : Set ℝ} (hI : I ∈ 𝓝 t) :
    ∀ᶠ p in 𝓝 (q, v), ∃ s ∈ I, m.Mark D M (m.launch M p.1 p.2) s

  arc {m : Wedge} (hm : m.Ordered) : ∃ D M e d, m.GateArc D M e d

  exceptional_iff {m : Wedge} (hm : m.Ordered) :
    m.Exceptional ↔ m.second .A + m.second .B = 0

/-!
## Aggregate

In addition to the
interfaces `TailSpec`, `PassageSpec`, `GateSpec`, we give here the
negative-energy direct ejection result used to reach all terminal speed
targets: for a suitable fixed small departure radius the amplitude can be
varied from zero (not direct) to a direct hyperbolic escape with speed
above the target. This uses the departures of `EjectionSpec`.
-/

structure CollinearSpec : Prop where
  tail : TailSpec
  passages : PassageSpec
  gates : GateSpec
  arms_reach {m : Wedge} (hm : m.Pos) (D : Wall)
      {h : ℝ} (hh : h < 0) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo 0 ε, ∃ P : ℝ, 0 < P ∧
      let B := fun a : ℝ => (D.sgn * a) * ρ ^ (m.p - 1)
      let z := fun a => arms.arm .near m (h * ρ^2) (B a)
      (∀ a ∈ Icc 0 P, arms.Small .near m (h * ρ^2) (B a)) ∧
      ¬ m.Direct D (z 0) 0 ∧
      m.Direct D (z P) 0 ∧ m.Hyper D (z P) ∧ s < m.speed D ρ (z P)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

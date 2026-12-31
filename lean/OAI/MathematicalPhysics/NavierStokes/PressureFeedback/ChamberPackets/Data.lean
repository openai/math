module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.BasicCalculusOfQCBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Setup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.TollLaw
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Set Filter
open scoped Real Topology FastNormed FastVector FastPacket ContDiff

/-! ## Carat weight for static data, sharp especially on the first probe mode -/

namespace Entry

def carat (p : ChamberPackets.CostBounds) (m : ℕ) :=
  if m = 0 then 1
  else max ((p.G ^ (0.4 : ℝ)) ^ m) ((p.G ^ (0.5 : ℝ)) / p.a 878.4)

def caratW (p : ChamberPackets.CostBounds) : Weight := fun _ _ => carat p

variable (p : ChamberPackets.CostBounds) [p.Ready]

lemma carat_base_one (m : ℕ) : 1 ≤ (p.G ^ (0.4 : ℝ)) ^ m :=
  one_le_pow₀ (by spend [])

lemma one_le_carat (m) : 1 ≤ carat p m := by
  unfold carat
  split
  · exact le_rfl
  · exact le_max_of_le_left (carat_base_one ..)

lemma carat_mono : Monotone (carat p) := by
  intro m n h
  by_cases hm : m = 0
  · rw [carat, ite_eq_left hm]; exact one_le_carat ..
  rw [carat, carat, ite_eq_right hm, ite_eq_right (by omega)]
  exact max_le_max (pow_le_pow_right₀ (by spend []) h) le_rfl

lemma carat_subrate : Subrate (caratW p) where
  one_le _ _ := one_le_carat p
  zero _ _ := by simp [caratW, carat]
  time _ _ _ := le_rfl
  sub _ _ m n := (carat_mono p (Nat.sub_le ..)).trans (by
    unfold caratW; spend [one_le_carat p m, one_le_carat p n])
  add _ _ m n := by
    unfold caratW
    rcases eq_or_ne m 0 with rfl | hm
    · simp [carat]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [carat]
    rw [carat, ite_eq_right (by omega), pow_add, carat, ite_eq_right hm, carat, ite_eq_right hn]
    spend [carat_base_one p m, carat_base_one p n]

lemma carat_bound (m) : carat p m ≤ (√p.G / p.a 878.4) ^ m := by
  rw [carat]
  split
  · subst m; simp
  · exact max_le (pow_le_pow_left₀ (by spend []) (by spend []) _)
      (le_trans (by spend []) (le_self_pow₀ (by spend []) (by omega)))

lemma carat_sharp (m) : carat p m ≤ (p.G ^ (0.5 : ℝ)) ^ m :=
  (carat_bound p m).trans (pow_le_pow_left₀ (by spend []) (by spend []) _)

lemma carat_basic (m) : carat p m ≤ p.G * (p.G ^ (0.4 : ℝ)) ^ m := by
  rw [carat]
  split <;> spend [carat_base_one p m]

end Entry

/-! ## Payload -/

/-- Static payloads for a camera. Spacetime fields are defined on all real times.
There are two views (true and probe-free) with the following data each.

* `y`, `yt`: flat-coordinate positions and velocity data on offsets
* `η`: flat-coordinate vorticity two-form (cores)
* `Y`, `Yt`: wall positions and velocities (derivatives on the play interval)
* `F`, `Ft`: flat-coordinate spatial differentials
* `Y₀`, `Yt₀`, `F₀`, `Ft₀`: at offset zero, in wall labels
-/
structure StaffView where
  y : ℝ → World → R3
  yt : ℝ → World → R3
  η : World → R3
  Y : ℝ → World → R3
  Yt : ℝ → World → R3

namespace StaffView

variable (f : StaffView)

abbrev F (t) (z : World) := fderiv ℝ (slice (f.y t) z.2) z.1
abbrev Ft (t) (z : World) := fderiv ℝ (slice (f.yt t) z.2) z.1
abbrev Y₀ (t) := slice (f.Y t) 0
abbrev Yt₀ (t) := slice (f.Yt t) 0
abbrev F₀ (t) := fderiv ℝ (f.Y₀ t)
abbrev Ft₀ (t) := fderiv ℝ (f.Yt₀ t)

end StaffView

/-- Nominal data. Directly inherited fields are true; `o` for no-probe.
Entrance `a` and end `b`; wall-label entrance vorticity `launch`.
On the flat chart, resolution scalar `R` and horizontal gauge displacement `u`
for movement tests on the muted frame. -/
structure Staff extends StaffView where
  a : ℝ
  b : ℝ
  o : StaffView
  launch : R3 → R3
  R : ℝ → ℝ
  u : ℝ → World → R3

namespace Staff

abbrev η₀ (f : Staff) (_t : ℝ) := f.launch
abbrev period (f : Staff) := Icc f.a f.b
abbrev views (f : Staff) : Set StaffView := {f.toStaffView, f.o}
abbrev Frozen (f : Staff) {E} (g : ℝ → E) := ∀ t, g (clip f.a f.b t) = g t

end Staff

/-! ## Precision and support for nominal poses in flat coordinates -/

/-- Like `Ultra`, with more generator derivatives and larger radius. -/
def Super {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : CostBounds} (c : Camera p) (k : ℕ) (g : World → E) (A : ℝ) : Prop :=
  ∀ z, QC p k (p.T ^ 4) (p.a 700.01 • c.gen (c.lane z)) g (strip p z) univ A

/-- Degree unit on the probe for geometry (much smaller than solver cutoff). -/
def CostBounds.minor (p : CostBounds) : ℕ := ⌈p.S ^ (0.001 : ℝ)⌉₊

namespace Staff

variable {p : CostBounds}

/-- Regularity and tariff carried by each of the two views. -/
structure Tender (c : Camera p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → World → E) : Prop where
  good : Good g
  cyclic (t : ℝ) : Cyclic (g t)
  zoned (t : ℝ) : Zoned (g t) (c.A 0)
  through (t : ℝ) : Through p.minor (g t)
  wide (t : ℝ) : Super c 400 (g t) (p.a 878.3)
  priced (t : ℝ) : Priced p 400 (Entry.caratW p t) (g t) (p.a 878.3)

/-- Probe-cleared second view. -/
structure Duplex (c : Camera p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g h : ℝ → World → E) : Prop where
  rich : Tender c g
  thin : Tender c h
  mean (t : ℝ) : mode 0 (g t) = h t

lemma Duplex.same_off {c : Camera p} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ → World → E} (g : Duplex c u v) (t) {x} (hx : x ∉ c.A 0) (a b) :
    v t (x, a) = u t (x, b) := by
  rw [← g.mean]
  simp [mode, probeKernel, probeShift, g.rich.zoned t x hx _ b]

/-- Nominal credentials in flat coordinates. -/
structure Slate (f : Staff) (c : Camera p) : Prop where
  y : Duplex c f.y f.o.y
  F : Duplex c f.F f.o.F
  yt : Duplex c f.yt f.o.yt
  Ft : Duplex c f.Ft f.o.Ft
  eta : Duplex c (fun _ => f.η) (fun _ => f.o.η)
  eta_grad : Duplex c (fun _ => jac f.η) (fun _ => jac f.o.η)
  F_grad : ∃ g h, Duplex c g h ∧
    ∀ (t : ℝ) (z : World), z.1 ∈ c.A 900 ∪ c.B 900 →
      jac (f.F t) z = g t z ∧ jac (f.o.F t) z = h t z
  live : Lives f.η (c.A 0 ∪ c.B 0)
  horizontal (z : World) : f.η z 2 = 0
  u_cyclic (t : ℝ) : Cyclic (f.u t)
  u_live (t : ℝ) : Lives (f.u t) (c.A 0)
  u_horizontal (t : ℝ) (z : World) : f.u t z 2 = 0
  u_wide (t : ℝ) : Super c 400 (f.u t) (p.a 878.3)
  u_grad (t : ℝ) : Super c 400 (jac (f.u t)) (p.a 878.3)
  mask : Super c 400 (blank (c.C.cut 950)) (p.a 878.3)

end Staff

/-!
## Wall geometry for the solver

Moving chart-cutoff paste as part of the actual nominal staff.
This section specifies what the paste accomplishes just at raw level.
The additional claims about alignment with Euler in Col and
small residual are elsewhere.

Spatial estimates here do not charge angles or probe weights; these
only enter via the flat chart to which we require exact agreement.
-/

variable {p : CostBounds}

/-- Available wall label zone. Width in Euclidean norm. -/
abbrev Camera.work (c : Camera p) :=
  Metric.closedBall (0 : R3) (1.8 * c.radius)

/-- Spatial information on both views, to be complemented by the
flat packet data. Through the active zones derivative bounds are unscaled. -/
structure StaffView.Trim (v : StaffView) (c : Camera p) : Prop where
  active (t b) :
    JetBoundOn 800 1 1 (slice (v.F t) b) (c.A 1000 ∪ c.B 1000) (p.a 879)
  active_t (t b) :
    JetBoundOn 800 1 1 (slice (v.Ft t) b) (c.A 1000 ∪ c.B 1000) (p.a 879)
  eta (b) : JetBoundOn 800 1 1 (slice v.η b) univ (p.a 879)
  inv (t z) : z.1 ∈ c.C 1000 → ‖(v.F t z).inverse‖ ≤ p.a 879
  det (t z) : z.1 ∈ c.C 1000 → 0.5 ≤ (v.F t z).det
  speed (t z) : z.1 ∈ c.C 1000 →
    ‖v.Ft t z * (v.F t z).inverse‖ ≤ p.S ^ (1.10 : ℝ)
  vorticity (t z) : z.1 ∈ c.C 1000 → ‖v.F t z (v.η z)‖ ≤ p.S ^ (1.10 : ℝ)

namespace Staff

/-- Through core and spare, wall and flat fields agree via the chart. -/
structure Panel (f : Staff) (c : Camera p) (v : StaffView) : Prop where
  good : Good v.Y
  outer : ∃ r : ℝ, ∀ t x b, r < ‖x‖ → v.Y t (x, b) = x
  pos : ∃ ε : ℝ, 0 < ε ∧ ∀ t x b, ε ≤ (fderiv ℝ (slice (v.Y t) b) x).det
  moves (b) : Moves fun t => slice (v.Y t) b
  cyclic (t) : Cyclic (v.Y t)
  zoned (t) : Zoned (v.Y t) (c.e '' c.A 0)
  frozen : f.Frozen v.Y
  jet (t b) : JetBoundOn 800 1 1 (slice (v.Y t) b) c.work (p.a 879)
  inv (t b) {x} : x ∈ c.work → ‖(fderiv ℝ (slice (v.Y t) b) x).inverse‖ ≤ p.a 879

  good_t : Good v.Yt
  cont_t : Continuous (Function.uncurry v.Yt)
  frozen_t : f.Frozen v.Yt
  jet_t (t b) : JetBoundOn 800 1 1 (slice (v.Yt t) b) c.work (p.a 879)
  deriv (z) {t} : t ∈ f.period →
    HasDerivWithinAt (fun r => v.Y r z) (v.Yt t z) f.period t

  trim : v.Trim c
  flat (t b) {x} : x ∈ c.C 1000 →
    slice (v.Y t) b ∘ c.e =ᶠ[𝓝 x] slice (v.y t) b
  flat_t (t b) {x} : x ∈ c.C 1000 →
    slice (v.Yt t) b ∘ c.e =ᶠ[𝓝 x] slice (v.yt t) b

/-- The pasted-wall credentials, independent of weight assignment.
The chart uses actual entrance positions as wall labels, a choice
saving higher derivative expenses where labels are relabeled passively.
-/
structure Woven (f : Staff) (c : Camera p) : Prop where
  start : 0 ≤ f.a
  duration : f.a < f.b
  stop : f.b ≤ 2
  chart : c.ChartOk
  panel : f.Panel c f.toStaffView
  muted : f.Panel c f.o
  launch : ContDiff ℝ ∞ f.launch
  closed : coordDivergence f.launch = 0
  support : Function.support f.launch ⊆ c.e '' (c.A 0 ∪ c.B 0)
  jet : JetBoundOn 800 1 1 f.launch univ (p.a 879)
  pull {x} : x ∈ c.C 1000 → pullTwo c.e f.launch =ᶠ[𝓝 x] slice f.η 0

  initial : f.Y₀ f.a = id
  same (t b) {x} : x ∉ c.e '' c.A 0 → f.Y t (x, b) = f.o.Y t (x, b)
  det (t) : JetBoundOn 800 1 1 (fun x => (f.F₀ t x).det - 1) c.work (p.V ^ 100)⁻¹
  flat_det (t b) : JetBoundOn 800 1 1 (fun x => (f.F t (x, b)).det - 1)
    (c.C 1000) (p.V ^ 100)⁻¹
  speed (t) {x} : x ∈ c.work →
    ‖f.Ft₀ t x * (f.F₀ t x).inverse‖ ≤ p.S ^ (1.10 : ℝ)

end Staff

/-! ## Movement and complete raw credentials -/

/-- Large horizontal-angle step criterion. -/
structure Camera.Step (c : Camera p) (x x' : World) : Prop where
  vertical : x'.1 2 = x.1 2
  horizontal : ‖x'.1 - x.1‖ ≤ p.a 700.001 * p.rx
  angle (i) :
    |(x'.2 - x.2 + c.phase (c.lane (x.1 2)) (x'.1 - x.1)) i| ≤ p.a 700.001 * p.ra i

namespace Staff

/-- Test matrix. -/
def focusJac (f : Staff) (t : ℝ) (x : World) : Mat 3 3 :=
  f.o.F t x * (1 + jac (f.u t) x).inverse

/-- STATIC test: quantitative movement of the (no-probe) chart in the
horizontal QC directions. Includes the plane angle with index 17.
The relative Jacobian test is made in the relabeling gauge. -/
structure Static (f : Staff) (c : Camera p) (t : ℝ) (x : World) : Prop where
  inv : ‖(f.o.F t x).inverse‖ ≤ p.a 818 * f.R t
  hor (h : R3) (hz : h 2 = 0) :
    ‖f.o.F t x h‖ ≤ p.a 818 / f.R t * ‖h‖
  angular (b : Ang) :
    ‖f.o.y t (x.1, b) - f.o.y t x‖ ≤ (p.a 820 * f.R t)⁻¹
  gauge : ‖f.u t x‖ ≤ (p.a 820)⁻¹
  gauge_jac : ‖jac (f.u t) x‖ ≤ p.a 818
  det : |(1 + jac (f.u t) x).det - 1| ≤ (p.a 701)⁻¹
  position {x'} (h : c.Step x x') :
    ‖f.o.y t x' - f.o.y t x‖ ≤ (p.a 703)⁻¹
  taper {x'} (h : c.Step x x') (l : ℝ) (hl : l ∈ Icc (80 : ℝ) 920) :
    ‖f.o.y t x' - f.o.y t x‖ *
      ‖(fderiv ℝ (c.C.cut l) x.1).comp (f.o.F t x).inverse‖ ≤ (p.a 701)⁻¹
  relative {x'} (h : c.Step x x') :
    ‖(f.focusJac t x' - f.focusJac t x) * (f.focusJac t x).inverse‖ ≤ (p.a 701)⁻¹
  phase {x'} (h : c.Step x x') (i) :
    |c.phase (c.lane (x.1 2)) (f.u t x' - f.u t x) i| ≤ (p.a 701)⁻¹ * p.ra i

/-- The geometry is deployed, but the ball estimates have not yet been
derived. Apart from `woven`, conditions are in the flat chart, including
the movement test. -/
structure Primed (f : Staff) (c : Camera p) : Prop where
  ok : c.Ok
  toll : Toll c f.a f.b
  slate : f.Slate c
  woven : f.Woven c
  depth (t) : 0 < f.R t
  static (t) {x} : x.1 ∈ c.C 950 → f.Static c t x

end Staff

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes

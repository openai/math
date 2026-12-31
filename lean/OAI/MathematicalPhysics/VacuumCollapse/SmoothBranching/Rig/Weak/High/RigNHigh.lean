module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet

/-!
# High design (Nn)

We work at the level of boosted jets about points marked for Top, using
the background at Base as a reference. `recipe` specifies target phase
jets `Q` in terms of desired scaled output rows, then how to set the
tiny-site pulses and the auxiliary mark controls so the readings match
in the limit of small wavelength. It also arranges regular projection
at the horizon crossings. `pair` attains any one such phase jet by a pair
of kicks on the way to the output, still at the model level.

All data are in chamber coordinates. See `RigN.Weak.Front`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Hb hiding Phase
open Bichar Code Ultra Set Function
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

/-- High rows excluding rates. See `highs`, `mem_highs`. -/
def highRows (c : Circuit) (d : Design) : Finset Row :=
  rows c d .top \ (rows c d .base ∪ c.nodes.image Row.rate)

@[expose] section

/-- Room to design with a profile supported in the given set. -/
def Beam (A : Set (V 3)) : Prop := ∃ w : V 3, rad w = 1 ∧ w ∈ interior A

/-- Spatial phase gradients on the horizontal slice centered at `x`. -/
def load (U : V 4 → ℝ) (x : V 4) (y : V 3) : V 3 :=
  sp (grad U (x + tx 0 y))

def dU (s : Sample) (a : Socket) : V 3 → V 3 :=
  load (s.U a) (s.event a.cord)

def point (U : V 4 → ℝ) (x : V 4) : Phase :=
  (sp x, load U x 0)

def state (s : Sample) (a : Socket) : Phase :=
  point (s.U a) (s.event a.cord)

def stamp (s : Sample) (a : Socket) : ℝ := s.event a.cord 0

/-- Target spatial phase in boosted variables, parametric. -/
structure Goal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ (uncurry Q)
  zero : ∀ h, Q h 0 = 0
  grad_zero : ∀ h, grad (Q h) 0 = 0

/-! ## Two kicks -/

/-- Sites and frequencies for the two kicks, in order of traversal. -/
structure Pair where
  v : Fin 2 → Vertex
  μ : Fin 2 → ℝ
  deriving Inhabited

namespace Pair

variable (p : Pair)

def time (i : Fin 2) : ℝ := (p.v i).x 0

structure Located (g : Met) (t : ℝ) (e : Phase) (S : Set ℝ) (σ : Half) : Prop where
  seat : ∀ i, Seat g (p.v i)
  pos : ∀ i, 0 < p.μ i
  mem : ∀ i, p.time i ∈ S
  loc : ∀ i, (ray g t e (p.time i)).1 = sp (p.v i).x
  freq : ∀ i, (ray g t e (p.time i)).2 = p.μ i • sp ((p.v i).k axis)
  order : σ.sign * p.time 0 < σ.sign * p.time 1

def impulse (σ : Half) (i : Fin 2) (f : Profile) : V 3 → V 3 :=
  Weak.impulse (p.v i) f.phi σ (p.μ i) axis (some 0)

def kick (σ : Half) (i : Fin 2) (f : Profile) (z : Phase) : Phase :=
  (z.1, z.2 + p.impulse σ i f z.1)

/-- Transport the initial Hessian graph through the kicked linear passages,
reading position and momentum at output. -/
def graph (g : Met) (U : V 4 → ℝ) (x : V 4) (σ : Half) (f : Fin 2 → Profile)
    (y : V 3) : Phase :=
  let t := x 0
  let e := point U x
  let a := phaseD (ray g) t e (p.time 0) (y, fderiv ℝ (load U x) 0 y)
  let b := phaseD (ray g) (p.time 0) (ray g t e (p.time 0)) (p.time 1)
    (p.kick σ 0 (f 0) a)
  phaseD (ray g) (p.time 1) (ray g t e (p.time 1)) t (p.kick σ 1 (f 1) b)

structure Law (g : Met) (U : V 4 → ℝ) (x : V 4) (σ : Half) (f : Fin 2 → Profile)
    (J : ℕ) (Q : V 3 → ℝ) : Prop where
  zero : ∀ i, p.impulse σ i (f i) 0 = 0
  impulse_cd : ∀ i, ContDiff ℝ ∞ (p.impulse σ i (f i))
  origin : p.graph g U x σ f 0 = 0
  cd : ContDiff ℝ ∞ (p.graph g U x σ f)
  proj : Bijective (fderiv ℝ (fun y => (p.graph g U x σ f y).1) 0)
  jet : Taylor.cut (J - 1) (fun y => (p.graph g U x σ f y).2) =
    Taylor.cut (J - 1) (fun y => grad Q (p.graph g U x σ f y).1)

end Pair

/-- Any of the stated times is available. Availability only has to be
dense on some open interval (e.g. removing countably many times). -/
structure Bay (g : Met) (t : ℝ) (e : Phase) (S : Set ℝ) (σ : Half) : Prop where
  room : (interior (closure S)).Nonempty
  order : ∀ a ∈ S, σ.sign * a < σ.sign * t
  lives : ∀ a ∈ S, Lives g t e a

class PairAPI : Prop where
  /-- Prescribe a boosted phase by two kicks. The two beams are free
  even after fixing the sites and frames. -/
  pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {Q : E → V 3 → ℝ} (hQ : Goal Q) {J : ℕ} (hJ : 2 ≤ J)
      {g U x S σ} (hu : ContDiffAt ℝ 2 U x)
      (hb : Bay g (x 0) (point U x) S σ) :
    ∃ p : Pair, p.Located g (x 0) (point U x) S σ ∧
    ∀ A : Fin 2 → Set (V 3), (∀ i, Beam (A i)) →
    ∃ T ∈ 𝓝 (0 : E), ∃ f : Fin 2 → E → Profile,
      (∀ i, Profile.Family (f i) T) ∧
      (∀ i, ∀ h ∈ T, (f i h).Support (A i)) ∧
      ∀ h ∈ T, p.Law g U x σ (fun i => f i h) J (Q h)

export PairAPI (pair)

/-! ## Joint high marks -/

def topJob (j : Job) : Job := { j with tier := .top }

abbrev highs (j : Job) : Finset Row := highRows j.c j.d

lemma mem_highs {j : Job} {r} : r ∈ highs j ↔
    r ∈ (topJob j).rows ∧ r ∉ j.base.rows ∧ r ∉ j.c.nodes.image Row.rate := by
  exact Finset.mem_sdiff.trans (and_congr Iff.rfl ((not_congr Finset.mem_union).trans not_or))

abbrev H (j : Job) := highs j → ℝ

def weight (ε : ℝ) : Row → ℝ
  | .rate _ | .root _ => 1
  | .link _ m | .phase _ m => ε ^ m.card / ε ^ 2
  | .write _ m => ε ^ m.card / ε ^ 2
  | .metric _ _ _ m => ε ^ m.card / ε ^ (1.463 : ℝ)

lemma weight_pos {ε : ℝ} (h : 0 < ε) (r : Row) : 0 < weight ε r := by
  cases r <;> rw [weight] <;> positivity

def scores (j : Job) (ε : ℝ) (s : Sample) : H j :=
  fun r => weight ε r.1 * s.eval j.d 0 r.1

lemma zeroRows {j : Job} {ε : ℝ} {s : Sample} (hε : 0 < ε)
    (hb : s.ZeroRows j.base 0)
    (hr : ∀ n ∈ j.c.nodes, s.rate n = j.d.rate n)
    (hh : scores j ε s = 0) : s.ZeroRows (topJob j) 0 := by
  intro r h
  by_cases hr₁ : r ∈ j.base.rows
  · exact hb r hr₁
  by_cases hr₂ : r ∈ j.c.nodes.image Row.rate
  · obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hr₂
    exact sub_eq_zero.mpr (hr n hn)
  exact (mul_eq_zero.mp (congrFun hh ⟨r, mem_highs.mpr ⟨h, hr₁, hr₂⟩⟩)).resolve_left
    (weight_pos hε r).ne'

def lamp (s : Sample) (a : Gate) : Vertex :=
  ⟨s.gate a, (s.scale a)⁻¹ • s.frame a, s.scale a⟩

structure Seed (j : Job) (s : Sample) (cross : Terminal → ℝ) : Prop where
  good : j.Good
  regular : s.Regular j.base
  rows : s.ZeroRows j.base 0
  cd : ∀ a ∈ j.c.sockets, ContDiffAt ℝ 2 (s.U a) (s.event a.cord)
  lives : ∀ t ∈ j.c.terms, t.gate ∈ j.c.emitters →
    let a := Socket.arm (.into t)
    Lives s.g (stamp s a) (state s a) (cross t)

/-- Stage 1: specify each boosted phase `Q`, with two constraints:
the spatial phase on the stable side of a link sent through unaltered,
and regular projection through another flight on each logic input (tested
at dial zero, `cross` the crossing time). -/
structure Target (j : Job) (s : Sample) (cross : Terminal → ℝ)
    (Q : Socket → H j → V 3 → ℝ) : Prop where
  goal : ∀ a ∈ j.c.sockets, Goal (Q a)
  stable : ∀ e ∈ j.c.links,
    ∀ h y, grad (Q (.link e .stable) h) y = fderiv ℝ (dU s (.link e .stable)) 0 y
  proj : ∀ t ∈ j.c.terms, t.gate ∈ j.c.emitters →
    let a := Socket.arm (.into t)
    Bijective fun y => (phaseD (ray s.g) (stamp s a) (state s a) (cross t)
      (y, fderiv ℝ (grad (Q a 0)) 0 y)).1

/-- Stage 2: the profiles and control formulas, to be chosen after the
tiny-site beams are fixed. `E` is the space of high-row parameters.
Argument of type `T3 4` is for physical background Christoffel symbols,
argument of type `Mat 4 4` is for current frame. -/
structure RecipeData (E : Type) where
  tiny : Gate → E → Profile
  special : Gate → ℝ
  chart : ℝ → Gate → E → T3 4 → Mat 4 4 → Fin 4 → DKey 4 → ℝ
  quotient : ℝ → Gate → E → DKey 4 → ℝ
  deriving Inhabited

abbrev Recipe (j : Job) := RecipeData (H j)

namespace Recipe

variable {j : Job} (r : Recipe j)

structure Good (A : Gate → Set (V 3)) : Prop where
  family : ∀ a ∈ j.c.emitters, Profile.Family (r.tiny a) univ
  support : ∀ a ∈ j.c.emitters, ∀ h, (r.tiny a h).Support (A a)
  chart (ε a) : Continuous (fun y : H j × T3 4 × Mat 4 4 =>
    r.chart ε a y.1 y.2.1 y.2.2)
  quotient (ε a) : Continuous (r.quotient ε a)
  fold : ∀ ε : ℝ, 0 < ε → ∀ a ∈ j.c.writes, ∀ h, r.quotient ε a h 0 = 1

/-- Reading a sample with the auxiliary controls as prescribed. -/
structure Fits (ε : ℝ) (h : H j) (bg : Met) (s : Sample) : Prop where
  special : ∀ a ∈ j.c.emitters, s.z (.special a) = r.special a
  chart : ∀ a ∈ j.c.emitters, ∀ i (m : DKey 4), 2 ≤ m.card → m.card ≤ j.d.J + 1 →
    s.z (.chart a i m) = r.chart ε a h (Coord.christ (physical bg) (s.gate a)) (s.frame a) i m
  quotient : ∀ a ∈ j.c.writes, ∀ m : DKey 4, m.card ≤ j.d.J - 2 →
    s.z (.quotient a m) = r.quotient ε a h m

/-- Hypotheses at the high tests. `bg` is the background metric at current
parameters; `s₀` is the limiting Base data. -/
structure Trial (s₀ : Sample) (Q : Socket → H j → V 3 → ℝ)
    (ε : Hy ℝ) (h : Hy (H j)) (h₀ : H j) (bg : Hy Met) (s : Hy Sample) : Prop where
  pos : Ev (0 < ε)
  small : Near (𝓝 0) ε
  dial : Near (𝓝 h₀) h
  fits : Ev (r.Fits ε h bg s)
  regular : Ev (s.Regular (topJob j))
  rows : Ev (s.ZeroRows j.base 0)
  gate : ∀ a ∈ j.c.gates, Near (𝓝 (s₀.gate a)) (s.gate a)
  frame : ∀ a ∈ j.c.gates, Near (𝓝 (s₀.frame a)) (s.frame a)
  scale : ∀ a ∈ j.c.gates, Near (𝓝 (s₀.scale a)) (s.scale a)
  lat : ∀ e ∈ j.c.links, ∀ i (m : DKey 3), 1 ≤ m.card → m.card ≤ j.d.J →
    Near (𝓝 (s₀.z (.x e i m))) (s.z (.x e i m))
  momentum : ∀ a ∈ j.c.sockets, Near (𝓝 (dU s₀ a 0)) (dU s a 0)
  boost : ∀ a ∈ j.c.sockets,
    TendsJet (j.d.J - 1) uf (fun _ y => ε⁻¹ • (dU s a (ε • y) - dU s a 0)) (fun _ => 0)
      (grad (Q a h₀)) 0
  bg_regular : ∀ a ∈ j.c.gates, Ev (Bichar.Regular bg (s.gate a))
  background : ∀ a ∈ j.c.gates, TendsCAt (j.d.J + 2 : ℕ) uf @bg s₀.g (s₀.gate a)
  away : ∀ a ∈ j.c.gates,
    TendsCAt j.d.J uf (fun _ y =>
      ε⁻¹ • (s.g (s.gate a + ε • y) - bg (s.gate a + ε • y))) (fun _ => 0) 0
  tiny : ∀ a ∈ j.c.emitters, ∃ v : Hy Vertex, Ev (v.x = s.gate a) ∧
    Tiny j.d.J ε bg s.g (lamp s₀ a) v (Cyl.met (r.tiny a h₀).wave)
  red : ∀ a ∈ j.c.writes, Ev (∀ᶠ y in 𝓝 (s.gate a), Optical s.g (s.v a) y)
  red_boost : ∀ a ∈ j.c.writes,
    TendsJet (j.d.J - 1) uf (fun _ y => load (s.v a) (s.gate a) (ε • y)) (fun _ => 0)
      (fun _ => sp ((s₀.frame a)ᵀ⁻¹ *ᵥ Hb.red)) 0

/-- Under `Trial` hypotheses the high rows converge, after scaling by the
weights, to the dial values. -/
def Benefit (s₀ : Sample) (Q : Socket → H j → V 3 → ℝ) : Prop :=
  ∀ ⦃ε : Hy ℝ⦄ ⦃h : Hy (H j)⦄ ⦃h₀ : H j⦄ ⦃bg : Hy Met⦄ ⦃s : Hy Sample⦄,
    r.Trial s₀ Q ε h h₀ bg s → Near (𝓝 h₀) (scores j ε s)

end Recipe

class RecipeAPI : Prop where
  recipe {j s cross} (h : Seed j s cross) :
    ∃ Q, Target j s cross Q ∧
    ∀ A : Gate → Set (V 3), (∀ a ∈ j.c.emitters, Beam (A a)) →
    ∃ r : Recipe j, r.Good A ∧ r.Benefit s Q

export RecipeAPI (recipe)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High

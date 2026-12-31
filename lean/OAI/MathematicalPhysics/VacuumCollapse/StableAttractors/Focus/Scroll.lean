module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailIncoming

/-!
# Regularity of an exterior scroll

Common bundles used for building and evaluating scrolls.
All the series are kept (internally) finite. This is useful both in working
around any finite stage (so coefficient equations even for some
non-polynomial operations have a literal Taylor interpretation),
and for actual evaluation at the large-frequency limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil Set Filter Topology
variable {c : Source.Config} {j : Job c}

def Target.zero : Target := ⟨0, ⟨0, 0, 0⟩⟩

/-- Plot in (a = frequency to minus a quarter, variation variable). -/
def Logbook.plot (b : Logbook c) (p : ℝ × ℝ) : Chord c :=
  (b.metric.eval p, b.slots.eval p, b.profile.eval p)

namespace Scroll

def phi (s : Scroll c) (p : ℝ × ℝ) : ScalF := s.phase.eval p
def V (s : Scroll c) (p : ℝ × ℝ) (θ : ℝ) : TenF :=
  fun x l => Sheet.eval p θ (s.amp l) x

/-- Evaluated exterior metric. -/
def evaluated (s : Scroll c) (k y : ℝ) : TenF :=
  fun x =>
    let p := (a k, y)
    (s.plot p).metric x + k⁻¹ • s.V p (k * s.phi p x) x

/-- A degree touched by a field of the scroll. -/
def Touched (s : Scroll c) (t : Tick) : Prop :=
  s.chord t ≠ 0 ∨ s.phase t ≠ 0 ∨ ∃ i : Tone, i.tick = t ∧ s.A i ≠ 0

/-- Kill variation terms. -/
def primal (s : Scroll c) : Scroll c where
  metric t := if t.δ then 0 else s.metric t
  slots t := if t.δ then 0 else s.slots t
  profile t := if t.δ then 0 else s.profile t
  phase t := if t.δ then 0 else s.phase t
  amp l := ⟨fun i => if i.δ then 0 else Rows.coef i (s.amp l)⟩

variable (v : j.Venue)

/-- Basic smoothness; sufficient even to compute Taylor coefficients
of actuations (everything internal). See `CodesAPI` for hypotheses
and the formal ports calculation. -/
structure Neat (s : Scroll c) : Prop extends ok : OK s where
  base : s.chord 0 = j.chord
  smetric (t) : COn ⊤ (s.metric t) j.arena
  sslots (t) : COn ⊤ (s.slots t) univ
  sprofile (t) : COn ⊤ (s.profile t) univ
  sphase (t) : COn ⊤ (s.phase t) v.exterior
  samp (i) : COn ⊤ (s.A i) v.exterior

/-- Time condition on the exterior fields. -/
def Repeat {E : Type} [Zero E] (late : Bool) (f : Pt → E) : Prop :=
  if late then ∀ x ∈ v.exterior, x 0 ≤ 0 → f x = 0
  else ∀ x ∈ v.exterior, ∀ n, f (j.echo n x) = f x

/-- All three parts have the appropriate rhythm. In pinning:
variation fields late, variation profile zero. -/
structure Rhythm (pin : Bool) (s : Scroll c) : Prop where
  chord (t : Tick) : if pin && t.δ then (s.chord t).Late else (s.chord t).Periodic j
  phase (t : Tick) : Repeat v (pin && t.δ) (s.phase t)
  amp (i : Tone) : Repeat v (pin && i.δ) (s.A i)

def Bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Pt → ℝ) (G : Gauge) (I : Set ℝ) (f : ℋ (Pt → E)) : Prop :=
  ∀ x : ℋ Pt, Ev (x ∈ v.exterior ∧ x 0 ∈ I) →
    G.Sym ⊤ f x (j.cost x) (b x)

/-- Estimates for each coefficient. Even for use beyond all finite
orders: terms at nonstandard indices satisfy the same estimates here.
`depth`: powers that occur in the scroll are at most subpower in
frequency. -/
structure Packed (K : Scale) (s : ℋ (Scroll c)) : Prop where
  neat : Ev (Neat v s)
  chord (t : ℋ Tick) : Both K (Chord.Tame j) (s.chord t)
  phase (t : ℋ Tick) : Both K (Bounds v 1) (s.phase t)
  inc (t : ℋ Tick) : Both K v.IncPhase (s.phase t)
  amp (i : ℋ Tone) : Both K (Bounds v (fun x => j.ρ x ^ j.m)) (s.A i)
  focus : Ev (∀ i (x : Pt), x ∈ v.exterior → x ∉ j.tubes (j.w / 2) → s.A i =ᶠ[𝓝 x] 0)
  optic : Ev (∀ i n x, x ∈ v.exterior →
    j.echo n x ∈ (j.beam i).tube j.G (4*j.w) →
      s.phase 0 x = (j.beam i).phase (j.echo n x))
  depth (t : ℋ Tick) (_ : Ev (s.Touched t)) : K.Bd 0 (fun [Cur] => (t.n : ℝ))

end Scroll

/-! ### Evaluations -/

/-- An evaluation prototype: metric in actual aligned coordinates,
still with a variation parameter for accessing linearized solutions. -/
structure Mock (c : Source.Config) where
  scroll : Scroll c
  metric : ℝ → TenF

namespace Mock

def primal (m : Mock c) : Mock c := ⟨m.scroll.primal, fun _ => m.metric 0⟩

/-- Trial family installed in the augmented system. Uses just the
slow profile so far. -/
def play (m : Mock c) (j : Job c) (k y : ℝ) : Aug.Play c :=
  let x : Chord c := (m.metric y, (m.scroll.plot (a k, y)).2)
  x.play j

/-- Lab acceleration defect composed with the chart. Note the
scaling factor on the target: the variation variable times inverse
frequency (matching `Monitor.ports`). To respond to the target itself
we'll want to scale the variation back up by `k` (after finishing at
the cusp, etc.). -/
def error (m : Mock c) (j : Job c) (k : ℝ) (r : Target) (y : ℝ) : TenF :=
  let p := m.play j k y
  (p.law.F p.g - (y * k⁻¹) • r.force p) ∘ p.phi

/-- Evaluated metric matching its scroll on the exterior. Estimates,
regularity, time behavior. -/
structure Basic (v : j.Venue) (K : Scale) (pin : Bool) (m : ℋ (Mock c)) : Prop where
  packed : Scroll.Packed v K m.scroll
  smooth : Ev (COn ⊤ (Function.uncurry m.metric) (univ ×ˢ j.arena))
  exterior : Ev (∀ y, EqOn (m.metric y) (m.scroll.evaluated K.val y) v.exterior)
  small (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) : Cv (m.metric 0 x - j.base.pull x) 0
  bound (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (Function.uncurry m.metric) (0, x)
      (fun [Cur] => K.val • (Sum.elim 1 (j.cost x) : Unit ⊕ Fin 4 → ℝ)) 1
  rhythm : Ev (Scroll.Rhythm v pin m.scroll)
  periodic : Ev (∀ y, (pin = false ∨ y = 0) →
    ∀ x ∈ j.arena, ∀ n, m.metric y (j.echo n x) = m.metric y x)
  past : pin = true → Ev (∀ y, ∀ x ∈ j.arena, x 0 ≤ 0 → m.metric y x = m.metric 0 x)

/-- Small residual for the value and variation. A weak estimate
at the tail: negligible times `ρ^(-100)` with derivative costs
(so the residual might even be large at negligible depths). -/
def Baked (j : Job c) (K : Scale) (r : ℋ Target) (m : ℋ (Mock c)) : Prop :=
  ∀ (x : ℋ Pt), Ev (x ∈ j.arena) → ∀ d : ℝ,
    K.g.Sym ⊤ (m.error j K.val r 0) x (j.cost x) (K.val ^ d / j.ρ x ^ 100) ∧
    K.g.Sym ⊤ (fun z => deriv (fun y => m.error j K.val r y z) 0)
      x (j.cost x) (K.val ^ d / j.ρ x ^ 100)

end Mock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

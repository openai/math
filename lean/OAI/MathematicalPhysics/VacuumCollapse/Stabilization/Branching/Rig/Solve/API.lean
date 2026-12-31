module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IntGrad
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# Correction theorem at array scale

The Me–Mi correction theorem, with cap stress as in Xi; joint formulation.
Additional macro-scale station solver and estimates.

We work in the separated-scale regime (`Early`, `Slow`, `Deep`). All fields
and families are required only through standard differentiability
orders. All norms use normalized cylinder conventions; analytic scales
as in `Rig.Spaces`.

* `Ground`: family of macro-stations at which to initiate the construction.
* `Lifts`: variations communicating between macro- and micro-scales.
* `Approx`: approximate solutions near the macro station. The hypothesis of
  the correction theorem.
* `Corrects`: attaining exact vacuum stations, close to the approximant.
* `CorrectionAPI`: existence of corrections.
* `MacroAPI`: solving at the macro station.
* `LayerAPI`: products with collar terms, and high-weight product estimates.
* `WeakAPI`: when the layers and the profile are even smaller,
  `Lifts` holds directly with no microlocal construction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra Filter Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Macro family -/

/-- Data for a macro station. Regularity bounds separately. -/
structure Seeded (α : ℝ) (p S : ℕ) (g : Tensor) (B : BlockField) : Prop where
  reg : Render.Reg α p g
  damped : Damping.Ma (1.0001 / (S : ℝ)) g
  loop : Echo p B
  pos : B.Pos
  adapted : B.Adapted g

section
open scoped SmoothBranching.FilterAll

variable [Zoom]

/-- The macroscopic family lies in a compact set at each regularity.
All hypotheses that should persist apply on this compact set.
This is used to access uniform estimates and solvers. -/
structure Ground (p : Hy ℕ) (α : Hy ℝ) (K : Hy (Set Param))
    (g : Hy (Param → Tensor)) (B : Hy (Param → BlockField)) : Prop where
  p_std : Std 2 p
  α_std : Std 2 α
  hp : Ev (0 < p)
  hα : Ev (IsCut α)
  compact : Ev (IsCompact K)
  g_cont : SlickOn K g
  b_cont : SlickOn K B
  station (n : ℕ) :
    ∃ D : Hy (Set (Tensor × BlockField)), Std 2 D ∧
      Ev ((cd n).Compact D ∧ (∀ x ∈ D, Seeded α p S x.1 x.2) ∧
        ∀ t ∈ K, (g t, B t) ∈ D)

/-- Ground for one station. -/
def StationPoint (p : Hy ℕ) (α : Hy ℝ) (g : Hy Tensor) (B : Hy BlockField) : Prop :=
  Ground p α {0} (fun _ => g) (fun _ => B)

lemma Ground.point {p : Hy ℕ} {α : Hy ℝ} {K : Hy (Set Param)}
    {g : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}
    (h : Ground p α K g B) {t : Hy Param} (ht : Ev (t ∈ K)) :
    StationPoint p α (g t) (B t) where
  p_std := h.p_std
  α_std := h.α_std
  hp := h.hp
  hα := h.hα
  compact := .of_forall (fun {_} => isCompact_singleton)
  g_cont := SlickOn.const (h.g_cont.slick ht)
  b_cont := SlickOn.const (h.b_cont.slick ht)
  station n :=
    let ⟨_, hD, hs⟩ := h.station n
    ⟨_, hD, filter_all _ => ⟨(¡hs).1, (¡hs).2.1, fun _ _ => (¡hs).2.2 t ¡ht⟩⟩

namespace StationPoint

variable {p : Hy ℕ} {α : Hy ℝ} {g : Hy Tensor} {B : Hy BlockField}
  (h : StationPoint p α g B)
include h

lemma g_slick : Slick g := h.g_cont.slick (t := 0) (.of_forall rfl)
lemma b_slick : Slick B := h.b_cont.slick (t := 0) (.of_forall rfl)

lemma seeded : Ev (Seeded α p S g B) :=
  let ⟨_, _, hs⟩ := h.station 0
  hs.mono fun e => e.2.1 _ (e.2.2 0 rfl)

end StationPoint

/-- A metric (e.g. the one for computing norms) macroscopically
near the station metric. -/
def Nearby (g ref : Hy Tensor) : Prop :=
  ∀ n : ℕ, ref - g ≲g[subp, cd n] b ^ (0.01 : ℝ)

end

/-! ## Correction -/

section

variable [Zoom] [Depth]

/-- Low test variations can be replaced by variations at micro-scale,
giving the same linear response up to a small error.
No family continuity or linearity required of this replacement. -/
def Lifts (p : Hy ℕ) (α : Hy ℝ) (g ref : Hy Tensor)
    (B : Hy BlockField) (a : Hy Pack) : Prop :=
  ∀ (z : Hy Circle) (v : Hy (Fin 2 → Pack)),
    Ev (LoopTwist p z v) → Ev (∀ i, Cap α (v i).2.1) → (∀ n : ℕ, Ev (cd n v 1)) →
    ∃ u : Hy (Fin 2 → Pack), Slick u ∧ Ev (LoopTwist p z u) ∧ Ev (∀ i, Cap α (u i).2.1) ∧
      (∀ (n : ℕ) (i : Fin 2), u i ≲g[poly, controlG ref (tw r n)] 1) ∧
      (∀ (n : ℕ) (i : Fin 2),
        lin B a (u i) - lin B (whole B g) (v i)
          ≲g[poly, forceG ref (tw r n)] r ^ (0.001 : ℝ))

/-- Geometry for estimates for the nonlinear system near `a`.
Here `ref` is a norm metric at macro scale. -/
structure Profiled (p : Hy ℕ) (α : Hy ℝ) (g ref : Hy Tensor)
    (B : Hy BlockField) (a : Hy Pack) : Prop where
  point : StationPoint p α g B
  nearby : Nearby g ref
  slick : Slick a
  cap : Ev (Cap α a.2.1)
  shield : Shield (met ref) (a.1 - ref) (b ^ (0.39 : ℝ))
  collar : Collar α g a 1

/-- Setting for linear pressure estimates at `a`. -/
structure Ready (p : Hy ℕ) (α : Hy ℝ) (g ref : Hy Tensor)
    (B : Hy BlockField) (a : Hy Pack) : Prop extends Profiled p α g ref B a where
  echoRef : Ev (Echo p ref)
  loops : Ev (Loops p a)
  safe : Exit.Safe p ref a.1
  grad (j : Hy ℤ) : intGrad ringSet (recenter j (a.1 - ref)) ≲[subp] b ^ (0.01 : ℝ)
  lifts : Lifts p α g ref B a

/-- Family of approximate solutions `a` with preliminary refinement `u`.
`ρ` sets the correction tolerance. -/
structure Approx (p : Hy ℕ) (α ρ : Hy ℝ) (K : Hy (Set Param))
    (g ref : Hy (Param → Tensor)) (B : Hy (Param → BlockField))
    (a u : Hy (Param → Pack)) : Prop where
  size : Ev (ρ ∈ Icc (r^3) (r ^ (1.89 : ℝ)))
  ground : Ground p α K g B
  ref_cont : SlickOn K ref
  a_cont : SlickOn K a
  u_cont : SlickOn K u
  ready {t : Hy Param} : Ev (t ∈ K) → Ready p α (g t) (ref t) (B t) (a t)
  loops : Ev (∀ t ∈ K, Loops p (u t) ∧ Cap α (u t).2.1)
  prelim {t : Hy Param} (h : Ev (t ∈ K)) (n : ℕ) :
    u t ≲g[poly, controlG (ref t) (tw r n)] r ^ (1.84 : ℝ)
  error {t : Hy Param} (h : Ev (t ∈ K)) (n : ℕ) :
    res (B t) (a t + u t) ≲g[poly, forceG (ref t) (tw r n)] ρ

/-- Successful return to a regular station. -/
structure Returns (p : ℕ) (α : ℝ) (S : ℕ) (b : ℝ)
    (g : Tensor) (B : BlockField) (x : Pack) : Prop where
  zero : res B x = 0
  whole : x = Solve.whole B x.1
  reg : Render.Reg α p x.1
  damped : Damping.Ma (1.0001 / (S : ℝ)) x.1
  bound (z : V 4) : ‖x.1 z - g z‖ ≤ b ^ (0.001 : ℝ)
  w14 (j : ℤ) : intGrad ringSet (recenter j (x.1 - g)) ≤ b ^ (0.001 : ℝ)

/-- Correction `v` of the refined approximation, small in all the requested
spaces at once. -/
structure Corrects (p : Hy ℕ) (α ρ : Hy ℝ) (K : Hy (Set Param))
    (g ref : Hy (Param → Tensor)) (B : Hy (Param → BlockField))
    (a u v : Hy (Param → Pack)) : Prop where
  cont : SlickOn K v
  loops : Ev (∀ t ∈ K, Loops p (v t) ∧ Cap α (v t).2.1)
  anchor : Ev (∀ t ∈ K, res (B t) (a t + u t) = 0 → v t = 0)
  bound {t : Hy Param} (h : Ev (t ∈ K)) (n : ℕ) :
    v t ≲g[far, controlG (ref t) (tw r n)] ρ
  returns : Ev (∀ t ∈ K, Returns p α S b (g t) (B t) (a t + u t + v t))

end

class CorrectionAPI : Prop where
  /-- The correction theorem. -/
  correct [Zoom] [Depth] [Early] [Slow] [Deep]
    {p : Hy ℕ} {α ρ : Hy ℝ} {K : Hy (Set Param)}
    {g ref : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}
    {a u : Hy (Param → Pack)} (h : Approx p α ρ K g ref B a u) :
    ∃ v : Hy (Param → Pack), Corrects p α ρ K g ref B a u v

/-! ## Macro linear solver -/

/-- Passing through the regular-source levels. -/
def regControl (w : ℝ → ℝ) : Gauge Pack :=
  (H (3/2) w).prod ((H (1/2) w).prod (H (3/2) w))

def regForce (w : ℝ → ℝ) : Gauge Force :=
  (H (1/2) w).prod (H (-1/2) w)

section

variable {w : ℝ → ℝ}

lemma regControl_valid : (regControl w).Valid := h_valid.prod (h_valid.prod h_valid)
lemma regForce_valid : (regForce w).Valid := h_valid.prod h_valid

end

section

variable {w : Hy (ℝ → ℝ)}

lemma regControl_ok : EvValid (regControl w) := .of_forall regControl_valid
lemma regForce_ok : EvValid (regForce w) := .of_forall regForce_valid

variable {R : Hy ℝ → Hy ℝ → Prop} {s : Hy ℝ} {B : Budget} [hr : GRel R B]
include hr

lemma regControl_iff {x : Hy Pack} :
    GBound R (regControl w) x s ↔
    GBound R (H (3/2) w) x.1 s ∧
    GBound R (H (1/2) w) x.2.1 s ∧
    GBound R (H (3/2) w) x.2.2 s :=
  (h_ok.prod_iff (prod_ok h_ok h_ok)).trans
    (and_congr_right' (h_ok.prod_iff h_ok))

lemma regForce_iff {x : Hy Force} :
    GBound R (regForce w) x s ↔
    GBound R (H (1/2) w) x.1 s ∧
    GBound R (H (-1/2) w) x.2 s :=
  h_ok.prod_iff h_ok

end

structure Source (p : Hy ℕ) (α : Hy ℝ) (K : Hy (Set Param))
    (f : Hy (Param → Force)) : Prop where
  cont : SlickOn K f
  loops : Ev (∀ t ∈ K, Loops p (f t))
  cap : Ev (∀ t ∈ K, Cap α (f t).2)

structure Response (p : Hy ℕ) (α : Hy ℝ) (K : Hy (Set Param))
    (g : Hy (Param → Tensor)) (B : Hy (Param → BlockField))
    (f : Hy (Param → Force)) (v : Hy (Param → Pack)) : Prop where
  cont : SlickOn K v
  loops : Ev (∀ t ∈ K, Loops p (v t))
  cap : Ev (∀ t ∈ K, Cap α (v t).2.1)
  solves : Ev (∀ t ∈ K, lin (B t) (whole (B t) (g t)) (v t) = f t)
  anchor : Ev (∀ t ∈ K, f t = 0 → v t = 0)

class MacroAPI : Prop where
  /-- Smooth-scale response in cylinder norms. -/
  smooth [Zoom] [Depth] [Early] [Slow] [Deep]
    {p : Hy ℕ} {α σ : Hy ℝ} {K : Hy (Set Param)}
    {g : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}
    (h : Ground p α K g B) {f : Hy (Param → Force)} (hf : Source p α K f)
    (hb : ∀ t : Hy Param, Ev (t ∈ K) → ∀ n : ℕ, f t ≲g[subp, cd n] σ) :
    ∃ v : Hy (Param → Pack), Response p α K g B f v ∧
      ∀ t : Hy Param, Ev (t ∈ K) → ∀ n : ℕ, v t ≲g[subp, cd n] σ

  /-- Regime of more regular sources in H gauges. -/
  regular [Zoom] [Depth] [Early] [Slow] [Deep]
    {p : Hy ℕ} {α σ : Hy ℝ} {K : Hy (Set Param)}
    {g : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}
    (h : Ground p α K g B) {f : Hy (Param → Force)} (hf : Source p α K f)
    (hb : ∀ t : Hy Param, Ev (t ∈ K) → ∀ n : ℕ, f t ≲g[poly, regForce (tw r n)] σ) :
    ∃ v : Hy (Param → Pack), Response p α K g B f v ∧
      ∀ t : Hy Param, Ev (t ∈ K) → ∀ n : ℕ, v t ≲g[poly, regControl (tw r n)] σ

  /-- Smooth-scale response, twisted, for one station. -/
  twisted [Zoom] [Depth] [Early] [Slow] [Deep]
    {p : Hy ℕ} {α σ : Hy ℝ} {g : Hy Tensor} {B : Hy BlockField}
    (h : StationPoint p α g B) {z : Hy Circle} {f : Hy (Fin 2 → Force)}
    (ht : Ev (LoopTwist p z f)) (hc : Ev (∀ i, Cap α (f i).2))
    (hb : ∀ n : ℕ, f ≲g[subp, cd n] σ) :
    ∃ v : Hy (Fin 2 → Pack), Ev (LoopTwist p z v) ∧ Ev (∀ i, Cap α (v i).2.1) ∧
      Ev (∀ i, lin B (whole B g) (v i) = f i) ∧ (∀ n : ℕ, v ≲g[subp, cd n] σ)

/-! ## Product and layer estimates -/

/-- High regularity weight with two transition scales. -/
def Heavy [Zoom] [Depth] (w : Hy (ℝ → ℝ)) : Prop :=
  ∃ (J m i : ℝ) (N : Hy ℝ), 10 ≤ J+i ∧ 0 ≤ m ∧ Ev (1 ≤ N) ∧ Ev (w = wt r N J m i)

namespace Heavy

variable [Zoom] [Depth]

lemma wt {J m i : ℝ} {N : Hy ℝ} (hN : Ev (1 ≤ N)) (hj : 10 ≤ J+i) (hm : 0 ≤ m) :
    Heavy (wt r N J m i) :=
  ⟨_, _, _, _, hj, hm, hN, .of_forall rfl⟩

lemma tw {J : ℝ} (hj : 10 ≤ J) : Heavy (tw r J) := by
  refine ⟨J, 0, 0, 1, by rwa [add_zero], le_rfl, .of_forall le_rfl, .of_forall ?_⟩
  intro _
  funext k
  simp only [Spaces.wt, Spaces.tw, Real.rpow_zero, mul_one, add_zero]

end Heavy

/-- The product estimates for two fields. -/
structure BilinearBounds [Zoom] [Depth] {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : Hy (ℝ → ℝ)) (L : E →L[ℝ] F →L[ℝ] G)
    (f : Hy (V 4 → E)) (g : Hy (V 4 → F)) : Prop where
  high {a c : Hy ℝ} (hf : f ≲g[poly, H (1/2) w] a) (hg : g ≲g[poly, H (-1/2) w] c) :
    (fun x => L (f x) (g x)) ≲g[poly, H (-1/2) w] r ^ (-1.5 : ℝ) * a * c
  low {a c : Hy ℝ} (hf : f ≲g[poly, H (-1/2) w] a) (hg : g ≲g[poly, H (-1/2) w] c) :
    (fun x => L (f x) (g x)) ≲g[poly, H (-3/2) (w * tau r)] r ^ (-1.5 : ℝ) * a * c
  thin {a c : Hy ℝ} (hf : ThinJet f (a*r)) (hg : g ≲g[poly, H (-1/2) w] c) :
    (fun x => L (f x) (g x)) ≲g[poly, H (-1/2) w] r ^ (0.5 : ℝ) * a * c
  layer {a c : Hy ℝ} (hf : Layer f a) (hg : g ≲g[poly, H (-1/2) w] c) :
    (fun x => L (f x) (g x)) ≲g[poly, H (-1/2) w] a*c

class LayerAPI : Prop where
  product [Zoom] [Depth] [Early] [Slow] [Deep] {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {w : Hy (ℝ → ℝ)} {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}
    (hw : Heavy w) (hf : Slick f) (hg : Slick g) (L : E →L[ℝ] F →L[ℝ] G) :
    BilinearBounds w L f g

  layer [Zoom] [Depth] [Early] [Slow] [Deep] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Hy (V 4 → E)} {a : Hy ℝ} (h : Layer f a) (hf : Slick f) (j : ℝ) :
    f ≲g[poly, H (-1/2) (tw r j)] a*r

/-! ## Weak case of the correction hypotheses -/

structure WeakProfile [Zoom] [Depth] (p : Hy ℕ) (α : Hy ℝ) (g : Hy Tensor)
    (B : Hy BlockField) (a : Hy Pack) : Prop where
  point : StationPoint p α g B
  slick : Slick a
  cap : Ev (Cap α a.2.1)
  shield : Shield (met g) (a.1 - g) (r ^ (0.49 : ℝ))
  collar : Collar α g a (√r)

class WeakAPI : Prop where
  base [Zoom] [Depth] [Early] [Slow] [Deep]
    {p : Hy ℕ} {α : Hy ℝ} {g : Hy Tensor} {B : Hy BlockField} {a : Hy Pack}
    (h : WeakProfile p α g B a) :
    Profiled p α g g B a ∧ Lifts p α g g B a

  /-- With a preliminary correction of second order size, we can linearize
  at the macro solution. -/
  compare [Zoom] [Depth] [Early] [Slow] [Deep]
    {p : Hy ℕ} {α : Hy ℝ} {g : Hy Tensor} {B : Hy BlockField} {a u : Hy Pack}
    (h : WeakProfile p α g B a) (hu : Slick u) (hc : Ev (Cap α u.2.1))
    (hb : ∀ n : ℕ, u ≲g[far, controlG g (tw r n)] r^2) (n : ℕ) :
    res B (a + u) - res B a - lin B (whole B g) u
      ≲g[poly, forceG g (tw r n)] r ^ (2.48 : ℝ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

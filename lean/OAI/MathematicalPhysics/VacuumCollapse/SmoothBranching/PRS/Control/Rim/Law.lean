module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.OpticFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersCoeff

/-!
# The gauge constraint in the exterior laser history

The additional seam and actuator laws, carried during the iteration:

* The launch data prescribed are the value of the full modulated gauge
  constraint on the seam, plus the first derivatives of its **mean**.
  In particular we need not perturb a transport problem with derivative
  data; the missing information can be recovered after saturation from a
  wave equation.
* The seam law holds to successive *exact orders* of the signed expansion,
  so we can mix histories and change solver data at shared endpoints.
* The sensor law for the auxiliary finite-rank gauge actuator need hold
  **only to improving orders after evaluation**, using the mean constraint.
  This weaker condition facilitates *switching* actuators between bridges.
  We round its order up to even so we only have to enforce an improvement
  at an even slow-metric step. The actuator ultimately can't tell if we're
  using the mean constraint or the physical one.

Here `OK` is the history law and `Rate` is information to saturate. We
also specify two kinds of tickets: in each case the promise is that
performing a certain move will improve the law. The move can satisfy
additional instructions (metric and gauge-correction requests; incoming
amplitude continuation). The `Player` is the associated ordinary chooser.
See `Rim.Processor` for the corresponding contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Cyl EAlg Ultra Stab.Laser Stab.Laser.GlobalK Optic WJ
open Render (rj1)
open scoped Matrix FastInstances FastInstances.Normed

local notation "X4" => V 4
local notation "G" => Ten ℝ

/-! ## Gauge readout -/

namespace Fiber

/-- Slow background data: cell, damping, baseline phase gradient. -/
abbrev Base := Jet1 Bank.Cell × X4 × X4

/-- Small data:
`((p, j g, ∇φ), (j v, v_θ, β))`.
Here p is the inverse-frequency parameter, g and φ are the slow metric
and phase **increments**; j and ∇ are radius-scaled. -/
abbrev Front := (ℝ × Jet1 G × X4) × Jet1 G × G × X4

def base (s : Site) (x : X4) : Base :=
  (rj1 s.mint.cell x, s.mint.d x, (rj1 s.carrier x).2)

def front (p : ℝ) (u : Film) (z : X4 × ℝ) : Front :=
  ((p, rj1 u.g z.1, (rj1 u.p z.1).2),
    rj1 (fun x => u.v (x, z.2)) z.1, dTheta u.v z, u.β z.1)

/-- Jet input to the decoder, with rapid phase derivative. -/
def jet (ξ : X4) (q : Front) : Jet1 G :=
  q.1.2.1 + q.1.1 • q.2.1 + (0, fun i => (ξ i + q.1.2.2 i) • q.2.2.1)

def push (c : Jet1 Bank.Cell) (j : Jet1 G) : Jet1 G :=
  (Bank.decode c.1 j.1, fun i =>
    fderiv ℝ (Function.uncurry Bank.decode) (c.1, j.1) (c.2 i, j.2 i))

/-- Re-centered gauge constraint in terms of jet data. -/
def constraint (d : Base) (q : Front) : X4 :=
  House.gaugeFiber d.2.1 (push d.1 (jet d.2.2 q)) -
    House.gaugeFiber d.2.1 (push d.1 0) + q.2.2.2

end Fiber

abbrev RollCmd := X4 × ℝ → X4

/-- Lifted constraint. -/
def reel (s : Site) (p : ℝ) (u : Film) : RollCmd :=
  fun z => Fiber.constraint (Fiber.base s z.1) (Fiber.front p u z)

/-- Nonlinear or linearized constraint, at the given angle. -/
def play (s : Site) (c : Cue) (p : ℝ) (bg u : Film) : RollCmd :=
  if c.linear then
    fun z => fderiv ℝ (Fiber.constraint (Fiber.base s z.1)) (Fiber.front p bg z)
      (Fiber.front 0 u z)
  else reel s p u

def coeff (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (ℓ : ℝ) : RollCmd :=
  fun z => cf n (fun b => play s c (b^4) (bg b) (u b) z) ℓ

def still (C : RollCmd) : Cmd :=
  fun x => circleMean (fun θ => C (x, θ))

/-! ## Seam and sensor laws -/

/-- Spuriously recorded stress: tape minus actuator on the mean constraint. -/
def ghost (d : Settle) (c : Cue) (bg u : Film) : Fabric :=
  u.j - d.box.act (still (play d.site c d.site.K⁻¹ bg u))

variable (w : Theater) (r : Ask)

/-- The weaker sensor law, at the indicated order. -/
def Sensor (n : ℕ) (bg : Hy Film) (x : Hy (Duo Film)) : Prop :=
  ∀ (i : Bool) (k : ℕ),
    ghost w.settle r.cue bg (x i) ≲g[w.scale.sub, cdGauge k] (w.scale.a ^ evenUp n)

/-- Seam law to order n for the mean and sensor, m for the full constraint. -/
structure OK (n m : ℕ) (bg : Hist Film) (x : Hist (Duo Film)) : Prop where
  slow (i : Bool) (k : ℕ) : k < n →
    Ev (∀ ℓ y, y ∈ r.cue.brim →
      rj1 (still (coeff w.site r.cue k bg (fun b => x b i) ℓ)) y = 0)
  full (i : Bool) (k : ℕ) : k < m →
    Ev (∀ ℓ y, y ∈ r.cue.brim → ∀ θ,
      coeff w.site r.cue k bg (fun b => x b i) ℓ (y, θ) = 0)
  sensor : Sensor w r n (bg w.scale.a) (x w.scale.a)

structure Rate (n : ℕ) (bg : Hy Film) (x : Hy (Duo Film)) : Prop where
  slow (i : Bool) (y : Hy X4) : Ev (y ∈ r.cue.brim) →
    ‖rj1 (still (play w.site r.cue w.site.K⁻¹ bg (x i))) y‖ ≲[w.scale.sub] w.scale.a ^ n
  full (i : Bool) (y : Hy X4) (θ : Hy ℝ) : Ev (y ∈ r.cue.brim) →
    ‖play w.site r.cue w.site.K⁻¹ bg (x i) (y, θ)‖ ≲[w.scale.sub] w.scale.a ^ n
  sensor : Sensor w r n bg x

/-! ## Moves -/

def Fits (s : Site) (c : Cue) (n : ℕ) (bg : ℝ → Film) (x : ℝ → Duo Film) (d : ℕ) : Prop :=
  ∀ (i : Bool), ∀ y ∈ s.exterior, ∀ θ, P1 d (fun ℓ => coeff s c n bg (fun b => x b i) ℓ (y, θ))

/-- Degree in the logarithmic variable. A lower bound on the number
of samples we ask to combine by interpolation (degree d: ≥ d+1). -/
def degree (s : Site) (c : Cue) (n : ℕ) (bg : ℝ → Film) (x : ℝ → Duo Film) : ℕ :=
  sInf {d | Fits s c n bg x d}

/-- Gauge contribution of mean row. -/
def entry (s : Site) (h : Fabric) (v : Cmd) : Cmd :=
  House.lin s.mint.d s.mint.g h + v

/-- Gauge contribution of wave row (trace condition only). -/
def accent (s : Site) (v : WaveFn) (y : X4) (θ : ℝ) : X4 :=
  lorenz (s.mint.g y) (rj1 s.carrier y).2 *ᵥ deriv (fun t => v (y, t)) θ

/-- Mean-update ticket at a log sample. We lengthen the mean seam
expansion and pay for the **current** weak-sensor error. -/
structure TicketA (n : ℕ) (bg : Hist Film) (x : Hist (Duo Film)) (ℓ : ℝ)
    (h : Hy (Duo Fabric)) (v : Hy (Duo Cmd)) (j : Hy (Duo Fabric)) : Prop where
  closer (i : Bool) :
    Ev (∀ y ∈ r.cue.brim, rj1 (still (coeff w.site r.cue n bg (fun b => x b i) ℓ)) y +
      rj1 (entry w.site (h i) (v i)) y = 0)
  pay (i : Bool) (k : ℕ) :
    (ghost w.settle r.cue (bg w.scale.a) (x w.scale.a i) +
        w.scale.a ^ n • (j i - w.box.act (entry w.site (h i) (v i))))
      ≲g[w.scale.sub, cdGauge k] (w.scale.a ^ (n+2))

/-- Amplitude-update ticket at a log sample. -/
def TicketB (n : ℕ) (bg : Hist Film) (x : Hist (Duo Film)) (ℓ : ℝ)
    (v : Hy (Duo WaveFn)) : Prop :=
  Ev (∀ i, ∀ y ∈ r.cue.brim, ∀ θ, coeff w.site r.cue n bg (fun b => x b i) ℓ (y, θ) +
    accent w.site (v i) y θ = 0)

structure Player where
  rise : Settle → Cue → ℂ → ℕ → (ℝ → Film) → (ℝ → Duo Film) → ℝ → Duo Fabric →
    Duo Fabric × Duo Cmd × Duo Fabric
  cast : Site → Cue → ℕ → (ℝ → Film) → (ℝ → Duo Film) → ℝ → Duo WaveFn

/-! ## Conventions -/

variable {w r} {n n' m m' : ℕ}

lemma pow_bound (ω : Scale) (hn : n' ≤ n) :
    ω.a ^ n ≲[ω.sub] ω.a ^ n' := by
  have ha : Ev (ω.a ≤ 1) := by ugrow [ω.a_sub]
  exact .of_le (ω.a_pos.mono fun h => pow_nonneg h.le _)
    ((ha.and ω.a_pos).mono fun h => pow_le_pow_of_le_one h.2.le h.1 hn)

section

variable {bg bg' : Hy Film} {x x' : Hy (Duo Film)}

lemma Sensor.mono (h : Sensor w r n bg x) (hn : n' ≤ n) :
    Sensor w r n' bg x :=
  fun i k => (h i k).trans (pow_bound _ (by unfold evenUp; omega))

lemma Sensor.congr (h : Sensor w r n bg x)
    (e : Ev (bg = bg')) (f : Ev (x = x')) : Sensor w r n bg' x' := by
  intro i k
  refine (h i k).congr ?_
  filter_upwards [e, f] with _ e f
  rw [e, f]

lemma Rate.mono (h : Rate w r n bg x) (hn : n' ≤ n) : Rate w r n' bg x where
  slow i y hy := (h.slow i y hy).trans (pow_bound _ hn)
  full i y θ hy := (h.full i y θ hy).trans (pow_bound _ hn)
  sensor := h.sensor.mono hn

lemma Rate.copy (h : Rate w r n bg x) (i : Bool) :
    Rate w r n bg (fun _ => x i) where
  slow _ := h.slow i
  full _ := h.full i
  sensor _ := h.sensor i

lemma Rate.congr (h : Rate w r n bg x)
    (e : Ev (bg = bg')) (f : Ev (x = x')) : Rate w r n bg' x' where
  slow i y hy := by
    refine .trans (.of_ev_eq ?_) (h.slow i y hy)
    filter_upwards [e, f] with _ e f
    rw [e, f]
  full i y θ hy := by
    refine .trans (.of_ev_eq ?_) (h.full i y θ hy)
    filter_upwards [e, f] with _ e f
    rw [e, f]
  sensor := h.sensor.congr e f

end

variable {bg bg' : Hist Film} {x x' : Hist (Duo Film)} {ℓ : ℝ}

lemma OK.mono (h : OK w r n m bg x) (hn : n' ≤ n) (hm : m' ≤ m) :
    OK w r n' m' bg x where
  slow i k hk := h.slow i k (hk.trans_le hn)
  full i k hk := h.full i k (hk.trans_le hm)
  sensor := h.sensor.mono hn

lemma OK.copy (h : OK w r n m bg x) (i : Bool) :
    OK w r n m bg (fun b _ => x b i) where
  slow _ := h.slow i
  full _ := h.full i
  sensor _ := h.sensor i

lemma OK.congr (h : OK w r n m bg x)
    (e : Ev (bg = bg')) (f : Ev (x = x')) : OK w r n m bg' x' where
  slow i k hk := by
    filter_upwards [e, f, h.slow i k hk] with _ e f h
    rw [← e, ← f]
    exact h
  full i k hk := by
    filter_upwards [e, f, h.full i k hk] with _ e f h
    rw [← e, ← f]
    exact h
  sensor := h.sensor.congr (e.mono fun h => congrFun h _) (f.mono fun h => congrFun h _)

lemma TicketA.congr {h h' j j' : Hy (Duo Fabric)} {v v' : Hy (Duo Cmd)}
    (t : TicketA w r n bg x ℓ h v j)
    (eh : Ev (h = h')) (ev : Ev (v = v')) (ej : Ev (j = j')) :
    TicketA w r n bg x ℓ h' v' j' where
  closer i := by
    filter_upwards [eh, ev, t.closer i] with _ eh ev h
    rw [← eh, ← ev]
    exact h
  pay i k := by
    refine (t.pay i k).congr ?_
    filter_upwards [eh, ev, ej] with _ eh ev ej
    rw [eh, ev, ej]

lemma TicketB.congr {v v' : Hy (Duo WaveFn)} (t : TicketB w r n bg x ℓ v)
    (e : Ev (v = v')) : TicketB w r n bg x ℓ v' := by
  unfold TicketB at *
  filter_upwards [e, t] with _ e t
  rw [← e]
  exact t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

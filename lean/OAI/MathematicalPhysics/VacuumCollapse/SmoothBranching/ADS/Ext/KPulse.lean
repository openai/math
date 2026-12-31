module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Pulse transmission

Compare ADS bchirp, "Transmission through an edge".

Here is a criterion in the language of effective kernels (`K.DSL`). In the
exterior grammar argument we're building backwards from the grammar of
slower clocks. We need to retain movement operations in earlier, faster
colors when inserting a packet. The grammar we're extending already knows
how to move, but what happens to the new fields carrying the pulse?

`transmit` works on one field at a time (say, on a hot atom in a
particular wing). The field belongs to a subspace `V` given to us.
Any of the earlier moves sends it into `V`, **without having to charge
a switch**, provided it meets a test. Some features:

* The test expresses rapid oscillation, measured microscopically along
  the earlier rulings (and asks also for some probes of that speed).
* Long edges will see nonstationary phase. Short edges will expand into
  local expressions, which will keep them in `V`.
* This handles both a simple carrier and the trickier case of an
  oscillatory clock with its own fine structure. We use action by a
  clock shift and/or a character; in the shift case there's a condition
  on `V` involving convolutions.
* We don't work with the detailed phase, but just with a **speed** at
  each point so that stripping the corresponding linear motion freezes
  the field to leading order. More precisely we get analyticity on the
  desired disc.
* We can use better widths along rulings than follow from general
  joint geometry estimates, or skip rulings altogether where there's
  no interaction (`Dead`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc DSL

namespace Pulse

variable [Zoom] {α β ρ : Type} {ι : α → Type}

/-- Parameters for shifting and modulating. -/
structure Action (ι : α → Type) where
  freq : K
  vel : Clocks ι

def Action.shift {X : Type} (a : Action ι) (t : K) (z : Clocks ι × X) : Clocks ι × X :=
  (z.1 + t • a.vel, z.2)

/-- Action on sheets (or similar profiles). -/
def Action.act {X : Type} (a : Action ι) (t : K) (Y : β → Clocks ι × X → KC)
    (b : β) (z : Clocks ι × X) : KC :=
  KC.wave (a.freq * t) * Y b (a.shift t z)

/-- Generator. -/
def Action.gen {X : Type} (a : Action ι) (Y : β → Clocks ι × X → KC)
    (b : β) (z : Clocks ι × X) : KC :=
  difZ (fun t => a.act t Y b z) 0 1

def Action.conv (a : Action ι) (ψ : K → KC) (d : K) (Y : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b z => ∫ᶻ t, ψ t * a.act (d * t) Y b z

/-- Pure carrier test. -/
def Action.carrier (ι : α → Type) : Action ι := ⟨1, 0⟩

theorem Action.shift_carrier {X : Type} (t : K) (z : Clocks ι × X) :
    (Action.carrier ι).shift t z = z := by simp [Action.shift, carrier]

theorem Action.act_carrier {X : Type} (t : K) (Y : β → Clocks ι × X → KC) (b z) :
    (Action.carrier ι).act t Y b z = KC.wave t * Y b z := by
  rw [Action.act, shift_carrier, show (carrier ι).freq = 1 from rfl, one_mul]

/-- Periodic, oscillatory along the action. -/
structure Signal (a : Action ι) (Y : Sheet β ι ρ) : Prop where
  periodic (b z) : PeriodicZ (fun t => a.act t Y b z)
  mean (b z) : ∫ᶻ t, a.act t Y b z ∂unitZ = 0

/-- Stability under the action generator and convolutions (not necessarily
under the action itself). -/
structure Rotate (a : Action ι) (H : ℝ) (V : Sheet β ι ρ → Prop) : Prop where
  gen {F} : V F → V (a.gen F)
  conv {F ψ} : V F → UniformZ H ψ → (∀ t, ψ t ≠ 0 → |t| < 2) →
    ∀ d, V (a.conv ψ d F)

/-! ## Microscopic condition -/

/-- Point visited at slope `w`. -/
def site (e : Palette β ρ) (b : β) (v : ρ → K) (l : Launch K) (θ : Clocks ι) (w : K) :
    Site ι ρ :=
  (θ, v, (e.chart b v).pos ((e.warp b v).unbend (l, w)))

def light (e : Palette β ρ) (b : β) (v : ρ → K) (l : Launch K) (w : K) : K :=
  (e.chart b v).light ((e.warp b v).unbend (l, w))

/-- No interaction on this ruling. -/
def Dead (e : Palette β ρ) (Y : Sheet β ι ρ) (b : β) (v : ρ → K) (l : Launch K) : Prop :=
  ∀ n w, flare n (light e b v l w) ≠ 0 → ∀ θ, Y b (site e b v l θ w) = 0

/-- Geometry cost along one ruling. -/
structure Cheap (r : ℝ) (e : Palette β ρ) (b : β) (v : ρ → K) (l : Launch K) : Prop where
  g (w) : Hol (fun y => (e.warp b v).g (l, y)) (disc (r - e.band) w)
  light (w) : Hol (Pulse.light e b v l) (disc r w)
  guard (side w) : Hol (fun y => (e.warp b v).limit side (l, y)) (disc r w)

/-- Fast, with demodulated profile tame on the disc; or simply zero there. -/
def Beat (r s : ℝ) (u : K) (f : K → KC) : Prop :=
  (Low (-s) u ∧ Hol f (disc r 0)) ∨ ∀ δ ∈ disc r 0, f δ = 0

/-- Testing at one marker level. -/
structure Level (a : Action ι) (r s : ℝ) (e : Palette β ρ) (V : Sheet β ι ρ → Prop)
    (Y : Sheet β ι ρ) (n : ℕ) (p : β → Site ι ρ → K) : Prop where
  -- speed unaffected by the action
  lifts (b) : Lifts (p b)
  invariant (t b z) : p b (a.shift t z) = p b z
  -- dyadic probes of the speed
  probe {ζ : K → KC} {m : K} : UniformZ e.band ζ →
    (∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1 / 2) 2) → m ≠ 0 → ∀ {F}, V F →
    V (fun b z => flare n ((e.chart b z.2.1).pad z.2.2) * ζ (p b z / m) * F b z)
  -- ruling by ruling, demodulate by the speed
  test (b v l) : Dead e Y b v l ∨
    (Cheap r e b v l ∧ ∀ w, flare n (light e b v l w) ≠ 0 → ∀ θ,
      let u := p b (site e b v l θ w)
      Beat r s u (fun δ => a.act (-(u * δ)) Y b (site e b v l θ (w + δ))))

/-- Microscopic test: for each (positive) marker level, there is a speed. -/
def Micro (a : Action ι) (r s : ℝ) (e : Palette β ρ) (V : Sheet β ι ρ → Prop)
    (Y : Sheet β ι ρ) : Prop :=
  ∀ n, ∃ p, Level a r s e V Y (n+1) p

end Pulse

open Pulse

/-! ## Transmission theorem -/

class PulseTheory : Prop where
  signal_carrier : ∀ [Zoom] {α β ρ : Type} {ι : α → Type} (Y : Sheet β ι ρ),
    Signal (Action.carrier ι) Y
  rotate_carrier : ∀ [Zoom] {α β ρ : Type} {ι : α → Type}
    {V : Sheet β ι ρ → Prop} {H}, Hull.Stable V → Rotate (Action.carrier ι) H V

  cheap : ∀ [Zoom] {β ρ : Type} [Finite ρ] {q η cost r} {e : Palette β ρ},
    e.Quality q η cost → 2 * q ≤ r → q + e.band ≤ r → ∀ b v l, Cheap r e b v l

  transmit : ∀ [Zoom] {α β ρ : Type} {ι : α → Type}
    [Finite α] [∀ i, Finite (ι i)] [Finite ρ]
    {q η cost W r s} {e : Palette β ρ} {P} {V : Sheet β ι ρ → Prop}
    {a : Pulse.Action ι} {Y},
    e.Quality q η cost → BasisSet P → e.Installed W P → e.band ≤ W → Crew P V →
    V Y → Rotate a e.band V → Signal a Y →
    Micro a r s e V Y → r + e.band < s →
    ∀ {op}, op ∈ e.edges → V (op Y)

namespace Pulse
export PulseTheory (signal_carrier rotate_carrier cheap transmit)
end Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

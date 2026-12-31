module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Scroll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core.SecondTailEmitter

-- internal

/-!
# Pulse-profile insertion for focused waves

Matching leading tail of fast radiation to leading cusp. Statements
in `Pulse`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

public section
noncomputable section

open ER Veil

@[expose] section

/-- Reading a column coefficient at one tick from a plot.
The odd column coefficients vanish. -/
structure ColumnTC {c : Source.Config} (j : Job c) (b : Logbook c) (z : Tick)
    (n : ℤ) (t : ℝ) (v : ℝ × ℝ → Fin 2 → Ten ℝ) : Prop where
  reg : CAt ⊤ v 0
  tc : plotCoeff z v = j.column b z n t
  odd : Odd z.n → j.column b z n t = 0

end

namespace Pulse
open Tail Wedge
open Source (Profile)

variable {c : Source.Config} {j : Job c} (v : j.Venue) (K : Scale)

/-- Primitive profile (including k⁻¹ and aᵒʳᵈᵉʳ).
Argument φ is the evaluated phase at y=0.
n is extra primitives wanted. -/
def emit (v : j.Venue) (k' : ℝ) (n : ℕ) (u : Harp j) (φ : ScalF) : Profile := /-impl-/
  Core.pref j k' • Core.long n
    (Core.prim (Core.width v) (c.moments+n) (Core.raw v k' u φ))

@[expose] section

/-- Incidence, size and symmetry data for the matched profile. -/
structure Input (pin : Bool) (u : ℋ (Harp j)) (s : ℋ (Scroll c)) : Prop where
  harp : ∃ b : ℝ, 0 ≤ b ∧ b < j.w / 8 ∧ Harp.OK j K b u
  packed : Scroll.Packed v K s
  rhythm : Ev (Scroll.Rhythm v pin s)
  inc (t : Tone) :
    v.IncAmp K.g Set.univ ⟨j.order, !pin⟩ u s.toLogbook t (s.A t)

/-- Profile increment. -/
def msg (k' : ℝ) (n : ℕ) (u : Harp j) (s : Scroll c) :=
  emit v k' n u (s.phi (a k', 0))

def echoCol (j : Job c) (d : Chord c) (r : ℤ) (t : ℝ) (i : Fin 2) : Ten ℝ :=
  raise (d.play j) (j.now r t) t (Pi.single i 1)

/-- Cusp map with the given profile, rest of chord unchanged. -/
def signal (j : Job c) (d : Chord c) (μ : Profile) : TenF :=
  Chord.cusp (d.metric, d.slots, μ) j

/-- Mismatch. For an unpinned beam the target profile has a `y` factor. -/
def flash (v : j.Venue) (pin : Bool) (k' : ℝ) (n : ℕ) (u : Harp j) (s : Scroll c)
    (d : ℝ × ℝ → Chord c) (z : ℝ × Pt) : Ten ℝ :=
  let p := (a k', z.1)
  k'⁻¹ • s.V p (k' * s.phi p z.2) z.2 -
    signal j (d p) ((if pin then (1:ℝ) else z.1) • msg v k' n u s) z.2

def input (j : Job c) (d : Chord c) (t : ℝ) : Ten ℝ × Source.Slots c :=
  let p := d.play j
  (p.g (p.ray t), p.slots t)

/-- Hypotheses on the chord plot for comparison. Its echoes match those of the formal
record at the level of Taylor coefficients; smooth data along the source. -/
structure Path (j : Job c) (K : Scale) (s : ℋ (Scroll c)) (d : ℋ (ℝ × ℝ → Chord c)) : Prop where
  tc (z : Tick) : Ev (∀ r t, ColumnTC j s.toLogbook z r t (fun p => echoCol j (d p) r t))
  sym (t b : ℋ ℝ) (_ : Ev (|b| ≤ a K.val)) :
    K.g.Sym ⊤ (fun z : (ℝ × ℝ) × ℝ => input j (d z.1) z.2) ((b, 0), t) 1 1
  safe (t b : ℋ ℝ) (_ : Ev (|b| ≤ a K.val)) :
    ordinary.Safe {z | Temporal (unpack z.1) ∧ z.2.pose.Valid}
      (input j (d (b, 0)) t)
  jacobian (x : ℋ Pt) (_ : ordinary.Dom (X.tail x) 1)
      (b : ℋ ℝ) (_ : Ev (|b| ≤ a K.val)) :
    K.g.Sym ⊤ (fun z : (ℝ × ℝ) × Pt => jac ((d z.1).play j).phi z.2) ((b, 0), x) 1 1

structure Regular (j : Job c) (v : j.Venue) (K : Scale) (μ : ℋ Profile) : Prop where
  valid : Ev (Source.Valid μ)
  support : Ev (tsupport μ ⊆ ⋃ i, v.patch i (32*j.w))
  sym (x : ℋ (X 3)) : K.g.Sym ⊤ μ x (fun _ => K.val) (a K.val ^ j.order)

end

end Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

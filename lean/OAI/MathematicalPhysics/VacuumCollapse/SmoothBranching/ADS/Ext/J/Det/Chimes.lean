module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetPatterns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSpectrum

/-!
# Chimes: stationary phase sums and Latin-square readout

ADS, "Distinguishing the collisions in one circuit" (including
"Sampling on a level cube"), "Recovering the test from the
measurements."

The events are distinguished by their mixed chirps when varying
the oscillator levels on cubes. We use this to achieve
noncancellation (during layout) and then for readout of probes.

This module gives the interface:

* scores for the layout procedures (pitch relative to a given
  local site);
* `ping`, leading phase sum at a score; simultaneous sounding
  lemma;
* Latin squares, to clear nuisances which can be arbitrary functions
  of the level of a single leg;
* readout with a Latin square of scores: if we have a small sum of
  **ratios** across it, infer a small signed sum of responses at
  **individual** events on the square.

Importantly, we can prepare layout at the level of scores, without
exact lattice/gap conditions or even exact balance. In this
application the price estimates with small decimal exponents are more
than sufficient. Readout is used after larger amplification or
normalization steps, but compares only leading responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable {N : ℕ}

section Latin

/-! A Latin square.

The five symbols are the principal legs. Place 25 variables in a
five by five square, so each row or column has each leg exactly
once. Regard this as ten experiments with signs + (rows) and −
(columns). For instance, varying oscillator levels with this
pattern, an additive nuisance in the levels, summed with the signs,
drops out. Also each pair of variables occurs together at most once:
this is important for distinguishing mixed chirps.
-/

/-- Index the cells by leg and row. -/
abbrev Cell := Fin 5 × Fin 5

/-- Row (false) or column (true). -/
abbrev Line := Bool × Fin 5

def Line.cell (l : Line) (i : Fin 5) : Cell :=
  (i, if l.1 then l.2 + i else l.2)

def alternating {F : Type} [AddCommGroup F] (f : Line → F) : F :=
  ∑ i : Fin 5, f (false, i) - ∑ i : Fin 5, f (true, i)

end Latin

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Scores -/

/-- The macroscopic data of a single reed. In local-plane use,
adjust B for the local pitch origin before applying this. -/
def asLeg (s : Stage) (r : Reed) : Leg K :=
  ((r.q / s.n, r.B / r.q, r.spin), (r.level + 1/2) / |r.q|)

/-- Word data (not recording rotation index or detuning). -/
abbrev Score (N : ℕ) := Quire N → Reed

/-- Chirp displacement lattice: multiples of Q (denominator of
the detuned rational), within √n. -/
def Step (s : Stage) (v : K) : Prop := IntK (v / s.Q) ∧ |v| ≤ s.n.sqrt

namespace Score

def shape (a : Score N) (s : Stage) : Shape K N :=
  fun i => asLeg s (a i)

/-- Chirp the principal legs. -/
def chirp (a : Score N) (u : Fin 5 → K) : Score N
  | .inl i => a (.inl i) + (0, 0, u i)
  | .inr i => a (.inr i)

variable [Stencil]

/-- Playable score: shadow a template; actual discrete spins and
levels. -/
def Playable (a : Score N) (s : Stage) : Prop :=
  (∀ i, (a i).Valid) ∧ ∃ w, Template s.model w ∧ Shadows (a.shape s) w

/-- Playable at this cut. -/
structure Plays (a : Score N) (s : Stage) (c : K) : Prop where
  playable : a.Playable s
  cut : ∃ w z, Shadows (a.shape s) w ∧ Shadows c z ∧ Cut s.model w z

end Score

/-! ## Ray response -/

/-- Ray primitive (cf. ADS, "Variation of the symbol at an event").
Arguments ((X,s), y, V). -/
abbrev Response := (K × K) × K × K → KC

/-- Total multiplier at an event (removed common i and n). -/
def strike (R : Response) (w : Shape K N) (e : Event K N) : KC :=
  ∑ i : Quire N, (w i).q • R (e.1, (w i).y, e.V i)

/-- Sufficient small growth and slow variation for the chirp
arguments. -/
structure Gentle (s : Stage) (R : Response) : Prop where
  hol (z) : Limited z → Hol R (disc (s.ny 0.0001) z)
  price (z) : Limited z → Price (s.ny (-0.0001)) (R z)

/-! ## API -/

/-- Sum of leading event contributions, and sum with a ray response
multiplier. -/
class Chime where
  ping [Zoom] (s : Stage) {N : ℕ} (a : Score N) (c : K) : KC
  echo [Zoom] (s : Stage) (R : Response) {N : ℕ} (a : Score N) (c : K) : KC

export Chime (ping echo)

variable [Stencil] [Chime]

/-- Noncancellation condition on a score. -/
def Score.Sounded (a : Score N) (s : Stage) : Prop :=
  ∃ c, a.Plays s c ∧ Low (s.ny 0.0001) (ping s a c)

def ratio (s : Stage) (R : Response) (a : Score N) (c : K) :=
  echo s R a c / ping s a c

structure ChimeKit (s : Stage) : Prop where
  /-- Liftable on the playable locus. -/
  ping_lifts (N : ℕ) :
    LiftsOn (fun z : Score N × K => ping s z.1 z.2) { z | z.1.Plays s z.2 }
  ping_price {N : ℕ} {a : Score N} {c : K} :
    a.Plays s c → Limited (ping s a c)
  /-- Stability under tiny tweaks of score data (same cut). -/
  ping_close {N : ℕ} {a b : Score N} {c : K} :
    a.Plays s c → b.Plays s c → Price (s.ny 2) (a-b) →
    Price (s.ny 0.1) (ping s a c - ping s b c)
  echo_price {R : Response} {N : ℕ} {a : Score N} {c : K} :
    Gentle s R → a.Plays s c → Price (s.ny (-0.0001)) (echo s R a c)
  echo_close {R : Response} {N : ℕ} {a b : Score N} {c : K} :
    Gentle s R → a.Plays s c → b.Plays s c → Price (s.ny 2) (a-b) →
    Price (s.ny 0.1) (echo s R a c - echo s R b c)
  /-- Simultaneous noncancellation. Each word uses distinct chirp
  variables for its principal legs; the variables can be shared
  arbitrarily across words. -/
  sound {ι J : Type} [Finite ι] [Finite J] {n : ι → ℕ}
      (a : ∀ i, Score (n i)) (c : ι → K) (idx : ι → Fin 5 → J) :
    (∀ i, (a i).Plays s (c i)) → (∀ i, Function.Injective (idx i)) →
    ∃ u : J → K, (∀ j, Step s (u j)) ∧
      ∀ i, Low 0 (ping s ((a i).chirp (u ∘ idx i)) (c i))
  /-- Latin readout. On the chirp cube we know a bound on a
  signed sum of ratios; only need it on good samples (pings not
  small at either the target cuts or given auxiliary cuts). Infer
  the signed sum estimate for the individual event multipliers.

  The shape `w` can be the ideal balanced shape; `a` is score
  data before chirping and needn't be precisely balanced. Only
  needs a mild proximity (we don't compare phases between `w`
  and `a`). The selected events `e` are at `w` and shadow targets,
  on the lift with cuts `c`. -/
  latin {R : Response} {N : ℕ}
      (a : Line → Score N) (c d : Line → K)
      (w : Line → Shape K N) (e : Line → Event K N) :
    Gentle s R →
    (∀ l, (a l).Plays s (c l)) →
    (∀ l, (a l).Plays s (d l)) →
    (∀ l, Price (s.ny 0.1) ((a l).shape s - w l)) →
    (∀ l, s.dome.Hit (w l) (e l)) →
    (∀ l, ∃ w' e', Target s.model w' e' ∧ Shadows (w l) w' ∧ Shadows (e l) e') →
    (∀ l, c l < (e l).s ∧ (e l).s < c l + 2 * K.pi) →
    (∀ u : Cell → K, (∀ j, Step s (u j)) →
      let b := fun l => (a l).chirp (u ∘ l.cell)
      (∀ l, Low 0 (ping s (b l) (c l))) →
      (∀ l, Low 0 (ping s (b l) (d l))) →
      Price (s.ny 0.02) (alternating (fun l => ratio s R (b l) (c l)))) →
    Price (s.ny 0.02) (alternating (fun l => strike R (w l) (e l)))

class ChimeLaw : Prop where
  kit [Zoom] {s : Stage} : s.Valid → ChimeKit s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

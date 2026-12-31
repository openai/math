module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Echo
public import OAI.MathematicalPhysics.NewtonianGravity.MainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Recedes
public import OAI.MathematicalPhysics.NewtonianGravity.Level

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Clock readings -/

variable {r n d : ℕ}

/-- Increment on block `j`. -/
def step (S : ℕ → ℝ) (j : ℕ) : ℝ := S (j+1) - S j

def weight (b : ℝ) (S : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 ^ (-b * S j)

def spanD (b : ℝ) (S : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 ^ (b * (j - 2 * S j) / 3)

/-- Minimal model assumptions for growth analysis. -/
structure Model (b : ℝ) (S : ℕ → ℝ) : Prop where
  pos : 0 < b
  zero : S 0 = 0
  steps : ∃ a u : ℝ, -1 < a ∧ u < 1/2 ∧ ∀ j, step S j ∈ Icc a u

/-- All blocks read as specified by the model. No requirement that the times
exhaust the solution: this will follow. Times are outward from launch; we
allow negative readings, for convenience with time shifts. -/
structure Reads (m : Mass (Fin n)) (s : Side) (x : Phase (Fin n) d)
    (b : ℝ) (S t : ℕ → ℝ) : Prop extends Model b S where
  times : ∀ j, s.time (t j) ∈ (m.vf d).times x
  lower : ∃ c, 0 < c ∧ ∀ j, c * weight b S j ≤ step t j
  upper : ∃ C, 0 < C ∧ ∀ j, step t j ≤ C * weight b S j
  diam : ∃ C, 0 < C ∧ ∀ j, ∀ u ∈ Icc (t j) (t (j+1)),
    m.endDiam s x u ∈ Icc (spanD b S j / C) (C * spanD b S j)

/-- The model comes from a palette. -/
def slope (p : Palette r) (e : Fin (r+1)) : ℝ :=
  3 * (p.θ e : ℝ) - 1

def height (p : Palette r) (e : ℕ → Fin (r+1)) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, slope p (e i)

/-- Refined duration formula with summable relative errors. -/
def Precise {ι : Type} (b : ℝ) (S t : ℕ → ℝ) (e : ℕ → ι) : Prop :=
  ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧
    Summable (fun j => step t j / weight b S j - u (e j))

/-! ### Construction interface -/

/-- A request for projections at finitely many observations, with a set of
acceptable values containing annuli of arbitrarily large ratio. -/
structure Probe (d : ℕ) where
  times : Finset ℝ
  dirs : Finset (V d)
  band : Set ℝ
  bound : ℝ
  bound_pos : 0 < bound
  short : ∀ t ∈ times, |t| ≤ bound
  nonzero : ∀ e ∈ dirs, e ≠ 0
  wide : ∀ C : ℝ, 1 < C → ∃ᶠ H in atTop, ∀ z, |z| ∈ Icc H (C * H) → z ∈ band

structure Probe.Hits (p : Probe d) (m : Mass (Fin n)) (x : Phase (Fin n) d) : Prop where
  normal : m.Normal .past x
  times : Icc (-p.bound) p.bound ⊆ (m.vf d).times x
  readings : ∀ t ∈ p.times, ∀ e ∈ p.dirs, ∀ i, ∀ v : ℝ, |v| ≤ p.bound →
    ⟪e, ((m.vf d).flow t x).1 i⟫ + v ∈ p.band ∧
    ⟪e, ((m.vf d).flow t x).2 i⟫ + v ∈ p.band

/-- Compact uniform volume on regular centered joints. The property `P z c x`
may depend on the scalar input `z`, uniform witness `c > 0` and launch `x`.
We only state a lower bound on outer measure. -/
def CompactVolume (m : Mass (Fin n)) (G : Set ℝ)
    (P : ℝ → ℝ → Phase (Fin n) d → Prop) : Prop :=
  ∀ (p : Probe d) (B : ℝ), ∃ c v : ℝ, 0 < c ∧ 0 < v ∧
    ∃ K, IsCompact K ∧ K ⊆ m.goodCenter d ∧
      ∀ (E : ℝ) (J : Biv d), ‖(E, J)‖ ≤ B → 1 ≤ |E| * ‖J‖ ^ 2 → centeredInput E J ∈ G →
        ENNReal.ofReal v ≤ m.vol (.joint E J) {x | x ∈ K ∧ p.Hits m x ∧ P (centeredInput E J) c x}

/-- A clock with time anchor and lower constant `c`. -/
def Anchored (m : Mass (Fin n)) (s : Side) (x : Phase (Fin n) d)
    (b : ℝ) (S : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ t, Reads m s x b S t ∧ 0 ≤ t 0 ∧
    ∀ j, c * weight b S j ≤ step t j

def Window (W : Set ℝ) : Prop :=
  W ⊆ Ioi 0 ∧ MeasurableSet W ∧ 0 < volume W

/-- Infinite volume including lifetime windows and enhanced recession.
Ends not designated `through` are normal. -/
def InfiniteVolume (m : Mass (Fin n)) (ε E : ℝ) (J : Biv d) (through : Side → Prop)
    (P : Side → Phase (Fin n) d → Prop) : Prop :=
  ∀ W : Side → Set ℝ, (∀ s, Window (W s)) →
    m.vol (.joint E J) {x | ∃ ij, ∀ s,
      (through s → P s x ∧ Recedes m s ε ij x) ∧
      (¬through s → m.Normal s x) ∧
      ((m.vf d).life s x ≠ ⊤ → ((m.vf d).life s x).toReal ∈ W s)} = ⊤

/-- Uniform bound over faithful suffixes having summable clock (vacuous
for nonsummable: the real `tsum` is then zero). -/
def Budget (m : Mass (Fin n)) (z b : ℝ) (S : Ghost → ℕ → ℝ) : Prop :=
  ∃ B, ∀ τ, Echo.Faithful m z τ → ∑' j, weight b (S τ) j ≤ B

/-- Construction output once bit step and lookahead parameter are chosen. -/
structure Produces (m : Mass (Fin n)) (d : ℕ) (ε : ℝ) (p : Palette r) (b I : ℕ) : Prop where
  compact : ∀ (G : Set ℝ) (e : ℝ → Ghost → ℕ → Fin (r+1)), Chat m G e I →
    CompactVolume (d := d) m G (fun z c x => ∃ τ, Echo.Faithful m z τ ∧
      Anchored m .future x b (height p (e z τ)) c)
  infinite : ∀ (E : ℝ) (J : Biv d) (through : Side → Prop)
    (e : Side → Ghost → ℕ → Fin (r+1)),
    (∀ s, Chat m {centeredInput E J} (fun _ => e s) I) →
    (∀ s, Budget m (centeredInput E J) b (fun τ => height p (e s τ))) →
    InfiniteVolume m ε E J through (fun s x => ∃ τ, Echo.Faithful m (centeredInput E J) τ ∧
      ∃ t, Reads m s x b (height p (e s τ)) t ∧ Precise b (height p (e s τ)) t (e s τ))

/-- Convenient choice of center velocity scaling for lifetime targeting. -/
def CenterOK (p : Palette r) : Prop :=
  p.θ p.central = 1/3 ∧ (∀ s, 0 < slope p (p.start s)) ∨
  p.θ p.central < 1/3 ∧ ∀ i, p.θ i ≤ 1/3

/-- Positive-volume construction interface. -/
def PaletteBlocks : Prop :=
  ∀ {n d} (m : Mass (Fin n)), 5 ≤ n → d = 2 ∨ d = 3 → m.Pos → m.total = 1 →
  ∀ ε ∈ Ioo (0:ℝ) 1, ∀ {r} (p : Palette r), p.Good n d → CenterOK p →
  ∃ b I, 0 < b ∧ Produces m d ε p b I

/-! ### Slopes and powers -/

/-- Admissible slopes `3/p − 1`. -/
def slopes (n d : ℕ) : Set ℝ :=
  {x | -1 < x ∧ x < 1/2 ∧ 0 < surplus n d ((1 + x) / 3)}

/-- Reciprocal, infinite at zero (and totalized to the left). -/
def recip (x : ℝ) : EReal :=
  (((ENNReal.ofReal x)⁻¹ : ℝ≥0∞) : EReal)

/-- Powers by a model reciprocal sequence. -/
def PowerPair (m : Mass (Fin n)) (s : Side) (x : Phase (Fin n) d) (u : ℕ → ℝ) : Prop :=
  m.lowerPower s x = recip (limsup u atTop) ∧ m.upperPower s x = recip (liminf u atTop)

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.StringAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeriesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Organ

/-!
# Local disc criteria
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common Filter

noncomputable instance : Cord := exists_tuned.choose

theorem tuned : Tuned := exists_tuned.choose_spec

variable (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]

/-- The fixed seed sections along a disc, centered at 0, in frame σ:
θ is exactly (δX)² and τ is δX times a series with invertible
constant coefficient. -/
structure Bud where
  δ : K
  ne : δ ≠ 0
  r : ℝ
  wide : 1 < r
  frame : (L K).Total (algebraMap K (DiskSeries K r))
  sigma : frame.coord (σ K) = 1
  theta : frame.read (θ K) = (δ • DiskSeries.X)^2
  u : DiskSeries K r
  tau : frame.read (τ K) = (δ • DiskSeries.X) * u
  lead : u.val.constantCoeff ≠ 0
  put : K → T K
  eval (t : K) (ht : ‖t‖ ≤ 1) :
    (E K).mapPts (DiskSeries.eval t (ht.trans_lt wide)) frame.point = put t
  put_zero : put 0 = 0

variable {K}

namespace Bud

variable (D : Bud K)

/-- Away from the singularity, by size. -/
def Cold (b : ℝ) (x : T K) : Prop :=
  ‖D.δ‖^2 ≤ b * g x

structure Grows (b : ℝ) : Prop where
  one_lt : 1 < b
  small : ‖D.δ‖ ≤ 1
  coeff (i) : ‖D.u.val.coeff i‖ ≤ b
  lead_low : b⁻¹ ≤ ‖D.u.val.constantCoeff‖
  unit (t : K) (ht : ‖t‖ ≤ 1) :
    b⁻¹ ≤ ‖DiskSeries.eval t (ht.trans_lt D.wide) D.u‖
  cover (x : T K) (h : ¬ D.Cold b x) : ∃ t, ‖t‖ ≤ 1 ∧ D.put t = x

variable (M : Dyad) (b : ℝ)

/-- A well-priced disc for spacing m, in a local field venue. -/
structure Disc : Prop extends D.Grows b where
  cap : Cap K b
  extra : IsUltrametricDist K ∨ 4 ≤ b
  shell (t : K) (ht : ‖t‖ ≤ 1) :
    stamp (D.put t) ^ (M.m^2) ∈ Set.Icc b⁻¹ b
  edge (t : K) (ht : ‖t‖ = 1) : D.Cold b (D.put t)
  apart (t : K) (ht : ‖t‖ ≤ 1) (h : T K) (hh : M.m • h = 0) (hne : h ≠ 0) :
    D.Cold b (D.put t + h)
  half (t : K) (ht : ‖t‖ = 1) (h : T K) (hh : (2:ℕ) • h = 0) :
    b⁻¹ ≤ g ((M.m / 2) • D.put t + h)

end Bud

/-- In the complex venue we further keep track of the radius in Betti coordinates. -/
structure Bud.Draft (D : Bud ℂ) (M : Dyad) (b : ℝ) : Prop extends D.Disc M b where
  lower : b⁻¹ ≤ M.m * ‖D.δ‖
  rad_lo (t : ℂ) (ht : ‖t‖ ≤ 1) : ‖t‖ ≤ b * (M.m * rad (D.put t))
  rad_hi (t : ℂ) (ht : ‖t‖ ≤ 1) : M.m * rad (D.put t) ≤ b * ‖t‖

def Polar : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ x : T ℂ,
    (rad x)^2 ≤ b * g x ∧ g x ≤ b * (rad x)^2 ∧
    rad x ≤ b * max (g x) (sz (τ ℂ) x)

def Basalt : Prop :=
  ∃ (b r : ℝ) (p : ℂ → T ℂ), 0 < r ∧
    ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ ≤ r →
      ∃ D : Bud ℂ, D.δ = δ ∧ D.Grows b ∧
        ∀ t, ‖t‖ ≤ 1 → D.put t = p (δ * t)

/-- Reed goal; for good primes we can take b arbitrarily close to 1,
for a fixed prime a fixed b (times a polynomial in m for p=2). -/
structure Reeds : Prop where
  basalt : Basalt
  cheap : ∀ᶠ p in cofinite, ∀ b, 1 < b → ∀ M,
    ∃ D : Bud (Cp p), D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖

  fixed (p : Nat.Primes) (hp : p.val ≠ 2) :
    ∃ b, 1 < b ∧ ∀ M, ∃ D : Bud (Cp p), D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖
  two (p : Nat.Primes) (hp : p.val = 2) :
    ∃ (B : ℝ) (a : ℕ), 1 < B ∧ ∀ M : Dyad,
      let b := B * M.m^a
      ∃ D : Bud (Cp p), D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖

/-- Air goal, from Basalt. -/
def Airborne : Prop :=
  Polar ∧ ∃ b : ℝ, 4 ≤ b ∧ ∀ M, ∃ D : Bud ℂ, D.Draft M b

/-! ## Stable profiles -/

variable {M : Dyad} {I : Type}

namespace Grid

/-- The product whose logarithmic potential controls the Pad construction. -/
def cloud [Fintype I] (R : Grid M K I) (w : I → ℕ) (x : T K) : ℝ :=
  ∏ j, g (x - R.p j) ^ w j

def Far (R : Grid M K I) (D : Bud K) (b : ℝ) (x : T K) : Prop :=
  ∀ j, D.Cold b (x - R.p j)

variable [Fintype I]

/-- The depths are twice these weights. Require exact total degree,
bounded multiples of the nominal depth, spacing-compatible divisibility,
and the crucial potential bound, comparing cloud values at points
away from all singularities with those around the rims of the discs. -/
structure Stable (R : Grid M K I) (D : Bud K) (b C : ℝ) (S : ℕ)
    (w : I → ℕ) : Prop where
  total : ∑ i, w i = M.m^2 * S
  bound (i) : w i ≤ 4*S
  dvd (i) : M.m^2 ∣ w i
  osc (x) (hx : R.Far D b x) (i) (t : K) (ht : ‖t‖ = 1) :
    R.cloud w x ≤ C^S * R.cloud w (D.put t + R.p i)

/-- The rim-friendly perturbation guarantee for a family of selectors. -/
def Plays (R : Grid M K I) (D : Bud K) (b C : ℝ) (F : Set (Set I)) : Prop :=
  ∀ A ∈ F, ∀ S r t : ℕ,
    M.m^2 ∣ S → r+t = 2*S → M.m^2 ∣ r → M.m^2 ∣ t →
      ∀ w, (∀ i ∈ A, w i = r) → (∀ i ∉ A, w i = t) → R.Stable D b C S w

end Grid

/-- Each singleton is cheaply isolate-able (taking eight intersections with
family members; one can always repeat some). -/
def Separates (F : Set (Set I)) : Prop :=
  ∀ i : I, ∃ A : Fin 8 → Set I, (∀ j, A j ∈ F) ∧ (⋂ j, A j) = {i}

/-- Halo goal at a grid. -/
structure Grid.Halo [Fintype I] (R : Grid M K I) : Prop where
  uniform (D : Bud K) {b} (h : D.Disc M b) (S : ℕ) (dvd : M.m^2 ∣ S) :
    R.Stable D b (b^64) S (fun _ => S)
  peak (D : Bud K) {b} (h : D.Disc M b) (S : ℕ) (dvd : M.m^2 ∣ S) (i : I) :
    ∃ w, R.Stable D b (b^64) S w ∧ w i = 4*S

/-- Halo goal. -/
def Haloes : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
    {M} {I} [Fintype I] (R : Grid M K I), R.Halo

/-- Heat goal from Haloes and Polar. -/
def Heated : Prop :=
  ∀ b : ℝ, 4 ≤ b → ∃ C, b ≤ C ∧
    ∀ {M} (D : Bud ℂ), D.Draft M b →
      ∀ {I} [Fintype I] (R : Grid M ℂ I), ∃ F, Separates F ∧ R.Plays D b C F

abbrev Work (M : Dyad) (K : Type) [Field K] [Algebra ℚ K] (S : ℕ) :=
  V K (M.m^2 * S)

/-- A stable profile yields principal-part interpolation:
at a selected grid point, match an input section through any requested
length less than the depth (only the very last coefficient can be
lost). Vanish at all other points through their full depth.
The estimate is in terms of the input's size on a disc around the point;
using a smaller radius also works and costs the inverse ratio to the jet length. -/
def Grid.Parts (R : Grid M K I) (D : Bud K) (C' : ℝ) (S : ℕ) (w : I → ℕ) : Prop :=
  ∀ i (L : ℕ), L < 2*w i →
    ∃ f : Work M K S →ₗ[K] Work M K S,
      (∀ s, (L:ℕ∞) ≤ (s - f s).order (R.p i)) ∧
      (∀ s j, j ≠ i → ((2 * w j : ℕ):ℕ∞) ≤ (f s).order (R.p j)) ∧
      ∀ s (q : K), 0 < ‖q‖ → ‖q‖ ≤ 1 → ∀ A : ℝ, 0 ≤ A →
        (∀ t, ‖t‖ ≤ ‖q‖ → sz s (D.put t + R.p i) ≤ A) →
        Bnd (f s) (C'^S * A / ‖q‖^L)

/-- Pad goal. -/
def Padded : Prop :=
  ∃ a : ℕ,
    ∀ {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
      {M} {D : Bud K} {b C}, D.Disc M b → b ≤ C →
      ∀ {I} [Fintype I] (R : Grid M K I),
        ∀ᶠ S in atTop, ∀ w, R.Stable D b C S w → R.Parts D (C^a) S w

/-! ## Crossing between the pencil and the metric geometry -/

namespace Pipe

/-- One power S and one local venue at a time:
the identification of pencil sections with metric sections,
its condition number and compatibility with *all* points. -/
structure Lens (g : Pipe M) (e : Ω →+* K) (b : ℝ) (S : ℕ) where
  view : (g.P.HMon S → K) ≃ₗ[K] Work M K S
  forward (f) : Bnd (view f) ((b^4)^S * ‖f‖)
  back {f C} : Bnd (view f) C → ‖f‖ ≤ (b^4)^S * C
  order (x : T Ω) (n : ℕ) (f) :
    (n:ℕ∞) ≤ (view f).order (liftT e x) ↔
      ((g.P.taylor (g.pts x) S n).map e).mulVec f = 0

structure Keyed (g : Pipe M) : Prop where
  lens {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
    (e : Ω →+* K) {b} : 1 < b → Cap K b →
      ∀ᶠ S in atTop, Nonempty (g.Lens e b S)

end Pipe

/-- One-point jet filling from analytic suppression. -/
def Pipe.Echo (g : Pipe M) (D : Bud ℂ) (b c : ℝ)
    (e : Ω →+* ℂ) (R : Grid M Ω I) (u : ℚ) (k : ℕ) : Prop :=
  ∀ (l : g.Lens e b (g.S u k)) (i : I) (f)
    (s : ℝ) (_ : s ≤ 3*u)
    (r : ℝ) (_ : 0 < r) (_ : r ≤ 1)
    (A : ℝ) (_ : 0 ≤ A),
    (∀ t, ‖t‖ ≤ r → sz (l.view f) (D.put t + (R.map e).p i) ≤ A) →
    ∃ w, ‖w‖ ≤ Real.exp (k * u * c) * A / r ^ ⌊k * s⌋₊ ∧
      Masks.JetZero g.P (M.width u) e k (g.pts (R.p i)) s (f - w)

/-- The correction claim from Padded and Haloes (Peal goal).
Any lens, for each sufficiently large factorial scale, is automatically
echoing. The threshold is not uniform in the grids (we'll only need
this for finitely many grids at a time). -/
def Echoes : Prop :=
  ∀ b : ℝ, 4 ≤ b →
    ∃ c : ℝ, 0 < c ∧
      ∀ {M} (D : Bud ℂ) (_ : D.Draft M b) (g : Pipe M)
        (e : Ω →+* ℂ) {I} [Fintype I] (R : Grid M Ω I) {u}, 0 < u →
        ∀ᶠ n in atTop, g.Echo D b c e R u (Nat.factorial n)

/-- Cue goal from Airborne and Echoes. -/
def Cued : Prop :=
  ∃ C, 0 < C ∧ ∀ {M} (g : Pipe M), g.Keyed → Couples g C

/-- Move goal from Airborne and Echoes. -/
def Mobile : Prop :=
  ∀ᶠ N in atTop, ∀ {M} (g : Pipe M), g.Keyed → Tracks g N

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

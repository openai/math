module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print

/-!
# The physical dictionary: demand matching contract

bchirp: physical response; F B5. Here we isolate the last step
of that response. In a boosted picture the metric is very close
to its plane limit, on fields of large transverse width. We assume
we can write certain stresses (the "transaction" and "iso"
columns) to leading order. `ActorTheory.solve` allows one to
combine them and neutral metric variations to write arbitrary
stress to high accuracy, subject only to the divergence.

## Vocabulary

* `Site`: `ι × K`, where `ι` is arbitrary (e.g., launch position,
  offset and external parameters). The K coordinate represents
  one ruling variable `s`. Work on `D` in this space.
* An accent is a complex command; an accent-matrix a matrix field (such
  as a density) on the same space. No reality requirements.
* `hop`: boosted chart at each site. We compare in these coordinates
  only; commands themselves need just calculus in s.
* `P` is a waveform predicate carrying a budget index. The data
  let us ask for responses when commanding fields in this class,
  while spending budget.
* The aperture `U` contains the accuracy target; within it the
  clean region `W` tells where we need compatibility. The sets
  can shrink slowly in step with Picard iteration.
* `Can` represents the bank of actual demands written. Thus callers
  can carry along implementation witnesses and just have to show
  they can add these payments.

All index order (U,Y₁,Y₂,s), as in `SW.Rosen`. The stress score
is S = m T m with m the plane metric and T an actual density
(EE convention, boost and scale already applied).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

namespace Actor

variable [Zoom] {ι : Type}

abbrev Site (ι : Type) := ι × K
abbrev Accent (ι : Type) := Site ι → KC
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) KC
abbrev AccentMat (ι : Type) := Site ι → Mat 4

/-- Ruling derivative. -/
def dot (f : Accent ι) : Accent ι :=
  fun x => difZ (fun s => f (x.1, s)) x.2 1

/-- Screen index in the four-frame. -/
def y (i : Fin 2) : Fin 4 := i.succ.castSucc

/-- Point on boosted axis. -/
def axis (s : K) : Fin 4 → K := ![0,0,0,s]

abbrev SymmOn {n : ℕ} (f : Site ι → Mat n) (U : Set (Site ι)) : Prop :=
  ∀ x ∈ U, (f x).IsSymm

abbrev StillOn (f : Accent ι) (U : Set (Site ι)) : Prop :=
  ∀ x ∈ U, dot f x = 0

/-- Call parameters. -/
structure Stage (ι : Type) where
  -- width, gain per iteration, stress fee, hard wage
  w : ℝ
  gain : ℝ
  b : ℝ
  N : ℝ
  -- initial level, iterations
  p₀ : ℝ
  n : ℕ
  -- geometry
  hop : Site ι → (Fin 4 → K) → Site ι
  g : AccentMat ι
  μ : Accent ι
  Λ : KC
  γ : Site ι → Mat 2
  G : Site ι → Mat 2
  ν : Accent ι
  Q : Site ι → Mat 2
  D : Set (Site ι)
  U : ℕ → Set (Site ι)
  W : ℕ → Set (Site ι)
  cutU : ℕ → Accent ι
  cutW : ℕ → Accent ι
  -- commands
  P : ℕ → Accent ι → Prop
  take : Accent ι → Accent ι
  Can : ℕ → AccentMat ι → Prop

namespace Stage

variable (a : Stage ι)

def level (j : ℕ) : ℝ := a.p₀ + j * a.gain

def hard : ℝ := a.level a.n + 4*a.N

def floor : ℝ := a.p₀ - 8*a.N

def steps : ℕ := 3 * a.n

def width (i : Fin 4) : ℝ := if i = 3 then a.w else -(1000*a.N)

/-- Slots needed around each site. -/
def rect (x : Site ι) : Set (Fin 4 → K) :=
  box a.width (axis x.2)

def Wide {X : Type} [Arcs X] (f : Site ι → X) : Prop :=
  ∀ x ∈ a.D, Hol (fun z => f (a.hop x z)) (a.rect x)

def Stable (V : Set (Site ι)) : Prop :=
  ∀ x ∈ V, Set.MapsTo (a.hop x) (a.rect x) V

/-- Model metric. -/
def m : AccentMat ι :=
  fun x => SW.Rosen.metric (a.γ x)

def stress (T : AccentMat ι) : AccentMat ι :=
  fun x => a.m x * T x * a.m x

def trace (T : AccentMat ι) : Accent ι :=
  fun x => EE.pair (a.m x) (T x)

/-- Screen observation, _after_ ruling differentiation. -/
def turn (T : AccentMat ι) (x : Site ι) : Mat 2 :=
  Matrix.of fun i j => dot (fun z => a.stress T z (y i) (y j)) x

def tilt (v : Fin 2 → KC) (T : AccentMat ι) (x : Site ι) : Mat 2 :=
  Matrix.of fun i j => a.stress T x (y i) (y j) - v j * a.stress T x (y i) 0

def mom (v : Fin 2 → KC) (x : Site ι) : Fin 4 → KC :=
  SW.Rosen.mom (a.G x) v 1

def divergence (T : AccentMat ι) (x : Site ι) : Fin 4 → KC :=
  EE.Spot.divDen (a.g ∘ a.hop x) (T ∘ a.hop x) (axis x.2)

def density (x : Site ι) : Mat 4 :=
  EE.Spot.density a.Λ (a.μ ∘ a.hop x) (a.g ∘ a.hop x) (axis x.2)

/-- `T` is the response to a metric column, with the identity
holding through the neighborhood (so the divergence is valid). -/
def Lin (h T : AccentMat ι) (x : Site ι) : Prop :=
  T ∘ a.hop x =ᶠ[nhdsZ (axis x.2)]
    EE.Spot.linDensity a.Λ (a.μ ∘ a.hop x) (a.g ∘ a.hop x) (h ∘ a.hop x)

abbrev PMat {n : ℕ} (k : ℕ) (f : Site ι → Mat n) : Prop :=
  ∀ i j, a.P k (fun x => f x i j)

abbrev Acts (c : Accent ι) : Prop :=
  ∀ ⦃k⦄, k ≤ a.steps → ∀ ⦃f⦄, a.P k f → a.P k (c * f)

structure Rates : Prop where
  pos : 0 < a.w
  gain_le : 10^9 * a.w ≤ a.gain
  b_le : 10^9 * a.gain ≤ a.b
  N_le : 10^9 * a.b ≤ a.N

structure BaseAt (x : Site ι) : Prop where
  hop_axis (s) (h : s ∈ disc a.w x.2) : a.hop x (axis s) = (x.1, s)
  γ_symm : (a.γ x).IsSymm
  inverse : a.γ x * a.G x = 1
  ν_sq : a.ν x ^ 2 = (a.γ x).det
  γ_price : Price (-a.w) (a.γ x)
  G_price : Price (-a.w) (a.G x)
  ν_price : Price (-a.w) (a.ν x)
  ν_low : Low a.w (a.ν x)
  G_low : Low a.w (a.G x 0 0)
  Q_price : Price (-a.w) (a.Q x)
  Q_low : Low a.w (EE.pair (a.G x) (a.Q x))
  metric : EE.Spot.IsMetricAt (a.g ∘ a.hop x) (axis x.2)
  volume : EE.Spot.IsVolumeAt (a.g ∘ a.hop x) (a.μ ∘ a.hop x) (axis x.2)
  g_err : Price (1000*a.N) (a.g x - a.m x)
  μ_err : Price (1000*a.N) (a.μ x - a.ν x)
  Λ_err : Price (1000*a.N) a.Λ

structure Shrink (V : ℕ → Set (Site ι)) (cut : ℕ → Accent ι) : Prop where
  sub ⦃j⦄ : j ≤ a.n → V j ⊆ a.D
  anti ⦃i j⦄ : i ≤ j → j ≤ a.n → V j ⊆ V i
  stable ⦃j⦄ : j ≤ a.n → a.Stable (V j)
  wide ⦃j⦄ : j < a.n → a.Wide (cut j)
  acts ⦃j⦄ : j < a.n → a.Acts (cut j)
  price ⦃j⦄ : j < a.n → ∀ x ∈ a.D, Price 0 (cut j x)
  zero ⦃j⦄ : j < a.n → ∀ x ∈ a.D, x ∉ V j → cut j x = 0
  one ⦃j⦄ : j < a.n → ∀ x ∈ V (j+1), cut j x = 1

structure Narrow (k : ℕ) : Prop where
  congr ⦃f g⦄ : Set.EqOn f g a.D → a.P k f → a.P k g
  zero : a.P k 0
  add ⦃f g⦄ : a.P k f → a.P k g → a.P k (f+g)
  smul (c : KC) ⦃f⦄ : a.P k f → a.P k (c • f)
  dot_mem ⦃f⦄ : a.P k f → a.P k (dot f)
  wide ⦃f⦄ : a.P k f → a.Wide f

structure Bank (k : ℕ) : Prop where
  congr ⦃T T'⦄ : Set.EqOn T T' a.D → a.Can k T → a.Can k T'
  zero : a.Can k 0
  add ⦃T T'⦄ : a.Can k T → a.Can k T' → a.Can k (T+T')
  narrow ⦃T⦄ : a.Can k T → a.PMat k T
  symm ⦃T⦄ : a.Can k T → SymmOn T a.D

structure Primitive (k : ℕ) (f : Accent ι) : Prop where
  mem : a.P (k+1) (a.take f)
  derivative : ∀ x ∈ a.D, dot (a.take f) x = f x
  price ⦃p⦄ : (∀ x ∈ a.D, Price p (f x)) →
    ∀ x ∈ a.D, Price (p-a.w) (a.take f x)
  local_price ⦃j⦄ : j ≤ a.n → ∀ ⦃p⦄, (∀ x ∈ a.U j, Price p (f x)) →
    ∀ x ∈ a.U j, Price (p-a.w) (a.take f x)

/-- Numerical and geometric premises, including command algebra. -/
structure Good : Prop extends Rates a where
  stable : a.Stable a.D
  shrinkU : a.Shrink a.U a.cutU
  shrinkW : a.Shrink a.W a.cutW
  base : ∀ x ∈ a.D, a.BaseAt x
  defect : ∀ x ∈ a.U 0, Price (a.hard - a.p₀ + 16*a.N) (a.density x)
  Q_wide : a.Wide a.Q
  γ_wide : a.Wide a.γ
  G_wide : a.Wide a.G
  ν_wide : a.Wide a.ν
  g_wide : a.Wide a.g
  μ_wide : a.Wide a.μ
  γ_acts : ∀ i j, a.Acts (fun x => a.γ x i j)
  G_acts : ∀ i j, a.Acts (fun x => a.G x i j)
  Ginv_acts : a.Acts (fun x => (a.G x 0 0)⁻¹)
  ν_acts : a.Acts a.ν
  νinv_acts : a.Acts (fun x => (a.ν x)⁻¹)
  narrow ⦃k⦄ : k ≤ a.steps → a.Narrow k
  bank ⦃k⦄ : k ≤ a.steps → a.Bank k
  mono ⦃i j⦄ : i ≤ j → j ≤ a.steps → ∀ ⦃f⦄, a.P i f → a.P j f
  can_mono ⦃i j⦄ : i ≤ j → j ≤ a.steps → ∀ ⦃T⦄, a.Can i T → a.Can j T
  primitive ⦃k⦄ : k < a.steps → ∀ ⦃f⦄, a.P k f → a.Primitive k f

/-- Pointwise guarantees for a transaction reply. -/
structure Tx (r : ℝ) (c : Mat 2) (T : AccentMat ι) (x : Site ι) : Prop where
  divergence : Price a.hard (a.divergence T x)
  stress : Price (r-a.N+100*a.b) (a.stress T x)
  trace : Price (r+100*a.gain) (a.trace T x)
  turn : ∃ z : KC, Price (r+100*a.gain) (a.turn T x - c - z • a.Q x)

/-- Guarantees for an iso reply. At this interface only exact momenta,
accuracy and compatibility matter. A stronger accuracy is requested on
the tilt and trace, but only for unforced columns. -/
structure Iso (v : Fin 2 → KC) (r : ℝ) (j : ℕ) (f : Accent ι)
    (T : AccentMat ι) (x : Site ι) : Prop where
  divergence : x ∈ a.W j → Price a.hard (a.divergence T x)
  stress : Price (r+100*a.gain) (a.stress T x -
    f x • Matrix.vecMulVec (a.mom v x) (a.mom v x))
  static_divergence : StillOn f a.D → Price a.hard (a.divergence T x)
  static_trace : StillOn f a.D → Price (r+a.N-a.b) (a.trace T x)
  static_tilt : StillOn f a.D → Price (r+a.N-a.b) (a.tilt v T x)

/-- Alternate provision: no need for iso columns on an
integration-closed waveform space with no constants of integration. -/
structure NoIso : Prop where
  all ⦃j⦄ : j ≤ a.n → a.W j = a.D
  start ⦃k⦄ : k < a.steps → ∀ ⦃f⦄, a.P k f →
    ∀ x ∈ a.D, a.take (dot f) x = f x

/-- Promised columns on wafer requests. -/
structure Writes : Prop where
  neutral ⦃k⦄ : k < a.steps → ∀ (h : AccentMat ι),
    a.PMat k h → SymmOn h a.D →
    (∀ x ∈ a.D, Price a.floor (h x)) →
    ∃ T, a.Can (k+1) T ∧ ∀ x ∈ a.U 0, a.Lin h T x
  transaction ⦃k⦄ : k < a.steps → ∀ r, a.floor ≤ r →
    ∀ c : Site ι → Mat 2,
    a.PMat k c → SymmOn c a.D →
    (∀ x ∈ a.D, Price r (c x)) →
    ∃ T, a.Can (k+1) T ∧ ∀ x ∈ a.U 0, a.Tx r (c x) T x
  span : a.NoIso ∨
    ∀ ⦃k⦄, k < a.steps → ∀ r, a.floor ≤ r →
    ∀ ⦃j⦄, j ≤ a.n → ∀ (i : Fin 6) (f : Accent ι),
    a.P k f → StillOn f (a.W j) →
    (∀ x ∈ a.D, Price r (f x)) →
    ∃ T, a.Can (k+1) T ∧ ∀ x ∈ a.U 0, a.Iso (Pen.Print.iso i) r j f T x

end Stage
end Actor

open Actor

/-- Physical matching. -/
class ActorTheory : Prop where
  solve [Zoom] {ι : Type} {a : Stage ι}
      (good : a.Good) (writes : a.Writes)
      {T₀ : AccentMat ι}
      (mem : a.PMat 0 T₀) (symm : SymmOn T₀ a.D)
      (price : ∀ x ∈ a.U 0, Price (a.p₀ + a.N) (T₀ x))
      (div : ∀ x ∈ a.U 0, x ∈ a.W 0 → Price a.hard (a.divergence T₀ x)) :
    ∃ T, a.Can a.steps T ∧ ∀ x ∈ a.U a.n,
      Price (a.level a.n - 4*a.N) (T₀ x - T x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

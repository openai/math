module
public import OAI.MathematicalPhysics.NewtonianGravity.LegDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.One

abbrev RowEnd (p : ℕ) :=
  SiteRow (Fin p) →L[ℝ] SiteRow (Fin p)

abbrev RowEnd.Ω (p : ℕ) :=
  SiteRow.omega (Fin p)

variable {p : ℕ}

namespace RowEnd

/-- Symplectic matrix. -/
def Symplectic (B : RowEnd p) : Prop :=
  Symp.Preserves (Ω p) (Ω p) B

def Hamiltonian (B : RowEnd p) : Prop :=
  B ∈ Symp.spAlg (Ω p)

def horiz (i : Fin p) : SiteRow (Fin p) :=
  (EuclideanSpace.single i 1, 0)

def vert (i : Fin p) : SiteRow (Fin p) :=
  (0, EuclideanSpace.single i 1)

/-- Column in the leading half. -/
def col (B : RowEnd p) (i : Fin p) :=
  B (horiz i)

def diagBlock (f : Fin p → ℝ) : V p →L[ℝ] V p :=
  Y.euc (fun i => f i • EuclideanSpace.proj i)

def diag (f g : Fin p → ℝ) : RowEnd p :=
  ContinuousLinearMap.prodMap (diagBlock f) (diagBlock g)

/-- Top left block. -/
def topLeft (B : RowEnd p) : V p →L[ℝ] V p :=
  (ContinuousLinearMap.fst ℝ _ _).comp (B.comp (ContinuousLinearMap.inl ℝ _ _))

structure Leading [NeZero p] (B : RowEnd p) : Prop where
  positive : 0 < (B.col 0).1 0
  two_ne :
    (B.col 0).1 0 * (B.col 1).1 1 -
    (B.col 0).1 1 * (B.col 1).1 0 ≠ 0
  invertible : B.topLeft.IsInvertible

end RowEnd

/-- Infinitesimal control across a single edge: varying its duration
at rate `dt` is compatible with varying the two endpoint states by
`U` and `V'` respectively, for *all* states. -/
def Leg.Control (l : Leg p) (m : Mass (SplitIx p)) (g : Gain)
    (t dt : ℝ) (U V' : RowEnd p) : Prop :=
  V' * l.stepS m g t =
    l.stepS m g t * U + dt • deriv (l.stepS m g) t

abbrev Route (p P : ℕ) :=
  Fin P → Leg p

variable {P : ℕ}

namespace Route

variable (route : Route p P)

/-- Station after a given number of steps. Final station assumed base. -/
def station : Fin (P+1) → StationIx p :=
  Fin.lastCases none fun i => (route i).src

structure Round : Prop where
  start : route.station 0 = none
  arrives (i : Fin P) : (route i).dst = route.station i.succ

/-- Prefix products, first edge first. -/
def prefixes {M : Type} [Monoid M] (A : Fin P → M) : Fin (P+1) → M :=
  Fin.induction 1 (fun i B => A i * B)

def pre (m : Mass (SplitIx p)) (g : Gain) (t : Fin P → ℝ) :
    Fin (P+1) → RowEnd p :=
  prefixes fun i => (route i).stepS m g (t i)

/-- Control over a whole tour, between any two prescribed infinitesimal
symplectic changes. -/
def Controllable (m : Mass (SplitIx p)) (g : Gain) (t : Fin P → ℝ) : Prop :=
  ∃ C : ℝ, ∀ (U V' : RowEnd p), U.Hamiltonian → V'.Hamiltonian →
    ∃ (B : Fin (P+1) → RowEnd p) (dt : Fin P → ℝ),
      B 0 = U ∧ B (Fin.last _) = V' ∧
      (∀ i, (B i).Hamiltonian) ∧
      (∀ i, (route i).Control m g (t i) (dt i) (B i.castSucc) (B i.succ)) ∧
      ‖B‖ + ‖dt‖ ≤ C * (‖U‖ + ‖V'‖)

end Route

structure HalfModes (p P : ℕ) (A : Type) where
  /-- Gain per step under each letter. -/
  gain : A → Gain
  /-- Common route for all letters. -/
  route : Route p P
  /-- Outward durations, in each departure's units. -/
  dur : Mass (SplitIx p) → A → Fin P → ℝ
  /-- Common eigenbasis. -/
  base : RowEnd p
  /-- Multiplier per period, in the leading cluster, faster first. -/
  rate : Fin p → ℝ

variable {A : Type}

namespace HalfModes

variable (M : HalfModes p P A)

/-- Prefix product (outward). -/
def pre (m : Mass (SplitIx p)) (a : A) : Fin (P+1) → RowEnd p :=
  M.route.pre m (M.gain a) (M.dur m a)

/-- Symplectic multiplier of a period. -/
def chi (a : A) : ℝ :=
  (M.gain a).multiplier ^ P

/-- Symplectic multiplier of a word of periods. -/
def prodChi {n : ℕ} (w : Fin n → A) : ℝ :=
  ∏ i, M.chi (w i)

/-- Matrix of n periods with total multiplier χ. -/
def cycle (n : ℕ) (χ : ℝ) : RowEnd p :=
  M.base *
    RowEnd.diag (fun i => M.rate i ^ n) (fun i => χ / M.rate i ^ n) *
    M.base.inverse

variable [NeZero p]

/-- Tests along a whole period, on first two columns of B. -/
def Tests (m : Mass (SplitIx p)) (a : A) (B : RowEnd p) : Prop :=
  ∀ i : Fin P, (M.route i).GoodTest m (M.dur m a i)
    (M.pre m a i.castSucc (B.col 0))
    (M.pre m a i.castSucc (B.col 1))

/-- Properties at given masses. -/
structure Valid (m : Mass (SplitIx p)) : Prop where
  round : M.route.Round
  visits (j : Fin p) : ∃ i, (M.route i).leaf = j
  base_symplectic : M.base.Symplectic
  gain_pos (a : A) : (M.gain a).Pos
  duration_pos (a : A) (i : Fin P) : 0 < M.dur m a i
  rate_zero : M.rate 0 = 1
  rate_pos (i : Fin p) : 0 < M.rate i
  rate_anti : StrictAnti M.rate
  gap (a : A) (i : Fin p) : M.chi a < (M.rate i)^2
  return_eq (a : A) : M.pre m a (Fin.last _) = M.cycle 1 (M.chi a)
  tests (a : A) : M.Tests m a M.base
  controllable (a : A) : M.route.Controllable m (M.gain a) (M.dur m a)

/-- Full specs as a germ, including computability. -/
structure Regular (m : Mass (SplitIx p)) : Prop where
  valid : ∀ᶠ m' in 𝓝 m, M.Valid m'
  nc_base : NC.NCConst M.base
  nc_rate : NC.NCConst M.rate
  nc_gain (a : A) : NC.NCConst (M.gain a)
  nc_dur (a : A) : NC.NCAt (fun m' => M.dur m' a) m

/-- Central frame admissibility for this half. `B` the frame, already
converted to outward time convention. We use (anti)symplectic frames;
`CenterSpec` assumes `Frame` is an open condition on endomorphisms. -/
structure Frame (m : Mass (SplitIx p)) (B : RowEnd p) : Prop where
  leading : RowEnd.Leading (M.base.inverse * B)
  tests {n : ℕ} (w : Fin n → A) (a : A) :
    M.Tests m a (M.cycle n (M.prodChi w) * B)

end HalfModes

/-- Periods exist, with common length and rates, for any nonempty finite
alphabet, prescribed first leaf, and sufficiently large NC-constant gains. -/
def PeriodSpec : Prop :=
  ∀ (p : ℕ) [NeZero p], 2 ≤ p →
    ∀ m : Mass (SplitIx p), m.Pos →
    ∃ (P : ℕ), ∃ (hP : 0 < P) (rate : Fin p → ℝ) (C : ℝ),
      (∀ i, 0 < rate i) ∧
      ∀ (leaf : Fin p) (A : Type) [Fintype A] [Nonempty A] (gain : A → Gain),
        (∀ a, C < (gain a).1) → (∀ a, C < (gain a).2) →
        (∀ a, NC.NCConst (gain a)) →
        ∃ M : HalfModes p P A,
          M.gain = gain ∧ M.rate = rate ∧
          M.route ⟨0, hP⟩ = ⟨leaf, false⟩ ∧ M.Regular m

/-- Slope difference of flight rays near and far, linear in a second row.
Apply to rows transported to this leg's departure. -/
def Leg.slopeDiff (l : Leg p) (m : Mass (SplitIx p)) (t : ℝ)
    (r : SiteRow (Fin p)) : SiteRow (Fin p) →L[ℝ] ℝ :=
  (l.splitVS m t r)⁻¹ • l.splitVS m t -
    (l.endVS t r)⁻¹ • l.endVS t

namespace HalfModes

variable (M N : HalfModes p P A) (m : Mass (SplitIx p)) [NeZero p]

/-- Admissible for the future (`M`) and past (`N`). -/
structure Central (B : RowEnd p) : Prop where
  symplectic : B.Symplectic
  future : M.Frame m B
  past : N.Frame m (SiteRow.rev * B)

/-- After fixing the leading column r we can find admissible NC frames,
their second column ranging over a dense subset of the hyperplane Ω(r,–)=0.
Moreover we can move this column to first order transverse to the kernel of
any single functional nonzero on that hyperplane, staying admissible. -/
def Room (r : SiteRow (Fin p)) : Prop :=
  ∀ U : Set (SiteRow (Fin p)), IsOpen U → (∃ y ∈ U, RowEnd.Ω p r y = 0) →
    ∃ B : RowEnd p, M.Central N m B ∧ NC.NCConst B ∧
      B.col 0 = r ∧ B.col 1 ∈ U ∧
      ∀ D : SiteRow (Fin p) →L[ℝ] ℝ, (∃ v, RowEnd.Ω p r v = 0 ∧ D v ≠ 0) →
        ∃ E : RowEnd p, NC.NCConst E ∧ E.col 0 = 0 ∧
          RowEnd.Ω p r (E.col 1) = 0 ∧ D (E.col 1) ≠ 0 ∧
          (∀ u : ℝ, |u| ≤ 1 → M.Central N m (B + u • E))

variable [NeZero P]

/-- Slope difference at first step under a given letter (outward). -/
def slope (a : A) (r : SiteRow (Fin p)) : SiteRow (Fin p) →L[ℝ] ℝ :=
  (M.route 0).slopeDiff m (M.dur m a 0) r

/-- Properties of the central row. -/
structure Seed (r : SiteRow (Fin p)) : Prop where
  nc : NC.NCConst r
  room : M.Room N m r
  slopes (a b : A) (x z : ℝ) :
    ∃ y, RowEnd.Ω p r y = 0 ∧ M.slope m a r y = x ∧
      N.slope m b (SiteRow.rev r) (SiteRow.rev y) = z

end HalfModes

/-- Central frame lemma. -/
def CenterSpec : Prop :=
  ∀ {p P : ℕ} [NeZero p] [NeZero P], 2 ≤ p →
    ∀ {m : Mass (SplitIx p)}, m.Pos →
    ∀ {A : Type} [Fintype A] [Nonempty A] (M N : HalfModes p P A),
      M.Valid m → N.Valid m → (M.route 0).leaf ≠ (N.route 0).leaf →
      IsOpen {B | M.Frame m B} → IsOpen {B | N.Frame m B} →
      ∃ r, M.Seed N m r

end OAI.MathematicalPhysics.NewtonianGravity.One

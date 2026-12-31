module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Price
public import OAI.NumberTheory.Langlands.BlochKato.SR.Note
public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer

/-!
# Endpoints-to-pressure interface

Paper 9 SR. The second limit (sky) retains per-anchor assay and edit
services. Activation endpoints produce a game (both orientations) in the sky.
The main chart ports and strip trains are carried on racks of this same
system. We record sunlight (solar distance) and price-eligible brushes
with pointwise saturation properties at spots, for feeding into the layer
machinery. On the pressure side, we record a simpler simultaneous
diagonal calibration: a two-marker ride representing the port envelope
values at equal parameters; planes at infinity; and tight
leakage at the anchor origins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R}

namespace Screen

variable (T : Screen B S)

abbrev D : T.R := centerKit n T.top false 0
abbrev C : T.R := centerKit n T.top true 0
abbrev bed : T.R := T.D.sum T.C

abbrev bedPart (o : Bool) : T.R := centerKit n T.top o 0

def bedJoin : (o : Bool) → Join (T.bedPart (!o)) (T.bedPart o) T.bed
| false => (Join.plain ..).swap
| true => Join.plain ..

end Screen

namespace Venue

variable (A : Venue T)

/-- Read the chosen axis with one of the two markers. -/
def row (o : Bool) (s : ℝ) : Brush T (T.reg · T.bed) :=
  fun i g =>
    Tone.single (A := (T.reg i T.bed).lab)
      (fun x =>
        blockRead (B := B) (A.read o i g) x.1 + x.2 ∘ (T.bedJoin o).right) s

end Venue

namespace Sky

variable (Y : Sky T)

abbrev ground : Ground := { X := Y.g.X T.nil, o := Y.g.o T.nil }

structure Ready : Prop extends Y.Stable where
  capital p : (Y.A p).Capital
  listens p : (Y.A p).Listens
  prices p : (Y.A p).toVenue.Prices

/-- Tightness of leakage at the origins. -/
structure Tight : Prop where
  smooth p o j : j ≤ (Y.A p).s.K →
    DifferentiableAt ℝ ((Y.A p).J o ((Y.A p).g.o T.nil)) (5 * j)
  tail (ε : ℝ) : 0 < ε → ∃ l : ℕ, ∀ᶠ p in Y.U.f, ∀ o,
    ∑ j ∈ Finset.Ico l ((Y.A p).s.K + 1),
      stakeW (Y.A p).s.C j * (Y.A p).leak o ((Y.A p).g.o T.nil) (5 * j) ≤ ε

/-- A calibration line for the two-marker space. -/
structure Line (o : Bool) (y : ℝ → Y.g.X T.bed) : Prop where
  iso : Isometry y
  chill : ∃ x, Tendsto (fun t => dist (y t) (Y.g.split (T.bedJoin o) x t)) atTop (𝓝 0)
  axis (t u : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p =>
      (Y.A p).axis o ((Y.A p).row o a) (Y.Z.rep _ (y t) p) -
        (Y.A p).axis o ((Y.A p).row o a) (Y.Z.rep _ (y u) p))
      Y.U.f (𝓝 (a * (u-t)))


abbrev Ports := SR.Ports (Entries n) Y.ground

/-- Ride at equal log radii, representing envelope values of the primary ports. -/
structure Ride (p : Y.Ports) where
  hop : Y.g.X T.nil → ℝ → Y.g.X T.bed
  metric x y s t : dist (hop x s) (hop y t)^2 ≤ dist x y ^ 2 + 2 * (s-t)^2
  H x s {t} : 0 < t → p.H x t s = (Y.g.d T.bed).h.M t (hop x (-s/2))
  V x s {t} : 0 < t → p.V x t s = (Y.g.d T.bed).v.M t (hop x (-s/2))
  line x s o : ∃ y, Y.Line o y ∧ y s = hop x s

/-- A deck presented on one of the racks. -/
structure Stage (o : Bool) (D : Deck) where
  a : T.R
  valid : ((Y.G o).d a).HasReserve 0
  present : D = { X := _, d := _, reserve := valid }

namespace Stage

variable {Y} {o : Bool} {D : Deck} (s : Y.Stage o D)

def asPoint (x : D.X) : Y.g.X s.a :=
  cast (congrArg Deck.X s.present) x

end Stage

/-- Relative spots for observing sunlight and saturation. -/
abbrev Spot := Y.V.Spot fun h => TimeGroup.kappa (T.Gr h.2)

def Sees (w : Y.Spot) (z : TimeGroup B.C.base.G) : Prop :=
  Tendsto (fun h => T.blur h.1.2 h.2) w.f (𝓝 z)

namespace Stage

open Analysis.Langlands Probability.Langlands

variable {Y} {o : Bool} {D : Deck} (s : Y.Stage o D)

/-- Lower bound for J increments on a raw temperature. -/
def Says (t : Brush T (T.reg · s.a)) (w : Y.Spot) (x y : D.X) (b u : ℝ) : Prop :=
  Lower w.f
    (fun h =>
      let d := u • t h.1.2 (T.record h.1.2 h.2)
      (T.view o h.1.2).rel.J (Y.rep h.1 (s.asPoint y)) d h.2 -
      (T.view o h.1.2).rel.J (Y.rep h.1 (s.asPoint x)) d h.2)
    (u * b)

def Sunny (w : Y.Spot) (x y : D.X) : Prop :=
  ∀ u : ℝ, 0 < u → Tendsto
    (fun h => (T.view o h.1.2).rel.δ (Y.rep h.1 (s.asPoint x)) (Y.rep h.1 (s.asPoint y)) u h.2)
    w.f (𝓝 (u * dist x y))

variable {p : Y.Ports}

def Warm (s : Y.Stage o p.D) : Prop :=
  ∃ t, Brush.Bare (T := T) t o ∧
    ∀ w z, Y.Sees w z → ∀ x Q r, 0 ≤ r →
      ∀ u : ℝ, 0 < u → s.Says t w
        (p.ins x (Cov.hot Q (T.music.row z) (-r))⁻¹)
        (p.ins x (Cov.hot Q (T.music.row z) r)⁻¹)
        (2*r) u

def Cold (s : Y.Stage o p.D) {β : Type} [Fintype β]
    (A : Matrix (FullIx (Entries n)) β ℂ) (M : ℝ) : Prop :=
  ∃ t, Brush.Cool (T := T) t M ∧
    ∀ w z, Y.Sees w z → ∀ x Q r, 0 ≤ r →
      ∀ u : ℝ, 0 < u → s.Says t w
        (p.ins x (Cov.cold Q A (-r))⁻¹)
        (p.ins x (Cov.cold Q A r)⁻¹)
        (2*M*r) u

structure Lit (s : Y.Stage o p.D) : Prop where
  warm : s.Warm
  second : s.Cold (secondCol _) 1
  aux : s.Cold (auxCol _) 1
  graph b : s.Cold (graphCol _ b) 2
  sun (w z) : Y.Sees w z → ∀ x Q P, s.Sunny w (p.ins x Q) (p.ins x P)
  small : T.size s.a ≤ mass n m + 4

/-- Twist assay on a train, for recurrence. -/
def Race {F : SR.Strip} (s : Y.Stage o F.D) {n' : ℝ}
    (tr : F.Train p n') (k δ : ℝ) : Prop :=
  ∀ ξ, n' ≤ ξ → ξ ≤ k * n' →
    ∃ t, Brush.Masked (T := T) t o true F.M ∧
      ∀ w z, Y.Sees w z →
        |z.1.toAdd + ξ| ≤ Real.exp (-δ*n') →

        ∀ (j j' : ℕ), (j:ℝ) ≤ n'^3 → (j':ℝ) ≤ n'^3 →
          ∀ (r r' : ℝ), 16*n' ≤ r → r ≤ 2*k*n' → 16*n' ≤ r' → r' ≤ 2*k*n' →
            ∀ u : ℝ, 0 < u → Age.u z * u ≤ T.d →
              s.Says t w (tr.a j r) (tr.a j' r')
                (F.M * (r-r') - Real.exp (-ξ - 10*n')) u

end Stage

structure Colored (o : Bool) (p : Y.Ports) (k δ : ℝ) : Prop where
  ports : ∃ s : Y.Stage o p.D, s.Lit
  strip : ∃ (F : SR.Strip) (s : Y.Stage o F.D),
    ∀ᶠ n' in atTop, ∃ tr : F.Train p n', s.Race tr k δ

def Finished (k δ : ℝ) : Prop :=
  Y.Tight ∧ ∃ p q : Y.Ports,
    Nonempty (Y.Ride p) ∧ p.Mirror q ∧ p.Projection ∧
    p.Warming (Real.sqrt (mass n m)) ∧
    Y.Colored false p k δ ∧ Y.Colored true q k δ

end Sky

/-- Activation theorem (from arena services). -/
def Finale : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} (B : Movie K n m) (S : Roll K)
    (k : ℕ), 2 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ (δ : ℝ) (l : ℕ), 0 < δ ∧ δ ≤ ε ∧
      ∀ (T : Screen B S) (Y : Sky T), Y.Ready → l ≤ T.top → Y.Finished k δ

end OAI.NumberTheory.Langlands.BlochKato.SR

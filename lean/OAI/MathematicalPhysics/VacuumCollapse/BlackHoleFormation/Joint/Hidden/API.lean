module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Mission
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointInsertDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureFull

/-!
# Hidden crossing conclusions

See `Success`, for VI §21 (`thm:joint`, parts 3 and 4; also for
`thm:comparison`, including crossings in both time directions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff

/-! ## Time directions and local tests for hidden crossings -/

inductive Dir | future | past
deriving DecidableEq

def Dir.cone (s : Dir) (c : Cone 4) : Cone 4 :=
  ⟨c.g, match s with
    | .future => c.time
    | .past => c.reverse.time⟩

/-- Orientation used to study one site (`Dir.past` reverses time). -/
def Dir.orient {N : Mfd 4} (s : Dir) (g : Lor N) : Lor N :=
  ⟨fun x => s.cone (g.cone x)⟩

@[simp] lemma orient_future {N : Mfd 4} (g : Lor N) : Dir.future.orient g = g := rfl
@[simp] lemma orient_past {N : Mfd 4} (g : Lor N) : Dir.past.orient g = g.reverse := rfl

lemma orient_mat (s : Dir) {N : Mfd 4} (g : Lor N) : (s.orient g).mat = g.mat := rfl

abbrev Test := Ball → Dir → Data → Prop

open scoped Matrix.Norms.Elementwise in
/-- Ball donors stable for smooth convergence of data on compacta. -/
def Stable (passes : Test) : Prop :=
  ∀ (B : Ball), 4 * B.r < 1 → ∀ (s : Dir) (n : ℕ) {ε : ℝ}, 0 < ε →
    ∃ d : Data, Insert.Donor B n ε d ∧
      ∀ {u : Data}, u.SmoothVac → EqOn u d B.closed →
      ∀ {I : Type} {l : Filter I} {v : I → Data},
      (∀ᶠ i in l, (v i).SmoothVac) → TendsCOn ∞ l v u univ →
      ∀ᶠ i in l, passes B s (v i)

/-!
## Reading across one hidden horizon patch

This section contains the scalar-reading interface for VI §21. We use the
geodesic and jet machinery, and upgrade
both its simultaneous-family and its single-observer prescription results:

* `Detectable`: **at most eight** coincidences on prescribed samples.
* `Encoded`: a **single** scalar entry from the gaps already separates
  the whole family on any unit rest axis, with at most two exceptions.
  Entries include the first two derivatives. This bound is sharp.

Proper time is written as an absolute time (from launch; crossing at
`T`). So a request at time `u` from crossing is at `T + u`. As with
`Future`, the scalar reading is `tide` parametrized by proper time
and the tensor record is `observe`.
-/

open SmoothBranching.Future
open scoped Matrix

variable {X : Mission} {ι α : Type}

/-- Agreement to all orders at the crossing. -/
def SmoothMatch (T : ℝ) (f : α → ℝ → ℝ) : Prop :=
  ∀ i j k, iteratedDeriv k (f i) T = iteratedDeriv k (f j) T

/-- Detection with equality locally finite on the open observation interval,
and already a bound on a prescribed test set `Z` of proper times from crossing. -/
structure Detectable (Z : Set ℝ) (bound : ℕ) (T δ : ℝ) (f : α → ℝ → ℝ) : Prop where
  match_at : SmoothMatch T f
  finite : ∀ i j, i ≠ j → ∀ t ∈ Ioo T (T + δ), ∀ᶠ s in 𝓝[≠] t, f i s ≠ f j s
  bounded : ∀ i j, i ≠ j →
    {u ∈ Z ∩ Ioo 0 δ | f i (T + u) = f j (T + u)}.encard ≤ bound

open Classical in
/-- Detection bound (with enhanced sensitivity on any prescribed
countable set of observers). -/
def sensitivity {β : Type} (C : Set β) (p : β) : ℕ := if p ∈ C then 2 else 8

/-- Sampling plan for one observer. -/
structure Plan where
  t : ℕ → ℝ
  m : ℕ → ℕ
  gap : ℕ → ℝ

structure Plan.Good (c : Plan) (T δ : ℝ) : Prop where
  mem (n) : c.t n ∈ Ioo T (T + δ)
  limit : Tendsto c.t atTop (𝓝 T)
  between (n) : c.gap n ∈ Ioo (c.t (n+1)) (c.t n)

def gapCode (x : ℝ) : Mat 3 3 :=
  !![1 + x ^ 2, x, 0; x, -1 + x ^ 2, 0; 0, 0, -2 * x ^ 2]

def gapIndex (p : ℕ × Fin 3) : ℝ := ↑(3 * (p.1 + 1) + p.2.val : ℕ)

/-- The exceptions depend only on axis components `w` in the chosen frame. -/
def exceptional (w : V 4) : Set (ℕ × Fin 3) :=
  {a | bil (gapCode (gapIndex a)) (sp w) (sp w) = 0}

/-- At all but two of the index-order pairs on the list of gap-test
times and orders 0,1,2, the scalar entry alone distinguishes the entire
family. So **any three** distinct entries together suffice. -/
structure Encoded (c : Plan) (T : ℝ) (w : V 4) (f : α → ℝ → ℝ) : Prop where
  match_at : SmoothMatch T f
  exceptions : (exceptional w).encard ≤ 2
  test : ∀ (a : ℕ × Fin 3) i j, i ≠ j →
    (iteratedDeriv a.2.val (f i) (c.gap a.1) = iteratedDeriv a.2.val (f j) (c.gap a.1) ↔
      a ∈ exceptional w)

/-- Two scalar entries cannot suffice for all axes. Here in a universal
form: for **any** two smooth vacuum regions with observers, starting
in adapted orthonormal frames, for any two times and orders where both
geodesics live, somehow orient the common measured axis so that both
observations agree. -/
def Sharpness : Prop :=
  ∀ (X Y : Region), X.Einstein 0 ∞ → Y.Einstein 0 ∞ →
    ∀ (p : Tangent X.M) (q : Tangent Y.M) (b c : Mat 4 4),
    Tetrad X.g p b → Tetrad Y.g q c →
    ∀ (t : Fin 2 → ℝ) (m : Fin 2 → ℕ),
    (∀ i, X.g.Lives X.U p (t i)) → (∀ i, Y.g.Lives Y.U q (t i)) →
    ∃ v : V 3, v ⬝ᵥ v = 1 ∧
      Rest X.g p (b *ᵥ tx 0 v) ∧ Rest Y.g q (c *ᵥ tx 0 v) ∧ ∀ i,
      iteratedDeriv (m i) (tide X p (b *ᵥ tx 0 v)) (t i) =
      iteratedDeriv (m i) (tide Y q (c *ᵥ tx 0 v)) (t i)

theorem Plan.Good.gap_mem {c : Plan} {T δ} (hc : c.Good T δ) (n : ℕ) : c.gap n ∈ Ioo T (T + δ) :=
  ⟨(hc.mem _).1.trans (hc.between n).1, (hc.between n).2.trans (hc.mem n).2⟩

/-! ## Joint conclusions -/

/-- Observer specification, including direction. -/
structure Probe where
  s : Dir
  l : Initial

def Probe.velocity (p : Probe) (X : Mission) : Tangent X.M :=
  (p.s.orient X.g).launch X.σ p.l

/-- In our application, the observer falls off MG at proper time T. -/
def Probe.T (p : Probe) (X : Mission) : ℝ :=
  (p.s.orient X.g).endTime X.U X.σ p.l

/-- Extension on the same ambient manifold; the embedding of X is the identity on U. -/
structure Attachment (X : Mission) where
  D : Set X.M
  g : Lor X.M

namespace Attachment
variable (A : Attachment X)

def horizon (s : Dir) := (s.orient A.g).horizon A.D X.slice

def world (s : Dir) : Region := ⟨X.M, s.orient A.g, A.D⟩

structure Valid : Prop where
  vacuum : A.g.Vacuum ∞ A.D
  proper : X.U ⊂ A.D
  agree : EqOn A.g.cone X.g.cone X.U
  strong : A.g.StronglyCausal A.D
  acausal : A.g.Acausal A.D X.slice
  depend : A.g.depend A.D X.slice = X.U
  panels : ∀ s : Dir, (s.orient A.g).Panels X.U (A.horizon s)

def landing (p : Probe) : X.M :=
  (p.s.orient A.g).pos A.D (p.velocity X) (p.T X)

def Cross (p : Probe) : Prop :=
  (p.s.orient A.g).Cross A.D X.U (A.horizon p.s) X.σ p.l (p.T X)

end Attachment

/-- Attachment followed by a maximal extension. -/
structure Edition (X : Mission) where
  first : Attachment X
  final : Region
  mark : X.M → final.M

namespace Edition
variable (e : Edition X)

structure Valid : Prop where
  initial : e.first.Valid
  iso : e.first.g.IsoEmb e.final.g ∞ e.first.D e.final.U e.mark
  vacuum : e.final.Vacuum ∞
  maximal : e.final.IsMaximal

def oriented (s : Dir) : Region := { e.final with g := s.orient e.final.g }

def velocity (p : Probe) : Tangent e.final.M :=
  SmoothBranching.tangentMap X.M e.final.M e.mark (p.velocity X)

def push (p : Probe) : Mat 4 4 :=
  jac X.M e.final.M e.mark (p.velocity X).base

/-- Measurement in the maximal extension with specified axis at launch. -/
def scalar (p : Probe) (v : V 4) : ℝ → ℝ :=
  tide (e.oriented p.s) (e.velocity p) (e.push p *ᵥ v)

def record (p : Probe) (b : Mat 4 4) (m : ℕ) : ℝ → Readings m :=
  observe m (e.oriented p.s) (e.velocity p) (e.push p * b)

/-- Common probe through the measurement interval, crossing in the initial extension
and retaining readings after enlargement. No global causality (or global Cauchy horizon
assertion) required in the maximal extension. -/
structure Slot (p : Probe) (x : X.M) (δ : ℝ) : Prop where
  landing : e.first.landing p = x
  horizon : e.first.Cross p
  initial : Crossing (p.s.orient X.g) X.U (p.velocity X) (p.T X) δ (e.first.world p.s)
    id (p.velocity X)
  enlarged : Crossing (p.s.orient X.g) X.U (p.velocity X) (p.T X) δ (e.oriented p.s)
    e.mark (e.velocity p)
  scalar_eq : ∀ v, EqOn (e.scalar p v) (tide (e.first.world p.s) (p.velocity X) v)
    (Icc 0 (p.T X + δ))
  record_eq : ∀ m b, Tetrad X.g (p.velocity X) b →
    EqOn (e.record p b m) (observe m (e.first.world p.s) (p.velocity X) b)
      (Icc 0 (p.T X + δ))
  frame : ∀ b, Tetrad X.g (p.velocity X) b →
    Tetrad e.final.g (e.velocity p) (e.push p * b)
  rest : ∀ v, Rest X.g (p.velocity X) v →
    Rest e.final.g (e.velocity p) (e.push p *ᵥ v)

end Edition

/-- In particular pairwise conformally inequivalent as unmarked spacetimes.
`Mutual` uses smooth immersions; see the C¹ upgrade for application to C² as well. -/
structure Diverse (e : α → Edition X) : Prop where
  valid : ∀ i, (e i).Valid
  pairwise : Pairwise fun i j => ¬ Mutual (e i).final (e j).final

namespace Attachment
variable (A : Attachment X)

/-- The crossings have disjoint neighborhoods (we ask just that each crossing point
have a neighborhood missing all other crossing points). -/
def Separate (p : ι → Probe) : Prop :=
  ∀ i, ∀ᶠ x in 𝓝 (A.landing (p i)), ∀ j, A.landing (p j) = x → j = i

/-- Space of joint records. We use even closed balls. -/
abbrev Records (p : ι → Probe) (b : ι → Mat 4 4) (c : ι → Plan) (r : ι → ℕ → ℝ) :=
  ∀ i j, Metric.closedBall
    (observe ((c i).m j) (A.world (p i).s) ((p i).velocity X) (b i) ((c i).t j)) (r i j)

/-- Independent records with gap distinction. Absolute proper times, e.g. the
requested samples for observer i lie between T and T+δ. Tetrads (with velocity
first) at launch specify the parallel frames; fix these before requesting records.
Each record occurs in a continuum of members, by the extra real label. -/
def Free : Prop :=
  ∀ (ι : Type) [Countable ι] [Nonempty ι] (p : ι → Probe) (b : ι → Mat 4 4),
    (∀ i, A.Cross (p i)) → A.Separate p → (∀ i, Tetrad X.g ((p i).velocity X) (b i)) →
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧
      (∀ i, ((p i).s.orient A.g).Lives A.D ((p i).velocity X) ((p i).T X + δ i)) ∧
      ∀ c : ι → Plan, (∀ i, (c i).Good ((p i).T X) (δ i)) →
        ∃ (r : ι → ℕ → ℝ) (e : A.Records p b c r × ℝ → Edition X),
          (∀ i j, 0 < r i j) ∧ Diverse e ∧
          (∀ k i, (e k).Slot (p i) (A.landing (p i)) (δ i)) ∧
          (∀ k i j, (e k).record (p i) (b i) ((c i).m j) ((c i).t j) = (k.1 i j).val) ∧
          ∀ i v, Rest X.g ((p i).velocity X) v →
            Encoded (c i) ((p i).T X) ((b i)⁻¹ *ᵥ v) (fun k => (e k).scalar (p i) v)

end Attachment

/-- The one-sided region, flashes and launch set at one site. -/
structure Site (X : Mission) where
  Q : Set X.M
  signal : ℕ → X.M
  launches : Set Initial

namespace Site
variable (a : Site X)

/-- First causal signal time on this observer (from launch to crossing),
realized even by light within Q. -/
def First (p : Probe) (x : X.M) (u : ℝ) : Prop :=
  let g := p.s.orient X.g
  let y := g.pos X.U (p.velocity X)
  IsLeast {t ∈ Ico 0 (p.T X) | g.Causal X.U x (y t)} u ∧ g.Light a.Q x (y u)

def patch (s : Dir) (A : Attachment X) : Set X.M :=
  (fun l => A.landing ⟨s, l⟩) '' a.launches

/-- Details including openness, positioning, through-crossing existence in A,
incompleteness in MG, and first receptions uniformly close to the crossing.
`many` supplies countably infinite observer selections. -/
structure Valid (s : Dir) (A : Attachment X) : Prop where
  open_zone : IsOpen a.Q
  connected : IsConnected a.Q
  zone : a.Q ⊆ (s.orient X.g).chronFuture X.U X.slice
  mem (n) : a.signal n ∈ a.Q
  blowup : Tendsto (fun n => |X.g.kretsch (a.signal n)|) atTop atTop
  isOpen : IsOpen a.launches
  nonempty : a.launches.Nonempty
  patch_open : ∀ x ∈ a.patch s A, a.patch s A ∈ 𝓝[A.horizon s] x
  many : ∃ l : ℕ → Initial, (∀ n, l n ∈ a.launches) ∧
    A.Separate (fun n => ⟨s, l n⟩)
  cross : ∀ l ∈ a.launches, A.Cross ⟨s, l⟩
  segment : ∀ l ∈ a.launches,
    let p : Probe := ⟨s, l⟩
    let g := s.orient X.g
    g.UnitTime (p.velocity X) ∧
    (∀ t : ℝ, 0 ≤ t → (g.Lives X.U (p.velocity X) t ↔ t < p.T X)) ∧
    MapsTo (g.pos X.U (p.velocity X)) (Ioo 0 (p.T X)) a.Q
  first : ∀ K, IsCompact K → K ⊆ a.launches → ∀ ε > (0 : ℝ),
    ∀ᶠ n in atTop, ∀ l ∈ K,
      let p : Probe := ⟨s, l⟩
      ∃ u, a.First p (a.signal n) u ∧ p.T X - u < ε

end Site

/-- Causally unrelated sets in MG. -/
def Apart (X : Mission) (Q R : Set X.M) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ R, ¬ X.g.Causal X.U x y ∧ ¬ X.g.Causal X.U y x

/-- The simultaneous family detecting on any single parallel axis.
Z: sample times (here proper time from crossing).
C: optional countable set of observer states for enhanced sensitivity, a
two-coincidence bound instead of eight. -/
def Samples (s : ι → Dir) (A : Attachment X) (a : ι → Site X) : Prop :=
  ∀ Z : Set ℝ, Z.Countable → ∀ C : Set (Tangent X.M), C.Countable →
    ∃ e : ℝ → Edition X, Diverse e ∧
      ∀ i, ∀ l ∈ (a i).launches,
        let p : Probe := ⟨s i, l⟩
        ∃ δ > 0, (∀ k, (e k).Slot p (A.landing p) δ) ∧
          ∀ v, Rest X.g (p.velocity X) v →
            Detectable Z (sensitivity C (p.velocity X)) (p.T X) δ
              (fun k => (e k).scalar p v)

/-- For interpreting the measurements; also sharpness of three-entry detection. -/
structure Readout : Prop where
  carriage {N : Mfd 4} {g : Lor N} {U : Set N} {p : Tangent N} :
    g.Regular ∞ U → p.base ∈ U → Carriage g U p
  smooth {Y : Region} : Y.Regular ∞ → ∀ p v, ContDiffOn ℝ ∞ (tide Y p v) (Y.g.life Y.U p)
  tetrad {N : Mfd 4} {g : Lor N} {p : Tangent N} :
    (g.cone p.base).Good → g.UnitTime p → ∃ b, Tetrad g p b
  faithful : Jet.Faithful
  sharp : Sharpness

/-- Hidden conclusions in X, relative to a comparison region W (use the closed
visible part in the closed future). The prescribed record result applies at the
sites in A and even for every reference attachment. `Separate` is automatic
for choices with disjoint crossing neighborhoods within the patch at each site,
by `patch_open` and the last condition in `sites` (isolation between patches). -/
structure Success (X : Mission) (W : Set X.M) (s : ι → Dir) : Prop where
  sites : ∃ (A : Attachment X) (a : ι → Site X),
    A.Valid ∧ (∀ i, (a i).Valid (s i) A) ∧ Samples s A a ∧
    (Pairwise fun i j => Apart X (a i).Q (a j).Q) ∧
    (∀ i, Apart X (a i).Q W) ∧
    ∀ i, ∀ x ∈ (a i).patch (s i) A,
      ∀ᶠ y in 𝓝 x, ∀ j, y ∈ (a j).patch (s j) A → j = i
  records (A : Attachment X) : A.Valid → A.Free
  readout : Readout

lemma Success.incomplete {W : Set X.M} {s : ι → Dir} (h : Success X W s) (i) :
    ∃ p : Tangent X.M, p.base ∈ X.slice ∧ ((s i).orient X.g).UnitTime p ∧
      BddAbove (((s i).orient X.g).life X.U p) := by
  obtain ⟨A, a, -, ok, -⟩ := h.sites
  obtain ⟨l, hl⟩ := (ok i).nonempty
  let p : Probe := ⟨s i, l⟩
  have seg := (ok i).segment l hl
  have hpos : 0 < p.T X := ((ok i).cross l hl).pos
  refine ⟨p.velocity X, ⟨l.1, rfl⟩, seg.1, p.T X, fun t ht => ?_⟩
  rcases le_total t 0 with hn | hn
  · exact hn.trans hpos.le
  exact ((seg.2.1 t hn).mp ht).le

/-! ## Contracts -/

/-- Interface for assembling visible and hidden parts. Y is a convenient
copy of the marked development. -/
class API : Prop where
  exists_test : ∃ passes, Stable passes ∧
    ∀ {ι : Type} [Finite ι] [Nonempty ι] {B : ι → Ball} {s : ι → Dir} {X : Mission},
      (Pairwise fun i j => Disjoint (B i).closed (B j).closed) →
      X.Valid → (∀ i, passes (B i) (s i) X.data) →
      ∃ Y : Mission, Y.Valid ∧ Y.data = X.data ∧
        ∀ {W : Set Y.M}, (∀ i, W ⊆ Y.domain (B i).closedᶜ) → Success Y W s

/-- Simultaneous detection initiated at one site. A target point on the
panel can be specified in advance; even the open window on the panel need
not vary with the prescribed sample tests. -/
class SamplingAPI : Prop where
  sample (S : Scene) (hs : S.Good) (x : S.N) (hx : x ∈ S.H) :
    ∃ U : Set S.N, IsOpen U ∧ x ∈ U ∧
      ∀ Z : Set ℝ, Z.Countable → ∀ C : Set (Tangent S.N), C.Countable →
        ∃ F : Family S ℝ, F.Good ∧ Sparse F.region ∧
        ∀ p T, S.Cross p T → S.g.pos S.P p T ∈ U →
          ∃ δ, Window F p T δ ∧
            ∀ v, Rest S.g p v → Detectable Z (sensitivity C p) T δ
              (fun i => tide (F.region i) p v)

/-- Independent records for one observer. No structure required on the
index set except a cardinality bound (we will combine countably many such
sites, and index by requested records **plus** an extra real parameter). -/
class RecordsAPI : Prop where
  sharpness : Sharpness
  records (S : Scene) (hs : S.Good) (hz : S.Λ = 0)
      (p T b) (h : S.Cross p T) (hb : Tetrad S.g p b) :
    ∃ δ > 0, S.g.Lives S.P p (T + δ) ∧
      ∀ c : Plan, c.Good T δ →
        ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧
          ∀ α : Type, Cardinal.mk α ≤ Cardinal.continuum →
          ∀ y : α → Records S p b c.t c.m r,
            ∃ F : Family S α, F.Good ∧ Sparse F.region ∧ Window F p T δ ∧
              (∀ i j, observe (c.m j) (F.region i) p b (c.t j) = (y i j).val) ∧
              ∀ v, Rest S.g p v → Encoded c T (b⁻¹ *ᵥ v) (fun i => tide (F.region i) p v)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden

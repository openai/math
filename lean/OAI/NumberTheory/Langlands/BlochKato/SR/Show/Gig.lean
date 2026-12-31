module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Deck
public import OAI.NumberTheory.Langlands.Mute
public import OAI.GroupTheory.Langlands.FastLie
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.BlochKato.CurveBasic

/-!
Hilbert-Schmidt bound for SR endpoint auditions.

# Sections

* Single-ray sensor algebra: `Setlist`
* Derivative bookkeeping: `Sings`
* Audition inequality: `Gig.Valid.profit` (with arena slope input)
-/

@[expose] public noncomputable section

open OAI.Analysis.Langlands

/-!
# Single-ray sensor algebra

For Paper 9 SR endpoint/tightness flat assays. A wordwise assay uses
finitely many measurable, disjoint audition regions per lottery outcome.
Each has a target field (joint reading), tilt budget and sensor weight.
This determines an exceptional-ray test. We verify validity and cost and
give a formula for the measured signal.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open _root_.MeasureTheory Lab EN

section Stitch

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]

def stitch (S : ι → Set Ω) (f : ι → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, (S i).indicator (f i) x

variable {S : ι → Set Ω} {f : ι → Ω → ℝ}

private lemma stitch_meas (m : ∀ i, MeasurableSet (S i)) (h : ∀ i, Measurable (f i)) :
    Measurable (stitch S f) :=
  Finset.measurable_sum _ fun i _ => (h i).indicator (m i)

omit [MeasurableSpace Ω] in
private lemma stitch_mem (d : Pairwise (Function.onFun Disjoint S))
    {i} {x} (h : x ∈ S i) : stitch S f x = f i x := by
  rw [stitch, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Set.indicator_of_mem h]
  exact fun _ _ hj => Set.indicator_of_notMem (Set.disjoint_right.mp (d hj) h) _

omit [MeasurableSpace Ω] in
private lemma stitch_off {x} (h : x ∉ ⋃ i, S i) : stitch S f x = 0 :=
  Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (mt (Set.mem_iUnion_of_mem i) h) _

omit [MeasurableSpace Ω] in
private lemma stitch_abs (d : Pairwise (Function.onFun Disjoint S))
    {C} (c : 0 ≤ C) (h : ∀ i x, |f i x| ≤ C) (x : Ω) :
    |stitch S f x| ≤ C := by
  by_cases hx : x ∈ ⋃ i, S i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [stitch_mem d hi]; exact h i x
  rw [stitch_off hx, abs_zero]; exact c

private lemma integral_stitched {μ : Measure Ω} {g : Ω → ℝ}
    (m : ∀ i, MeasurableSet (S i)) (d : Pairwise (Function.onFun Disjoint S))
    (int : ∀ i, IntegrableOn (f i) (S i) μ)
    (same : ∀ i, ∀ x ∈ S i, g x = f i x)
    (off : ∀ x, x ∉ ⋃ i, S i → g x = 0) :
    ∫ x, g x ∂μ = ∑ i, ∫ x in S i, f i x ∂μ := by
  have e : g = stitch S f := by
    funext x
    by_cases h : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      rw [stitch_mem d hi]; exact same i x hi
    rw [stitch_off h]; exact off x h
  rw [e]
  unfold stitch
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_indicator (m i)
  · exact fun i _ => (integrable_indicator_iff (m i)).mpr (int i)

end Stitch

def fan (p : Nat.Primes) {r : ℝ} (hr : 0 < r) : Fan :=
  ⟨{p}, ⟨{r}, by simpa⟩⟩

section
variable (p : Nat.Primes) {r : ℝ} (hr : 0 < r)

def key : (fan p hr).primes := ⟨p, Finset.mem_singleton_self p⟩
def note : (fan p hr).mesh.Index := ⟨r, Finset.mem_singleton_self r⟩

lemma oneKey (q) : q = key p hr :=
  Subtype.ext (Finset.mem_singleton.mp q.2)

lemma oneNote (j) : j = note p hr :=
  Subtype.ext (Finset.mem_singleton.mp j.2)

private lemma sum_key (f : (fan p hr).primes → ℝ) :
    ∑ q, f q = f (key p hr) :=
  Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun _ _ ne =>
    absurd (oneKey ..) ne

private lemma sum_note (f : (fan p hr).mesh.Index → ℝ) :
    ∑ j, f j = f (note p hr) :=
  Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun _ _ ne =>
    absurd (oneNote ..) ne

end

/-- Single-stage audition regions. `bill` in raw square units (divide by
ray to get twice soundtrack cost). -/
structure Setlist (G : Type) (p : Nat.Primes) (L : Lottery) (A : Lab finiteKit) (ι : Type) where
  region : L → ι → Set (PhasePair G p)
  target : L → ι → PhasePair G p → Tone A
  bill : L → ι → ℝ

namespace Setlist

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {p : Nat.Primes} {A : Lab finiteKit}
    {L : Lottery} {ι : Type} [Fintype ι]
    (b : Setlist G p L A ι) {r : ℝ} (hr : 0 < r)

def bend (k : L) : Bend G (fan p hr).mesh p A where
  active := ⋃ i, b.region k i
  target _ z x y := stitch (b.region k) (fun i z => b.target k i z x y) z
  twice := stitch (b.region k) (fun i _ => b.bill k i / r)

def tilts : Tilts G (fan p hr) L A :=
  fun k q => (oneKey p hr q).symm ▸ b.bend hr k

variable (w : L → ι → ℝ)

def dial (k : L) : PhasePair G p → ℝ :=
  stitch (b.region k) (fun i _ => w k i)

def sensor (f : Age G) : Pickup G (fan p hr) L where
  f := f
  curve k q := (oneKey p hr q).symm ▸ fun z => pluck (note p hr) (b.dial w k z)

def mass (k : L) (i : ι) : ℝ := (legMeasure G p).real (b.region k i)

structure Clean : Prop where
  event (k i) : MeasurableSet (b.region k i)
  apart (k) : Pairwise (Function.onFun Disjoint (b.region k))

variable {b}

private lemma curv (f : Age G) (k z j) :
    ((b.sensor hr w f).curve k (key p hr) z).curv j = b.dial w k z / r := by
  rw [oneNote p hr j]
  simp [sensor, pluck, Curve.tent, note]

lemma Clean.curv_bound (h : b.Clean) {C : ℝ} (c : 0 ≤ C)
    (hw : ∀ k i, |w k i| ≤ C) (f : Age G) (k q z j) :
    |((b.sensor hr w f).curve k q z).curv j| ≤ C / r := by
  obtain rfl := oneKey p hr q
  rw [curv, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right
    (stitch_abs (h.apart k) c (fun i _ => hw k i) _) hr.le

lemma Clean.sensor_valid (h : b.Clean) {f : Age G} (hf : B.score.Test f) :
    (b.sensor hr w f).Valid B (b.tilts hr) where
  test := hf
  meas k q j := by
    obtain rfl := oneKey p hr q
    simp only [curv]
    exact (stitch_meas (h.event k) fun _ => measurable_const).div_const _
  bounded := by
    obtain ⟨C, hc⟩ := (Set.finite_range (fun ki : L × ι => |w ki.1 ki.2|)).bddAbove
    exact ⟨_, h.curv_bound hr w (le_max_left 0 C)
      (fun k i => le_max_of_le_right (hc ⟨(k,i),rfl⟩)) f⟩
  supported k q z hz := by
    obtain rfl := oneKey p hr q
    ext j
    have : b.dial w k z = 0 := stitch_off hz
    rw [curv, this, zero_div]
    rfl

lemma Clean.charge (h : b.Clean) (f : Age G) (B : Surface G) :
    (b.sensor hr w f).charge B =
      ‖B.score.vec f‖ ^ 2 + L.avg (fun k => ∑ i, b.mass k i * ((w k i) ^ 2 / r)) := by
  refine congrArg (_ + ·) (L.avg_congr fun k => ?_)
  rw [sum_key]
  change ∫ z, (pluck (note p hr) (b.dial w k z)).pair (pluck _ _) ∂legMeasure G p = _
  simp only [pluck_sq]
  rw [integral_stitched (f := fun i _ => (w k i)^2 / r) (h.event k) (h.apart k)]
  · simp [mass]
  · exact fun _ => integrable_const _
  · intro i z hz
    rw [dial, stitch_mem (h.apart k) hz]
    rfl
  · intro z hz
    rw [dial, stitch_off hz]; simp

lemma Clean.bill (h : b.Clean) :
    (b.tilts hr).bill = L.avg (fun k => ∑ i, b.mass k i * (b.bill k i / r)) := by
  refine L.avg_congr fun k => ?_
  rw [sum_key]
  change ∫ z in ⋃ i, b.region k i, stitch (b.region k) (fun i _ => b.bill k i / r) z
    ∂legMeasure G p = _
  rw [← integral_indicator (MeasurableSet.iUnion (h.event k)),
    integral_stitched (f := fun i _ => b.bill k i / r) (h.event k) (h.apart k)]
  · simp [mass]
  · exact fun _ => integrable_const _
  · intro i z hz
    rw [Set.indicator_of_mem (Set.mem_iUnion_of_mem i hz)]
    exact stitch_mem (h.apart k) hz
  · exact fun _ hz => Set.indicator_of_notMem hz _

variable {E : Engine B} {P : Plan E.remote A}

structure Valid (P : Plan E.remote A) (b : Setlist G p P.both A ι) : Prop extends b.Clean where
  good : p ∈ B.good
  meas (k i) : Measurable (b.target k i)
  bounded : ∃ C, ∀ k i z x y, |b.target k i z x y| ≤ C
  can (k i z) : z ∈ b.region k i →
    CanTilt E.X.rate ((P.cell k).s.beam z)
      (B.factors (fan p hr).mesh z) (fun _ => b.target k i z) (b.bill k i / r)

variable {b : Setlist G p P.both A ι} {hr}

private lemma meet (h : b.Clean) (k i j z) (hz : z ∈ b.region k i) :
    (b.bend hr k).target j z = b.target k i z := by
  funext x y
  exact stitch_mem (h.apart k) hz

lemma Valid.allows (h : b.Valid hr P) : E.Allows P (b.tilts hr) where
  good := by simpa [fan] using h.good
  valid k q := by
    obtain rfl := oneKey p hr q
    change (b.bend hr k).Valid _ _
    constructor
    · exact MeasurableSet.iUnion (h.event k)
    · exact fun j => Measurable.of_eval fun x => Measurable.of_eval fun y =>
        stitch_meas (h.event k) fun i =>
          (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (h.meas k i))
    · obtain ⟨C, hc⟩ := h.bounded
      exact ⟨max 0 C, fun _ z x y => stitch_abs (h.apart k) (le_max_left ..)
        (fun _ _ => le_max_of_le_right (hc k ..)) z⟩
    · exact stitch_meas (h.event k) fun _ => measurable_const
    · obtain ⟨C,hc⟩ := (Set.finite_range (fun i => |b.bill k i / r|)).bddAbove
      exact ⟨max 0 C, stitch_abs (h.apart k) (le_max_left ..)
        (fun i _ => le_max_of_le_right (hc ⟨i,rfl⟩))⟩
    · intro z hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      have ht : (b.bend hr k).twice z = b.bill k i / r := stitch_mem (h.apart k) hi
      simp only [meet h.toClean k i _ z hi, ht]
      exact h.can k i z hi

/-- Discrepancy on one audition region (`P` explicit for inference). -/
def diff (P : Plan E.remote A) (b : Setlist G p P.both A ι) (r : ℝ)
    (x : State E.X A) (k : P.both) (i : ι) (z : PhasePair G p) : ℝ :=
  (E.ray p r).J x (b.target k i z) z - E.pull (P.cell k).s x p r z

lemma Valid.signal (h : b.Valid hr P) (w : P.both → ι → ℝ)
    (f : Age G) (x : State E.X A)
    (int : ∀ k i, IntegrableOn (b.diff P r x k i) (b.region k i) (legMeasure G p)) :
    E.signal P (b.tilts hr) (b.sensor hr w f) x = E.spectral P.rel f x +
      P.both.avg (fun k => ∑ i,
        (∫ z in b.region k i, b.diff P r x k i z ∂legMeasure G p) * (w k i / r)) := by
  refine congrArg (_ + ·) (P.both.avg_congr fun k => ?_)
  rw [sum_key, sum_note]
  simp only [curv]
  change ∫ z, E.discrepancy (P.cell k).s (b.bend hr k) x (note p hr) z *
    (b.dial w k z / r) ∂legMeasure G p = _
  rw [integral_stitched (f := fun i z => b.diff P r x k i z * (w k i / r))
    (h.event k) (h.apart k)]
  · simp_rw [integral_mul_const]
  · exact fun _ => (int ..).mul_const _
  · intro i z hz
    rw [Engine.discrepancy, meet h.toClean k i _ z hz, dial, stitch_mem (h.apart k) hz]
    rfl
  · intro z hz; simp [dial, stitch_off hz]

end Setlist
end OAI.NumberTheory.Langlands.BlochKato.SR.Show

/-!
# Derivative bookkeeping for the flat assay

The Assay API asks for whole derivative vectors but pays a single
coordinate. Bookkeeping convenient for the audition: `Sings` records
Lipschitz control, existence of a derivative vector, and its value in
one specified meter direction.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open Assay Filter
open scoped Topology RealInnerProductSpace

variable {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : I → Type} [∀ i, PseudoMetricSpace (X i)]

structure Sings (U : UFrame I) (atPt : ∀ i, V → X i) (d : V)
    (f : ∀ i, X i → ℝ) (s : ℝ) : Prop where
  lip : ∃ C, ∀ i x y, |f i x - f i y| ≤ C * dist x y
  grad : ∃ g, Deriv U (fun i x => f i (atPt i x)) g ∧ ⟪g, d⟫ = s

namespace Sings

variable {U : UFrame I} {a : ∀ i, V → X i} {d : V}
    {f g : ∀ i, X i → ℝ} {s t : ℝ}

lemma congr (h : Sings U a d f s) (eqn : ∀ i x, f i x = g i x) (st : s = t) :
    Sings U a d g t := by
  rwa [← st, ← funext (fun i => funext (eqn i))]

lemma zero : Sings U a d (fun _ _ => 0) 0 :=
  ⟨⟨0, by simp⟩, ⟨0, fun _ => by simp, by simp⟩⟩

lemma add (h : Sings U a d f s) (k : Sings U a d g t) :
    Sings U a d (fun i x => f i x + g i x) (s+t) := by
  obtain ⟨⟨c,hc⟩,v,hv,rfl⟩ := h
  obtain ⟨⟨c',hc'⟩,v',hv',rfl⟩ := k
  refine ⟨⟨c+c', fun i x y => ?_⟩,
    v+v', fun x => ?_, inner_add_left ..⟩
  · rw [add_sub_add_comm, add_mul]
    exact (abs_add_le ..).trans (add_le_add (hc ..) (hc' ..))
  · simp only [add_sub_add_comm (f _ _), add_div, inner_add_left]
    exact (hv x).add (hv' x)

lemma pre (h : Sings U a d f s) (c : ℝ) :
    Sings U a d (fun i x => c * f i x) (c*s) := by
  obtain ⟨⟨l,hl⟩,v,hv,rfl⟩ := h
  refine ⟨⟨|c| * l, fun i x y => ?_⟩,
    c • v, fun x => ?_, real_inner_smul_left ..⟩
  · rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl ..) (abs_nonneg _)
  · simp only [← mul_sub, mul_div_assoc, real_inner_smul_left]
    exact (hv x).const_mul _

lemma post (h : Sings U a d f s) (c : ℝ) :
    Sings U a d (fun i x => f i x * c) (s*c) := by
  simpa only [mul_comm c] using h.pre c

lemma sub (h : Sings U a d f s) (k : Sings U a d g t) :
    Sings U a d (fun i x => f i x - g i x) (s-t) := by
  simpa [sub_eq_add_neg] using h.add (k.pre (-1))

lemma sum {J : Type} {f : ∀ i, X i → J → ℝ} {s : J → ℝ} {A : Finset J}
    (h : ∀ j, Sings U a d (fun i x => f i x j) (s j)) :
    Sings U a d (fun i x => ∑ j ∈ A, f i x j) (∑ j ∈ A, s j) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j A hj ih =>
    simp only [Finset.sum_insert hj]; exact (h j).add ih

lemma avg {L : Lottery} {f : ∀ i, X i → L → ℝ} {s : L → ℝ}
    (h : ∀ k, Sings U a d (fun i x => f i x k) (s k)) :
    Sings U a d (fun i x => L.avg (f i x)) (L.avg s) :=
  sum fun k => (h k).pre _

lemma move {b : ∀ i, V → X i} (h : Sings U a d f s)
    (close : ∀ x, Tendsto (fun i => dist (a i x) (b i x)) U.f (𝓝 0)) :
    Sings U b d f s := by
  obtain ⟨g,hg,e⟩ := h.grad
  refine ⟨h.lip,g,fun x => ?_,e⟩
  obtain ⟨C,hC⟩ := h.lip
  have hd (z) : Tendsto (fun i => f i (a i z) - f i (b i z)) U.f (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i => C * dist (a i z) (b i z)) (fun i => ?_) ?_
    · simpa only [Real.norm_eq_abs] using hC i (a i z) (b i z)
    · simpa only [mul_zero] using (close z).const_mul C
  apply (hg x).congr_dist
  intro s hs
  refine (UFrame.eventually_prod _).mpr (Eventually.of_forall fun t => ?_)
  change ∀ᶠ i in U.f, dist
    ((f i (a i (t • x)) - f i (a i 0)) / t)
    ((f i (b i (t • x)) - f i (b i 0)) / t) ∈ s
  simp only [Real.dist_eq, ← sub_div, sub_sub_sub_comm (f _ (a _ (t • x))) (f _ (a _ 0))]
  exact ((((hd _).sub (hd _)).div_const t).abs).eventually (by simpa only
    [sub_self, zero_div, abs_zero] using! hs)

end Sings
end OAI.NumberTheory.Langlands.BlochKato.SR.Show

/-!
# Audition inequality

The Hilbert–Schmidt bound for SR endpoint assays. A `Gig` packages
wordwise audition data plus scores (`reply`, `credit`) associated to
meter directions in the arena. Can work with any fixed series giving
the point of the audition, not necessarily the loaded series.

Uses Paper 9 sr:25:HS in the form of `Assay.Law` from SW.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open Filter Assay Lab EN _root_.MeasureTheory
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R}

/-- Reward per audition region (before multiplying by area and dividing
by the ray parameter). Weight is the sensor pluck height. Reply is the
diagonal derivative of target minus pullback on the region. -/
def reward {D : Type} [Fintype D] (w reply : D → ℝ) (bill : ℝ) :=
  (∑ j, (w j * reply j - (w j)^2 / 2)) - bill / 2

abbrev Tickets (R : Render a) := joint R.L

abbrev Raw (T : Screen B S) (a : T.R) := ∀ i, T.W i a

abbrev start (R : Render a) (u : Raw T a) := fun i => (R.map i (u i)).pt

abbrev basis (R : Render a) : OrthonormalBasis R.Tag ℝ R.V :=
  EuclideanSpace.basisFun _ _

variable {R : Render a}

/-- Audition track on a single ticket (region at the anchor prime). -/
structure Track (R : Render a) where
  event (i : T.I) : Set (PhasePair (T.Gr i) R.A.p)
  target (i : T.I) : PhasePair (T.Gr i) R.A.p → Tone (R.full i).lab
  mass : ℝ
  bill : ℝ
  w : R.Tag → ℝ
  reply : R.Tag → ℝ

namespace Track

variable (t : Track R)

def pay := reward t.w t.reply t.bill

def win (r : ℝ) := t.mass * t.pay / r

/-- Observed discrepancy. -/
def delta (r : ℝ) (k : Tickets R) (i : T.I) (x : State (T.E i).X (R.full i).lab)
    (z : PhasePair (T.Gr i) R.A.p) : ℝ :=
  ((R.E i).ray R.A.p r).J x (t.target i z) z -
    (R.E i).pull ((R.plan i).cell k).s x R.A.p r z

structure Valid (u : Raw T a) {r : ℝ} (hr : 0 < r) (k : Tickets R) : Prop where
  event i : MeasurableSet (t.event i)
  meas i : Measurable (t.target i)
  bounded i : ∃ C, ∀ z x y, |t.target i z x y| ≤ C
  mass i : (legMeasure _ _).real (t.event i) = t.mass
  can i z : z ∈ t.event i →
    CanTilt (T.E i).X.rate (((R.plan i).cell k).s.beam z)
      ((T.surface i).factors (fan R.A.p hr).mesh z)
      (fun _ => t.target i z) (t.bill / r)
  int i x : IntegrableOn (t.delta r k i x) (t.event i) (legMeasure _ _)
  reply j : Sings T.U (start R u) (basis R j)
    (fun i x => ∫ z in t.event i, t.delta r k i x z ∂legMeasure _ _)
    (t.mass * t.reply j)

def blank : Track R := ⟨fun _ => ∅, fun _ _ => 0, 0, 0, 0, 0⟩

lemma valid_blank (u : Raw T a) {r : ℝ} (hr : 0 < r) (k : Tickets R) :
    blank.Valid u hr k where
  event _ := MeasurableSet.empty
  meas _ := measurable_const
  bounded _ := ⟨0, fun _ _ _ => (abs_zero).le⟩
  mass _ := measureReal_empty
  can _ _ h := h.elim
  int _ _ := integrableOn_empty
  reply _ := by simp [blank]; exact Sings.zero

end Track

/-- Spectral picks of an audition and their scores. -/
structure Record (R : Render a) where
  test (j : R.Tag) (i : T.I) : Age (T.Gr i)
  fee : R.Tag → ℝ
  credit : R.Tag → ℝ

def Record.spectral (b : Record R) := ∑ j, (b.credit j - b.fee j / 2)

/-- Common data for the audition. -/
structure Record.Valid (b : Record R) (u : Raw T a) : Prop where
  good i : R.A.p ∈ (T.surface i).good
  test j i : (T.surface i).score.Test (b.test j i)
  fee j i : ‖(T.surface i).score.vec (b.test j i)‖ ^ 2 = b.fee j
  ordinary p : Sings T.U (start R u) 0
    (fun i => (R.E i).ordinary (R.plan i) p) 0
  credit j : Sings T.U (start R u) (basis R j)
    (fun i => (R.E i).spectral (R.plan i).rel (b.test j i)) (b.credit j)

structure Gig (R : Render a) (ι : Type) extends Record R where
  r : ℝ
  pos : 0 < r
  play : Tickets R → ι → Track R

namespace Gig

variable {ι : Type} [Fintype ι] (g : Gig R ι)

def gain := (Tickets R).avg fun k => ∑ e, (g.play k e).win g.r

structure Valid (u : Raw T a) : Prop extends g.toRecord.Valid u where
  play k e : (g.play k e).Valid u g.pos k
  apart k i : Pairwise (fun e f => Disjoint ((g.play k e).event i) ((g.play k f).event i))

private def s (i : T.I) : Setlist (T.Gr i) R.A.p (Tickets R) (R.full i).lab ι where
  region k e := (g.play k e).event i
  target k e := (g.play k e).target i
  bill k e := (g.play k e).bill

variable {g} {u : Raw T a}

private lemma Valid.stage (h : g.Valid u) (i) : (g.s i).Valid g.pos (R.plan i) where
  event k e := (h.play k e).event i
  apart k := h.apart k i
  good := h.good i
  meas k e := (h.play k e).meas i
  bounded := by
    choose C hC using fun z : Tickets R × ι => (h.play z.1 z.2).bounded i
    obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
    exact ⟨M, fun k e z x y => (hC (k,e) z x y).trans (hM ⟨_,rfl⟩)⟩
  can k e := (h.play k e).can i

omit [Fintype ι] in
private lemma Valid.mass (h : g.Valid u) i :
    (g.s i).mass = fun k e => (g.play k e).mass :=
  funext fun k => funext fun e => (h.play k e).mass i

variable (g)

-- wordwise pickup
private def bends i : Tilts (T.Gr i) (fan R.A.p g.pos) (R.plan i).both (R.full i).lab :=
  (g.s i).tilts g.pos

private def pick (j : R.Tag) (i) : Pickup (T.Gr i) (fan R.A.p g.pos) (R.plan i).both :=
  (g.s i).sensor g.pos (fun k e => (g.play k e).w j) (g.test j i)

private def due :=
  (Tickets R).avg fun k => ∑ e, (g.play k e).mass * ((g.play k e).bill / g.r)

private def value (j) := g.credit j +
  (Tickets R).avg (fun k => ∑ e, (g.play k e).mass * (g.play k e).reply j * ((g.play k e).w j / g.r))

private def charge (j) := g.fee j +
  (Tickets R).avg (fun k => ∑ e, (g.play k e).mass * (((g.play k e).w j)^2 / g.r))

private lemma tally :
    g.spectral + g.gain =
      (∑ j, (g.value j - g.charge j / 2)) - g.due / 2 := by
  have val j : g.value j - g.charge j / 2 = (g.credit j - g.fee j / 2) +
      (Tickets R).avg (fun k => ∑ e, (g.play k e).mass / g.r *
        ((g.play k e).w j * (g.play k e).reply j - ((g.play k e).w j)^2 / 2)) := by
    rw [value, charge, add_div, add_sub_add_comm, ← Lottery.avg_div, ← Lottery.avg_sub]
    refine congrArg (_ + ·) ((Tickets R).avg_congr fun k => ?_)
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [val]
  rw [Finset.sum_add_distrib, add_sub_assoc]
  refine congrArg (g.spectral + ·) ?_
  rw [gain, due, ← Lottery.avg_sum, ← Lottery.avg_div, ← Lottery.avg_sub]
  refine (Tickets R).avg_congr fun k => ?_
  rw [Finset.sum_div]
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Track.win, Track.pay, reward, ← Finset.mul_sum]
  ring

variable {g}

private lemma sing (h : g.Valid u) (j) :
    Sings T.U (start R u) (basis R j)
      (fun i => (R.E i).signal (R.plan i) (g.bends i) (g.pick j i)) (g.value j) := by
  have eqn (i x) := (h.stage i).signal (fun k e => (g.play k e).w j) (g.test j i) x
    (fun k e => (h.play k e).int i x)
  refine Sings.congr ?_ (fun i x => (eqn i x).symm) rfl
  unfold value
  refine (h.credit j).add ?_
  refine Sings.avg (L := Tickets R) (fun k => ?_)
  refine Sings.sum (fun e => ?_)
  exact ((h.play k e).reply j).post _

omit [Fintype ι] in
lemma Valid.move {v : Raw T a} (h : g.Valid u)
    (close : Tendsto (fun i => dist (u i) (v i)) T.U.f (𝓝 0)) : g.Valid v := by
  have hd x : Tendsto (fun i => dist (start R u i x) (start R v i x)) T.U.f (𝓝 0) := by
    simpa only [start, Chart.pt, Render.map, dist_push, dist_tens_tens_right]
  exact { h with
    ordinary := fun b => (h.ordinary b).move hd
    play := fun k e => { h.play k e with reply := fun j => ((h.play k e).reply j).move hd }
    credit := fun j => (h.credit j).move hd }

private lemma sensor (h : g.Valid u) (j) :
    ∃ v, AimSensor T.U R.E R.plan (fun i => R.map i (u i)) g.bends
      (g.pick j) v (g.charge j) ∧ inner ℝ v (basis R j) = g.value j := by
  obtain ⟨v,hv,e⟩ := (sing h j).grad
  refine ⟨v, ⟨Eventually.of_forall fun i => ?_, hv, ?_, fun r hr => ?_⟩, e⟩
  · exact (h.stage i).toClean.sensor_valid _ _ (h.test j i)
  · obtain ⟨C,hC⟩ := (Set.finite_range (fun z : Tickets R × ι => |(g.play z.1 z.2).w j|)).bddAbove
    exact ⟨_, Eventually.of_forall fun i =>
      (h.stage i).toClean.curv_bound _ _ (le_max_left 0 C)
        (fun k e => le_max_of_le_right (hC ⟨(k,e),rfl⟩)) _⟩
  · refine Eventually.of_forall fun i => le_of_eq_of_le ?_ hr.le
    rw [pick, (h.stage i).toClean.charge, h.fee, h.mass]
    rfl

private lemma aim (h : g.Valid u) {χ} (price : ∀ i, χ ≤ R.price i) :
    ∃ gradients, Aim T.U R.E R.plan (fun i => R.map i (u i))
      g.bends gradients (χ - g.due / 2) := by
  choose C hC using fun j => (h.ordinary j).lip
  choose grads hg _ using fun j => (h.ordinary j).grad
  refine ⟨grads, ?_, hg, Eventually.of_forall fun i => (h.stage i).allows,
    fun n hn => Eventually.of_forall fun i => ?_⟩
  · obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
    exact ⟨M, Eventually.of_forall fun i j x y => (hC j i x y).trans
      (mul_le_mul_of_nonneg_right (hM ⟨j,rfl⟩) dist_nonneg)⟩
  · rw [Engine.net, bends, (h.stage i).toClean.bill, h.mass]
    exact hn.le.trans (sub_le_sub (price i) le_rfl)

theorem Valid.bound [Assay.Law] (h : g.Valid u) {χ lam rate : ℝ}
    (price : ∀ i, χ ≤ R.price i)
    (load : Loaded T.U R.E R.plan (fun i => R.map i (u i)) lam rate) :
    χ + (g.spectral + g.gain) ≤ rate ^ 2 / (4 * lam) := by
  obtain ⟨_, aims⟩ := aim h price
  obtain ⟨_, _, -, main⟩ := Assay.Law.assay load aims
  choose v hv e using sensor h
  have bill := main (basis R) hv
  rw [tally, add_sub, add_sub_right_comm]
  simp only [e] at bill
  refine (bill.trans (min_le_right ..)).trans (div_le_div_of_nonneg_right
    (sub_le_self _ (sq_nonneg _)) (mul_nonneg (by norm_num) load.pos.le))

end Gig

lemma tax_nonneg (R : Render a) (u v : ℝ) : 0 ≤ R.tax u v := by
  unfold Render.tax Stakes.tax Edit.tax
  positivity

/-- Audition inequality with arena slope input. -/
theorem Gig.Valid.profit [Assay.Law] {A : Arena T} {o : Bool} {q : Edit T a}
    {χ α β s} {N : ℕ+} {extra : Padding T.top}
    {ι : Type} [Fintype ι] {g : Gig (A.render o q N extra) ι} {x : A.g.X a}
    (h : g.Valid (fun i => A.rep i x))
    (cap : A.Capital) (hq : q.Valid) (price : A.Guarantees o q χ)
    (ha : 0 < α) (hb : 0 < β)
    (slope : ((A.edited o q).mix α β).SlopeLe x s) :
    χ + (g.spectral + g.gain) ≤
      (s^2 + 2 * (A.render o q N extra).tax α β) / (4 * α * β) := by
  obtain ⟨u, hu, load⟩ := cap.loaded o hq ha hb slope N extra
  unfold Arena.Sees at hu
  simp only [dist_comm (u _)] at hu
  have pay := (h.move hu).bound (price N extra) load
  refine le_trans pay (le_of_eq ?_)
  rw [div_pow, Real.sq_sqrt (by have := tax_nonneg (A.render o q N extra) α β; positivity)]
  field_simp

/-- Render-level bound for all gigs (spectral plus exceptional). -/
def Ceiling (R : Render a) (u : Raw T a) (C : ℝ) :=
  ∀ {ι : Type} [Fintype ι] (g : Gig R ι), g.Valid u → g.spectral + g.gain ≤ C

theorem ceiling [Assay.Law] {A : Arena T} {o : Bool} {q : Edit T a}
    {χ α β s} {x : A.g.X a}
    (cap : A.Capital) (hq : q.Valid) (price : A.Guarantees o q χ)
    (ha : 0 < α) (hb : 0 < β)
    (slope : ((A.edited o q).mix α β).SlopeLe x s) (N : ℕ+) (extra) :
    Ceiling (A.render o q N extra) (fun i => A.rep i x)
      ((s^2 + 2 * (A.render o q N extra).tax α β) / (4 * α * β) - χ) :=
  fun _ h => (le_sub_iff_add_le').mpr (h.profit cap hq price ha hb slope)

/-- Audition with tracks supplied on a selection of tickets. -/
theorem Ceiling.audition {u C} (cap : Ceiling R u C)
    {b : Record R} (hb : b.Valid u)
    {Z I : Type} [Fintype Z] [Fintype I] {ticket : Z → Tickets R}
    (inj : Function.Injective ticket) (t : Z → I → Track R)
    {r : ℝ} (hr : 0 < r)
    (valid : ∀ z j, (t z j).Valid u hr (ticket z))
    (apart : ∀ z i, Pairwise (fun j k => Disjoint ((t z j).event i) ((t z k).event i))) :
    ∑ z, (Tickets R).w (ticket z) * (∑ j, (t z j).win r) ≤ C - b.spectral := by
  classical
  let g : Gig R I := ⟨b,r,hr,fun k j =>
    if h : ∃ z, ticket z = k then t h.choose j else Track.blank⟩
  have onstage (z) : g.play (ticket z) = t z := by
    have h : ∃ z', ticket z' = ticket z := ⟨_, rfl⟩
    simp only [g, dite_eq_left h, inj h.choose_spec]
  have off (k) (hk : ¬ ∃ z, ticket z = k) : g.play k = fun _ => Track.blank := by
    simp only [g, dite_eq_right hk]
  have vg : g.Valid u := by
    refine ⟨hb, fun k j => ?_, fun k i => ?_⟩
    · by_cases h : ∃ z, ticket z = k
      · obtain ⟨z,rfl⟩ := h
        rw [onstage]; exact valid z j
      rw [off _ h]
      exact Track.valid_blank ..
    · by_cases h : ∃ z, ticket z = k
      · obtain ⟨z,rfl⟩ := h
        rw [onstage]; exact apart z i
      rw [off _ h]
      exact fun _ _ _ => Set.disjoint_empty _
  have win : g.gain ≤ C - b.spectral := (le_sub_iff_add_le').mpr (cap g vg)
  refine le_of_eq_of_le ?_ win
  unfold Gig.gain Lottery.avg
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ticket)), Finset.sum_image inj.injOn]
  · simp only [onstage]; rfl
  · intro k _ h
    simp at h
    simp [off k (by simpa), Track.blank, Track.win]

end OAI.NumberTheory.Langlands.BlochKato.SR.Show

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Forecast


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.SupplementaryPaths

open LaunchDepth Ports Repinning MovingDomain WaveMatch Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale] [Params]

/-! ## Runs on the pieces and on whole paths -/

section
variable [Base]
variable (r : Roll) (Ω K : Set AsymptoticVector3) (G : Placement) (P : AsymptoticVector3 → 𝓡)
variable (Y : ℕ → Motion) (x : Pack) (f : Motion)

/-- Shorter agrees with ambient on corresponding suffixes. Agrees
with fixed-wave incidence up to station gate. -/
abbrev Wake := Forecast r.c r.k x

/-- Force starts late. Only relevant starting with suffix of
station; use a common field on all paths, zero before. -/
def Late (r : Roll) (Ω : Set AsymptoticVector3) (f : Motion) : Prop :=
  EqOn f 0 (Track.toGate r.c r.k ×ˢ Ω)

/-- A run on an entire path. -/
abbrev Tour (c : LaunchDepth.Track) (i : ℕ) (Ω K : Set AsymptoticVector3)
    (G : Placement) (P : AsymptoticVector3 → 𝓡)
    (Y : Motion) (x : Pack) (f : Motion) :=
  LaunchedMotion (Track.screen c i) Ω K (c.start i) (G i) P Y (x.shorter c i) f

/-- Leg hops up to station, then full tour from there. -/
structure Cast : Prop where
  holds : Holds Ω P
  wake : Wake r x
  late : Late r Ω f
  station : Tour r.c r.k Ω K G P (Y r.k) x f
  leg {i} : i < r.k → Hop r.c i (Track.pairBand r.c i) Ω K G P (Y i)

/-- Tours with synchrony. -/
structure Journey : Prop where
  holds : Holds Ω P
  wake : Wake r x
  late : Late r Ω f
  tour {i} : i ≤ r.k → Tour r.c i Ω K G P (Y i) x f
  sync : r.Sync Ω Y

/-- Choosing different station depth for same track. -/
def Roll.thru (r : Roll) (k : ℕ) : Roll := ⟨r.c, k⟩

variable {r Ω K G P Y x f}
variable {W ε : ℝ} {k : ℕ}

omit [Base] in
theorem Roll.OK.thru (h : r.OK W ε) (le : k ≤ r.k) : (r.thru k).OK W ε :=
  ⟨h.toTimed, le.trans h.le, h.route, h.season⟩

theorem Wake.thru (h : r.OK W ε) (le : k ≤ r.k) (a : Wake r x) : Wake (r.thru k) x where
  actual := a.actual
  suffix_eq hi := a.suffix_eq (hi.trans le)
  prog hi := (a.prog (hi.trans le)).mono
    (inter_subset_inter_right _ (h.route.to_mono le h.le))

omit [Base] in
theorem Late.thru (h : r.OK W ε) (le : k ≤ r.k) (a : Late r Ω f) : Late (r.thru k) Ω f :=
  EqOn.mono (prod_mono (h.route.to_mono le h.le) Subset.rfl) a

omit [Base] in
theorem Late.zero (r : Roll) (Ω) : Late r Ω 0 := fun _ _ => rfl

theorem Journey.thru (h : r.OK W ε) (le : k ≤ r.k) (a : Journey r Ω K G P Y x f) :
    Journey (r.thru k) Ω K G P Y x f where
  holds := a.holds
  wake := a.wake.thru h le
  late := a.late.thru h le
  tour hi := a.tour (hi.trans le)
  sync := a.sync.restrict le

theorem Wake.zero (a : Wake r x) : EqOn (x.shorter r.c 0) x.ambient (Track.screen r.c 0) :=
  a.actual.mono inter_subset_right

theorem Wake.patch (h : r.OK W ε) (a : Wake r x) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r.k) :
    EqOn (x.shorter r.c i) (x.shorter r.c j) (r.patch i j) := by
  rcases hij.eq_or_lt with rfl | hij
  · exact fun _ _ => rfl
  intro t ht
  have v := Roll.patch_suffix hij ht
  exact (a.suffix_eq (hij.le.trans hj) (h.route.suffix_anti hij.le (h.le_m hj) v)).trans
    (a.suffix_eq hj v).symm

end

/-!
## The path supplement

Use Cleat.Bill to measure each piece's contribution after its
light weight. A stage's deployment charge is whatever is read off
the actual trajectory during deployment. Split it as

1. root contribution from the station (using the station light),
2. supplemental bills, one per earlier leg (using strip weights).

Thus stage transitions can use the root bill and supplements
**relative** to the previous stage. This accounting is done for the
current choice of station. The split can be changed whenever
the previous stage offers the itinerary through at least the same
range of keys. For the actual split, see `Journey.split` in `Stitch`.
-/

abbrev Stream := 𝓡 → AsymptoticVector3 → AsymptoticVector3

def dim (w : 𝓡 → 𝓡) (b : Stream) : Stream :=
  fun t => w t • b t

def beam (Ω : Set AsymptoticVector3) (Y : Motion) (w : 𝓡 → 𝓡) :=
  dim w (aura Ω Y)

variable [HarmonicTransfer.Return.Baseline]

def charge (Ω : Set AsymptoticVector3) (Y : Motion) (w : 𝓡 → 𝓡) : Bill :=
  emit (beam Ω Y w)

/-- The actual source. -/
abbrev deployed (χ : Light) (Ω : Set AsymptoticVector3) (Y : ℕ → Motion) :=
  beam Ω (Y 0) (χ 0)

/-- Supplements as read from a family of motions (even if not
yet assembled). Use on legs i < k. -/
def coupon (χ : Light) (Ω : Set AsymptoticVector3) (Y : ℕ → Motion) (i : ℕ) :=
  charge Ω (Y i) (strip χ i)

def extras (k : ℕ) (u : ℕ → Bill) : Bill :=
  ∑ i ∈ Finset.range k, u i

/-- A deployment is split exactly (this is the premise for comparing
supplements in two deployments). -/
def Split (k : ℕ) (total station : Bill) (u : ℕ → Bill) : Prop :=
  total = station + extras k u

omit [HarmonicTransfer.Return.Baseline]
variable {k : ℕ} {u v : ℕ → Bill} {s b : Bill}

theorem extras_congr (h : ∀ i, i < k → u i = v i) : extras k u = extras k v :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

theorem extras_sub (k : ℕ) (u v : ℕ → Bill) :
    extras k (u - v) = extras k u - extras k v :=
  Finset.sum_sub_distrib u v

theorem Split.congr (h : Split k s b u) (e : ∀ i, i < k → u i = v i) :
    Split k s b v := by
  rwa [Split, ← extras_congr e]

end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes

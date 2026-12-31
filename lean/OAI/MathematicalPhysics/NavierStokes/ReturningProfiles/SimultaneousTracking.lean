module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Simultaneous tracking: common basin and settings space

(Paper V, introductions to Theorems 1.7 and 1.8.)
We also include the identification of `M` with a product over any
finite subordinate compact partition. In `Realize` we see that for good schedules
the settings map continuously maps `B` into `M`.

Times in `M`, `observe`, `map` are physical; all profiles and poses
are in viscosity-one units. In particular changing time units for
these settings does *not* shift the pose clock.
-/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-- Schedule of classes on a compact set of positive viscosities.
Also allow the empty set. -/
structure Schedule where
  K : Set ℝ
  compact : IsCompact K
  positive : K ⊆ Ioi 0
  assign : K → ProfileClass

namespace Schedule

/-- Convert the time coordinate of a settings triple. -/
def units (ν : ℝ) (a : Settings) : Settings :=
  (ν * a.1, a.2)

/-- The settings from a physical launch in E. -/
def readout (ν : ℝ) (f : E) : Settings :=
  units ν⁻¹ (settingsMap (ν⁻¹ • f))

/-- The ancient slice, physical velocity. -/
def sliceAt (ν : ℝ) (a : Settings) : E :=
  ν • slice (units ν a)

section
variable (s : Schedule)

instance : CompactSpace s.K := isCompact_iff_compactSpace.mp s.compact

theorem pos (ν : s.K) : 0 < ν.val := s.positive ν.property

/-- The affirmative condition in Theorem 1.7. -/
def Good : Prop := IsLocallyConstant s.assign ∧ ∀ ν, (s.assign ν).Stable

/-- Common basin. -/
def B : Set H :=
  {f | ∀ ν : s.K, ν.val⁻¹ • f ∈ (s.assign ν).basin}

/-- Space of settings. We use the ambient metric: uniform distance on
triples, with the max metric on triples using L⁴ distance on poses. -/
def M : Set C(s.K, Settings) :=
  {a | ∀ ν, a ν ∈ (s.assign ν).settings}

/-- Auxiliary basin, allowing the launch to depend on viscosity and
be just in E. -/
def Ω : Set C(s.K, E) :=
  {w | ∀ ν : s.K, ν.val⁻¹ • w ν ∈ (s.assign ν).basinE}

/-- Settings map for families of launches in E (when each is in
the corresponding basin and the schedule is good). -/
def observe (w : C(s.K, E)) : C(s.K, Settings) :=
  ContinuousMap.mkD (fun ν => readout ν (w ν)) 0

/-- Viscosity-dependent prescription by ancient slices. -/
def ancient (a : C(s.K, Settings)) : C(s.K, E) :=
  ContinuousMap.mkD (fun ν => sliceAt ν (a ν)) 0

/-- Σ: settings for a *common* launch f (via the inclusion H → E).
As with `observe` and `ancient`, totalized outside the domain. -/
def map (f : H) : C(s.K, Settings) :=
  s.observe (.const _ (incl f))

end

/-!
## Cutting up the viscosity domain

The settings space is isometric to a finite product
over any finite compact partition subordinate to the assignment. The factors
are continuous-map spaces taking values in the individual classes'
settings spaces (i.e., as in V 1.8). A partition exists in the locally
constant case.
-/

structure Partition (s : Schedule) (ι : Type) where
  piece : ι → Set s.K
  profile : ι → ProfileClass
  closed (i : ι) : IsClosed (piece i)
  cover (ν : s.K) : ∃! i, ν ∈ piece i
  assigned (i : ι) : ∀ ν ∈ piece i, s.assign ν = profile i

/-- The partition by actual fibers (index type finite by
`IsLocallyConstant.range_finite`). -/
def fibers {s : Schedule} (h : IsLocallyConstant s.assign) : s.Partition (range s.assign) where
  piece i := {ν | s.assign ν = i.val}
  profile i := i
  closed i := h.isClosed_fiber i
  cover ν := ⟨⟨s.assign ν, ν, rfl⟩, rfl, fun _ hi => Subtype.ext (Eq.symm hi)⟩
  assigned _ _ hν := hν

/-- Sections valued in a class-dependent space. In particular
`s.M = s.sections ProfileClass.settings` (definitionally). -/
def sections (s : Schedule) {X : Type} [MetricSpace X] (w : ProfileClass → Set X) :
    Set C(s.K, X) :=
  {a | ∀ ν, a ν ∈ w (s.assign ν)}

/-- For constant assignments, the single-factor presentation. -/
def constantFactor {s : Schedule} {P : ProfileClass} (h : ∀ ν, s.assign ν = P)
    {X : Type} [MetricSpace X] (w : ProfileClass → Set X) :
    s.sections w ≃ᵢ C(s.K, w P) where
  toFun a := ⟨_, a.val.continuous.subtype_mk fun ν => h ν ▸ a.property ν⟩
  invFun a := ⟨⟨_, continuous_subtype_val.comp a.continuous⟩,
    fun ν => by rw [h ν]; exact (a ν).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun a b := by
    rw [ContinuousMap.edist_eq_iSup, Subtype.edist_eq, ContinuousMap.edist_eq_iSup]; rfl

namespace Partition

variable {s : Schedule} {ι : Type} (d : s.Partition ι)
variable {X : Type} [MetricSpace X] (w : ProfileClass → Set X)

instance (i : ι) : CompactSpace (d.piece i) :=
  isCompact_iff_compactSpace.mp (d.closed i).isCompact

/-- Restrict to the pieces. -/
def split (a : s.sections w) (i : ι) : C(d.piece i, w (d.profile i)) :=
  let mem (ν : d.piece i) : a.val ν ∈ w (d.profile i) :=
    d.assigned _ _ ν.property ▸ a.property ν
  ⟨_, (a.val.continuous.comp continuous_subtype_val).subtype_mk mem⟩

variable [Fintype ι]

theorem isOpen (i : ι) : IsOpen (d.piece i) := by
  have : (d.piece i)ᶜ = ⋃ j : {j // j ≠ i}, d.piece j := by
    ext ν
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := (d.cover ν).exists
      exact ⟨⟨j, fun hji => h (hji ▸ hj)⟩, hj⟩
    · rintro ⟨j, hj⟩ h
      exact j.property ((d.cover ν).unique hj h)
  rw [← isClosed_compl_iff, this]
  exact isClosed_iUnion_of_finite fun _ => d.closed _

theorem split_isometry : Isometry (d.split w) := by
  rw [isometry_iff_dist_eq]
  intro a b
  have iff (r : ℝ) (hr : 0 ≤ r) : dist (d.split w a) (d.split w b) ≤ r ↔ dist a b ≤ r := by
    simp only [Subtype.dist_eq, dist_pi_le_iff hr, ContinuousMap.dist_le hr]
    constructor
    · intro h ν
      obtain ⟨i, hi⟩ := (d.cover ν).exists
      exact h i ⟨ν, hi⟩
    · exact fun h i ν => h ν
  exact le_antisymm ((iff _ dist_nonneg).mpr le_rfl) ((iff _ dist_nonneg).mp le_rfl)

theorem split_onto : Function.Surjective (d.split w) := by
  intro g
  let f (i : ι) : C(d.piece i, X) :=
    ⟨_, continuous_subtype_val.comp (g i).continuous⟩
  let a : C(s.K, X) :=
    ContinuousMap.liftCover d.piece f
      (fun i j ν hi hj => by cases (d.cover ν).unique hi hj; rfl)
      (fun ν => (d.cover ν).exists.imp fun i hi => (d.isOpen i).mem_nhds hi)
  have eq (i : ι) (ν : d.piece i) : a ν = (g i ν).val :=
    show a ν = f i ν from ContinuousMap.liftCover_coe _
  have ha (ν : s.K) : a ν ∈ w (s.assign ν) := by
    obtain ⟨i, hi⟩ := (d.cover ν).exists
    rw [d.assigned _ _ hi]
    exact (eq i ⟨ν, hi⟩).symm ▸ (g i ⟨ν, hi⟩).property
  exact ⟨⟨a, ha⟩, funext fun i => ContinuousMap.ext fun ν => Subtype.ext (eq i ν)⟩

/-- Product presentation by restriction (in particular for `s.M`). -/
def factor : s.sections w ≃ᵢ (∀ i, C(d.piece i, w (d.profile i))) where
  toEquiv := Equiv.ofBijective (d.split w) ⟨(d.split_isometry w).injective, d.split_onto w⟩
  isometry_toFun := d.split_isometry w

theorem factor_apply (a : s.sections w) (i : ι) (ν : d.piece i) :
    (d.factor w a i ν).val = a.val ν := rfl

end Partition
end Schedule
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

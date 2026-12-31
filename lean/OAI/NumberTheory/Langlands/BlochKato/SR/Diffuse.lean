module

public import OAI.NumberTheory.Langlands.BlochKato.SR.MintRig
public import OAI.Analysis.Langlands.LinearLimit
public import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.Analysis.Langlands.Age.Profile

/-!
# Diffusing a meter through weak means

To transfer local data through the two levels of recovery, we
use a weak limit through the fleet and then evaluate along the
spot. The result is a linear meter; constants independent of
the modifications (such as continuous label data) can often be
pinned on it as well.

Meters are entirely local to the positive part of the profile,
so we first mask their input samples.
-/

@[expose] public noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {L : Layer R D}

namespace Slot

def patch (s : Slot L) (i) : Set (L.s i).Ω :=
  {ω | 0 < s.f ((L.s i).label ω)}

variable {s : Slot L}

theorem paper (s : Slot L) : Paper R.M s.f :=
  ⟨s.tile.nonneg, s.tile.compact, s.tile.continuous, s.tile.test⟩

theorem active (p : s.Place) : ∀ᶠ r in p.val.U.f, r.2 ∈ s.patch r.1 :=
  (s.tile.continuous.continuousAt.tendsto.comp p.val.tendsto).eventually
    (lt_mem_nhds p.val.pos)

theorem tendsto (p : s.Place) {t : R.Time → ℝ} (ht : Continuous t) :
    Tendsto (fun r => t ((L.s r.1).label r.2)) p.val.U.f (𝓝 (t p.z)) :=
  ht.continuousAt.tendsto.comp p.val.tendsto

end Slot
namespace Armada

open Analysis.Langlands

variable (A : Armada L) (s : Slot L)

include A in
theorem proj i : MeasurePreserving (L.s i).label (L.s i).μ (TimeGroup.kappa R.G) := by
  obtain ⟨j,_⟩ := (Eventually.of_forall (f := (A.F i).U.f) (fun _ => trivial)).exists
  exact ((A.sails i).ready.law j).proj

include A in
theorem meas i : MeasurableSet (s.patch i) :=
  measurableSet_lt measurable_const (s.tile.continuous.measurable.comp (A.proj i).measurable)

include A in
theorem sigma i : SigmaFinite (L.s i).μ :=
  SigmaFinite.of_map _ (A.proj i).measurable.aemeasurable
    (by rw [(A.proj i).map_eq]; infer_instance)

abbrev Sample := A.relay.Sample

def lab (r : A.Sample) := (L.s r.1.1).label r.2

set_option backward.isDefEq.respectTransparency.types false in
/-- Active filter. Does *not* depend on spot. -/
def active : Filter A.Sample :=
  A.U.f.bind fun k => map (Sigma.mk k) ((A.relay.B k).here s.f)

set_option backward.isDefEq.respectTransparency.types false in
theorem along : Tendsto (fun r => r.1) (A.active s) A.U.f :=
  fun t h => show ∀ᶠ k in A.U.f, ∀ᶠ _ in (A.relay.B k).here s.f, k ∈ t from
    (eventually_mem_set.mpr h).mono fun _ hk => Eventually.of_forall fun _ => hk

theorem eventually_iff {p : A.Sample → Prop} : (∀ᶠ r in A.active s, p r) ↔
    ∀ᶠ i in L.U.f, ∀ᶠ j in (A.F i).U.f, ∀ᵐ ω ∂(L.s i).μ,
      ω ∈ s.patch i → p ⟨⟨i,j⟩,ω⟩ :=
  eventually_congr (.of_forall fun i =>
    eventually_congr (.of_forall fun j => ((A.F i).B j).here_iff s.f))

theorem pos : ∀ᶠ r in A.active s, 0 < s.f (A.lab r) :=
  (A.eventually_iff s).mpr (.of_forall fun _ => .of_forall fun _ => .of_forall fun _ h => h)

abbrev bills (i) := fun j => ((A.F i).B j).bill

def mask (i : L.I) :
    (A.Sample → ℝ) →ₗ[ℝ] ((A.F i).I → (L.s i).Ω → ℝ) where
  toFun X j := (s.patch i).indicator fun ω => X ⟨⟨i,j⟩,ω⟩
  map_add' := by
    intros; ext j ω; by_cases h : ω ∈ s.patch i <;> simp [h]
  map_smul' := by
    intros; ext j ω; by_cases h : ω ∈ s.patch i <;> simp [h]

def fog (i : L.I) : (A.Sample → ℝ) →ₗ[ℝ] ((L.s i).Ω → ℝ) :=
  letI := A.sigma i
  (weakMean (A.F i).U.ultra (A.bills i)).comp (A.mask s i)

abbrev Guard (X : A.Sample → ℝ) := Guarded (A.active s) X

variable {s} {X : A.Sample → ℝ}

theorem guard_mask (h : A.Guard s X) :
    ∃ C, ∀ᶠ i in L.U.f, ∀ᶠ j in (A.F i).U.f, ∀ᵐ ω ∂(L.s i).μ,
      |A.mask s i X j ω| ≤ C := by
  obtain ⟨C,h⟩ := h
  refine ⟨|C|, ((A.eventually_iff s).mp h).mono fun i hi => hi.mono fun j hj => hj.mono fun ω hω => ?_⟩
  by_cases e : ω ∈ s.patch i
  · simpa [mask, e] using (hω e).trans (le_abs_self _)
  · simp [mask, e]

theorem bdd (h : A.Guard s X) :
    ∀ᶠ i in L.U.f, WeakMean.Bdd (A.F i).U.ultra (L.s i).μ (A.mask s i X) := by
  obtain ⟨_,g⟩ := A.guard_mask h
  exact g.mono fun _ gi => ⟨_,gi⟩

abbrev Captures (i) := WeakMean.Weak (A.F i).U.ultra (A.bills i)

theorem fog_captures (h : A.Guard s X) :
    ∀ᶠ i in L.U.f, A.Captures i (A.mask s i X) (A.fog s i X) := by
  filter_upwards [A.bdd h] with i hi
  let := A.sigma i
  exact WeakMean.weak _ hi

theorem fog_bdd (h : A.Guard s X) :
    ∃ C, ∀ᶠ i in L.U.f, ∀ᵐ ω ∂(L.s i).μ, |A.fog s i X ω| ≤ C := by
  obtain ⟨C,g⟩ := A.guard_mask h
  use C
  filter_upwards [g] with i hi
  let := A.sigma i
  exact WeakMean.abs_le _ hi

theorem fog_nonneg (h : A.Guard s X) (hx : ∀ᶠ r in A.active s, 0 ≤ X r) :
    ∀ᶠ i in L.U.f, ∀ᵐ ω ∂(L.s i).μ, 0 ≤ A.fog s i X ω := by
  filter_upwards [A.bdd h, (A.eventually_iff s).mp hx] with i hi hi'
  let := A.sigma i
  refine WeakMean.nonneg _ hi (hi'.mono fun j hj => hj.mono fun ω hω => ?_)
  by_cases e : ω ∈ s.patch i
  · simpa [mask, e] using hω e
  · simp [mask, e]

def readout (p : s.Place) : (A.Sample → ℝ) →ₗ[ℝ] ℝ :=
  (linearLimit p.val.U.f).comp (show _ →ₗ[ℝ] _ from {
    toFun := fun X q => A.fog s q.1 X q.2
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp })

theorem tendsto_fog (p : s.Place) (h : A.Guard s X) :
    Tendsto (fun q => A.fog s q.1 X q.2) p.val.U.f (𝓝 (A.readout p X)) := by
  obtain ⟨_,g⟩ := A.fog_bdd h
  exact linearLimit_tendsto (p.val.lift _ g)

def meter (p : s.Place) : BillMeter (A.active s) where
  e := A.readout p
  nonneg h hx := ge_of_tendsto (A.tendsto_fog p h) (p.val.lift _ (A.fog_nonneg h hx))

variable {x : ∀ i, (L.s i).Ω → ℝ}

theorem reports_mask (p : s.Place) (h : A.Guard s X)
    (hx : ∀ᶠ i in L.U.f, A.Captures i (A.mask s i X) ((s.patch i).indicator (x i))) :
    Tendsto (fun q => x q.1 q.2) p.val.U.f (𝓝 ((A.meter p).e X)) := by
  have e : ∀ᶠ i in L.U.f, A.fog s i X =ᵐ[(L.s i).μ] (s.patch i).indicator (x i) := by
    filter_upwards [A.fog_captures h, hx] with i hi hi'
    let := A.sigma i
    exact hi.congr hi' (.of_forall fun _ => EventuallyEq.rfl)
  refine (A.tendsto_fog p h).congr' ?_
  filter_upwards [p.val.lift _ e, Slot.active p] with q eq qmem
  exact eq.trans (Set.indicator_of_mem qmem _)

/-- The readout is obtained specifically on any available weak limit. -/
theorem reports (p : s.Place) (h : A.Guard s X)
    (hx : ∀ᶠ i in L.U.f, A.Captures i (fun j ω => X ⟨⟨i,j⟩,ω⟩) (x i)) :
    Tendsto (fun q => x q.1 q.2) p.val.U.f (𝓝 ((A.meter p).e X)) := by
  apply A.reports_mask p h
  filter_upwards [hx] with i hi
  have mul (u t : (L.s i).Ω → ℝ) :
      (s.patch i).indicator u * t = u * (s.patch i).indicator t := by
    ext ω
    by_cases e : ω ∈ s.patch i <;> simp [e]
  constructor
  · intro t ht
    rw [mul]
    exact hi.integrable (ht.indicator (A.meas s i))
  · intro t ht
    rw [mul]
    exact (hi.tendsto (ht.indicator (A.meas s i))).congr
      fun _ => congrArg _ (mul _ t).symm

theorem normal (p : s.Place) : (A.meter p).Normal :=
  tendsto_nhds_unique (A.reports p (X := 1) (x := fun _ _ => 1)
    (Guarded.const _) (.of_forall fun _ => WeakMean.weak_num _)) tendsto_const_nhds

theorem loc_read (p : s.Place) {t : R.Time → ℝ} (ht : Continuous t) :
    (A.meter p).Read (fun r => t (A.lab r)) (t p.z) := by
  have h := s.paper.guard (A.pos s) ht
  refine ⟨h, tendsto_nhds_unique (A.reports_mask p h
    (x := fun i ω => t ((L.s i).label ω)) ?_) (Slot.tendsto p ht)⟩
  refine .of_forall fun i => WeakMean.weak_const (f := (s.patch i).indicator
    fun ω => t ((L.s i).label ω)) ?_
  intro u hu
  obtain ⟨C,hb⟩ := s.tile.compact.hasCompactSupport.exists_bound_of_continuousOn ht.continuousOn
  refine (hu.abs.const_mul |C|).mono' ?_ (.of_forall fun ω => ?_)
  · exact ((ht.measurable.comp (A.proj i).measurable).indicator (A.meas s i)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  · rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (u _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    by_cases e : ω ∈ s.patch i
    · rw [Set.indicator_of_mem e]
      change 0 < s.f ((L.s i).label ω) at e
      exact (hb _ (subset_tsupport _ e.ne')).trans (le_abs_self _)
    · simp [e]

def beam (p : s.Place) : A.relay.Beam p where
  l := A.active s
  along := A.along s
  active := A.pos s
  m := A.meter p
  normal := A.normal p
  loc ht := (A.normal p).pin_of_sq (A.loc_read p ht) (A.loc_read p (ht.pow 2))

end Armada
end OAI.NumberTheory.Langlands.BlochKato.SR

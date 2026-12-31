module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Summit
public import OAI.NumberTheory.Langlands.LMS.Average
import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.BLine.Radius
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry

/-!
# Aggregate speeds and paths on evaluation pieces

Suppose endpoints are chosen from a finite list of H1.6 inputs.
(Thus harmonic-length hypothesis for **each** such description.)
Their energy (squared distance from start) profiles are WPSH. So if the average energy
is constant, each energy is constant: on an open disk any finite
collection of WPSH functions has approximate common maxima over
pairs of points.

In particular if path speed is constant on aggregate, each leg
travels proportionately to its H1.6 endpoint, and those individual
speeds are constant on the open disk.

See `relay` to implement the variant at any sector, i.e., matching
all evaluations of a measured path at the comparison sites.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open Persistence Arith Digit BLine _root_.MeasureTheory _root_.Filter _root_.Topology

variable {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p}

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}

variable [μ.IsOpenPosMeasure]

/-- Constant averages of WPSH profiles, finitely many profiles with
continuous samples: each profile constant on an open disk. -/
private lemma constant [IsProbabilityMeasure μ]
    (f : Ω → C p → ℝ) (fin : (Set.range f).Finite) (w : ∀ i, WPSHOn a.openDisk (f i))
    (hc : ∀ z, pt z ∈ a.openDisk → Continuous (fun i => f i z))
    {c} (avg : ∀ z, pt z ∈ a.openDisk → LMS.Average μ c (fun i => f i z))
    {z} (hz : pt z ∈ a.openDisk) (i) :
    f i z = f i 0 := by
  by_cases hz' : z = 0
  · rw [hz']
  let d : Disk (C p) := ⟨0, ‖z‖, norm_pos_iff.mpr hz', z, rfl⟩
  have sub : d.closed ⊆ a.openDisk := by
    have : d.r < pRad p a.d := by
      change dist z 0 < _ at hz
      rwa [dist_zero_right] at hz
    exact fun _ h => lt_of_le_of_lt h this
  have zmem : pt z ∈ d.closed := by change dist z 0 ≤ ‖z‖; simp
  have z0 : pt 0 ∈ d.closed := by change dist 0 0 ≤ d.r; simpa using d.pos.le
  let F i := max (f i z) (f i 0)
  let b := ∫ i, F i ∂μ
  have a1 := avg z hz
  have a0 := avg _ zero_disk
  have hF : LMS.Average μ b F := ⟨a1.integrable.sup a0.integrable, rfl⟩
  have bc : b ≤ c := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    have vg := sub d.g_mem_closed
    have ev : ∀ᶠ y in d.g.access, ∀ g ∈ Set.range f, max (g z) (g 0) ≤ g y + ε := by
      rw [fin.eventually_all]
      rintro _ ⟨j, rfl⟩
      have bd {x} (hx : pt x ∈ d.closed) : f j x ≤ extend (f j) d.g :=
        (w j _ (sub hx)).extend_pt.symm.trans_le (((w j).mono sub).disk_le hx)
      exact ((w j _ vg).tendsto_access.add_const ε).eventually
        (le_mem_nhds ((max_le (bd zmem) (bd z0)).trans_lt (lt_add_of_pos_right _ he)))
    obtain ⟨y, hy, hy'⟩ := (((d.g.tendsto_pt_cn.mono_left d.g.access_le).eventually
      (disk_open.mem_nhds vg)).and ev).exists
    exact hF.le ((avg _ hy).add (.const _))
      (Eventually.of_forall fun j => hy' _ ⟨j, rfl⟩)
  have le1 : (fun j => f j z) ≤ᵐ[μ] F := Eventually.of_forall fun _ => le_max_left ..
  have le0 : (fun j => f j 0) ≤ᵐ[μ] F := Eventually.of_forall fun _ => le_max_right ..
  have eq := le_antisymm (a1.le hF le1) bc
  have ae := ((a1.eq_iff hF le1).mp eq).trans ((a0.eq_iff hF le0).mp eq).symm
  exact congrFun (Measure.eq_of_ae_eq ae (hc _ hz) (hc _ zero_disk)) i

theorem relay_interp {Y : Ω → Type*} [∀ i, MetricSpace (Y i)] [∀ i, CAT0 (Y i)]
    (X : ∀ i, ℝ → Y i) {M c v : ℝ} (hM : 0 < M)
    (C : ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M,
      Continuous (fun j => dist (X j s) (X j t) ^ 2))
    (S : ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M,
      LMS.Average μ (c * (s - t) ^ 2) (fun j => dist (X j s) (X j t) ^ 2))
    (hv : v ∈ Set.Icc 0 M) (i) :
    X i v = interp (X i 0) (X i M) (v/M) := by
  have h0 : 0 ∈ Set.Icc 0 M := ⟨le_rfl, hM.le⟩
  have h1 : M ∈ Set.Icc 0 M := ⟨hM.le, le_rfl⟩
  have ok {v} (hv : v ∈ Set.Icc 0 M) : v / M ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hv.1 hM.le, (div_le_one hM).mpr hv.2⟩
  let a := v/M
  let f j := (1-a)*dist (X j 0) (X j v) ^ 2 + a*dist (X j M) (X j v) ^ 2 -
    a*(1-a)*dist (X j 0) (X j M) ^ 2
  have cf : Continuous f :=
    ((continuous_const.mul (C _ h0 _ hv)).add (continuous_const.mul (C _ h1 _ hv))).sub
      (continuous_const.mul (C _ h0 _ h1))
  have bd j : dist (interp (X j 0) (X j M) a) (X j v) ^ 2 ≤ f j := by
    unfold f
    exact dist_interp_sq_le _ _ _ (ok hv).1 (ok hv).2
  have avg : LMS.Average μ 0 f := by
    convert (((S _ h0 _ hv).const_mul (1-a)).add ((S _ h1 _ hv).const_mul a)).sub
      ((S _ h0 _ h1).const_mul (a*(1-a))) using 1
    unfold a
    field_simp
    ring
  have ae := (avg.zero_iff (Eventually.of_forall fun j => (sq_nonneg _).trans (bd j))).mp rfl
  have eq : f i = 0 := congrFun (Measure.eq_of_ae_eq ae cf continuous_const) i
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((bd i).trans_eq eq) (sq_nonneg _)))).symm

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}
  {P : Portable B T} [EvalRank] [Digit.API]

section
variable [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
    (h : P.Correct) (j : Marking.JointAt P.marking p)
    (had : (Study.line (C p)).Admissible)
include h j had

attribute [local instance] Summit.pp

lemma Summit.wpsh (s : Summit a) : WPSHOn a.openDisk s.energy := by
  have hd : (Study.line (C p)).Domain a.openDisk := ⟨had, disk_open, Set.subset_univ _⟩
  obtain ⟨e⟩ := (inferInstance : Nonempty (B.prime p).Eval)
  have marked := (j e hd).markOn ((h.register s.rate hd s.moves).mem e)
  refine ((Jensen.MarkOn.const 0).dist_sq marked disk_open (j e hd)).congr ?_
  intro v hv
  filter_upwards [v.tendsto_pt_cn.eventually (disk_open.mem_nhds hv)] with z hz
  exact (s.energy_eq h e hz).symm

lemma relay_fast [IsProbabilityMeasure μ]
    (S : Ω → Summit a) (fin : (Set.range S).Finite)
    (hc : ∀ z, pt z ∈ a.openDisk → Continuous (fun i => (S i).energy z))
    {c} (avg : ∀ z, pt z ∈ a.openDisk → LMS.Average μ c (fun i => (S i).energy z))
    (i) : (S i).Fast := by
  have fin' : (Set.range (Summit.energy ∘ S)).Finite := by rw [Set.range_comp]; exact fin.image _
  exact fun _ hz => constant _ fin' (fun i => (S i).wpsh h j had) hc avg hz i

end

variable [B.R.SystemGrouping] {v : B.R.Place} {A : Row B.R.B}

namespace Leg

open Langlands

variable (l : Leg P a A) (h : P.Correct) (hv : v.SectorOf (B.prime p))
include h hv

lemma rep_measure (e : v.Eval) (z) :
    (∀ q, v.sections.rep (l.measure v z q) e =
      interp 0 (v.sections.rep (l.measure v z 1) e) q) ∧
    (pt z ∈ a.openDisk → dist 0 (v.sections.rep (l.measure v z 1) e) ^ 2 = l.s.energy z) := by
  obtain ⟨f, _, _, _, hf⟩ := hv.system.eval
  unfold measure
  have eq q : v.sections.rep ((B.prime p).res v (l.line z q)) e =
      interp 0 (f e (l.tip (e.expand _) z)) q := by
    rw [← (hf (l.regular h z q).1).2, (l.regular h z q).2]
    rw [((f e).isometry A).interp, (f e).map_zero]
  rw [eq 1, interp_one]
  refine ⟨eq, fun hz => ?_⟩
  rw [← (f e).map_zero, ((f e).isometry A).dist_eq, l.tip_energy h _ hz]

lemma good_measure (z q) : v.sections.Good (l.measure v z q) := by
  obtain ⟨_, _, _, _, hf⟩ := hv.system.eval
  exact (hf (l.regular h z q).1).1

lemma measure_interp (z q) : l.measure v z q = interp 0 (l.measure v z 1) q := by
  apply ((v.sections.eq_iff_rep ..)).mpr
  filter_upwards [v.sections.rep_interp 0 (l.measure v z 1) q] with e he
  rw [(l.rep_measure h hv e z).1 q, he, v.sections.rep_zero_exact]

end Leg

/-- Grouped paths. Assume the path measured by good sections on the disk,
speed in the ordinary distance, and matching to endpoints at each evaluation.
Then the paths agree there with the corresponding legs all through the open
disk; and those legs have the speed condition for Blade comparison.
At height zero agreement doesn't even need this open disk restriction.

Here legs use a common maximum height `M`, so they read
`leg.measure v z (t / M)` at height `t`.
-/
theorem relay [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
    (h : P.Correct) (j : Marking.JointAt P.marking p)
    (had : (Study.line (C p)).Admissible)
    (hv : v.SectorOf (B.prime p))
    {x : C p → ℝ → v.system A} {M} (speed : Speed a M 0 x)
    (good : ∀ z ∈ a.disk, ∀ t ∈ Set.Icc 0 M, v.sections.Good (x z t))
    (l : v.Eval → Leg P a A) (fin : (Set.range (fun e => (l e).s)).Finite)
    (top : ∀ e z, pt z ∈ a.openDisk →
      v.sections.rep (x z M) e = v.sections.rep ((l e).measure v z 1) e)
    (e) :
    (l e).s.Fast ∧ ∀ z ∈ a.disk, ∀ t ∈ Set.Icc 0 M, (pt z ∈ a.openDisk ∨ t = 0) →
      v.sections.rep (x z t) e = v.sections.rep ((l e).measure v z (t/M)) e := by
  obtain ⟨c, hc⟩ := speed.speed
  let X z (e : v.Eval) t := v.sections.rep (x z t) e
  have start z (hz : z ∈ a.disk) e : X z e 0 = 0 := by
    unfold X; rw [speed.start _ hz, v.sections.rep_zero_exact]
  have C z (hz : z ∈ a.disk) s (hs : s ∈ Set.Icc 0 M) t (ht : t ∈ Set.Icc 0 M) :
      Continuous (fun e => dist (X z e s) (X z e t) ^ 2) :=
    (v.sections.continuous_dist (good _ hz _ hs) (good _ hz _ ht)).pow 2
  have S z (hz : z ∈ a.disk) s (hs : s ∈ Set.Icc 0 M) t (ht : t ∈ Set.Icc 0 M) :
      LMS.Average v.law (c^2 * (s - t)^2) (fun e => dist (X z e s) (X z e t) ^ 2) := by
    refine ⟨v.sections.integrable_dist_sq .., ?_⟩
    unfold X
    rw [v.sections.integral_dist_sq, hc z hz _ hs _ ht, mul_pow, sq_abs]
  constructor
  · have sub z (hz : pt z ∈ a.openDisk) : z ∈ a.disk := by
      change dist z 0 < _ at hz
      rw [dist_zero_right] at hz
      exact hz.le
    have eq z (hz : pt z ∈ a.openDisk) :
        (fun e => (l e).s.energy z) = (fun e => dist (X z e 0) (X z e M) ^ 2) := by
      funext e
      rw [start z (sub z hz)]
      unfold X
      rw [top e _ hz, ((l e).rep_measure h hv e z).2 hz]
    have h0 : 0 ∈ Set.Icc 0 M := ⟨le_rfl, speed.top_pos.le⟩
    have h1 : M ∈ Set.Icc 0 M := ⟨speed.top_pos.le, le_rfl⟩
    exact relay_fast h j had _ fin
      (fun z hz => eq z hz ▸ C z (sub z hz) _ h0 _ h1)
      (fun z hz => eq z hz ▸ S z (sub z hz) _ h0 _ h1)
      e
  · intro z hz t ht ht'
    rw [((l e).rep_measure h hv e z).1]
    change X z e t = _
    rcases ht' with ho|rfl
    · rw [relay_interp (X z) speed.top_pos (C z hz) (S z hz) ht e, start z hz, ← top e z ho]
    · rw [start z hz, zero_div, interp_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

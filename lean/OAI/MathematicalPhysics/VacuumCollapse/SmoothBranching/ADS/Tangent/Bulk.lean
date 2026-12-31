module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectDataScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Evolution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlicedPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Dense schedules and bulk convergence for regular tangent experiments

Proof of the `DenseAPI` of `Limits`. See its docstring for conventions
and ADj for manuscript context.

* Dense schedules: suffices that center hits imply spacetime realization
  (`BulkTheorem`).
* For this realization we reduce to placements on one compact window
  at a time, chosen to have good causality.
* Center slices: fit into these coordinates, persist with timing.
* Consuming the windows: solutions for the perturbed problem embed into
  the greatest development.
* Solving: compact Cauchy stability for the solutions in the windows
  (varying cosmological constant).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix
noncomputable section
open SmoothBranching.Extensions

/-!
# Dense schedules

ADj2.4. Uncountably many tangent requests exhaustible with finite lists.

Test economy: a property of results is affordable for an experiment if
it follows from success on finitely many windows at some precision.
This defines a filter on possible results (centers, offsets, universes, ...).
We show all these filters for valid experiments are based in a single
countable family of properties. Work with finite intersections of
simple tests: a jet observable carries points of some box into some box.

Then:

* To realize one experiment on a given sequence, exhaust in that basis.
* To offer an arbitrary set of experiments for realization along a given
  sequence, request a dense schedule: for each relevant basis element,
  eventually enforce it via some experiment affording it.
* If these options work, a single universal choice of basis element
  at each index realizes each experiment along some subsequence.
-/

section
open _root_.Filter _root_.Set
open scoped _root_.ContDiff Matrix.Norms.Elementwise Topology

/-- Spacetime realization follows from center hits. -/
@[expose] public def BulkTheorem : Prop :=
  ∀ (E : Experiment), E.Valid → ∀ (R : ℕ → Scale) (X : ℕ → Universe)
    (c : ∀ n, Center (X n)) (m : ℕ → ℕ), Tendsto m atTop atTop →
    (∀ᶠ n in atTop, (R n).Good (m n) ∧ (R n).Comp (m n) (X n)) →
    (∀ k, ∀ᶠ n in atTop, (c n).Hit (R n) E.data k) →
    E.bulk R X

/-! ## Separability of observations -/

universe u
section
variable {Ω : Type u} {A B : Type} [TopologicalSpace A] [PseudoMetricSpace B]

/-- A family of pointwise observations, possibly restricted to some guard set.
Think allowed chart in a chart family. Each observation may fail (invalid
domain); if it succeeds it returns a value in B. -/
structure Observation (Ω : Type u) (A B : Type) where
  guard : Set A
  valid : Ω → A → Prop
  value : Ω → A → B

namespace Observation

variable (w : Observation Ω A B)

/-- Observational convergence on an open set, uniform on compacta. -/
def Converges (l : Filter Ω) (U : Set A) (f : A → B) : Prop :=
  ∀ K : Set A, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r in l, ∀ x ∈ K, x ∈ w.guard → w.valid r x ∧ dist (w.value r x) (f x) < ε

open TopologicalSpace

variable [SecondCountableTopology A] [SecondCountableTopology B]

def boxes : Set (Set Ω) :=
  ⋃ U ∈ countableBasis A, ⋃ V ∈ countableBasis B,
    {{r | ∀ x ∈ U, x ∈ w.guard → w.valid r x ∧ w.value r x ∈ V}}

theorem countable_boxes : w.boxes.Countable :=
  (countable_countableBasis _).biUnion (fun _ _ =>
    (countable_countableBasis _).biUnion (fun _ _ => countable_singleton _))

theorem transfer [LocallyCompactSpace A] {d l : Filter Ω} {U : Set A} {f : A → B}
    (h : w.Converges d U f)
    (hU : IsOpen U) (hf : ∀ x ∈ U, x ∈ closure w.guard → ContinuousAt f x)
    (hboxes : ∀ s ∈ w.boxes, s ∈ d → s ∈ l) :
    w.Converges l U f := by
  intro K hK hKU ε hε
  refine hK.induction_on (p := fun S =>
    ∀ᶠ r in l, ∀ x ∈ S, x ∈ w.guard → w.valid r x ∧ dist (w.value r x) (f x) < ε) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun _ _ hx => hx.elim)
  · exact fun _ _ hst ht => ht.mono (fun _ hr x hx => hr x (hst hx))
  · exact fun _ _ h₁ h₂ => (h₁.and h₂).mono (fun _ hr x hx => hx.elim (hr.1 x) (hr.2 x))
  intro x hx
  by_cases hxc : x ∈ closure w.guard
  swap
  · exact ⟨_, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxc),
      Eventually.of_forall (fun _ _ hy hgy => (hy (subset_closure hgy)).elim)⟩
  obtain ⟨V, hV, hxV, hVb⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp
    (Metric.ball_mem_nhds (f x) (half_pos hε))
  obtain ⟨δ, hδ, hbV⟩ := Metric.mem_nhds_iff.mp
    (((isBasis_countableBasis _).isOpen hV).mem_nhds hxV)
  obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hU (hKU hx)
  obtain ⟨W, hW, hxW, hWf⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hxL)
      ((hf x (hKU hx) hxc) (Metric.ball_mem_nhds _ (half_pos hδ))))
  have ht : ∀ᶠ r in l, ∀ y ∈ W, y ∈ w.guard → w.valid r y ∧ w.value r y ∈ V := by
    refine hboxes _ (mem_iUnion₂_of_mem hW (mem_iUnion₂_of_mem hV rfl)) ?_
    refine (h L hL hLU _ (half_pos hδ)).mono ?_
    intro r hr y hy hgy
    have hy' := hr y (hWf hy).1 hgy
    exact ⟨hy'.1, hbV (Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      (add_halves δ ▸ add_lt_add hy'.2 (Metric.mem_ball.mp (hWf hy).2))))⟩
  refine ⟨W, mem_nhdsWithin_of_mem_nhds (((isBasis_countableBasis _).isOpen hW).mem_nhds hxW), ?_⟩
  refine ht.mono (fun r hr y hy hgy => ⟨(hr y hy hgy).1, ?_⟩)
  have hyV := hbV (Metric.ball_subset_ball (half_le_self hδ.le) (hWf hy).2)
  apply (dist_triangle_right _ _ (f x)).trans_lt
  exact add_halves ε ▸ add_lt_add (Metric.mem_ball.mp (hVb (hr y hy hgy).2))
    (Metric.mem_ball.mp (hVb hyV))

end Observation
end

/-! ## The affordable filter -/

structure Run where
  r : Scale
  O : Offset
  X : Universe
  o : Offset
  c : Center X

def level (k : ℕ) : Set Run :=
  {u | 0 < u.r.m ∧ u.r.m ≤ 1 ∧ Fits u.r u.O u.o k ∧ u.c.Valid k u.r.T}

def passes {E : Experiment} (a : E.Test) (k : ℕ) (u : Run) : Prop :=
  a.Pass (wallTimes u.X) u.X.stress u.r.m u.o k

def success (E : Experiment) (k : ℕ) (ts : List E.Test) : Set Run :=
  {u | u ∈ level k ∧ u.c.Hit u.r E.data k ∧ ∀ a ∈ ts, passes a k u}

theorem success_mono {E : Experiment} {j k : ℕ} {ts ts' : List E.Test}
    (hj : j ≤ k) (ht : ts ⊆ ts') :
    success E k ts' ⊆ success E j ts := by
  rintro u ⟨⟨h, h', hF, hV⟩, hc, ha⟩
  exact ⟨⟨h, h', hF.mono h h' hj, hV.mono hj⟩, hc.mono hj,
    fun _ hm => Experiment.Test.Pass.mono (ha _ (ht hm)) hj⟩

/-- Properties affordable by an experiment. -/
def budget (E : Experiment) : Filter Run where
  sets := {s | ∃ k ts, success E k ts ⊆ s}
  univ_sets := ⟨0, [], subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨k, ts, h⟩ hst
    exact ⟨k, ts, h.trans hst⟩
  inter_sets := by
    rintro _ _ ⟨j, t, h⟩ ⟨k, t', h'⟩
    exact ⟨max j k, t ++ t',
      subset_inter ((success_mono (le_max_left _ _) (List.subset_append_left _ _)).trans h)
        ((success_mono (le_max_right _ _) (List.subset_append_right _ _)).trans h')⟩

variable {E : Experiment}

theorem budget_level (k : ℕ) : level k ∈ budget E :=
  ⟨k, [], fun _ h => h.1⟩

theorem budget_center (k : ℕ) : ∀ᶠ u in budget E, u.c.Hit u.r E.data k :=
  ⟨k, [], fun _ h => h.2.1⟩

theorem budget_passes (a : E.Test) (k : ℕ) : ∀ᶠ u in budget E, passes a k u :=
  ⟨k, [a], fun _ h => h.2.2 _ List.mem_cons_self⟩

theorem le_budget {l : Filter Run} (h : ∀ k, level k ∈ l)
    (hc : ∀ k, ∀ᶠ u in l, u.c.Hit u.r E.data k)
    (hp : ∀ (a : E.Test) k, ∀ᶠ u in l, passes a k u) :
    l ≤ budget E := by
  rintro s ⟨k, ts, hst⟩
  have he : ∀ᶠ u in l, ∀ a ∈ ts, passes a k u :=
    (eventually_all_finite ts.finite_toSet).mpr (fun a _ => hp a k)
  exact mem_of_superset ((eventually_mem_set.mpr (h k)).and ((hc k).and he)) hst

/-! ## Center data observations -/

theorem precision (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, j ≤ k ∧ tol k < ε :=
  ((eventually_ge_atTop j).and (tendsto_tol.eventually (gt_mem_nhds hε))).exists

def dataObs (j : ℕ) :
    Observation Run (V 3) (V 3 [×j]→L[ℝ] (Mat 3 3 × Mat 3 3)) where
  guard := univ
  valid _ _ := True
  value u := iteratedFDeriv ℝ j (u.c.data u.r.m)

theorem data_budget (j : ℕ) :
    (dataObs j).Converges (budget E) univ (iteratedFDeriv ℝ j E.data) := by
  intro K hK _ ε hε
  obtain ⟨r, hr⟩ := hK.bddAbove_image continuous_rad.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨k, hjk, hk⟩ := precision (max j n) hε
  rw [max_le_iff] at hjk
  refine (budget_center k).mono ?_
  intro u hu x hx _
  have h : rad x ≤ k :=
    (hr ⟨x, hx, rfl⟩).trans (hn.le.trans (Nat.cast_le.mpr hjk.2))
  refine ⟨trivial, ?_⟩
  rw [dist_eq_norm_sub]
  exact (hu.close x h j hjk.1).trans hk

local instance jetFD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) : FiniteDimensional ℝ (V 3 [×n]→L[ℝ] F) := by
  induction n with
  | zero =>
      exact (continuousMultilinearCurryFin0 ℝ _ F).toLinearEquiv.symm.finiteDimensional
  | succ n ih =>
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V 3) F
      exact e.toLinearEquiv.symm.finiteDimensional

local instance jet_countable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) :
    SecondCountableTopology (V 3 [×n]→L[ℝ] F) := by infer_instance

theorem jle (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)

theorem data_transfer {l : Filter Run} (hE : E.Valid) (hv : ∀ k, level k ∈ l)
    (hb : ∀ j, ∀ s ∈ (dataObs j).boxes, s ∈ budget E → s ∈ l) (k : ℕ) :
    ∀ᶠ u in l, u.c.Hit u.r E.data k := by
  have h : ∀ᶠ u in l, ∀ j ∈ Iic k, ∀ x, rad x ≤ k →
      ‖iteratedFDeriv ℝ j (u.c.data u.r.m) x - iteratedFDeriv ℝ j E.data x‖ < tol k := by
    refine (eventually_all_finite (finite_Iic k)).mpr (fun j _ => ?_)
    refine ((dataObs j).transfer (data_budget j) isOpen_univ
      (fun _ _ _ => (hE.vac.cd.continuous_iteratedFDeriv (jle j)).continuousAt)
      (hb j) _ (isCompact_rad_le k) (subset_univ _) _ (tol_pos k)).mono ?_
    intro u hu x hx
    rw [← dist_eq_norm_sub]
    exact (hu x hx trivial).2
  exact ((eventually_mem_set.mpr (hv k)).and h).mono
    (fun u hu => ⟨hu.1.2.2.2, fun x hx j hj => hu.2 j hj x hx⟩)

/-! ## Waveform observations -/

def pole (b : Bool) : cyl := ((0 : ℝ), sph.pole b)
def guardSide (b : Bool) : Set cyl := {q | sph.side q.2 = b}

theorem pole_chart {b : Bool} {q : cyl} (hq : q ∈ guardSide b) :
    cyl.chart (pole b) = cyl.chart q := by
  have e : (sph 2).chart (sph.pole b) = (sph 2).chart q.2 := by
    change sph.side q.2 = b at hq
    rw [sph.chart, sph.side_pole, sph.chart, hq]
  exact congrArg (prodChart line (sph 2) (line.chart q.1)) e

theorem pole_source (b : Bool) :
    closure (guardSide b) ⊆ (cyl.chart (pole b)).source := by
  have hc : Continuous (fun q : cyl => sph.denom b q.2.1) :=
    continuous_const.add (continuous_const.mul
      ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)))
  have hs : closure (guardSide b) ⊆ {q | 1 ≤ sph.denom b q.2.1} :=
    closure_minimal (by rintro q (rfl : sph.side q.2 = b); exact sph.denom_side _)
      (isClosed_le continuous_const hc)
  intro q hq
  have hm : q.2 ∈ ((sph 2).chart (sph.pole b)).source := by
    rw [sph.chart, sph.side_pole]
    exact (zero_lt_one.trans_le (hs hq)).ne'
  exact ⟨⟨trivial, hm⟩, trivial⟩

def sample (u : Run) (p : Pol) : cyl → Mat 3 3 :=
  u.r.m • (u.X.stress ∘ stamp u.r.m p (u.o p))

def waveJet (b : Bool) (j : ℕ) (f : cyl → Mat 3 3) (q : cyl) :=
  iteratedFDeriv ℝ j (cyl.inChart f (cyl.chart (pole b))) (cyl.chart (pole b) q)

def waveObs (p : Pol) (b : Bool) (j : ℕ) :
    Observation Run cyl (V 3 [×j]→L[ℝ] Mat 3 3) where
  guard := guardSide b
  valid u q := stamp u.r.m p (u.o p) q ∈ wallTimes u.X
  value u := waveJet b j (sample u p)

theorem wave_budget {w : Waveform} (hw : w ∈ E.waves) (b : Bool) (j : ℕ) :
    (waveObs w.pol b j).Converges (budget E) w.dom (waveJet b j w.signal) := by
  intro K hK hs ε hε
  obtain ⟨k, hjk, hk⟩ := precision j hε
  let a : E.Test := ⟨w, hw, K, hK, hs⟩
  refine (budget_passes a k).mono ?_
  intro u hu q hq hqg
  have hp := hu q hq
  refine ⟨hp.1, ?_⟩
  change dist (waveJet _ _ _ _) _ < _
  rw [dist_eq_norm_sub, waveJet, waveJet, pole_chart hqg]
  exact (hp.2 j hjk).trans hk

theorem waveJet_continuous {b : Bool} {j : ℕ} {f : cyl → Mat 3 3} {q : cyl}
    (hf : cyl.TensorAt ∞ f q) (hq : q ∈ closure (guardSide b)) :
    ContinuousAt (waveJet b j f) q :=
  ((hf _ (pole_source b hq)).continuousAt_iteratedFDeriv (jle j)).comp
    ((cyl.chart (pole b)).continuousAt (pole_source b hq))

theorem wave_transfer {l : Filter Run} (hE : E.Valid)
    (hb : ∀ p b j, ∀ s ∈ (waveObs p b j).boxes, s ∈ budget E → s ∈ l)
    (a : E.Test) (k : ℕ) :
    ∀ᶠ u in l, passes a k u := by
  have h : ∀ᶠ u in l, ∀ b, ∀ j ∈ Iic k, ∀ q ∈ a.K, q ∈ guardSide b →
      stamp u.r.m a.w.pol (u.o a.w.pol) q ∈ wallTimes u.X ∧
      dist (waveJet b j (sample u a.w.pol) q) (waveJet b j a.w.signal q) < tol k := by
    exact eventually_all.mpr (fun b => (eventually_all_finite (finite_Iic k)).mpr
      (fun j _ => (waveObs _ b j).transfer (wave_budget a.mem b j) (hE.isOpen _ a.mem)
        (fun q hq => waveJet_continuous (hE.smooth _ a.mem q hq))
        (hb _ b j) _ a.compact a.subset _ (tol_pos k)))
  refine h.mono ?_
  intro u hu q hq
  have hg : q ∈ guardSide (sph.side q.2) := rfl
  refine ⟨(hu _ k self_mem_Iic q hq hg).1, fun j hj => ?_⟩
  have ht := (hu _ j hj q hq hg).2
  rw [dist_eq_norm_sub, waveJet, waveJet, pole_chart hg] at ht
  exact ht

/-! ## One countable basis -/

def tests : Set (Set Run) :=
  range level ∪ ((⋃ j, (dataObs j).boxes) ∪ ⋃ p, ⋃ b, ⋃ j, (waveObs p b j).boxes)

theorem countable_tests : tests.Countable :=
  (countable_range _).union
    ((countable_iUnion (fun _ => Observation.countable_boxes _)).union
      (countable_iUnion (fun _ => countable_iUnion (fun _ =>
        countable_iUnion (fun _ => Observation.countable_boxes _)))))

theorem transfer {l : Filter Run} (hE : E.Valid)
    (hb : ∀ s ∈ tests, s ∈ budget E → s ∈ l) :
    l ≤ budget E := by
  have hv := fun k => hb _ (Or.inl ⟨k, rfl⟩) (budget_level k)
  exact le_budget hv
    (data_transfer hE hv (fun j s hs => hb _ (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hs⟩)))))
    (wave_transfer hE (fun p b j s hs =>
      hb _ (Or.inr (Or.inr (mem_iUnion_of_mem p (mem_iUnion_of_mem b (mem_iUnion_of_mem j hs)))))))

theorem enum_tests : ∃ t : ℕ → Set Run, tests = range t :=
  countable_tests.exists_eq_range ⟨level 0, Or.inl ⟨0, rfl⟩⟩

def suite (a : Finset ℕ) : Set Run :=
  ⋂ j ∈ (a : Set ℕ), enum_tests.choose j

open Classical
def stage (E : Experiment) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => enum_tests.choose j ∈ budget E)

theorem budget_stage (n : ℕ) :
    suite (stage E n) ∈ budget E :=
  (biInter_mem (stage E n).finite_toSet).mpr (fun _ hj => (Finset.mem_filter.mp hj).2)

theorem tendsto_stage (hE : E.Valid) {u : ℕ → Run} {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (hu : ∀ᶠ n in atTop, u n ∈ suite (stage E (g n))) :
    Tendsto u atTop (budget E) := by
  apply transfer hE
  rw [enum_tests.choose_spec]
  rintro _ ⟨j, rfl⟩ hs
  exact (hu.and (hg.eventually (eventually_gt_atTop j))).mono
    (fun _ hn => mem_iInter₂.mp hn.1 j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.2, hs⟩))

/-! ## Scheduling -/

theorem diagonal {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ n in atTop, P n i) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ ∀ᶠ n in atTop, P n (g n) :=
  ⟨fun n => Nat.findGreatest (P n) n,
    tendsto_atTop.mpr (fun i => ((h i).and (eventually_ge_atTop i)).mono
      (fun _ hn => Nat.le_findGreatest hn.2 hn.1)),
    (h 0).mono (fun _ hn => Nat.findGreatest_spec (Nat.zero_le _) hn)⟩

variable {R : ℕ → Scale} {O o : ℕ → Offset} {X : ℕ → Universe}

def PassSuite (r : Scale) (O : Offset) (a : Finset ℕ) (X : Universe) (o : Offset) : Prop :=
  ∃ c, (⟨r, O, X, o, c⟩ : Run) ∈ suite a

theorem occurs (bulk : BulkTheorem) (hE : E.Valid)
    {m g : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ n in atTop, ((R n).Good (m n) ∧ (R n).Comp (m n) (X n)) ∧
      PassSuite (R n) (O n) (stage E (g n)) (X n) (o n)) :
    E.Occurs R O X o := by
  let c (n : ℕ) : Center (X n) :=
    if h : PassSuite (R n) (O n) (stage E (g n)) (X n) (o n) then h.choose else ⟨0, (X n).σ⟩
  let u (n : ℕ) : Run := ⟨R n, O n, X n, o n, c n⟩
  have hu : Tendsto u atTop (budget E) := by
    apply tendsto_stage hE hg
    refine h.mono ?_
    intro n hn
    simpa only [u, c, dite_eq_left hn.2] using hn.2.choose_spec
  exact ⟨fun k => (hu.eventually (eventually_mem_set.mpr (budget_level k))).mono
      (fun _ hv => hv.2.2.1),
    fun a k => hu.eventually (budget_passes a k),
    bulk E hE R X c m hm (h.mono (fun _ hn => hn.1))
      (fun k => hu.eventually (budget_center k))⟩

theorem buy {a : Finset ℕ} (ha : suite a ∈ budget E) :
    ∃ ts : List E.Test, ∀ᶠ n in (atTop : Filter ℕ),
      ∀ (r : Scale), r.Good (n + 1) → ∀ O X o, E.Hit r O X o (n + 1) ts → PassSuite r O a X o := by
  obtain ⟨k, ts, h⟩ := ha
  refine ⟨ts, (eventually_ge_atTop k).mono ?_⟩
  intro n hn r hr O X o hhit
  obtain ⟨c, hc⟩ := hhit.center
  have hm : r.m ≤ 1 :=
    hr.tiny.trans (pow_le_one₀ hr.positive.le (hr.smallEnergy.trans (by
      apply inv_le_one_of_one_le₀
      exact le_add_of_nonneg_of_le (by positivity) (by norm_num))))
  exact ⟨c, h (success_mono (Nat.le_succ_of_le hn) (fun _ hm => hm)
    ⟨⟨hr.m_pos, hm, hhit.fits, hc.toValid⟩, hc, hhit.passes⟩)⟩

/-- Choose an option at each stage, eventually legal, so every sequence
of options appears on a subsequence. -/
theorem selector {I : Type} [Countable I] (i₀ : I) {P : ℕ → I → Prop}
    (h : ∀ i, ∀ᶠ n in atTop, P n i) :
    ∃ a : ℕ → I, (∀ᶠ n in atTop, P n (a n)) ∧
      ∀ b : ℕ → I, ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, a (f n) = b n := by
  have : Nonempty I := ⟨i₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let a (n : ℕ) := if P n (e n.unpair.1) then e n.unpair.1 else i₀
  refine ⟨a, (h i₀).mono ?_, ?_⟩
  · intro n hn
    unfold a
    split <;> assumption
  intro b
  have hstep (n k : ℕ) : ∃ m, k < m ∧ a m = b n := by
    obtain ⟨j, hj⟩ := he (b n)
    obtain ⟨l, hl⟩ := eventually_atTop.1 ((h (b n)).and (eventually_gt_atTop k))
    have hl' := hl (Nat.pair j l) (Nat.right_le_pair _ _)
    exact ⟨Nat.pair j l, hl'.2, by simp only [a, Nat.unpair_pair, hj, ite_eq_left hl'.1]⟩
  choose g hg using hstep
  let f : ℕ → ℕ := Nat.rec (g 0 0) (fun n => g (n + 1))
  refine ⟨f, strictMono_nat_of_lt_succ (fun n => (hg (n + 1) (f n)).1), ?_⟩
  rintro (_|n)
  · exact (hg 0 0).2
  · exact (hg _ (f n)).2

variable {A : Set Experiment}

def affordable (A : Set Experiment) : Set (Finset ℕ) :=
  {a | ∃ E ∈ A, suite a ∈ budget E}

def option {E : Experiment} (hE : E ∈ A) (i : ℕ) : affordable A :=
  ⟨stage E i, E, hE, budget_stage i⟩

def Works (n : ℕ) (r : Scale) (O : Offset) (a : Finset ℕ) : Prop :=
  Shared r O (n + 1) (PassSuite r O a)

theorem offer (bulk : BulkTheorem) (hA : ∀ E ∈ A, E.Valid)
    (hr : ∀ᶠ n in atTop, (R n).Good (n + 1))
    (h : ∀ a : affordable A, ∀ᶠ n in atTop, Works n (R n) (O n) a) :
    (∀ E ∈ A, Regular R O E) ∧ (A.Nonempty → Single R O A) := by
  constructor
  · intro E hE
    obtain ⟨g, hg, hg'⟩ := diagonal (fun i => h (option hE i))
    exact ⟨fun n => PassSuite (R n) (O n) (stage E (g n)), hg', fun _ _ hh =>
      occurs bulk (hA _ hE) (tendsto_add_atTop_nat 1) hg
        ((hr.and hh).mono (fun _ hn => ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩))⟩
  rintro ⟨E₀, h₀⟩
  obtain ⟨a, ha, ha'⟩ := selector (option h₀ 0) h
  refine ⟨fun n => PassSuite (R n) (O n) (a n), ha, ?_⟩
  intro E hE
  obtain ⟨f, hf, hfa⟩ := ha' (option hE)
  refine ⟨f, hf, ?_⟩
  intro X o hh
  apply occurs bulk (hA _ hE)
    ((tendsto_add_atTop_nat 1).comp hf.tendsto_atTop) tendsto_id
  refine (hf.tendsto_atTop.eventually (hr.and hh)).mono ?_
  intro n hn
  simp only [hfa n] at hn
  exact ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩

/-- Schedule each item eventually. -/
theorem schedule {I B : Type} [Countable I] (p : I → B) :
    ∃ ts : ℕ → List B, ∀ i, ∀ᶠ n in atTop, p i ∈ ts n := by
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨fun _ => [], isEmptyElim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  refine ⟨fun n => (List.range n).map (p ∘ e), ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := he i
  exact (eventually_gt_atTop j).mono (fun _ hn => List.mem_map.mpr ⟨j, List.mem_range.mpr hn, rfl⟩)

theorem request (a : affordable A) :
    ∃ p : (Σ e : A, List e.val.Test), ∀ᶠ n in (atTop : Filter ℕ),
      ∀ (r : Scale) (O : Offset), r.Good (n + 1) →
        Shared r O (n + 1) (fun X o => p.fst.val.Hit r O X o (n + 1) p.snd) →
        Works n r O a := by
  obtain ⟨E, hE, h⟩ := a.property
  obtain ⟨ts, ht⟩ := buy h
  refine ⟨⟨⟨E, hE⟩, ts⟩, ht.mono ?_⟩
  rintro n hn r O hr ⟨o, fits, U, hU, hm, hx⟩
  refine ⟨o, fits, U, hU, hm, ?_⟩
  intro d hd
  obtain ⟨X, hXd, hC, ho⟩ := hx d hd
  exact ⟨X, hXd, hC, hn r hr O X o ho⟩

/-- ADj2.4, reducing spacetime realization to `BulkTheorem`. -/
theorem denseProof (bulk : BulkTheorem) : DenseAPI where
  exhaust {E} hE := by
    choose ts ht using fun i => buy (budget_stage (E := E) i)
    obtain ⟨g, hg, hh⟩ := diagonal ht
    refine ⟨fun n => ts (g n), ?_⟩
    intro R O X o h
    exact occurs bulk hE (tendsto_add_atTop_nat 1) hg ((h.and hh).mono
      (fun _ hn => ⟨⟨hn.1.1, hn.1.2.1⟩, hn.2 _ hn.1.1 _ _ _ hn.1.2.2⟩))
  dense A hA := by
    choose p hp using request (A := A)
    obtain ⟨ts, ht⟩ := schedule p
    refine ⟨ts, ?_⟩
    intro R O h
    apply offer bulk hA (h.mono (fun _ hn => hn.1))
    intro a
    filter_upwards [h, hp a, ht a] with n hn hm ha
    exact hm _ _ hn.1 (hn.2 _ ha)

end

/-!
# Bulk convergence: reduction to a compact window

See ADj.

* Reduction to convergence on any given compact (`Setup.Region`).
* Shadows towards a slice in a larger compact set. Safety means
  this shadow stays inside; stable by causal closure. On the safe
  region we have dependence on slice data; shadows of compact subsets
  are compact there.
* Window: a coordinate patch over such a compact set, containing
  the shadow of a requested compact. It lies in a single periodicity
  cell; and we know the spatial labeling in the slice.
* Hence it suffices to build placements in these coordinates
  with converging metrics (`Window.region`).

This sets up for compact Cauchy stability and embedding compact
pieces in the reflecting maximal development.
-/

section
namespace Bulk
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

/-! ## Reduction to one compact at a time -/

section

section

structure Setup where
  M : Mfd 4
  g : Lor M
  U : Set M
  σ : V 3 → M
  dev : g.Dev U σ
  smooth : (g.data σ).SmoothVac
  X : ℕ → Universe
  R : ℕ → Scale
  c : ∀ n, Center (X n)
  comp : ∀ᶠ n in atTop, 0 < (R n).m ∧ ∃ j, (R n).Comp j (X n)
  small : Tendsto (fun n => (R n).m) atTop (𝓝 0)
  hit (k : ℕ) : ∀ᶠ n in atTop, (c n).Hit (R n) (g.data σ) k

variable (S : Setup)

lemma Setup.mem (x) : S.σ x ∈ S.U := S.dev.cauchy.subset ⟨x, rfl⟩

def Setup.place (K : Set S.M) (f : ∀ n, S.M → (S.X n).M) (n : ℕ) :
    Placement S.M (S.X n) :=
  ⟨S.c n, interior K, f n⟩

def Setup.Region (K : Set S.M) : Prop :=
  ∃ f, (∀ᶠ n in atTop, (S.place K f n).Valid (S.R n) S.g S.σ) ∧
    ∀ p ∈ interior K, S.M.TendsTensorAt ∞ atTop
      (fun n => ((S.place K f n).induced (S.R n).m).mat) S.g.mat p

end

structure Box (M : Mfd 4) where
  q : M
  K : Set M
  L : Set M
  cK : IsCompact K
  cL : IsCompact L
  subset : K ⊆ (M.chart q).source
  inner : K ⊆ interior L

variable {M : Mfd 4}

theorem box_cover {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ b : ℕ → Box M, (∀ i, (b i).L ⊆ U) ∧ ∀ p ∈ U, ∃ i, p ∈ interior (b i).K := by
  have aux (p : U) : ∃ b : Box M, b.L ⊆ U ∧ p.val ∈ interior b.K := by
    obtain ⟨L, hL, hpL, hLs⟩ := exists_compact_subset ((M.chart p).open_source.inter ho)
      ⟨M.mem p, p.property⟩
    obtain ⟨K, hK, hpK, hKL⟩ := exists_compact_subset isOpen_interior hpL
    have hsub := hKL.trans (interior_subset.trans (hLs.trans inter_subset_left))
    exact ⟨⟨p, K, L, hK, hL, hsub, hKL⟩, hLs.trans inter_subset_right, hpK⟩
  choose b hU hb using aux
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨e, he⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    (fun p => interior (b p).K) (fun _ => isOpen_interior)
    (fun p hp => mem_iUnion.mpr ⟨_, hb ⟨p, hp⟩⟩)
  exact ⟨b ∘ e, fun i => hU _, fun _ hp => mem_iUnion.mp (he hp)⟩

theorem test_of_tends {q : M} {K : Set M} (hc : IsCompact K)
    (hs : K ⊆ (M.chart q).source) {G : ℕ → Lor M} {g : Lor M}
    (h : ∀ p ∈ K, M.TendsTensorAt ∞ atTop (fun n => (G n).mat) g.mat p)
    (k : ℕ) :
    ∀ᶠ n in atTop, MetricTest (G n) g q K k := by
  unfold MetricTest
  apply hc.eventually_all
  intro p hp
  have ht := h p hp q (hs hp)
  have hv := (tendsto_id (x := (atTop : Filter ℕ))).prodMap ((M.chart q).continuousAt (hs hp))
  refine (hv.eventually (ht.eventually_contDiffAt (jle k) (by simp))).and ?_
  refine (eventually_all_finite (finite_Iic k)).mpr (fun j _ => ?_)
  have ha := Metric.tendstoUniformlyOnFilter_iff.mp (ht.uniform_jet (jle j)) _ (tol_pos k)
  refine (hv.eventually ha).mono ?_
  intro _ hz
  rw [← dist_eq_norm_sub, dist_comm]
  exact hz

theorem Box.tends (b : Box M) {U : Set M} {G : ℕ → Lor M} {g : Lor M}
    (hg : g.Regular ∞ U) {p : M} (hp : p ∈ U) (hpK : p ∈ interior b.K)
    (h : ∀ k, ∀ᶠ n in atTop, MetricTest (G n) g b.q b.K k) :
    M.TendsTensorAt ∞ atTop (fun n => (G n).mat) g.mat p := by
  have hq := b.subset (interior_subset hpK)
  have hc := hg.smooth p hp _ hq
  refine (Mfd.tendsTensorAt_iff_chart (hg.regAt hp) hq).mpr (TendsCAt.infty fun k => ?_)
  have hK := (M.chart b.q).image_mem_nhds hq (mem_interior_iff_mem_nhds.mp hpK)
  refine TendsCAt.of_uniform hK (hc.of_le (jle k)) ?_ ?_
  · intro m hm _
    filter_upwards [h k] with _ hn
    rintro _ ⟨z, hz, rfl⟩
    exact ((hn z hz).1.of_le hm).contDiffWithinAt
  · intro j _
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨k, hj, hk⟩ := precision j hε
    filter_upwards [h k] with _ hn
    rintro _ ⟨z, hz, rfl⟩
    rw [dist_comm, dist_eq_norm_sub]
    exact ((hn z hz).2 j hj).trans hk

theorem diagonal_mono {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ n in atTop, P i n) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Tendsto g atTop atTop ∧ ∀ᶠ n in atTop, P (g n) n := by
  choose m hm using fun i => eventually_atTop.1 (h i)
  exact ⟨fun n => Nat.findGreatest (fun i => m i ≤ n) n,
    fun _ _ h => Nat.findGreatest_mono (fun _ h' => le_trans h' h) h,
    tendsto_atTop.mpr (fun i => ((eventually_ge_atTop i).and (eventually_ge_atTop (m i))).mono
      (fun _ hn => Nat.le_findGreatest hn.1 hn.2)),
    (eventually_ge_atTop (m 0)).mono
      (fun n hn => hm _ _ (Nat.findGreatest_spec (P := fun i => m i ≤ n) (Nat.zero_le n) hn))⟩

theorem exhaust (S : Setup) (h : ∀ K, IsCompact K → K ⊆ S.U → S.Region K) :
    ∃ a, Realization S.R S.X S.g S.U S.σ a := by
  obtain ⟨b, hU, hb⟩ := box_cover S.dev.isOpen (S.mem 0)
  let K (j : ℕ) := ⋃ i ∈ Iic j, (b i).L
  have hc (j) : IsCompact (K j) := (finite_Iic j).isCompact_biUnion (fun _ _ => Box.cL _)
  have hs {i j} (hij : i ≤ j) : (b i).K ⊆ interior (K j) :=
    (b i).inner.trans (interior_mono (fun _ hx => mem_iUnion₂.mpr ⟨i, hij, hx⟩))
  have hKU (j) : K j ⊆ S.U := iUnion₂_subset (fun i _ => hU i)
  choose f hf using fun j => h _ (hc j) (hKU j)
  let a (j : ℕ) := S.place (K j) (f j)
  have he (j) : ∀ᶠ n in atTop, (a j n).Valid (S.R n) S.g S.σ ∧
      ∀ i ∈ Iic j, MetricTest ((a j n).induced (S.R n).m) S.g (b i).q (b i).K j :=
    (hf j).1.and ((eventually_all_finite (finite_Iic j)).mpr
      (fun i hi => test_of_tends (b i).cK (b i).subset (fun _ hp => (hf j).2 _ (hs hi hp)) j))
  obtain ⟨g, hg, ht, he⟩ := diagonal_mono he
  refine ⟨fun n => a (g n) n, he.mono (fun _ hn => hn.1), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h => interior_mono (biUnion_mono (Iic_subset_Iic.mpr (hg h))
      (fun _ _ => subset_rfl))
  · intro n
    exact (closure_minimal interior_subset (hc _).isClosed).trans (hKU _)
  · intro L hL hLU
    apply hL.eventually_all
    intro p hp
    obtain ⟨i, hi⟩ := hb p (hLU hp)
    clear hp
    filter_upwards [tendsto_fst.eventually (ht.eventually (eventually_ge_atTop i)),
      tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hi)] with _ hj hp
    exact hs hj hp
  · exact fun k => (S.hit k).mono (fun _ hn => hn.toValid)
  · intro q L hL hLU hsub
    refine test_of_tends hL hsub fun p hp => ?_
    obtain ⟨i, hi⟩ := hb p (hLU hp)
    refine (b i).tends S.dev.toRegular (hLU hp) hi fun k => ?_
    filter_upwards [he, ht.eventually (eventually_ge_atTop i),
      ht.eventually (eventually_ge_atTop k)] with n hn hi hk z hz
    obtain ⟨cd, close⟩ := hn.2 i hi z hz
    exact ⟨cd.of_le (Nat.cast_le.mpr hk), close.mono hk (tol_strictAnti.antitone hk)⟩

theorem m_small {r : Scale} {k : ℕ} (h : r.Good k) (hk : 0 < k) :
    r.m ≤ tol k := by
  have htol : Scale.tol k ≤ tol k := by
    unfold Scale.tol tol
    exact inv_anti₀ (by positivity) (by gcongr; norm_num)
  have he := h.smallEnergy.trans htol
  have ht : tol k ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  exact h.tiny.trans ((pow_le_of_le_one h.positive.le (he.trans ht) hk.ne').trans he)

theorem reduction [Cau.DevSeed] [Cau.CBG]
    (h : ∀ (S : Setup) K, IsCompact K → K ⊆ S.U → S.Region K) : BulkTheorem := by
  intro E hE R X c m hm hr hc
  refine ⟨hE.vac.exists_mg, ?_⟩
  intro M g U σ hg hd
  have hsmall : Tendsto (fun n => (R n).m) atTop (𝓝 0) :=
    squeeze_zero' (hr.mono (fun _ hn => hn.1.m_pos.le))
      ((hr.and (hm.eventually (eventually_gt_atTop 0))).mono
        (fun _ hn => m_small hn.1.1 hn.2))
      (tendsto_tol.comp hm)
  let S : Setup := ⟨M, g, U, σ, hg, hd.symm ▸ hE.vac, X, R, c,
    hr.mono (fun _ hn => ⟨hn.1.m_pos, _, hn.2⟩), hsmall, hd.symm ▸ hc⟩
  exact exhaust S (h S)

end

section

/-! ## Shadows and safety -/

abbrev MetricField := V 4 → Mat 4 4

section
variable {D : Set (V 4)} {g : MetricField} {x y : V 4}

structure Nice (g : MetricField) (D : Set (V 4)) : Prop where
  compact : IsCompact D
  slices : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, Sliced (g y)
  cd : ∀ x ∈ D, ContDiffAt ℝ ∞ g x

def Toward (g : MetricField) (D : Set (V 4)) (x y : V 4) : Prop :=
  (0 ≤ y 0 ∧ (Lor.ofSlice g).Causal D y x) ∨
  (y 0 ≤ 0 ∧ (Lor.ofSlice g).Causal D x y)

def shadow (g : MetricField) (D A : Set (V 4)) : Set (V 4) :=
  {y | ∃ x ∈ A, Toward g D x y}

def safe (g : MetricField) (D : Set (V 4)) : Set (V 4) :=
  {x ∈ interior D | ∀ y, Toward g D x y → y ∈ interior D}

variable {A : Set (V 4)}

theorem Toward.refl (hx : x ∈ D) : Toward g D x x :=
  (le_total 0 (x 0)).imp (fun h => ⟨h, .refl hx⟩) (fun h => ⟨h, .refl hx⟩)

theorem Toward.mem (h : Toward g D x y) : y ∈ D :=
  h.elim (fun h => h.2.left_mem) (fun h => h.2.right_mem)

theorem subset_shadow (h : A ⊆ D) : A ⊆ shadow g D A :=
  fun x hx => ⟨x, hx, .refl (h hx)⟩

theorem safe_interior : safe g D ⊆ interior D := fun _ h => h.1
theorem safe_subset : safe g D ⊆ D := safe_interior.trans interior_subset

theorem Nice.sliced (hg : Nice g D) (x : V 4) (hx : x ∈ D) : Sliced (g x) :=
  (hg.slices x hx).self_of_nhds

theorem Nice.regular (hg : Nice g D) (x : V 4) (hx : x ∈ D) : Bichar.Regular g x :=
  ⟨(hg.cd x hx).of_le (by decide), hg.slices x hx⟩

theorem Nice.good (hg : Nice g D) : (Lor.ofSlice g).GoodOn D :=
  Lor.goodOn_ofSlice hg.sliced (fun x hx => (hg.cd x hx).continuousAt.continuousWithinAt)

theorem Nice.temporal (hg : Nice g D) : (Lor.ofSlice g).TemporalOn (fun x : V 4 => x 0) D :=
  Lor.temporalOn_ofSlice hg.sliced

section
variable [Lor.PathTheory]

theorem Toward.nonneg (h : Toward g D x y) (hg : Nice g D) (hx : 0 ≤ x 0) :
    0 ≤ y 0 ∧ (Lor.ofSlice g).Causal D y x := by
  rcases h with h | h
  · exact h
  have : x = y :=
    Classical.byContradiction (fun hn => (h.2.temporal_lt hg.good hg.temporal hn).not_ge (h.1.trans hx))
  subst y
  exact ⟨hx, h.2⟩

theorem Toward.nonpos (h : Toward g D x y) (hg : Nice g D) (hx : x 0 ≤ 0) :
    y 0 ≤ 0 ∧ (Lor.ofSlice g).Causal D x y := by
  rcases h with h | h
  swap
  · exact h
  have : y = x :=
    Classical.byContradiction (fun hn => (h.2.temporal_lt hg.good hg.temporal hn).not_ge (hx.trans h.1))
  subst y
  exact ⟨hx, h.2⟩

theorem Toward.trans {z : V 4} (h : Toward g D x y) (hg : Nice g D)
    (hy : Toward g D y z) : Toward g D x z := by
  rcases h with h | h
  · have hz := hy.nonneg hg h.1
    exact .inl ⟨hz.1, hz.2.trans h.2⟩
  · have hz := hy.nonpos hg h.1
    exact .inr ⟨hz.1, h.2.trans hz.2⟩

theorem Nice.safe_toward (hg : Nice g D) (hx : x ∈ safe g D) (h : Toward g D x y) :
    y ∈ safe g D :=
  ⟨hx.2 _ h, fun _ hy => hx.2 _ (h.trans hg hy)⟩

theorem Nice.shadow_safe (hg : Nice g D) (h : A ⊆ safe g D) :
    shadow g D A ⊆ safe g D := by
  rintro y ⟨x, hx, hxy⟩
  exact hg.safe_toward (h hx) hxy

theorem Nice.shadow_toward (hg : Nice g D) (hx : x ∈ shadow g D A) (h : Toward g D x y) :
    y ∈ shadow g D A := by
  obtain ⟨z, hz, hzx⟩ := hx
  exact ⟨z, hz, hzx.trans hg h⟩

end

section
variable [Lor.LimitAPI]

theorem Nice.closed_toward (hg : Nice g D) :
    IsClosed {z : V 4 × V 4 | Toward g D z.1 z.2} := by
  have hc := (hg.temporal.stronglyCausal hg.good).isClosed_causal hg.good hg.compact
  have ht : Continuous (fun z : V 4 × V 4 => z.2 0) :=
    (continuous_apply _).comp continuous_snd
  exact ((isClosed_le continuous_const ht).inter (hc.preimage continuous_swap)).union
    ((isClosed_le ht continuous_const).inter hc)

theorem Nice.shadow_compact (hg : Nice g D) (hA : IsCompact A) :
    IsCompact (shadow g D A) := by
  have he : shadow g D A = Prod.snd '' ((A ×ˢ D) ∩ {z | Toward g D z.1 z.2}) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, y), ⟨⟨hx, hxy.mem⟩, hxy⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.1, hz.1.1, hz.2⟩
  rw [he]
  exact ((hA.prod hg.compact).inter_right hg.closed_toward).image continuous_snd

theorem Nice.open_safe (hg : Nice g D) : IsOpen (safe g D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : ∀ᶠ w in 𝓝 x, ∀ y ∈ D \ interior D, ¬ Toward g D w y :=
    (hg.compact.diff isOpen_interior).eventually_forall_of_forall_eventually
      (fun _ hy => hg.closed_toward.isOpen_compl.mem_nhds (fun ht => hy.2 (hx.2 _ ht)))
  filter_upwards [isOpen_interior.mem_nhds hx.1, h] with w hw hw'
  exact ⟨hw, fun y ht => not_not.mp (fun hn => hw' y ⟨ht.mem, hn⟩ ht)⟩

end

/-! ## Persistence of safety -/

section
variable [Geometry.TubeAPI] {ι : Type} {G : ι → MetricField} {l : Filter ι}
  {a b : ι → V 4}

private theorem causal_lim (hg : Nice g D) (hG : ∀ᶠ i in l, Nice (G i) D)
    (hc : TendsCOn ∞ l G g D) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (h : ∃ᶠ i in l, (Lor.ofSlice (G i)).Causal D (a i) (b i)) :
    (Lor.ofSlice g).Causal D x y := by
  let k := l ⊓ 𝓟 {i | (Lor.ofSlice (G i)).Causal D (a i) (b i)}
  have : k.NeBot := frequently_iff_neBot.mp h
  have ht : Tendsto id k l := tendsto_id.mono_left inf_le_left
  exact Geometry.TubeAPI.causal_closed hg.compact hg.regular
    ((ht.eventually hG).mono (fun _ hi => hi.regular))
    (hc.reindex ht).tendstoLocallyUniformlyOn
    (le_principal_iff.mp inf_le_right) (ha.comp ht) (hb.comp ht)

private theorem toward_lim (hg : Nice g D) (hG : ∀ᶠ i in l, Nice (G i) D)
    (hc : TendsCOn ∞ l G g D) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (h : ∃ᶠ i in l, Toward (G i) D (a i) (b i)) :
    Toward g D x y := by
  have ht : Tendsto (fun i => b i 0) l (𝓝 (y 0)) :=
    ((continuous_apply _).tendsto y).comp hb
  rcases frequently_or_distrib.mp h with h | h
  · exact .inl ⟨ge_of_tendsto_of_frequently ht (h.mono (fun _ hi => hi.1)),
      causal_lim hg hG hc hb ha (h.mono (fun _ hi => hi.2))⟩
  · exact .inr ⟨le_of_tendsto_of_frequently ht (h.mono (fun _ hi => hi.1)),
      causal_lim hg hG hc ha hb (h.mono (fun _ hi => hi.2))⟩

theorem Nice.persists (hg : Nice g D) (hG : ∀ᶠ i in l, Nice (G i) D)
    (hc : TendsCOn ∞ l G g D) (hA : IsCompact A) (h : A ⊆ safe g D) :
    ∀ᶠ i in l, A ⊆ safe (G i) D := by
  have he : ∀ᶠ i in l, ∀ z ∈ A ×ˢ (D \ interior D), ¬ Toward (G i) D z.1 z.2 := by
    apply (hA.prod (hg.compact.diff isOpen_interior)).eventually_all
    intro z hz
    refine not_frequently.mp (fun hf => hz.2.2 ((h hz.1).2 z.2 ?_))
    have hz' := tendsto_snd (f := l) (g := 𝓝 z)
    exact toward_lim hg (tendsto_fst.eventually hG) (hc.reindex tendsto_fst)
      hz'.fst_nhds hz'.snd_nhds hf
  refine he.mono ?_
  intro i hi x hx
  exact ⟨(h hx).1, fun y ht => not_not.mp (fun hn => hi (x, y) ⟨hx, ht.mem, hn⟩ ht)⟩

end

/-! ## Dependence and footprint -/

private theorem steps [Lor.PathCalc] (hg : Nice g D) (hx : x ∈ interior D)
    {v : V 4} (hv : 0 < v 0) (hb : bil (g x) v v < 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (Lor.ofSlice g).Causal D (x - h • v) x ∧
      (Lor.ofSlice g).Causal D x (x + h • v) := by
  let q (t : ℝ) := x + t • v
  have hd (t) : HasDerivAt q v t := by
    exact (show HasDerivAt (fun s : ℝ => s • v) v t from
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt).const_add x
  have q0 : q 0 = x := by simp [q]
  have ht : Tendsto q (𝓝 0) (𝓝 x) := q0 ▸ (hd 0).continuousAt
  have he : ∀ᶠ t in 𝓝 0, q t ∈ D ∧ bil (g (q t)) v v < 0 :=
    (ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and
      (ht.eventually (((hg.cd x (interior_subset hx)).continuousAt.bil
        continuousAt_const continuousAt_const) (gt_mem_nhds hb)))
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  have seg {s t} (hs : a < s) (hst : s ≤ t) (ht : t < b) :
      (Lor.ofSlice g).Causal D (q s) (q t) := by
    have hs' := fun {r} (hr : r ∈ Icc s t) =>
      hab (show r ∈ Ioo a b from ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩)
    refine .of_deriv hst (fun _ _ => (hd _).differentiableAt)
      (fun _ hr => (hs' hr).1) ?_
    intro r hr
    rw [(hd r).deriv]
    exact (hg.sliced _ (hs' hr).1).causal_iff.mpr ⟨(hs' hr).2.le, hv.le⟩
  filter_upwards [Ioo_mem_nhdsGT hb, Ioo_mem_nhdsGT (neg_pos.mpr ha)] with h hh hh'
  have f := seg ha hh.1.le hh.2
  have p := seg (show a < -h by simpa using neg_lt_neg hh'.2) (neg_nonpos.mpr hh'.1.le) hb
  rw [q0] at f p
  exact ⟨by simpa only [q, neg_smul, sub_eq_add_neg] using p, f⟩

variable [Lor.PathTheory]

theorem Nice.shadowPastStep (hg : Nice g D) (h : A ⊆ safe g D)
    (hx : x ∈ shadow g D A) (hx0 : 0 < x 0) :
    PDE.PastStep g (shadow g D A) x := by
  intro v hv hb
  have c : Continuous (fun t : ℝ => (x - t • v) 0) :=
    (continuous_apply _).comp (continuous_const.sub (continuous_id.smul continuous_const))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (x - t • v) 0 :=
    mem_nhdsWithin_of_mem_nhds ((c.tendsto 0) (le_mem_nhds (by simpa using hx0)))
  exact ((steps hg (hg.shadow_safe h hx).1 hv hb).and he).mono
    (fun _ ht => hg.shadow_toward hx (.inl ⟨ht.2, ht.1.1⟩))

theorem Nice.shadowFutureStep (hg : Nice g D) (h : A ⊆ safe g D)
    (hx : x ∈ shadow g D A) (hx0 : x 0 < 0) :
    PDE.FutureStep g (shadow g D A) x := by
  intro v hv hb
  have c : Continuous (fun t : ℝ => (x + t • v) 0) :=
    (continuous_apply _).comp (continuous_const.add (continuous_id.smul continuous_const))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), (x + t • v) 0 ≤ 0 :=
    mem_nhdsWithin_of_mem_nhds ((c.tendsto 0) (ge_mem_nhds (by simpa using hx0)))
  exact ((steps hg (hg.shadow_safe h hx).1 hv hb).and he).mono
    (fun _ ht => hg.shadow_toward hx (.inr ⟨ht.2, ht.1.2⟩))

variable [Lor.LimitAPI]

theorem Nice.depends (hg : Nice g D) :
    PDE.Depends g (safe g D) {x | x 0 = 0} := by
  intro x hx
  have h := singleton_subset_iff.mpr hx
  refine ⟨shadow g D {x}, hg.shadow_compact isCompact_singleton,
    ⟨x, rfl, .refl (safe_subset hx)⟩, hg.shadow_safe h, 0, ?_⟩
  intro y hy
  rcases lt_trichotomy 0 (y 0) with h0 | h0 | h0
  · exact .inl (.inl ⟨h0, hg.shadowPastStep h hy h0⟩)
  · exact .inr h0.symm
  · exact .inl (.inr ⟨h0, hg.shadowFutureStep h hy h0⟩)

theorem Nice.footprint (hg : Nice g D) (h : A ⊆ safe g D)
    (hx : x ∈ shadow g D A) (hx0 : 0 ≤ x 0) :
    ∃ y : V 4, y 0 = 0 ∧ (Lor.ofSlice g).Causal (shadow g D A) y x := by
  have hx' := hg.shadow_safe h hx
  have ne : (shadow g D {x}).Nonempty := ⟨x, x, rfl, .refl (safe_subset hx')⟩
  obtain ⟨y, hy, hm⟩ := (hg.shadow_compact isCompact_singleton).exists_isMinOn
    ne (continuous_apply 0).continuousOn
  obtain ⟨hy0, hca⟩ : 0 ≤ y 0 ∧ (Lor.ofSlice g).Causal D y x := by
    obtain ⟨_, rfl, ht⟩ := hy
    exact ht.nonneg hg hx0
  refine ⟨y, ?_, hca.restrict ?_⟩
  · by_contra hn
    obtain ⟨v, hb, hv⟩ := (hg.good.good _ hca.left_mem).exists_time
    obtain ⟨t, ht, ht0⟩ := ((hg.shadowPastStep (singleton_subset_iff.mpr hx') hy
      (hy0.lt_of_ne (Ne.symm hn)) v hv hb).and self_mem_nhdsWithin).exists
    exact (sub_lt_self (y 0) (mul_pos ht0 hv)).not_ge (hm ht)
  · intro z hyz hzx
    exact hg.shadow_toward hx (.inl ⟨hy0.trans (hyz.temporal_le hg.temporal), hzx⟩)

end

/-! ## A normalized window in the target -/

/-- A compact stability test window. D is a compact set inside the
coordinate patch of the target development. The requested compact K
is safe in D. Coordinates respect the center slice and the metric is
sliced. The normalization puts D strictly in one periodicity cell.
`label` changes spatial coordinates on the slice to the original ones.
-/
structure Window (S : Setup) (K : Set S.M) where
  e : OpenPartialHomeomorph S.M (V 4)
  source : e.source ⊆ S.U
  chart : IsChart S.M ∞ e
  temporal : S.g.TemporalOn (fun x => e x 0) e.source
  label : V 3 ≃L[ℝ] V 3
  slice (x) : S.σ x ∈ e.source → e (S.σ x) = tx 0 (label.symm x)
  inv (z) : tx 0 z ∈ e.target → e.symm (tx 0 z) = S.σ (label z)
  D : Set (V 4)
  compact : IsCompact D
  domain : D ⊆ e.target
  size : ∀ p ∈ D, ‖sp p‖ < 1 / 4
  sub : K ⊆ e.source
  mapsTo : MapsTo e K (safe (S.g.inChart e).mat D)

theorem causal_congr [Lor.PathCalc] {M : Mfd 4} {g h : Lor M}
    {U : Set M} {x y : M} (he : EqOn g.cone h.cone U) (hc : g.Causal U x y) :
    h.Causal U x y := by
  refine hc.map (F := id) (fun _ hx => hx) (fun x _ => M.reg_one x) ?_
  intro z hz v hv
  rw [jac_id, Matrix.one_mulVec]
  change (h.cone z).causal _
  rw [← he hz]
  exact hv

variable {S : Setup} {K : Set S.M}

private theorem inChart_sliced [Lor.PathCalc] {e : OpenPartialHomeomorph S.M (V 4)}
    (he : IsChart S.M 1 e) (hU : e.source ⊆ S.U)
    (ht : S.g.TemporalOn (fun x => e x 0) e.source) :
    (∀ p ∈ e.target, Sliced ((S.g.inChart e).mat p)) ∧
    EqOn (S.g.inChart e).cone (Lor.ofSlice (S.g.inChart e).mat).cone e.target := by
  apply (S.dev.toGoodOn.inChart he subset_rfl (fun _ h => hU (e.map_target h))).eq_ofSlice
  intro p hp
  have ht' := (S.g.isoEmb_chart_symm₁ he).pull_temporalAt hp (ht _ (e.map_target hp))
  have eq : (fun p : V 4 => p 0) =ᶠ[𝓝 p] ((fun x => e x 0) ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact (congrFun (e.right_inv hq) 0).symm
  refine ⟨ht'.cdAt.congr_of_eventuallyEq eq, ?_⟩
  rw [jac_congr eq]
  exact ht'.pos

namespace Window

variable (w : Window S K)

def base : MetricField := (S.g.inChart w.e).mat

def image : Set (V 4) := w.e '' K

theorem compact_image (hK : IsCompact K) : IsCompact w.image :=
  hK.image_of_continuousOn (w.e.continuousOn.mono w.sub)

theorem image_safe : w.image ⊆ safe w.base w.D :=
  w.mapsTo.image_subset

theorem chart₁ : IsChart S.M 1 w.e := w.chart.of_le (by decide)

theorem ricciFlat [CurvatureAPI] : (S.g.inChart w.e).RicciFlat ∞ w.e.target :=
  S.dev.toRicciFlat.inChart (by decide) (w.chart.of_le (by decide)) w.source

theorem sliced [Lor.PathCalc] : ∀ p ∈ w.e.target, Sliced (w.base p) :=
  (inChart_sliced w.chart₁ w.source w.temporal).1

theorem cones [Lor.PathCalc] : EqOn (S.g.inChart w.e).cone (Lor.ofSlice w.base).cone w.e.target :=
  (inChart_sliced w.chart₁ w.source w.temporal).2

theorem cd : ContDiffOn ℝ ∞ w.base w.e.target :=
  (Lor.regular_flat.mp
    (S.dev.toRegular.inChart (w.chart.of_le (by decide)) w.source)).2.2

theorem nice [Lor.PathCalc] : Nice w.base w.D where
  compact := w.compact
  slices _ hp := (eventually_mem_set.mpr
    (w.e.open_target.mem_nhds (w.domain hp))).mono (fun _ h => w.sliced _ h)
  cd _ hp := w.cd.contDiffAt (w.e.open_target.mem_nhds (w.domain hp))

end Window

private theorem shrink (B : Set (V 3)) (hB : IsCompact B) :
    ∃ e : V 3 ≃L[ℝ] V 3, ∀ x ∈ B, ‖e x‖ < 1 / 4 := by
  obtain ⟨R, hR⟩ := hB.bddAbove_image continuous_norm.continuousOn
  obtain ⟨C, hC⟩ := exists_gt (max 0 R)
  have hpos := (max_lt_iff.mp hC).1
  have hr : 0 < 4 * C := by positivity
  let a := Units.mk0 (4 * C)⁻¹ (inv_ne_zero hr.ne')
  refine ⟨a • ContinuousLinearEquiv.refl ℝ _, fun x hx => ?_⟩
  change ‖(4 * C)⁻¹ • x‖ < _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
  have := (hR ⟨x, hx, rfl⟩).trans_lt (max_lt_iff.mp hC).2
  linarith only [this]

private theorem coords [Wall.FlowAPI] (hK : IsCompact K) (hKU : K ⊆ S.U) :
    ∃ (e : OpenPartialHomeomorph S.M (V 4)) (s : V 3 ≃L[ℝ] V 3),
      K ⊆ e.source ∧ e.source ⊆ S.U ∧ IsChart S.M ∞ e ∧ S.g.TemporalOn (fun x => e x 0) e.source ∧
      (∀ x, S.σ x ∈ e.source → e (S.σ x) = tx 0 (s x)) ∧
      (∀ x ∈ e.source, 0 ≤ e x 0 ↔ x ∈ S.g.future S.U (range S.σ)) ∧
      (∀ x ∈ e.source, e x 0 ≤ 0 ↔ x ∈ S.g.past S.U (range S.σ)) ∧
      (∀ x ∈ K, ‖sp (e x)‖ < 1 / 4) := by
  obtain ⟨e, hsub, hU, hc, hc', ht, _, hs, hf, hp⟩ := Wall.FlowAPI.bulk S.dev.toRegular
    (cdOn_univ.mp S.dev.cd) S.dev.embedding S.dev.spacelike S.dev.cauchy hK hKU
  have heK := hK.image_of_continuousOn (e.continuousOn.mono hsub)
  have hsp : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
  obtain ⟨s, hsmall⟩ := shrink _ (heK.image hsp)
  let d : V 4 ≃L[ℝ] V 4 :=
    (txCLE 3).symm.trans (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr s).trans (txCLE 3))
  let e' := e.transHomeomorph d.toHomeomorph
  refine ⟨e', s, hsub, hU, ⟨?_, ?_⟩, ht, ?_, hf, hp, ?_⟩
  · change CdOn S.M (flat 4) ∞ (d ∘ e) e.source
    exact CdOn.comp (cdOn_flat_iff.mpr d.contDiff.contDiffOn) hc (mapsTo_univ _ _)
  · exact hc'.comp (cdOn_flat_iff.mpr d.symm.contDiff.contDiffOn) (fun p hp => hp)
  · intro x hx
    change tx (e (S.σ x) 0) (s (sp (e (S.σ x)))) = _
    rw [hs x hx, sp_tx]
    rfl
  · intro x hx
    change ‖sp (tx _ (s _))‖ < _
    rw [sp_tx]
    exact hsmall _ (mem_image_of_mem _ (mem_image_of_mem _ hx))

theorem Setup.window [Lor.PathTheory] [Lor.LimitAPI] [Wall.FlowAPI]
    (S : Setup) (K : Set S.M) (hK : IsCompact K) (hKU : K ⊆ S.U) : Nonempty (Window S K) := by
  have hg := S.dev.toGoodOn
  have hσ := S.dev.cauchy
  let L := (S.g.future S.U K ∩ S.g.past S.U (range S.σ)) ∪
    (S.g.past S.U K ∩ S.g.future S.U (range S.σ))
  have hc : IsCompact L :=
    (hσ.isCompact_future_inter_past hg S.dev.isOpen hK hKU).union
      (hσ.isCompact_past_inter_future hg S.dev.isOpen hK hKU)
  have hKL : K ⊆ L := fun x hx =>
    (hσ.past_or_future hg S.dev.isOpen (hKU hx)).imp
      (fun h => ⟨⟨x, hx, .refl (hKU hx)⟩, h⟩)
      (fun h => ⟨⟨x, hx, .refl (hKU hx)⟩, h⟩)
  obtain ⟨e, s, hL, hU, he, ht, hs, hf, hp, hb⟩ := coords hc (union_subset
    (inter_subset_left.trans Lor.future_subset) (inter_subset_left.trans Lor.past_subset))
  have heL := hc.image_of_continuousOn (e.continuousOn.mono hL)
  have hsp : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
  obtain ⟨D, hD, hLD, hsub⟩ := exists_compact_between heL
    (e.open_target.inter (isOpen_lt hsp.norm (continuous_const (y := 1 / 4))))
    (image_subset_iff.mpr (fun x hx => ⟨e.map_source (hL hx), hb x hx⟩))
  have hDe : D ⊆ e.target := hsub.trans inter_subset_left
  refine ⟨⟨e, hU, he, ht, s.symm, hs, ?_, D, hD, hDe, fun _ hx => (hsub hx).2,
    hKL.trans hL, ?_⟩⟩
  · intro z hz
    have hx := e.map_target hz
    obtain ⟨_, ⟨x, rfl⟩, hax⟩ :=
      (hf _ hx).mp (by rw [e.right_inv hz]; exact le_refl 0)
    obtain ⟨_, hy, hxy⟩ := (hp _ hx).mp (by rw [e.right_inv hz]; exact le_refl 0)
    have eq := hσ.acausal ⟨x, rfl⟩ hy hax hxy
    have hz' : z = s x := by
      have h := hs x (eq.symm ▸ hx)
      rw [eq, e.right_inv hz] at h
      simpa only [sp_tx] using congrArg sp h
    rw [← eq, hz', s.symm_apply_apply]
  have he' : IsChart S.M 1 e := he.of_le (by decide)
  have transport {p q} (h : (Lor.ofSlice (S.g.inChart e).mat).Causal D p q) :
      S.g.Causal S.U (e.symm p) (e.symm q) :=
    (causal_congr ((inChart_sliced he' hU ht).2.symm.mono hDe) h).of_inChart
      he' hDe (fun _ h => hU (e.map_target (hDe h)))
  intro x hx
  refine ⟨hLD (mem_image_of_mem _ (hKL hx)), ?_⟩
  intro y hxy
  have hy := hDe hxy.mem
  refine hLD ⟨e.symm y, ?_, e.right_inv hy⟩
  rcases hxy with h | h
  · have hc := transport h.2
    rw [e.left_inv (hL (hKL hx))] at hc
    exact .inr ⟨⟨x, hx, hc⟩, (hf _ (e.map_target hy)).mp (by rw [e.right_inv hy]; exact h.1)⟩
  · have hc := transport h.2
    rw [e.left_inv (hL (hKL hx))] at hc
    exact .inl ⟨⟨x, hx, hc⟩, (hp _ (e.map_target hy)).mp (by rw [e.right_inv hy]; exact h.1)⟩

/-! ## From soundings in the window to a realization -/

def scaled (X : Universe) (r : Scale) : Lor X.M :=
  X.g.scale ((r.m ^ 2)⁻¹)

namespace Window

variable (w : Window S K)

/-- The placement task in coordinates. -/
structure Landing (n : ℕ) (G : MetricField) (f : V 4 → (S.X n).M) : Prop where
  cd : ∀ p ∈ w.image, CdAt (flat 4) (S.X n).M ∞ f p
  det : ∀ p ∈ w.image, (jac (flat 4) (S.X n).M f p).det ≠ 0
  cone : EqOn ((scaled (S.X n) (S.R n)).pullback (flat 4) f).cone
    (Lor.ofSlice G).cone w.image
  inj : InjOn f w.image
  maps : MapsTo f w.image (late (S.X n) (S.R n).T ∩ (S.X n).phys)
  center : (S.c n).slice ⊆ late (S.X n) (S.R n).T
  seam : ∀ z, tx 0 z ∈ w.image → w.label z ∈ (S.c n).ball ∧
    f (tx 0 z) = (S.c n).σ (w.label z)

def overlap (G : MetricField) : Prop :=
  ∀ p ∈ w.image, ∃ v, (S.g.inChart w.e).time p v ∧ (Lor.ofSlice G).time p v

theorem eventually_overlap [Lor.PathCalc] (hK : IsCompact K) {G : ℕ → MetricField}
    (hc : TendsCOn ∞ atTop G w.base w.D) :
    ∀ᶠ n in atTop, w.overlap (G n) := by
  unfold overlap
  apply (w.compact_image hK).eventually_all
  intro p hp
  have hD := safe_subset (w.image_safe hp)
  obtain ⟨v, hb, hv⟩ := (w.nice.good.good _ hD).exists_time
  have ht := (hc p hD).tendsto
  have ht' := (w.nice.cd _ hD).continuousAt.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  filter_upwards [(ht.bil tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds hb),
    (ht'.bil tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds hb),
    tendsto_snd.eventually (w.e.open_target.mem_nhds (w.domain hD))] with z hz hz' hm
  refine ⟨v, ?_, hz, hv⟩
  change ((S.g.inChart w.e).cone _).time _
  rw [w.cones hm]
  exact ⟨hz', hv⟩

def place (n : ℕ) (f : V 4 → (S.X n).M) : Placement S.M (S.X n) :=
  ⟨S.c n, interior K, f ∘ w.e⟩

variable {w}

section
variable {n : ℕ} {G : MetricField} {f : V 4 → (S.X n).M} (hf : w.Landing n G f)
include hf

theorem Landing.diff {x} (hx : x ∈ K) :
    jac S.M (S.X n).M (f ∘ w.e) x =
      jac (flat 4) (S.X n).M f (w.e x) * jac S.M (flat 4) w.e x := by
  have h := jac_comp x ((hf.cd _ ⟨x, hx, rfl⟩).of_le (by decide)) (w.chart₁.cdAt (w.sub hx))
  exact h

theorem Landing.induced {x} (hx : x ∈ K) :
    ((w.place n f).induced (S.R n).m).cone x =
      ((Lor.ofSlice G).cone (w.e x)).pull (jac S.M (flat 4) w.e x) := by
  change ((scaled _ _).cone (f (w.e x))).pull (jac S.M (S.X n).M (f ∘ w.e) x) = _
  rw [hf.diff hx, Cone.pull_mul, ← hf.cone ⟨x, hx, rfl⟩]
  rfl

theorem Landing.valid (hK : IsCompact K) (hc : (S.c n).Good) (ho : w.overlap G) :
    (w.place n f).Valid (S.R n) S.g S.σ := by
  have iso := S.g.isoEmb_chart₁ w.chart₁
  have sub : interior K ⊆ w.e.source := interior_subset.trans w.sub
  have hm : MapsTo w.e (interior K) w.image := fun x hx => ⟨x, interior_subset hx, rfl⟩
  have compact : IsCompact (closure (interior K)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed)
  refine ⟨hc, hf.center, isOpen_interior, compact, hf.maps.comp hm,
    hf.inj.comp (w.e.injOn.mono sub) hm, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hf.cd _ (hm hx)).comp x (w.chart.cdAt (sub hx))).cdWithinAt
  · intro x hx
    change (SmoothBranching.jac _ _ (f ∘ w.e) x).det ≠ 0
    rw [hf.diff (interior_subset hx), Matrix.det_mul]
    exact mul_ne_zero (hf.det _ (hm hx)) (iso.det _ (sub hx))
  · intro z hz
    have hi := hm hz
    rw [w.slice z (sub hz)] at hi
    have hs := hf.seam _ hi
    rw [← w.slice z (sub hz), w.label.apply_symm_apply] at hs
    exact hs
  · intro x hx
    obtain ⟨v, hv, hv'⟩ := ho _ (hm hx)
    obtain ⟨u, rfl⟩ := mulVec_surjective_iff_det_ne.mpr (iso.det _ (sub hx)) v
    refine ⟨u, (iso.time_iff (sub hx)).mp hv, ?_⟩
    change (((w.place n f).induced (S.R n).m).cone x).time _
    rw [hf.induced (interior_subset hx)]
    exact hv'

end

theorem region [Lor.PathCalc] (hK : IsCompact K) {G : ℕ → MetricField}
    (hc : TendsCOn ∞ atTop G w.base w.D)
    (hl : ∀ᶠ n in atTop, ∃ f, w.Landing n (G n) f) :
    S.Region K := by
  classical
  let f (n : ℕ) : V 4 → (S.X n).M :=
    if h : ∃ f, w.Landing n (G n) f then h.choose else fun _ => (S.X n).σ 0
  have hf : ∀ᶠ n in atTop, w.Landing n (G n) (f n) :=
    hl.mono (fun _ hn => by unfold f; rw [dite_eq_left hn]; exact hn.choose_spec)
  refine ⟨fun n => f n ∘ w.e, ?_, ?_⟩
  · filter_upwards [hf, S.hit 0, w.eventually_overlap hK hc] with n hn hh ho
    exact hn.valid hK hh.toGood ho
  intro x hx
  have he := w.sub (interior_subset hx)
  have he' := w.chart.of_le (show ∞ + 1 ≤ ∞ by decide)
  refine ((Mfd.tendsTensorAt_flat_iff.mpr
    (hc _ (safe_subset (w.mapsTo (interior_subset hx))))).pullback
    (he'.cdAt he).tendsMCAt).congr ?_ (Mfd.eventuallyEq_pullback_inChart w.chart₁ he S.g.mat)
  filter_upwards [tendsto_fst.eventually hf,
    tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hx)] with z hz hxz
  exact (congrArg Cone.g (hz.induced hxz)).symm

end Window

end
end Bulk
end

/-!
# The center slice for bulk convergence

Reparametrizing the disk. Lateness. Smooth convergence of the Cauchy
data in the window coordinates.
-/

section
namespace Bulk
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

def cosm (r : Scale) := r.m ^ 2 * (-3)

structure Ready (X : Universe) (r : Scale) (c : Center X) : Prop where
  valid : c.Valid 0 r.T
  pos : 0 < r.m
  comp : ∃ j, r.Comp j X

namespace Ready

variable {X : Universe} {r : Scale} {c : Center X} (h : Ready X r c)

/-- Parametrize the center by the standard disk. -/
def expand : V 3 ≃L[ℝ] V 3 :=
  Units.mk0 _ h.valid.pos.ne' • ContinuousLinearEquiv.refl ℝ _

def center : V 3 → X.M :=
  c.σ ∘ h.expand

include h

theorem expand_radius (x : V 3) : rad (h.expand x) = c.radius * rad x :=
  (rad_smul _ _).trans (congrArg (· * rad x) (abs_of_pos h.valid.pos))

theorem expand_ball (x : V 3) : h.expand x ∈ c.ball ↔ x ∈ disk := by
  change rad _ ≤ _ ↔ _
  rw [h.expand_radius, mem_disk, mul_le_iff_le_one_right h.valid.pos]

theorem expand_interior (x : V 3) : rad (h.expand x) < c.radius ↔ x ∈ interior disk := by
  rw [h.expand_radius, mem_interior_disk, mul_lt_iff_lt_one_right h.valid.pos]

theorem preimage_ball : h.expand ⁻¹' c.ball = disk := Set.ext h.expand_ball

theorem slice : h.center '' disk = c.slice := by
  unfold center
  rw [← h.preimage_ball, image_comp, image_preimage_eq _ h.expand.surjective]
  rfl

theorem mg : X.MG := by
  obtain ⟨_, _, hf⟩ := h.comp
  exact hf.mg

theorem whole [Piece.BasicAPI] : X.W.Whole X.U h.center := by
  refine ⟨h.mg.toLocal, ⟨?_, ?_⟩, by rw [h.slice]; exact h.valid.cauchy⟩
  · have sec : X.W.Section ∞ c.ball c.σ :=
      ⟨isCompact_rad_le _, h.mg.toLocal.around.mono h.valid.cauchy.subset,
        h.valid.cdNear, h.valid.spacelike, h.valid.injOn⟩
    rw [← h.preimage_ball]
    exact sec.reparam (φ := h.expand.toHomeomorph) h.expand.contDiff h.expand.symm.contDiff
  · intro θ
    have hb := (h.expand_ball _).mpr (sphere_mem_disk θ)
    exact ((h.valid.face _ hb).mpr (by rw [h.expand_radius, rad_eq_one.mpr θ.2, mul_one])).2

/-! ### Lateness

Every point of the initial slice can signal the wall before `r.T - 1`,
so if a point can't, it is in the initial future. Meanwhile each
center slice misses this region of early contact: a signal from the
center into that part of the wall would violate the causal convexity
of its Cauchy slice.
-/

theorem mem_late [Lor.PathCalc] [Wall.CausalAPI] {x : X.M} (hx : x ∈ X.U)
    (hno : ∀ y ∈ X.face, (X.mark y).1 ≤ r.T - 1 → ¬ X.h.Causal X.U x y) :
    x ∈ late X r.T := by
  constructor
  · rcases h.mg.toDev.whole.past_or_future hx with ⟨z, hz, hxz⟩ | hy
    · obtain ⟨_, _, hf⟩ := h.comp
      obtain ⟨y, hy, hle, hzy⟩ := hf.reach z hz
      exact (hno y hy hle (hxz.trans (hzy.causal h.mg.toBasic.goodOn))).elim
    · exact hy
  · rintro ⟨y, ⟨hy, hle⟩, hxy⟩
    exact hno y hy hle hxy

theorem slice_late [Lor.PathCalc] [Wall.CausalAPI] [Piece.BasicAPI] :
    c.slice ⊆ late X r.T := by
  have cut (θ : sph 2) : r.T - 1 < X.W.cut h.center θ := by
    have rim (q : sph 2) : r.T - 1 < (X.W.rim h.center q).1 := by
      have hs : h.center q.1 ∈ c.slice := h.slice ▸ mem_image_of_mem _ (sphere_mem_disk q)
      have ht := h.valid.timing _ hs (h.whole.boundary q)
      exact sub_lt_iff_lt_add'.mpr (by simpa [tol, Wall.rim, Universe.mark] using (abs_lt.mp ht).1)
    exact rim _
  intro x hx
  apply h.mem_late (h.valid.cauchy.subset hx)
  intro y hy hle hxy
  exact ((cut _).trans_le ((h.whole.stamp hy).future.mp
    ⟨x, h.slice.symm ▸ hx, hxy⟩)).not_ge hle

/-! ### Rescaled metric and induced data -/

theorem einstein : (scaled X r).Einstein (cosm r) ∞ X.phys := by
  have he : cosm r = -3 / (r.m ^ 2)⁻¹ := by rw [div_inv_eq_mul, mul_comm]; rfl
  rw [he]
  exact h.mg.einstein.scale (inv_pos.mpr (sq_pos_of_pos h.pos))

theorem phys {x} (hx : rad x < c.radius) : c.σ x ∈ X.phys := by
  have ht := ((h.valid.face x hx.le).not.mpr hx.ne)
  rw [Universe.face, h.mg.toBasic.face_eq] at ht
  exact not_not.mp fun hn => ht ⟨h.valid.cauchy.subset ⟨x, hx.le, rfl⟩, hn⟩

theorem space {x} (hx : rad x < c.radius) :
    ((scaled X r).first (flat 3) c.σ x).PosDef := by
  rw [scaled, Lor.scale_first]
  exact (Wall.spacelike_phys (h.valid.spacelike x hx.le)).smul (inv_pos.mpr (sq_pos_of_pos h.pos))

end Ready

/-- Hypotheses for the surface data calculus. -/
structure Surface {N : Mfd 4} (g : Lor N) (σ : V 3 → N) (x : V 3) : Prop where
  regular : ∃ U, σ x ∈ U ∧ g.Regular ∞ U
  cd : CdAt (flat 3) N ∞ σ x
  space : (g.first (flat 3) σ x).PosDef

namespace Surface

variable {N : Mfd 4} {g : Lor N} {σ : V 3 → N} {x : V 3}

theorem smooth [SurfaceAPI] (h : Surface g σ x) :
    ContDiffAt ℝ ∞ (g.induced σ) x := by
  obtain ⟨_, hx, hg⟩ := h.regular
  exact (hg.of_le (by decide)).contDiffAt_induced (h.cd.of_le (by decide)) hx h.space

theorem vacuum [SurfaceAPI] [SecondAPI] (h : Surface g σ x) {Λ : ℝ}
    (hr : N.ricci g.mat (σ x) = Λ • g.mat (σ x)) :
    (g.induced σ).VacAtΛ Λ x := by
  obtain ⟨_, hx, hg⟩ := h.regular
  exact hg.two.vacAtΛ_induced (h.cd.of_le (by decide)) hx h.space hr

variable (s : V 3 ≃L[ℝ] V 3)

private theorem cd_s {k : ℕ∞ω} : CdAt (flat 3) (flat 3) k s x :=
  cdAt_flat_iff.mpr s.contDiff.contDiffAt

theorem det : (jac (flat 3) (flat 3) s x).det ≠ 0 := by
  have he := congrArg Matrix.det (jac_comp x (cd_s s.symm) (cd_s s))
  rw [show s.symm ∘ s = id from funext s.symm_apply_apply, jac_id, Matrix.det_one,
    Matrix.det_mul] at he
  exact right_ne_zero_of_mul_eq_one he.symm

theorem comp [SurfaceAPI] (h : Surface g σ (s x)) : Surface g (σ ∘ s) x where
  regular := h.regular
  cd := h.cd.comp x (cd_s s)
  space := by
    rw [Lor.first_precomp _ (h.cd.of_le (by decide)) (cd_s s)]
    exact h.space.pull_of_det_ne (det s)

theorem data_comp [SurfaceAPI] (h : Surface g σ (s x)) :
    g.induced (σ ∘ s) x = (g.induced σ).pullback s x := by
  obtain ⟨_, hx, hg⟩ := h.regular
  have h1 := Lor.first_precomp g (h.cd.of_le (by decide)) (cd_s (x := x) s)
  have h2 := Lor.dataK_precomp (hg.of_le (by decide)) (h.cd.of_le (by decide))
    (cd_s (x := x) s) hx h.space (det s)
  simp only [Data.pullback, Coord.pullback, jacmat_eq_jac, Lor.induced, Data.h, Data.k, h1, h2]

theorem data_scale (h : Surface g σ x) {a : ℝ} (ha : 0 < a) :
    (g.scale (a ^ 2)).induced σ x = (g.induced σ).scale a x := by
  obtain ⟨_, hx, hg⟩ := h.regular
  exact Lor.scale_data (hg.good _ hx) h.space ha

end Surface

theorem Ready.surface {X : Universe} {r : Scale} {c : Center X}
    (h : Ready X r c) {x} (hx : rad x < c.radius) :
    Surface (scaled X r) c.σ x where
  regular := ⟨_, h.phys hx, h.einstein.toRegular⟩
  cd := h.valid.cdNear.cdAt hx.le
  space := h.space hx

/-! ### Convergence on the slice -/

namespace Setup

variable (S : Setup)

abbrev ReadyAt (n : ℕ) := Ready (S.X n) (S.R n) (S.c n)

theorem ready : ∀ᶠ n in atTop, S.ReadyAt n := by
  filter_upwards [S.hit 0, S.comp] with n hh hc
  exact ⟨hh.toValid, hc.1, hc.2⟩

theorem cosm_small : Tendsto (fun n => cosm (S.R n)) atTop (𝓝 0) := by
  simpa [cosm] using (S.small.pow 2).mul_const (-3)

theorem large : Tendsto (fun n => (S.c n).radius) atTop atTop := by
  refine tendsto_atTop.2 (fun x => ?_)
  obtain ⟨k, hk⟩ := exists_nat_gt x
  exact (S.hit k).mono (fun _ hn => (hk.trans hn.large).le)

theorem inside {x : V 3} :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, rad z.2 < (S.c z.1).radius := by
  obtain ⟨C, hC⟩ := exists_gt (rad x)
  filter_upwards [tendsto_fst.eventually (S.large.eventually (eventually_ge_atTop C)),
    tendsto_snd.eventually ((continuous_rad.tendsto x).eventually (gt_mem_nhds hC))] with z hn hx
  exact hx.trans_le hn

theorem surface (x : V 3) : Surface S.g S.σ x where
  regular := ⟨S.U, S.mem x, S.dev.toRegular⟩
  cd := (cdOn_univ.mp S.dev.cd) x
  space := S.dev.spacelike x

def obs (n : ℕ) : Data := (S.c n).data (S.R n).m

theorem observe [SurfaceAPI] (x : V 3) :
    TendsCAt ∞ atTop S.obs (S.g.induced S.σ) x where
  contDiffAt := S.smooth.cd.contDiffAt
  eventually_contDiffAt hk _ := by
    filter_upwards [S.inside, tendsto_fst.eventually S.ready] with z hx hn
    exact (hn.surface hx).smooth.of_le hk
  tendsto_jet j hj := by
    have hd := (S.surface x).smooth.continuousAt_iteratedFDeriv hj
    apply (hd.tendsto.comp tendsto_snd).congr_dist
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b, hb⟩ := exists_nat_gt (rad x)
    obtain ⟨k, ⟨hj', hbk⟩, htol⟩ := ((eventually_ge_atTop j |>.and (eventually_ge_atTop b)).and
      (tendsto_tol.eventually (gt_mem_nhds hε))).exists
    filter_upwards [tendsto_fst.eventually (S.hit k),
      tendsto_snd.eventually ((continuous_rad.tendsto x).eventually (gt_mem_nhds hb))] with z hn hx
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm_sub]
    exact (hn.close _ (hx.le.trans (Nat.cast_le.mpr hbk)) _ hj').trans htol

end Setup

theorem tx_cd {k : ℕ∞ω} {x : V 3} :
    CdAt (flat 3) (flat 4) k (tx 0) x :=
  cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id)

theorem tx_continuous : Continuous (tx 0 : V 3 → V 4) :=
  continuous_const.tx continuous_id

namespace Window

variable {S : Setup} {K : Set S.M} (w : Window S K)

def seam (n : ℕ) : V 3 → (S.X n).M := (S.c n).σ ∘ w.label

def release (n : ℕ) : Data := (scaled (S.X n) (S.R n)).induced (w.seam n)

def refData : Data := S.g.induced (S.σ ∘ w.label)

theorem room {B : Set (V 3)} (hB : IsCompact B) :
    ∀ᶠ n in atTop, ∀ x ∈ B, rad (w.label x) < (S.c n).radius :=
  hB.eventually_all (fun x _ =>
    (tendsto_id.prodMap (w.label.continuous.tendsto x)).eventually S.inside)

variable [SurfaceAPI]

theorem tends_release (x : V 3) :
    TendsCAt ∞ atTop w.release w.refData x := by
  apply ((S.observe (w.label x)).data_pullback
    w.label.contDiff.contDiffAt.tendsCAt).congr
  · filter_upwards [tendsto_fst.eventually S.ready,
      (tendsto_id.prodMap (w.label.continuous.tendsto x)).eventually S.inside] with z hn hx
    exact ((hn.surface hx).data_comp w.label).symm
  · exact .of_forall fun _ => ((S.surface _).data_comp w.label).symm

theorem surface {n : ℕ} (hn : S.ReadyAt n) {x : V 3}
    (hx : rad (w.label x) < (S.c n).radius) :
    Surface (scaled (S.X n) (S.R n)) (w.seam n) x :=
  (hn.surface hx).comp w.label

theorem release_vac [SecondAPI] {n : ℕ} (hn : S.ReadyAt n) {x : V 3}
    (hx : rad (w.label x) < (S.c n).radius) :
    ContDiffAt ℝ ∞ (w.release n) x ∧ (w.release n).VacAtΛ (cosm (S.R n)) x :=
  ⟨(w.surface hn hx).smooth,
    (w.surface hn hx).vacuum (hn.einstein.ricci _ (hn.phys hx))⟩

theorem ref_vac [SecondAPI] (x : V 3) :
    ContDiffAt ℝ ∞ w.refData x ∧ w.refData.VacAtΛ 0 x := by
  have h := (S.surface (w.label x)).comp w.label
  exact ⟨h.smooth, h.vacuum (S.dev.toRicciFlat.einstein.ricci _ (S.mem _))⟩

theorem ref_slice [Lor.PathCalc] [SecondAPI] {x : V 3} (hx : tx 0 x ∈ w.e.target) :
    w.refData x = Coord.sliceData w.base 0 x := by
  have eq : S.σ ∘ w.label =ᶠ[𝓝 x] w.e.symm ∘ tx 0 :=
    ((tx_continuous.tendsto x).eventually (w.e.open_target.mem_nhds hx)).mono
      (fun _ hy => (w.inv _ hy).symm)
  have hs := w.sliced _ hx
  have iso := (S.g.isoEmb_chart_symm (k := 1) (w.chart.of_le (by decide))).toLocalIso
  have hg := (S.dev.toRegular.mono w.e.open_source w.source).of_le
    (show 1 ≤ ∞ by decide)
  have hp : ((S.g.inChart w.e).first (flat 3) (tx 0) x).PosDef := by
    rw [Lor.flat_first, Coord.slice_pullback]
    exact hs.sliceMetric_posDef
  have ec := w.cones.eventuallyEq_of_mem (w.e.open_target.mem_nhds hx)
  have h1 := iso.first_comp tx_cd hx
  have h2 := iso.dataK_comp hg tx_cd hx hp
  have l1 := Lor.first_congr (g := S.g) (M := flat 3) .rfl eq
  have l2 := Lor.dataK_congr (g := S.g) (M := flat 3) .rfl eq
  have r1 := Lor.first_congr (M := flat 3) ec .rfl
  have r2 := Lor.dataK_congr (M := flat 3) ec .rfl
  exact Eq.trans (congrArg₂ Prod.mk (l1.trans (h1.trans r1)) (l2.trans (h2.trans r2)))
    (Coord.sliceData_eq_induced hs).symm

end Window
end Bulk
end

/-!
# Consuming bulk windows

Given the solutions in the windows on their safe regions, this places
the test sets in the greatest reflecting development. Uses the compact
building-block technology, applied to the pieces before and after the
center as a matched pair (`Halves`).

There is a timing subtlety. Center points are late and thus so are the
images of the future half by causal propagation. But we also want
the past half! The past half shadows toward the slice, so a hypothetical
signal from there into the early wall would pull back into the window all
the way to the center slice. This is impossible.
-/

section
namespace Bulk.Window
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

section
variable {S : Setup} {K : Set S.M}

/-- Solution of the Einstein equations on the safe region of the window,
with exact data agreement on the center slice. -/
structure Solution (w : Window S K) (n : ℕ) (G : MetricField) : Prop where
  nice : Nice G w.D
  einstein : (Lor.ofSlice G).Einstein (cosm (S.R n)) ∞ (safe G w.D)
  agreement (x) : tx 0 x ∈ safe G w.D → Coord.sliceData G 0 x = w.release n x

end

/-! ## One window in a spacetime at a given scale -/

structure Case where
  S : Setup
  K : Set S.M
  w : Window S K
  n : ℕ
  G : MetricField
  sol : w.Solution n G
  ready : S.ReadyAt n
  compact : IsCompact w.image
  sub : w.image ⊆ safe G w.D
  room (x) : tx 0 x ∈ safe G w.D → rad (w.label x) < (S.c n).radius

def clock (p : V 4) := p 0

theorem clock_cont : Continuous clock := continuous_apply _

theorem sp_cont : Continuous (sp : V 4 → V 3) :=
  (txCLE 3).symm.continuous.snd

namespace Case

variable (s : Case)

abbrev X := s.S.X s.n
abbrev c := s.S.c s.n
abbrev r := s.S.R s.n

def domain := safe s.G s.w.D

def core := shadow s.G s.w.D s.w.image

def W : Wall (flat 4) :=
  ⟨Lor.ofSlice s.G, fun _ => s.r.m⁻¹, fun _ => s.X.mark (s.X.σ 0)⟩

theorem nice : Nice s.G s.w.D := s.sol.nice

theorem o : IsOpen s.domain := s.sol.einstein.toRegular.isOpen

theorem image_core : s.w.image ⊆ s.core :=
  subset_shadow (s.sub.trans safe_subset)

theorem core_sub [Lor.PathTheory] : s.core ⊆ s.domain := s.nice.shadow_safe s.sub

theorem core_compact [Lor.LimitAPI] : IsCompact s.core := s.nice.shadow_compact s.compact

theorem positive (p) : 0 < s.W.Ω p := inv_pos.mpr s.ready.pos

theorem metric : s.W.g = (Lor.ofSlice s.G).scale (s.r.m ^ 2) := by
  apply Lor.ext
  funext p
  simp only [Wall.g, ite_eq_left (s.positive p)]
  change (s.W.h.cone p).scale ((s.r.m⁻¹ ^ 2)⁻¹) = _
  rw [inv_pow, inv_inv]
  rfl

theorem physical : s.W.Local ∞ s.domain where
  low := by decide
  high := le_rfl
  isOpen := ⟨fun _ _ => (s.positive _).le, fun _ h =>
    mem_nhdsWithin_of_mem_nhds (s.o.mem_nhds h)⟩
  regularNear := ⟨_, subset_rfl, s.sol.einstein.toRegular⟩
  cdNear := ⟨_, s.o, subset_rfl, cdOn_const⟩
  transverse _ hp := ((s.positive _).ne' hp.2).elim
  param_exists _ hp := ((s.positive _).ne' hp.2).elim
  einstein := by
    have hm := sq_pos_of_pos s.ready.pos
    have he : cosm s.r / s.r.m ^ 2 = -3 := mul_div_cancel_left₀ _ hm.ne'
    rw [s.metric, s.o.interior_eq, ← he]
    exact s.sol.einstein.scale hm

/-! ### Express the slice in disk coordinates -/

def tag : V 3 ≃L[ℝ] V 3 :=
  s.ready.expand.trans s.w.label.symm

def seam : V 3 → V 4 :=
  tx 0 ∘ s.tag

theorem center_tag : s.w.seam s.n ∘ s.tag = s.ready.center :=
  funext fun x => congrArg s.c.σ (s.w.label.apply_symm_apply (s.ready.expand x))

theorem seam_disk {x} (hx : s.seam x ∈ s.domain) : x ∈ interior disk := by
  have hr := s.room (s.tag x) hx
  have he : s.w.label (s.tag x) = s.ready.expand x := s.w.label.apply_symm_apply _
  exact (s.ready.expand_interior x).mp (he ▸ hr)

theorem seam_cd : Cd (flat 3) (flat 4) ∞ s.seam :=
  fun _ => tx_cd.comp _ (cdAt_flat_iff.mpr s.tag.contDiff.contDiffAt)

def B : Set (V 3) := s.seam ⁻¹' s.core

theorem seam_image {p} (hp : p ∈ s.core) (hp0 : clock p = 0) :
    p ∈ s.seam '' s.B := by
  have he : s.seam (s.tag.symm (sp p)) = p := by
    rw [seam, Function.comp_apply, s.tag.apply_symm_apply, ← hp0, clock, tx_sp]
  exact ⟨_, show s.seam _ ∈ s.core from he.symm ▸ hp, he⟩

theorem B_disk [Lor.PathTheory] : s.B ⊆ disk :=
  fun _ hx => interior_subset (s.seam_disk (s.core_sub hx))

theorem B_compact [Lor.PathTheory] [Lor.LimitAPI] : IsCompact s.B :=
  isCompact_disk.of_isClosed_subset (s.core_compact.isClosed.preimage s.seam_cd.continuous) s.B_disk

section
variable [SurfaceAPI] [SecondAPI]

theorem surface {z} (hz : tx 0 z ∈ s.domain) : Surface (Lor.ofSlice s.G) (tx 0) z where
  regular := ⟨_, hz, s.sol.einstein.toRegular⟩
  cd := tx_cd
  space := by
    rw [Lor.flat_first, Coord.slice_pullback]
    exact (s.nice.sliced _ (safe_subset hz)).sliceMetric_posDef

omit [SecondAPI] in
private theorem retag {N N' : Mfd 4} {g : Lor N} {g' : Lor N'}
    {σ : V 3 → N} {σ' : V 3 → N'} {x} (e : V 3 ≃L[ℝ] V 3) {a : ℝ} (ha : 0 < a)
    (h : Surface g σ (e x)) (h' : Surface g' σ' (e x))
    (eq : g.induced σ (e x) = g'.induced σ' (e x)) :
    (g.scale (a ^ 2)).induced (σ ∘ e) x =
      (g'.scale (a ^ 2)).induced (σ' ∘ e) x := by
  rw [(h.comp e).data_scale ha, (h'.comp e).data_scale ha]
  apply Data.scale_congr
  rw [h.data_comp, h'.data_comp]
  simp only [Data.pullback, Coord.pullback, Data.h, Data.k, eq]

theorem seam_agree {x} (hx : s.seam x ∈ s.domain) :
    s.W.g.induced s.seam x = s.X.g.induced s.ready.center x := by
  have h := (Coord.sliceData_eq_induced (s.nice.sliced _ (safe_subset hx))).symm.trans
    (s.sol.agreement _ hx)
  have he := retag s.tag s.ready.pos (s.surface hx)
    (s.w.surface s.ready (s.room _ hx)) h
  rw [scaled, Lor.scale_scale, mul_inv_cancel₀ (pow_ne_zero _ s.ready.pos.ne'),
    Lor.scale_one, s.center_tag] at he
  rw [s.metric]
  exact he

theorem matches_slices [Lor.PathTheory] [Lor.LimitAPI] :
    s.X.W.Match s.W s.ready.center s.seam s.B := by
  obtain ⟨C, hC, hBC, hsub⟩ := exists_compact_between s.B_compact
    (s.o.preimage s.seam_cd.continuous) (fun _ hx => s.core_sub hx)
  have hsec : s.W.Section ∞ C s.seam :=
    ⟨hC, s.physical.around.mono (image_subset_iff.mpr hsub),
      ⟨_, isOpen_univ, subset_univ _, cdOn_univ.mpr s.seam_cd⟩,
      fun _ hx => ((s.surface (hsub hx)).comp s.tag).space,
      fun _ _ _ _ eq => s.tag.injective (by
        have he := congrArg sp eq
        simpa only [seam, Function.comp_apply, sp_tx] using he)⟩
  have hi : C ⊆ interior disk := fun _ hx => s.seam_disk (hsub hx)
  refine ⟨C, hsec, s.B_disk, fun _ hx => mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp (hBC hx)), hi.trans interior_subset, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx => iff_of_false (s.positive _).ne' (not_not.mpr (hi hx))
  · intro z hz
    exact ((mem_interior_disk.mp (hi hz)).ne (rad_eq_one.mpr z.2)).elim
  · intro x hx
    rw [Wall.data_h (hi hx), Wall.data_h (hi hx)]
    exact congrArg Prod.fst (s.seam_agree (hsub hx))
  · intro x hx
    rw [Wall.data_k (hi hx), Wall.data_k (hi hx)]
    exact congrArg Prod.snd (s.seam_agree (hsub hx))

end

/-! ### The two halves -/

def P := s.core ∩ {p | clock p ≤ 0}
def F := s.core ∩ {p | 0 ≤ clock p}

theorem split : s.P ∪ s.F = s.core :=
  (union_subset inter_subset_left inter_subset_left).antisymm (fun p hp =>
    (le_total (clock p) 0).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩))

variable [Lor.PathTheory]

theorem temp : s.W.h.TemporalOn clock s.core :=
  fun _ hp => s.nice.temporal _ (safe_subset (s.core_sub hp))

theorem halves [Lor.LimitAPI] : s.W.Halves s.seam s.B s.P s.F where
  compact := s.B_compact
  compact_past := s.core_compact.inter_right (isClosed_le clock_cont continuous_const)
  compact_future := s.core_compact.inter_right (isClosed_le continuous_const clock_cont)
  around := by rw [s.split]; exact s.physical.around.mono s.core_sub
  temporal_past := ⟨clock, fun _ hp => s.temp _ hp.1⟩
  temporal_future := ⟨clock, fun _ hp => s.temp _ hp.1⟩
  inter := by
    ext p
    constructor
    · intro hp
      exact s.seam_image hp.1.1 (le_antisymm hp.1.2 hp.2.2)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨hx, le_refl (0 : ℝ)⟩, hx, le_refl (0 : ℝ)⟩
  down p hp := by
    have h : 0 < clock p := lt_of_le_of_ne hp.1.2 fun e => hp.2 (s.seam_image hp.1.1 e.symm)
    refine ⟨s.w.D ∩ {q | 0 ≤ clock q}, mem_nhdsWithin_of_mem_nhds
      (inter_mem (mem_interior_iff_mem_nhds.mp (s.core_sub hp.1.1).1)
        ((clock_cont.tendsto p) (le_mem_nhds h))), ?_⟩
    intro q hqp
    have h0 := hqp.left_mem.2
    exact ⟨s.nice.shadow_toward hp.1.1 (.inl ⟨h0, hqp.mono inter_subset_left⟩), h0⟩
  up p hp := by
    have h : clock p < 0 := lt_of_le_of_ne hp.1.2 fun e => hp.2 (s.seam_image hp.1.1 e)
    refine ⟨s.w.D ∩ {q | clock q ≤ 0}, mem_nhdsWithin_of_mem_nhds
      (inter_mem (mem_interior_iff_mem_nhds.mp (s.core_sub hp.1.1).1)
        ((clock_cont.tendsto p) (ge_mem_nhds h))), ?_⟩
    intro q hqp
    have h0 := hqp.left_mem.2
    exact ⟨s.nice.shadow_toward hp.1.1 (.inr ⟨h0, (hqp.mono inter_subset_left).of_reverse⟩), h0⟩
  clock x hx :=
    ⟨clock, ⟨s.temp _ hx, .of_forall fun _ => rfl⟩,
      .of_forall fun _ hp => ⟨hp.2, s.seam_image hp.1⟩,
      .of_forall fun _ hp => ⟨hp.2, s.seam_image hp.1⟩⟩

end Case

/-! ### Copy into the greatest development -/

structure Visit (s : Case) where
  U : Set (V 4)
  f : V 4 → s.X.M
  sub : s.core ⊆ U
  good : s.W.Local ∞ U
  emb : s.W.Emb s.X.W ∞ U s.X.U f
  seam : EqOn (f ∘ s.seam) s.ready.center s.B

theorem visit [Lor.PathTheory] [Lor.LimitAPI] [SurfaceAPI] [SecondAPI]
    [Wall.FullAPI] [Piece.BasicAPI] [Piece.ConsumeAPI] (s : Case) : Nonempty (Visit s) := by
  obtain ⟨f, hf, hm, he⟩ := s.ready.mg.full.consumeHalves s.ready.whole s.halves s.matches_slices
  rw [s.split] at hf hm
  obtain ⟨U, hU, hsub, hemb⟩ := hf.restrict s.ready.mg.isOpen hm
  exact ⟨⟨U, f, hsub, hU, hemb, fun _ hx => (he _ hx).self_of_nhdsWithin (s.B_disk hx)⟩⟩

namespace Visit

variable {s : Case} (v : Visit s)

theorem iso : (Lor.ofSlice s.G).LocalIso (scaled s.X s.r) ∞ v.U s.X.phys v.f := by
  have hu : interior v.U = v.U :=
    interior_subset.antisymm (fun _ hx => v.good.toBasic.interior_iff.mpr ⟨hx, s.positive _⟩)
  have h := v.emb.phys.scale ((s.r.m ^ 2)⁻¹)
  rw [s.metric, Lor.scale_scale, inv_mul_cancel₀ (pow_ne_zero _ s.ready.pos.ne'),
    Lor.scale_one, hu] at h
  exact h

/-! A causal arc in a sub-image lifts. -/

theorem lift [Lor.PathCalc] {L : Set (V 4)} (hL : L ⊆ v.U) {p q} (hp : p ∈ v.U) (hq : q ∈ v.U)
    (h : s.X.h.Causal (v.f '' L) (v.f p) (v.f q)) :
    (Lor.ofSlice s.G).Causal L p q := by
  have hg := v.good.toBasic
  have hx := s.ready.mg.toBasic
  obtain ⟨r, hr, hi⟩ := v.emb.exists_inverse hg hx
  have hm := hx.mono (v.emb.relOpen_image hg hx)
  have ht : MapsTo r (v.f '' L) L :=
    (hi.mono hL).mapsTo subset_rfl
  have hc := hr.map_causal' hm hg (image_mono hL) ht h
  rw [hi hp, hi hq] at hc
  exact hc

variable [Lor.PathTheory] [Lor.LimitAPI]

/-- A path to the wall from the past half passes through the center. -/
theorem hit_center {p} (hp : p ∈ s.core) (hp0 : clock p < 0)
    {y} (hy : y ∈ s.X.face) (h : s.X.h.Causal s.X.U (v.f p) y) :
    ∃ q ∈ s.core, clock q = 0 ∧ s.X.h.Causal s.X.U (v.f q) y := by
  -- Thicken the core to detect a would-be first exit in the open past.
  obtain ⟨L, hL, hcL, hL'⟩ := exists_compact_between s.core_compact
    (v.iso.isOpen.inter s.o) (subset_inter v.sub s.core_sub)
  let T := L ∩ {p | clock p ≤ 0}
  have hT : T ⊆ v.U := inter_subset_left.trans (hL'.trans inter_subset_left)
  have hT' : T ⊆ s.w.D :=
    inter_subset_left.trans (hL'.trans (inter_subset_right.trans safe_subset))
  let O := interior (v.f '' T)
  have hcompact : IsCompact T := hL.inter_right (isClosed_le clock_cont continuous_const)
  have hcl : closure O ⊆ v.f '' T :=
    closure_minimal interior_subset
      (hcompact.image_of_continuousOn (v.emb.cdNear.continuousOn.mono hT)).isClosed
  have hin {q} (hq : q ∈ s.core) (hq0 : clock q < 0) : v.f q ∈ O := by
    apply mem_interior_iff_mem_nhds.mpr
    rw [← v.iso.map_nhds (v.sub hq)]
    exact image_mem_map (inter_mem (mem_interior_iff_mem_nhds.mp (hcL hq))
      ((clock_cont.tendsto q) (ge_mem_nhds hq0)))
  have hout : y ∉ O := by
    intro hm
    obtain ⟨q, hq, rfl⟩ := interior_subset hm
    exact (s.ready.mg.toBasic.pos (v.iso.mapsTo (hT hq))).ne' hy.2
  obtain ⟨z, hz, hpz, hzy⟩ := h.exit isOpen_interior (hin hp hp0) hout
  rw [(isOpen_interior (s := v.f '' T)).frontier_eq] at hz
  obtain ⟨q, hq, rfl⟩ := hcl hz.1
  -- Shadow trapping: the exit is in the core too!
  have hl := v.lift hT (v.sub hp) (hT hq) (hpz.mono (inter_subset_right.trans hcl))
  have hq' := s.nice.shadow_toward hp (.inr ⟨hq.2, hl.mono hT'⟩)
  exact ⟨q, hq', le_antisymm hq.2 (not_lt.mp (fun hn => hz.2 (hin hq' hn))), hzy⟩

theorem center_first {p} (hp : p ∈ s.core) {y} (hy : y ∈ s.X.face)
    (h : s.X.h.Causal s.X.U (v.f p) y) :
    ∃ x ∈ s.c.slice, s.X.h.Causal s.X.U x y := by
  obtain ⟨q, hq, hq0, hqy⟩ : ∃ q ∈ s.core, clock q = 0 ∧ s.X.h.Causal s.X.U (v.f q) y := by
    rcases lt_or_ge (clock p) 0 with ht | ht
    · exact v.hit_center hp ht hy h
    obtain ⟨q, hq, hqp⟩ := s.nice.footprint s.sub hp ht
    exact ⟨q, hqp.left_mem, hq, (v.emb.map_causal v.good.toBasic s.ready.mg.toBasic
      (hqp.mono v.sub)).trans h⟩
  obtain ⟨x, hx, rfl⟩ := s.seam_image hq hq0
  exact ⟨_, s.ready.slice ▸ (show v.f (s.seam x) ∈ s.ready.center '' disk from
    ⟨x, s.B_disk hx, (v.seam hx).symm⟩), hqy⟩

theorem landing [Wall.CausalAPI] [Piece.BasicAPI] :
    s.w.Landing s.n s.G v.f where
  cd _ hp := (v.emb.cdNear.cdAt (v.sub (s.image_core hp))).of_le (by decide)
  det _ hp := v.emb.det _ (v.sub (s.image_core hp))
  cone _ hp := v.iso.cone _ (v.sub (s.image_core hp))
  inj := v.emb.injOn.mono (s.image_core.trans v.sub)
  maps _ hp := by
    have hphys := v.iso.mapsTo (v.sub (s.image_core hp))
    refine ⟨s.ready.mem_late (interior_subset hphys) ?_, hphys⟩
    intro y hy ht h
    obtain ⟨x, hx, hxy⟩ := v.center_first (s.image_core hp) hy h
    exact (s.ready.slice_late hx).2 ⟨y, ⟨hy, ht⟩, hxy⟩
  center := s.ready.slice_late
  seam z hz := by
    have hp := s.image_core hz
    refine ⟨(s.room z (s.core_sub hp)).le, ?_⟩
    obtain ⟨x, rfl⟩ := s.tag.surjective z
    exact (v.seam hp).trans (congrFun s.center_tag.symm x)

end Visit

theorem region_of_solutions [Lor.PathTheory] [Lor.LimitAPI] [Geometry.TubeAPI]
    [SurfaceAPI] [SecondAPI] [Wall.CausalAPI] [Wall.FullAPI] [Piece.BasicAPI] [Piece.ConsumeAPI]
    {S : Setup} {K : Set S.M} {w : Window S K} {G : ℕ → MetricField}
    (hK : IsCompact K) (hc : TendsCOn ∞ atTop G w.base w.D)
    (h : ∀ᶠ n in atTop, w.Solution n (G n)) : S.Region K := by
  apply region hK hc
  have hI := w.compact_image hK
  have hs := w.nice.persists (h.mono (fun _ hn => hn.nice)) hc hI w.image_safe
  filter_upwards [h, hs, S.ready, w.room (w.compact.image sp_cont)] with n hn hs hr hroom
  let s : Case := ⟨S, K, w, n, G n, hn, hr, hI, hs,
    fun x hx => hroom x ⟨_, safe_subset hx, sp_tx _ _⟩⟩
  obtain ⟨v⟩ := visit s
  exact ⟨v.f, v.landing⟩

end Bulk.Window
end

/-!
# Bulk convergence

Last step: Cauchy stability in the compact windows of `Window`.
-/

namespace Bulk
open _root_.Set _root_.Filter PDE PDE.Ein
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Periodic background -/

structure Background where
  g : MetricField
  per : PerOn univ g
  smooth : ContDiff ℝ ∞ g
  sliced (x) : Sliced (g x)

variable {S : Setup} {K : Set S.M}

/-- Extend the reference sliced metric off the window to all spacetime. Periodic in space. -/
theorem extend [Lor.PathCalc] (w : Window S K) :
    ∃ b : Background, ∀ x ∈ w.D, b.g =ᶠ[𝓝 x] w.base := by
  have hc : Continuous (fun x : V 4 => ‖sp x‖) := (txCLE 3).symm.continuous.snd.norm
  let A := w.e.target ∩ {x | ‖sp x‖ < 1 / 4}
  have ho : IsOpen A := w.e.open_target.inter (isOpen_lt hc continuous_const)
  obtain ⟨χ, hχ, -, out, hin⟩ := exists_contDiff_cutoff_of_isClosed
    ho.isClosed_compl w.compact.isClosed (disjoint_compl_left_iff_subset.mpr
      (fun _ hx => ⟨w.domain hx, w.size _ hx⟩))
  let g := fun x => flatten (χ x) (w.base x)
  have outside (x) (hx : x ∉ A) : g =ᶠ[𝓝 x] fun _ => eta 4 :=
    (out.filter_mono (nhds_le_nhdsSet hx)).mono (fun _ hy => flatten_one_le hy.ge _)
  have smooth : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ A
    · exact flatten_smooth.contDiffAt.comp x (hχ.contDiffAt.prodMk
        (w.cd.contDiffAt (w.e.open_target.mem_nhds hx.1)))
    · exact contDiffAt_const.congr_of_eventuallyEq (outside x hx)
  have sl (x) : Sliced (g x) := by
    by_cases hx : x ∈ A
    · exact (w.sliced x hx.1).flatten _
    · rw [(outside x hx).eq_of_nhds]
      exact sliced_eta _
  have hr : (1 : ℝ) / 4 < 1 / 2 := by norm_num
  refine ⟨⟨_, perOn_periodize4 g, contDiff_periodize4 smooth hr (fun x h =>
    (outside x (fun h' => h.not_ge h'.2.le)).eq_of_nhds), fun _ => sl _⟩, ?_⟩
  intro x hx
  filter_upwards [hin.filter_mono (nhds_le_nhdsSet hx),
    (hc.tendsto x).eventually (gt_mem_nhds ((w.size x hx).trans hr))] with y hy h
  exact (periodize4_eq g h).trans (flatten_nonpos hy.le _)

namespace Background

variable (b : Background)

theorem symm (x) : (b.g x).IsSymm := (b.sliced x).isSymm

theorem metric (x) : Coord.IsMetricAt ∞ b.g x :=
  ⟨b.smooth.contDiffAt, .of_forall b.symm, (b.sliced x).det_ne⟩

def settings (x) := target (-gaugePrincipal (b.g x) (grad b.g x))

theorem canonical (x) : C b.settings b.g x = 0 := by
  rw [C, settings, gauge_target, add_neg_cancel]

theorem settings_cd : ContDiff ℝ ∞ b.settings :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (gaugePrincipal_cd b.smooth.contDiffAt (b.smooth.contDiffAt.grad (by decide))
      (b.metric x).det_ne).neg.prodMk contDiffAt_const

theorem settings_per : PerOn univ b.settings :=
  ((b.per.prodMk (PerOn.pi (b.per.pd isOpen_univ)))).comp
    (fun z => target (-gaugePrincipal z.1 z.2))

def residual := F b.settings b.g

theorem residual_cd : ContDiff ℝ ∞ b.residual :=
  contDiff_iff_contDiffAt.mpr fun x =>
    F_regular (b.settings_cd.contDiffAt.of_le (by decide)) (b.smooth.contDiffAt.of_le (by decide))
      (b.metric x).det_ne

theorem residual_per : PerOn univ b.residual :=
  .mk fun _ _ n => (F_translate _ _ _ _).symm.trans
    (F_congr (.of_forall (fun _ => b.settings_per.add_latt4 trivial n))
      (.of_forall (fun _ => b.per.add_latt4 trivial n)))

theorem residual_symm (x) : (b.residual x).IsSymm :=
  F_symm _ (.of_forall b.symm)

theorem residual_zero [Reduction] [CurvatureAPI] {w : Window S K} {x} (hx : x ∈ w.D)
    (he : b.g =ᶠ[𝓝 x] w.base) : b.residual x = 0 := by
  rw [residual, ← FΛ_zero]
  apply (ricci_iff 0 (b.settings_cd.contDiffAt.of_le (by decide))
    ((b.metric x).of_le (by decide)) (.of_forall b.canonical)).mp
  rw [Coord.ricci_congr he, zero_smul, ← Mfd.ricci_flat]
  exact w.ricciFlat.ricci x (w.domain hx)

theorem sliceData [CauchyAPI] {g : MetricField} {x}
    (h : Coord.IsMetricAt 1 g (tx 0 x)) :
    Coord.sliceData g 0 x =
      (dataH (slice g 0) x, dataK (slice g 0) (slice (pd 0 g) 0) x) :=
  congrArg₂ Prod.mk rfl (CauchyAPI.dataK_slice h).symm

abbrev Sheet := V 3 → Mat 4 4

theorem per_grad {f : Sheet} (h : IsPeriodic f) : IsPeriodic (grad f) :=
  fun _ n => (grad_translate _ _ _).symm.trans
    (grad_congr (.of_forall (fun _ => h _ n)))

def data : Data := Coord.sliceData b.g 0

theorem data_cd [SecondAPI] : ContDiff ℝ ∞ b.data :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    Coord.contDiffAt_sliceData ((b.metric _).of_le (by decide)) (b.sliced _)

theorem data_valid [SecondAPI] (x) : b.data.ValidAt x :=
  Coord.validAt_sliceData ((b.metric _).of_le (by decide)) (b.sliced _)

theorem data_eq [CauchyAPI] (x) : b.data x =
    (dataH (slice b.g 0) x, dataK (slice b.g 0) (slice (pd 0 b.g) 0) x) :=
  sliceData ((b.metric _).of_le (by decide))

theorem data_per [CauchyAPI] : IsPeriodic b.data := by
  intro x n
  have h := b.per 0 trivial
  have h' := b.per.pd isOpen_univ 0 0 trivial
  rw [b.data_eq, b.data_eq]
  simp only [dataH, dataK, h x n, h' x n, per_grad h x n]

/-! ## Gauge completion of the data -/

def row (x) := slice b.g 0 x 0

theorem tx_smooth : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) :=
  contDiff_iff_contDiffAt.mpr fun _ => cdAt_flat_iff.mp tx_cd

theorem row_cd : ContDiff ℝ ∞ b.row :=
  contDiff_pi.mpr (contDiff_matrix.mp (b.smooth.comp tx_smooth) 0)

def bottom (d : Data) : Sheet :=
  fun x => assemble (b.row x) (d.h x)

def kick (d : Data) : Sheet :=
  velocity (slice b.settings 0) (b.bottom d) d.k 0

theorem bottom_per {d} (h : IsPeriodic d) : IsPeriodic (b.bottom d) :=
  ((b.per 0 trivial).prodMk h).comp (fun z => assemble (z.1 0) z.2.1)

theorem kick_per {d} (h : IsPeriodic d) : IsPeriodic (b.kick d) := by
  intro x n
  simp only [kick, velocity, Data.k, h x n, b.bottom_per h x n, per_grad (b.bottom_per h) x n,
    b.settings_per 0 trivial x n, Pi.zero_apply]

variable [CauchyAPI]

theorem bottom_ref : b.bottom b.data = slice b.g 0 :=
  funext fun _ => CauchyAPI.assemble_sliceMetric (b.symm _)

theorem kick_ref : b.kick b.data = slice (pd 0 b.g) 0 := by
  have hk : b.data.k = dataK (slice b.g 0) (slice (pd 0 b.g) 0) :=
    funext fun x => congrArg Prod.snd (b.data_eq x)
  have hc : dataC (slice b.settings 0) (slice b.g 0) (slice (pd 0 b.g) 0) = 0 :=
    funext fun _ => (CauchyAPI.dataC_slice _ (b.smooth.differentiable (by decide) _)).trans
      (b.canonical _)
  rw [kick, b.bottom_ref, hk, ← hc]
  exact funext fun _ => CauchyAPI.velocity_data _ (b.sliced _) (pd_symm (.of_forall b.symm) _)

theorem bottom_tends {D : ℕ → Data} {d : Data} {x}
    (h : TendsCAt ∞ atTop D d x) :
    TendsCAt ∞ atTop (fun n => b.bottom (D n)) (b.bottom d) x :=
  (b.row_cd.contDiffAt.tendsCAt.prodMk h.fst).post CauchyAPI.contDiff_assemble.contDiffAt

theorem kick_tends {D : ℕ → Data} {d : Data} {x}
    (h : TendsCAt ∞ atTop D d x) (hs : Sliced (b.bottom d x)) :
    TendsCAt ∞ atTop (fun n => b.kick (D n)) (b.kick d) x := by
  have h₀ := b.bottom_tends h
  have hg : TendsCAt ∞ atTop (fun n => grad (b.bottom (D n))) (grad (b.bottom d)) x :=
    .pi fun _ => (h₀.fderiv_right (by decide)).clm_apply tendsCAt_fixed
  exact ((b.settings_cd.comp tx_smooth).contDiffAt.tendsCAt.prodMk
    (h₀.prodMk (hg.prodMk (h.snd.prodMk tendsCAt_fixed)))).post
      (CauchyAPI.contDiffAt_velocityJet hs)

structure Suitable (d : Data) : Prop where
  per : IsPeriodic d
  smooth : ContDiff ℝ ∞ d
  symmH (x) : (d.h x).IsSymm
  symmK (x) : (d.k x).IsSymm

theorem bottom_symm {d} (h : Suitable d) (x) : (b.bottom d x).IsSymm :=
  CauchyAPI.isSymm_assemble _ (h.symmH x)

theorem bottom_input {d} (h : Suitable d) :
    IsPeriodic (b.bottom d) ∧ ContDiff ℝ ∞ (b.bottom d) ∧ ∀ x, (b.bottom d x).IsSymm :=
  ⟨b.bottom_per h.per, contDiff_iff_contDiffAt.mpr (fun _ =>
    (b.bottom_tends h.smooth.contDiffAt.tendsCAt).contDiffAt), b.bottom_symm h⟩

theorem kick_input {d} (h : Suitable d) (hs : ∀ x, Sliced (b.bottom d x)) :
    IsPeriodic (b.kick d) ∧ ContDiff ℝ ∞ (b.kick d) ∧ ∀ x, (b.kick d x).IsSymm :=
  ⟨b.kick_per h.per, contDiff_iff_contDiffAt.mpr (fun x =>
    (b.kick_tends h.smooth.contDiffAt.tendsCAt (hs x)).contDiffAt),
    fun x => CauchyAPI.isSymm_velocity _ _ _ (h.symmK x)⟩

structure Input (D : ℕ → Data) : Prop where
  tends (x) : TendsCAt ∞ atTop D b.data x
  suitable : ∀ᶠ n in atTop, Suitable (D n)

theorem eventually_sliced {D} (h : b.Input D) :
    ∀ᶠ n in atTop, ∀ x, Sliced (b.bottom (D n) x) := by
  have ev : ∀ᶠ n in atTop, ∀ x ∈ cube, (b.bottom (D n) x).IsSymm → Sliced (b.bottom (D n) x) :=
    isCompact_cube.eventually_all fun x _ => by
      have ht := b.bottom_tends (h.tends x)
      rw [b.bottom_ref] at ht
      exact ht.tendsto.eventually (isOpen_sliced.eventually_mem (fun _ => b.sliced _))
  filter_upwards [ev, h.suitable] with n hsl hd x
  obtain ⟨y, hy, he⟩ := (b.bottom_per hd.per).exists_mem_cube x
  exact he ▸ hsl y hy (b.bottom_symm hd y)

/-- Extend the *difference* of the data to the spatial torus by precomposition
with a smooth periodic fold. -/
theorem input [SurfaceAPI] [SecondAPI] [Lor.PathCalc] (w : Window S K)
    (he : ∀ x ∈ w.D, b.g =ᶠ[𝓝 x] w.base) :
    ∃ D, b.Input D ∧ ∀ n x, tx 0 x ∈ w.D → D n x = w.release n x := by
  obtain ⟨f, hp, hc, hr, hi⟩ := exists_contDiff_periodic_local_id_ball 0
    (show (1 : ℝ) / 4 < 1 / 2 by norm_num) zero_lt_one (by norm_num)
  refine ⟨fun n x => b.data x + (w.release n (f x) - w.refData (f x)), ⟨?_, ?_⟩, ?_⟩
  · intro x
    have h := hc.contDiffAt.tendsCAt.andThen (w.tends_release (f x))
    have ht := b.data_cd.contDiffAt.tendsCAt.add (h.sub h.contDiffAt.tendsCAt)
    simpa only [sub_self, add_zero] using ht
  · filter_upwards [S.ready, w.room (isCompact_closedBall 0 1)] with n hn hroom
    have rel (x) := w.release_vac hn (hroom _ (Metric.ball_subset_closedBall (hr x)))
    exact
      { per := b.data_per.add (hp.comp (w.release n - w.refData))
        smooth := contDiff_iff_contDiffAt.mpr fun x => b.data_cd.contDiffAt.add
          (((rel x).1.sub (w.ref_vac _).1).comp x hc.contDiffAt)
        symmH := fun x => (b.data_valid x).pos.isSymm.add ((rel x).2.pos.isSymm.sub
          (w.ref_vac _).2.pos.isSymm)
        symmK := fun x => (b.data_valid x).symm.add ((rel x).2.symm.sub (w.ref_vac _).2.symm) }
  · intro n x hx
    have hfx : f x = x := hi (by
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [sp_tx] using (w.size _ hx).le)
    dsimp only
    rw [hfx, w.ref_slice (w.domain hx), data, Coord.sliceData_congr (he _ hx), add_sub_cancel]

/-! ## Propagate constraints -/

theorem solution [Lor.PathTheory] [Lor.LimitAPI] [SecondAPI] [Ein.Evolution]
    (w : Window S K) (n : ℕ) (G : MetricField) (d : Data)
    (hn : Nice G w.D)
    (hf : EqOn (FΛ (cosm (S.R n)) b.settings G) 0 w.D)
    (hs : ∀ x, Sliced (b.bottom d x))
    (hd : slice G 0 = b.bottom d)
    (he : slice (pd 0 G) 0 = b.kick d)
    (hv : ∀ x, tx 0 x ∈ w.D →
      d x = w.release n x ∧ (w.release n).VacAtΛ (cosm (S.R n)) x) :
    w.Solution n G := by
  have hm (y) (hy : y ∈ safe G w.D) : Coord.IsMetricAt 2 G y :=
    ⟨(hn.cd y (safe_subset hy)).of_le (by decide),
      (hn.slices y (safe_subset hy)).mono (fun _ h => h.isSymm),
      (hn.sliced y (safe_subset hy)).det_ne⟩
  have hd₁ : dataH (slice G 0) = d.h := by
    rw [hd]
    exact funext (fun _ => CauchyAPI.sliceMetric_assemble _ _)
  have hd₂ : dataK (slice G 0) (slice (pd 0 G) 0) = d.k := by
    rw [hd, he]
    exact funext (fun x => CauchyAPI.dataK_velocity _ _ _ (hs x))
  have cauchy (x) (hx : tx 0 x ∈ safe G w.D) :
      ConstrainedAtΛ (cosm (S.R n)) (slice b.settings 0) (slice G 0)
        (slice (pd 0 G) 0) x := by
    have vac := (hv x (safe_subset hx)).2
    have eq : d =ᶠ[𝓝 x] w.release n :=
      ((tx_continuous.tendsto x).eventually
        (mem_interior_iff_mem_nhds.mp hx.1)).mono (fun _ hy => (hv _ hy).1)
    rw [ConstrainedAtΛ, hd₁, hd₂]
    have h₁ : d.h =ᶠ[𝓝 x] (w.release n).h := eq.fun_comp Prod.fst
    have h₂ : d.k =ᶠ[𝓝 x] (w.release n).k := eq.fun_comp Prod.snd
    refine ⟨?_, (Coord.ham_congr h₁ h₂).trans vac.ham,
      (Coord.mom_congr h₁ h₂).trans vac.mom⟩
    rw [hd, he]
    exact CauchyAPI.dataC_velocity _ _ _ (hs x)
  have hsmooth := b.settings_cd
  have init (y) (hy : y ∈ safe G w.D ∩ {y | y 0 = 0}) :
      C b.settings G y = 0 ∧ grad (C b.settings G) y = 0 := by
    have eh : ∃ x, tx 0 x = y := ⟨sp y, (hy.2 : y 0 = 0) ▸ tx_sp _⟩
    obtain ⟨x, rfl⟩ := eh
    exact CauchyAPI.vanish_of_constrainedAtΛ (hm _ hy.1) (hn.sliced _ (safe_subset hy.1))
      (hsmooth.contDiffAt.of_le (by decide)) (hf (safe_subset hy.1))
      (((tx_continuous.tendsto x).eventually (hn.open_safe.eventually_mem hy.1)).mono cauchy)
  refine ⟨hn, ⟨Lor.regular_ofSlice (fun y hy => hn.sliced _ (safe_subset hy)) hn.open_safe
    (fun _ hy => (hn.cd _ (safe_subset hy)).contDiffWithinAt), ?_⟩, ?_⟩
  · intro y hy
    rw [Mfd.ricci_flat]
    exact (Ein.Evolution.vanish _
      (fun _ _ => hsmooth.contDiffAt.of_le (by decide))
      (fun _ hx => (hn.cd _ (safe_subset hx)).of_le (by decide))
      (fun _ hx => hn.slices _ (safe_subset hx))
      (fun _ hx => hf.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx.1))
      hn.depends init y hy).2.2
  · intro x hx
    rw [sliceData ((hm _ hx).of_le (by decide)), hd₁, hd₂]
    exact (hv x (safe_subset hx)).1

/-! ## Solve the reduced system nearly tracking the background -/

omit [CauchyAPI] in
theorem residual_small (S : Setup) (x) :
    TendsCAt ∞ atTop (fun n => b.residual - FΛ (cosm (S.R n)) b.settings b.g) 0 x := by
  have hΛ := (S.cosm_small.const_mul 2).neg
  rw [mul_zero, neg_zero] at hΛ
  apply ((tendsCAt_const hΛ).smul b.smooth.contDiffAt.tendsCAt).congr
  · refine .of_forall fun z => ?_
    simp only [Pi.sub_apply, FΛ, symmMat_of_isSymm (b.symm _), residual, neg_smul,
      sub_add_cancel_left]
  · exact .of_forall fun _ => zero_smul _ _

omit [CauchyAPI] in
theorem small {n : ℕ} {f : ℕ → V n → Mat 4 4} {f₀} {x}
    (h : TendsCAt ∞ atTop f f₀ x) :
    TendsCAt ∞ atTop (fun i => f i - f₀) 0 x := by
  apply (h.sub h.contDiffAt.tendsCAt).congr
  · exact .of_forall fun _ => rfl
  · exact .of_forall fun _ => sub_self _

variable [Lor.PathTheory] [Lor.LimitAPI] [SecondAPI] [SurfaceAPI] [CurvatureAPI]
variable [FinitePropagation] [WaveSmoothAPI] [Reduction] [Ein.Evolution]

theorem track (w : Window S K) (he : ∀ x ∈ w.D, b.g =ᶠ[𝓝 x] w.base) :
    ∃ G, TendsCOn ∞ atTop G w.base w.D ∧ ∀ᶠ n in atTop, w.Solution n (G n) := by
  obtain ⟨D, hD, heD⟩ := b.input w he
  have hb (x) : TendsCAt ∞ atTop (fun i => b.bottom (D i)) (slice b.g 0) x := by
    rw [← b.bottom_ref]
    exact b.bottom_tends (hD.tends x)
  have hk (x) : TendsCAt ∞ atTop (fun i => b.kick (D i)) (slice (pd 0 b.g) 0) x := by
    rw [← b.kick_ref]
    exact b.kick_tends (hD.tends x) (by rw [b.bottom_ref]; exact b.sliced _)
  let t (x : V 4) := x 0
  obtain ⟨a, c, hac⟩ : ∃ a c, insert 0 (t '' w.D) ⊆ Ioo a c := by
    have ht := (w.compact.image (show Continuous t from continuous_apply _)).insert 0
    obtain ⟨a, ha⟩ := ht.bddBelow
    obtain ⟨c, hc⟩ := ht.bddAbove
    exact ⟨_, _, fun _ hx => ⟨(sub_one_lt _).trans_le (ha hx),
      (hc hx).trans_lt (lt_add_one _)⟩⟩
  have hz : 0 ∈ Ioo a c := hac (mem_insert _ _)
  have hw : w.D ⊆ slab (Ioo a c) :=
    fun _ hx => hac (mem_insert_of_mem _ (mem_image_of_mem t hx))
  have hsl := b.eventually_sliced hD
  obtain ⟨G, hG, hsol⟩ := solve_tends S.cosm_small (n := ∞) (by decide) le_rfl (.inl rfl)
    isOpen_univ (subset_univ _) hz
    (fun _ _ => b.settings_cd.contDiffAt.tendsCAt.of_le (by decide))
    (fun _ _ => b.smooth.contDiffAt.tendsCAt.of_le (by decide))
    (fun _ _ => b.sliced _)
    (t := fun _ => 1) (.of_forall fun _ => ⟨one_ne_zero, le_rfl⟩)
    (d := fun i => b.bottom (D i)) (fun x _ => by
      simp only [inv_one, one_smul]
      exact (small (hb x)).of_le (by decide))
    (e := fun i => b.kick (D i)) (fun x _ => by
      simp only [inv_one, one_smul]
      exact (small (hk x)).of_le (by decide))
    (r := fun _ => b.residual) (fun x _ => by
      simp only [inv_one, one_smul]
      exact (b.residual_small S x).of_le (by decide))
    (.of_forall fun _ => ⟨b.settings_per, (b.settings_cd.of_le (by decide)).contDiffOn⟩)
    (.of_forall fun _ => ⟨b.per, fun _ _ => b.symm _⟩)
    (hD.suitable.mono fun _ => b.bottom_input)
    ((hD.suitable.and hsl).mono fun _ h => b.kick_input h.1 h.2)
    (.of_forall fun _ => ⟨b.residual_per, b.residual_cd.contDiffOn, fun _ _ => b.residual_symm _⟩)
  refine ⟨G, ?_, ?_⟩
  · simp only [inv_one, one_smul] at hG
    intro x hx
    apply ((hG x (hw hx)).add b.smooth.contDiffAt.tendsCAt).congr
    · exact .of_forall fun _ => sub_add_cancel _ _
    · exact (he x hx).mono (fun _ h => (zero_add _).trans h)
  · have ho := isOpen_slab (isOpen_Ioo (a := a) (b := c))
    have hc : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
    filter_upwards [hsl, S.ready, w.room (w.compact.image hc), hsol] with n hs hn hroom hg
    obtain ⟨-, smooth, sl, hF, hd, hk⟩ := hg
    refine b.solution w n _ _ ⟨w.compact, fun _ hx => (ho.eventually_mem (hw hx)).mono sl,
      fun _ hx => smooth.contDiffAt (ho.mem_nhds (hw hx))⟩ ?_ hs hd hk ?_
    · exact fun _ hx => (hF (hw hx)).trans (b.residual_zero hx (he _ hx))
    · exact fun x hx => ⟨heD n x hx, (w.release_vac hn (hroom x ⟨_, hx, sp_tx _ _⟩)).2⟩

end Background

section
variable [Lor.PathTheory] [Lor.LimitAPI] [Wall.FlowAPI] [Wall.CausalAPI] [Wall.FullAPI]
variable [SurfaceAPI] [SecondAPI] [CurvatureAPI] [Geometry.TubeAPI]
variable [Piece.BasicAPI] [Piece.ConsumeAPI]
variable [FinitePropagation] [WaveSmoothAPI] [Reduction] [CauchyAPI] [Ein.Evolution]
variable [Cau.DevSeed] [Cau.CBG]

/-- ADj2.3. Smooth spacetime realization for center hits. -/
public theorem convergence : BulkTheorem := by
  apply reduction
  intro S K hK hKU
  obtain ⟨w⟩ := S.window K hK hKU
  obtain ⟨b, he⟩ := extend w
  obtain ⟨G, hc, h⟩ := b.track w he
  exact Window.region_of_solutions hK hc h

public theorem mkDenseAPI : DenseAPI :=
  denseProof convergence

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tangent.Bulk.mkDenseAPI

end Bulk

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent

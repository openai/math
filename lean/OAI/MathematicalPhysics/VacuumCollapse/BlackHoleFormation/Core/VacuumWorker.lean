module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Close
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Shallow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairWeakPassage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Solve

/-!
# Vacuum passage through the E horizon

Mirroring `SmoothBranching.Merger.Close`, we apply the whole-face
repair theorem. This is a simpler application because we do not
seek smoothness on rulings: we set the second barrier to coincide
with the first. The finite past sweep gives vanishing gauge and
smoothness in pre, from rim seeds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.VacuumWorker

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

section
open SmoothBranching

open Set Filter SmoothBranching.Merger SmoothBranching.World SmoothBranching.PDE SmoothBranching.Repair
open scoped Topology ContDiff NNReal
open SmoothBranching.ECore SmoothBranching.Merger.EWorker HWorker

local notation "k₀" => Target.r + 10000

/-! ## Worker for the passage -/

section
open SmoothBranching.Extensions

variable [Target] [BaseStation] [BiGauge] [ECore] [EWorker] [HWorker]

public class Plan where
  bench : Bench
  valid : bench.Valid (deck C)

private theorem plan_exists [EWidth] [EBase] [ClosedZone] [Ein.CauchyAPI] [Repair.API] :
    Nonempty Plan := by
  obtain ⟨b, v⟩ := Repair.API.repair (stable_deck EWidth.small C)
  exact ⟨⟨b, v⟩⟩

@[instance_reducible] public def makePlan [EWidth] [EBase] [ClosedZone] [Ein.CauchyAPI] [Repair.API] :
    Plan :=
  Classical.choice plan_exists

variable [Plan]
open Plan

@[expose] public def context (r : ERequest) : Setup where
  k := k₀
  o := o
  lo := lo
  L := C + 1
  lam := r.lambda
  g := phys r
  S := BiGauge.e
  H := (h r).toRadGraph
  G := (h r).toRadGraph

omit [BaseStation] [Plan] in
private lemma b (r : ERequest) (t x) : (context r).b t x = (h r).r (t,x) :=
  max_self _

public structure Ready (r : ERequest) : Prop where
  expansion : EWorker.good r
  per : PerOn univ (phys r)
  graph : HWorker.good r
  repair : bench.good (context r)

@[expose, instance_reducible] public def worker : AWorker where
  h := h
  good := Ready
  allows r := bench.allows r.n (context r)

attribute [local instance] worker

variable [IZone] [HWorkerOK]

private lemma cont {v : ℕ → ERequest} {r} (hr : Ready r) (hv : ∀ j, Ready (v j)) (d : EVary v r) :
    HVaries (fun j => h (v j)) (h r) ∧ AnglesVary (fun j => h (v j)) (h r) :=
  HWorkerOK.continuous hr.expansion (fun j => (hv j).expansion) hr.graph (fun j => (hv j).graph) d

public theorem angles : AngleOK :=
  ⟨fun hr hv d => (cont hr hv d).2⟩

variable [EWorkerOK]

/-- Lower semicontinuity for the fold data: as in
`Merger.Close`, both the horizon and wave trace continuity are
used. -/
public theorem worker_ok : AWorkerOK := by
  refine ⟨Ready.expansion, fun hr => valid.nonempty (Ready.repair hr) _,
    fun hr hv d => (cont hr hv d).1, ?_⟩
  intro v r hr hv d f hf
  change Ready r at hr
  change ∀ j, Ready (v j) at hv
  change bench.allows r.n (context r) f at hf
  refine (valid.lower hr.repair (fun j => (hv j).repair) d.lambda ?_ ?_ hf).elim ?_
  · intro ε hε
    have c : TendsCOn (Target.r + 9990:ℕ) atTop
        (fun j y => (h (v j)).r (0, angle y))
        (fun y => (h r).r (0, angle y))
        {y | rad y = 1} := fun _ => (cont hr hv d).1.tends
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (c.tendstoUniformlyOn (isCompact_rad_eq _)) ε hε] with j hj
    intro x hx
    have ex : angle x = x := by simpa [hx] using rad_smul_angle x
    have lt := hj x hx
    rw [ex, dist_comm, Real.dist_eq] at lt
    rw [b, b]
    exact sub_le_iff_le_add'.mp (abs_lt.mp lt).2.le
  · have c := EWorkerOK.continuous hr.expansion (fun j => (hv j).expansion) d
    have le : (order Target.r : ℕ∞ω) ≤ reserve Target.r := by
      exact_mod_cast (show order Target.r ≤ reserve Target.r by unfold order reserve; omega)
    refine trace_tends (k := order Target.r) (u := fun j => phys (v j)) (g := phys r)
      (by dsimp [deck, order]; omega) ?_ (.of_forall fun j => (hv j).per)
    intro p
    have z : ContDiffAt ℝ (order Target.r) (fun q : V 4 => -q 0) p := by fun_prop
    have u := z.tendsCAt.neg.add (z.tendsCAt.andThen ((d.c _).of_le le))
    exact (u.post (g := fun x => Real.exp (2*x)) (by fun_prop)).smul (c _)
  · rintro p ⟨hp, a⟩
    choose q hq using fun j => valid.nonempty (hv j).repair (v j).n
    refine ⟨fun j => if (v j).n = r.n then p j else q j, fun j => ?_, fun ε hε => ?_⟩
    · change bench.allows (v j).n _ _
      dsimp only
      split
      · rename_i e; rw [e]; exact hp j
      · exact hq j
    · filter_upwards [d.index, a ε hε] with j hj aj
      rw [ite_eq_left hj]
      exact aj

end

/-! ## Verification on actual runs -/

attribute [local instance] worker
open Plan
open scoped SmoothBranching.Assembly.Worker SmoothBranching.Assembly.Target SmoothBranching.Assembly.Merger

variable [Run] [IField] [ECore] [EWorker] [BiGauge] [HWorker]

public theorem matchSweep [BaseStation] [Plan] [Choices] : SweepMatch where
  eq _ := rfl

private lemma depth_eq (n : ℕ) (p : V 4) :
    (context (request n)).depth p = (h (request n)).gap p :=
  (Setup.depth_eq _ _).trans (min_self _)

variable [BaseStation] [EBase]

omit [Run] [IField] [EWorker] [HWorker] [BaseStation] [EBase] [BiGauge] in
private lemma lo_lt (c : 0 < clearance) : radiusAt 1 < lo :=
  lt_add_of_pos_right _ (half_pos c)

variable [EWidth]

private lemma barrier {n} (w : Sweep n) :
    (context (request n)).Barrier (h (request n)).toRadGraph where
  front {t} ht := {
    rim_lt := by
      rw [← radiusAt_zero]
      exact (radiusAt_strictMono zero_lt_one).trans (lo_lt EBase.clearance_pos)
    lower := by
      intro x hx
      have a := (abs_le.mp (w.gap ht hx)).1
      change - (width / 2) ≤ _ at a
      change radiusAt 1 + clearance / 2 ≤ (h (request n)).r (t, x)
      linarith only [EBase.lower t x hx, a, EWidth.small]
    upper := fun hx => (w.basic.upper ht hx).le
    lip := (w.lipschitz ht).weaken (le_add_of_nonneg_right zero_le_one) }
  reg := w.basic.reg.of_le (by
    exact_mod_cast (show 2 ≤ Run.seamOrder by unfold Run.seamOrder; omega))
  out := w.null.outflow

variable [Sweeps] [Auxiliary] [EShallow]

private lemma guided : ∀ᶠ n in atTop,
    (context (request n)).Guidance (h (request n)) (fun p => rad (sp p) = rim) := by
  have k : (↑(Run.seamOrder + 20 + 20:ℕ):ℕ∞ω) ≤ order Run.r := by
    exact_mod_cast (show Run.seamOrder + 20 + 20 ≤ order Run.r by unfold Run.seamOrder order; omega)
  filter_upwards [Sweeps.valid, EShallow.reg, Auxiliary.per, Auxiliary.wave, Auxiliary.sealed]
    with n w reg per wave seed
  exact {
    periodic_g := fun {t} _ => per t trivial
    periodic_S := fun _ => EBase.per_s _ trivial
    temporal := fun _ => reg.2 _
    cd := fun _ => reg.1.contDiffAt.of_le k
    smooth := fun _ => EBase.smooth.contDiffAt
    k_bound := by change 100 ≤ k₀; omega
    o_pos := o_pos
    H := barrier w
    G := barrier w
    wave := fun {p} ht hr d => wave p ht hr (by
      rw [depth_eq] at d
      change rad (sp p) - Γ.r (RadGraph.base p) < width
      exact (sub_le_sub (sub_nonpos.mp d) le_rfl).trans_lt <|
        (abs_le.mp (w.gap ht (rad_angle (sp p)))).2.trans_lt (half_lt_self EWidth.pos))
    agrees := rfl
    basic := w.basic
    null := w.null
    finitePast := w.brief.finitePast
    rim_seed := fun _ e => e.symm
    seed_neg := fun ht _ e => w.basic.gap_neg_of_rim ht e.le
    gateSmooth := fun ht _ e => (seed _ ht e).mono fun _ => And.left
    gateGauge := fun ht _ e => (seed _ ht e).mono fun _ a => a.2.1 }

variable [IShallow] [Lor.PathCalc] [Lor.LimitAPI] [Graph.BarrierAPI] [Ein.Evolution]

private lemma tends : (deck C).Tends (fun n => context (request n)) where
  fits := by
    filter_upwards [Sweeps.valid, guided] with n w g
    refine ⟨?_, rfl, rfl, rfl, ?_, rfl⟩
    · refine ⟨g.toBasic, fun ht hr d => ?_⟩
      rw [depth_eq] at d
      exact (g.aux ht hr d.le (fun e => (d.ne e).elim)).2
    · intro x hx
      rw [b]
      exact sub_le_iff_le_add'.mp ((abs_le.mp (w.gap o_pos hx)).2.trans (half_lt_self EWidth.pos).le)
  lam := Auxiliary.lam
  trace := trace_tends (m := Run.r+10000+20) (by unfold order; omega)
    EShallow.local Auxiliary.per

variable [Plan]

public theorem ready [EReady] : AReady where
  often := by
    filter_upwards [EReady.often, Auxiliary.per, Sweeps.valid, valid.ready tends] with n e p w r
    exact ⟨e, p, w.good, r⟩

public theorem ok [BaseOK] [Stride] [Choices] [Allowed] : Closed.WeakPassage := by
  have repair := valid.works tends (f := Choices.val) Allowed.often
  refine ⟨?_, fun _ hx => Sweeps.tends_fold hx,
    ⟨lo, C+1, fun n => (h (request n)).toRadGraph, repair⟩, ?_⟩
  · filter_upwards [Sweeps.valid] with n w
    have d := Iic_subset_Iio.mpr o_pos
    exact ⟨w.basic.mono d,
      fun t ht x hx => (lo_lt EBase.clearance_pos).trans_le (((barrier w).front (d ht)).lower hx),
      w.null.mono d, w.brief.mono d⟩
  · filter_upwards [repair.vac, guided] with n v g
    intro p hp hz
    exact g.repairedSmooth v.toResult (hp.1.trans_lt (half_pos g.o_pos)) hp.2.1 hz.le
      (fun e => (hz.ne e).elim)

/-! ## Higher-order passage

The actual E solution has more derivatives than needed for launching,
continuity and fold matching. Repeat repair at a higher order to get
a vacuum patch across the horizon; this time we do not mind the behavior
of the repaired solution under perturbation, or what fold data it produces.
Only inherent agreement on pre is important for using the patch later.
-/

open SmoothBranching.ADS.Star CoreOut

public theorem windows [BaseOK] [Stride] [Choices] [EmitterStart] [Folds]
    [Plus] [HighExpansion] [IterationAPI] [Ein.Reduction] :
    Windows := by
  constructor
  filter_upwards [Sweeps.valid, tends.fits, HighExpansion.cd] with n w fit cd

  let s := { context (request n) with k := Plus.j + 5 }
  have hs : s.Protected := { fit.protected_part with
    cd := fun _ => cd.contDiffAt
    k_bound := HighExpansion.high.trans (Nat.le_add_right _ _) }
  obtain ⟨g, hg, -⟩ := IterationAPI.iterate hs zero_lt_one
  have vac := Deck.solved hs.toBasic hg

  let b := h (request n)
  let x := b.cyl (-1, b.star)
  have time : x 0 < 0 := neg_one_lt_zero
  have gap : b.gap x = 0 := w.basic.gap_cyl (time.trans o_pos) w.basic.rad_star
  have depth (y : V 4) : s.depth y = b.gap y := depth_eq n y
  have dx : s.depth x ≤ 0 := ((depth x).trans gap).le
  have tx : x 0 < s.topTime := time.trans (half_pos hs.o_pos)
  obtain ⟨lower, upper⟩ := w.basic.inside (time.trans o_pos) gap
  have v := vac.vacuum tx lower.le dx

  refine ⟨g, x, ?_, gap, v.self_of_nhds.2.1, ?_⟩
  · exact inter_mem ((continuous_apply 0).continuousAt (ge_mem_nhds time))
      ((continuous_rad.comp continuous_sp).continuousAt (Icc_mem_nhds lower upper))
  · filter_upwards [v, vac.ricci tx lower.le dx,
      (continuous_apply 0).continuousAt (gt_mem_nhds tx)] with y hy rv ty
    exact ⟨hy.1, rv, fun h' => vac.eq ty ((depth y).trans_le h')⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance]
  BlackHoleFormation.Core.VacuumWorker.makePlan
  BlackHoleFormation.Core.VacuumWorker.worker
  BlackHoleFormation.Core.VacuumWorker.worker_ok
  BlackHoleFormation.Core.VacuumWorker.angles
  BlackHoleFormation.Core.VacuumWorker.ready
  BlackHoleFormation.Core.VacuumWorker.ok
  BlackHoleFormation.Core.VacuumWorker.matchSweep
  BlackHoleFormation.Core.VacuumWorker.windows

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.VacuumWorker

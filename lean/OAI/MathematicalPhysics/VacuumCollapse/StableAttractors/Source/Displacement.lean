module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSafeQuad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

-- internal

/-!
# Pose chart displacement estimates

Changes of chart between the lab and aligned frames. The displacement
is a smooth symbol of order zero given symbolic control and safety of
the pose. Differences enjoy the gain in smallness of the pose difference.

Extracted from `Third.Wedge.Uncut.Climate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Filter Topology Function
open scoped Accelerate

variable {cfg : Config}

/-- `fwd`: pose chart (aligned → lab); `back`: unchart. -/
inductive ChartWay | fwd | back

namespace ChartWay

def go : ChartWay → Pose cfg → X 3 → X 3
  | fwd => Pose.fwd
  | back => Pose.back

def shift (σ : ChartWay) (z : Pose cfg × X 3) := X.cons 0 (σ.go z.1 z.2 - z.2)

def map (σ : ChartWay) (z : ℝ → Pose cfg) (x : X 4) :=
  X.cons (x 0) (σ.go (z (x 0)) (X.tail x))

def site := {z : Pose cfg | z.Valid}

variable (σ : ChartWay)

theorem shift_eq (z : ℝ → Pose cfg) (x : X 4) :
    σ.shift (z (x 0), X.tail x) = σ.map z x - x := /-impl-/ by
  rw [shift, map, ← X.cons_tail x, ← X.cons_sub, X.cons_zero, X.tail_cons, sub_self]

theorem reg : COn ⊤ (σ.shift (cfg := cfg)) (site ×ˢ Set.univ) := /-impl-/ by
  rintro ⟨z, x⟩ ⟨(hv : z.Valid), _⟩
  have reg : CAt ⊤ (uncurry σ.go) (z, x) := by
    cases σ
    · exact hv.smooth_fwd x
    · exact hv.smooth_back x
  change CAt _ (fun p => X.cons 0 (uncurry σ.go p - p.2)) _
  exact CAt.Rules.xcons (CAt.const _) (reg.sub contDiffAt_snd)

theorem far {z : Pose cfg} {x : X 3} (hz : z.Valid) (hx : 0.04 ≤ ‖x - focus‖) :
    σ.shift (z, x) = 0 := /-impl-/ by
  cases σ
  · simp [shift, go, hz.fwd_support x hx]
  · simp [shift, go, hz.back_support x hx]

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [Fintype ι]
  {g : Gauge} {k : ℕ∞} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι}

theorem pair_shift {y : ℋ (E → X 3)} (hy : g.Drift k y x c 1 m)
    {z w : ℋ (E → Pose cfg)}
    (hz : g.Sym k z x c 1 m) (sz : g.Safe site (z x))
    (hw : g.Sym k w x c 1 m) (sw : g.Safe site (w x))
    (hd : g.Sym k (z-w) x c s m) :
    g.Sym k (fun p => σ.shift (w p, y p)) x c 1 m ∧
      g.Sym k (fun p => σ.shift (z p, y p) - σ.shift (w p, y p)) x c s m := /-impl-/ by
  by_cases h : Ev (0.04 < ‖y x - focus‖)
  · have he : Ev (∀ᶠ p in 𝓝 x,
        σ.shift (z p, y p) = 0 ∧ σ.shift (w p, y p) = 0) := by
      evt [h, hy.uc.continuous, hz.uc.continuous, hw.uc.continuous,
        sz.mem, sw.mem] with h fy fz fw vz vw
      filter_upwards [(fy.sub continuousAt_const).norm.eventually (lt_mem_nhds h),
        fz.eventually (Pose.isOpen_valid.mem_nhds vz),
        fw.eventually (Pose.isOpen_valid.mem_nhds vw)]
        with p (dp : 0.04 < ‖y p - focus‖) zp wp
      exact ⟨σ.far zp dp.le, σ.far wp dp.le⟩
    constructor <;> apply Gauge.Sym.zero.congr <;> evt [he]
    · exact he.mono fun p h => h.2
    · filter_upwards [he] with p hp
      rw [hp.1, hp.2, sub_zero]
  have safe : g.Safe Set.univ (y x) := by
    apply Gauge.Safe.univ
    refine Gauge.Safe.of_compact (isCompact_closedBall focus 0.04) ?_
    evt [Ev.not_iff.mpr h] with h
    rwa [Metric.mem_closedBall, dist_eq_norm, ← not_lt]
  have b := hy.sym safe.dom
  constructor
  · exact (hw.prodMk b).smooth (fun _ h => (σ.reg _ h).lower le_top) (sw.prod safe)
  have diff : g.Sym k (fun p => (z p, y p) - (w p, y p)) x c s m := by
    apply (hd.prodMk (Gauge.Sym.zero (F := X 3))).congr
    evt []; exact Eventually.of_forall fun p => by simp
  exact diff.diff_post (hz.prodMk b) (hw.prodMk b) (sz.prod safe) (sw.prod safe)
    (Pose.isOpen_valid.prod isOpen_univ) σ.reg

/-- Uniform displacement estimate and its stability in the pose,
even for arguments with unbounded value. -/
theorem pair {y : ℋ (E → X 4)} (hy : g.Drift k y x c 1 m)
    (z w : ℋ (E → ℝ → Pose cfg))
    (hz : g.Sym k (fun p => z p (y p 0)) x c 1 m) (sz : g.Safe site (z x (y x 0)))
    (hw : g.Sym k (fun p => w p (y p 0)) x c 1 m) (sw : g.Safe site (w x (y x 0)))
    (hd : g.Sym k (fun p => z p (y p 0) - w p (y p 0)) x c s m) :
    g.Sym k (fun p => σ.map (w p) (y p) - y p) x c 1 m ∧
      g.Sym k (fun p => σ.map (z p) (y p) - σ.map (w p) (y p)) x c s m := /-impl-/ by
  have t : g.Drift k (fun p => X.tail (y p)) x c 1 m :=
    Gauge.Drift.pi fun i => hy.apply i.succ
  simpa only [σ.shift_eq, sub_sub_sub_cancel_right] using σ.pair_shift t hz sz hw sw hd

theorem single {y : ℋ (E → X 4)} (hy : g.Drift k y x c 1 m)
    (z : ℋ (E → ℝ → Pose cfg))
    (hz : g.Sym k (fun p => z p (y p 0)) x c 1 m) (sz : g.Safe site (z x (y x 0))) :
    g.Sym k (fun p => σ.map (z p) (y p) - y p) x c 1 m := /-impl-/
  (σ.pair hy z z hz sz hz sz (hz.sub hz)).1

end ChartWay

/-! ### Unit-cost estimates in spacetime -/

variable (σ : ChartWay) {g : Gauge} {k : ℕ∞} {x : ℋ (X 4)} {s : ℋ ℝ}
  {z w : ℋ (ℝ → Pose cfg)}

theorem ChartWay.unit (hz : g.Sym k z (x 0) 1 1) (sz : g.Safe ChartWay.site (z (x 0))) :
    g.Sym k (σ.map z - id) x 1 1 := /-impl-/ by
  have i : g.Drift k id x 1 1 := Gauge.Drift.id
  exact σ.single i (fun _ => z) (hz.comp (x := x) (i.apply 0).fits_one) sz

theorem ChartWay.unit_diff
    (hz : g.Sym k z (x 0) 1 1) (sz : g.Safe ChartWay.site (z (x 0)))
    (hw : g.Sym k w (x 0) 1 1) (sw : g.Safe ChartWay.site (w (x 0)))
    (hd : g.Sym k (z-w) (x 0) 1 s) :
    g.Sym k (σ.map z - σ.map w) x 1 s := /-impl-/ by
  have i : g.Drift k id x 1 1 := Gauge.Drift.id
  have t := (i.apply 0).fits_one
  have e := hd.comp (f := fun y => y 0) (x := x) t
  exact (σ.pair i (fun _ => z) (fun _ => w) (hz.comp (x := x) t) sz
    (hw.comp (x := x) t) sw e).2

theorem ChartWay.unit_drift (hz : g.Sym k z (x 0) 1 1) (sz : g.Safe ChartWay.site (z (x 0))) :
    g.Drift k (σ.map z) x 1 1 := /-impl-/ by
  simpa using! (σ.unit hz sz).drift.add Gauge.Drift.id

theorem chart_drift (hz : g.Sym k z (x 0) 1 1) (sz : g.Safe {a | Pose.Valid a} (z (x 0))) :
    g.Drift k (chart z) x 1 1 ∧ g.Drift k (unchart z) x 1 1 := /-impl-/
  ⟨ChartWay.fwd.unit_drift hz sz, ChartWay.back.unit_drift hz sz⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.DeployExecution
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Construction
import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationLaunch
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical

/-! # Deployment for a smooth launch neighborhood

Take the physical game from IV GH, deployment here (based on IV
Construction), and smooth launches through time zero.
All fit at the common prices, with a suitable finite budget parameter.

This is Paper V §8.1, starting with a smooth perturbation in the
high-Sobolev neighborhood.
-/

open OAI.Analysis.VectorCalculus (R3)
open OAI.Analysis
open AsymptoticField.SeparatedParameters AsymptoticField.Tropical Calculus.JetBounds
open Fourier.WeightedSobolev
open scoped AsymptoticField.Hyperfinite NormEstimates VectorCalculus
open scoped OAI.MathematicalPhysics.NavierStokes.StableCascade

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

/-! ## Execution record

Keep entire slot films across the full age window; read at any year
of a run these give exactly the forecast. This lets us carry over the
estimates on actual fields (even across each epoch, with envelope
through its end) from IV.
-/

section

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar
  StableCascade.Board StableCascade.Certificate StableCascade.Mesh Engine
open scoped Analysis.VectorCalculus.FastVector Fast

variable [Scale] [Params] [StableCascade.Calendar] [Almanac] [Markers] [Cinema] [StableCascade.Width] [Engine]

@[expose] public def forecast (i : ℕ) : Forecast Ctrl :=
  (Engine.slot i).forecast (fun x => (movie x).site i)

@[expose] public def execute (i : ℕ) (p : StableCascade.GeoBudget) (cs : Controls Ctrl)
    (life : EReal) (v : ℝ → Flow) : Execution i where
  base := epochs p (forecast i cs)
  life := life
  v := v
  film b := movie ((Engine.slot i).rows cs b)
  row b := (Engine.slot i).rows cs b

variable {i : ℕ} [Certified i] {p : StableCascade.GeoBudget}

/-- Every run on a suitable trajectory yields a sound history.
We use drift zero with tolerance zero. -/
theorem sound_of_run (c : Cost i p)
    {cs life v}
    (script : (Engine.slot i).Script cs (StableCascade.Mesh.outer i))
    (run : Run p (forecast i) 0 life v cs)
    (reg : StableCascade.DriftRegular p.ν p.k 0 life v 0) :
    (execute i p cs life v).Sound p := by
  let h := (execute i p cs life v).toHistory
  have ca := Certified.causal (i := i)
  refine ⟨?_, fun _ => rfl, fun _ => script.norm _, script.tie ca, script.first ca⟩
  have ctrl e a j : h.ctrl e a j = cs (stamp e j) a := by
    change (movie _).raw a j = _
    rw [Certified.ctrl]
    exact StableCascade.RawSlot.ctrl ..
  show h.Good p
  exact {
    cost := c
    base_zero := rfl
    next e := by rw [← c.W, ← c.K]; rfl
    regular := reg
    verified e := by simp_rw [ctrl]; exact run e
    pay _ := Certified.paid _
    joined e a ha j hj := by
      have small z : ‖((Engine.slot i).rows cs z).1‖ ≤ StableCascade.Mesh.outer i :=
        (script.norm z).trans (div_le_self (scalePower_pos _ _).le (by norm_num))
      let t : Fin maxAge := ⟨a, ha⟩
      let k : StableCascade.Mesh.Knot i := ⟨j, Nat.lt_succ_of_le hj⟩
      exact Certified.edge _ _ (small _) (small _) t k
        (congrFun (script.k ca e t) k) (congrFun (script.j ca e t) k)
  }

end

/-! ## Entry at time zero for smooth launches

Use the mild equation in bounded functions for the GH trajectory
requirements (as in IV). If all Sobolev orders are available at launch,
we can start directly with no preliminary evolution: the solution in
each high Sobolev space on each slab gives qualitative bounds through
zero on all spatial derivatives.
-/

section

open BoundedMild Set _root_.MeasureTheory Filter
open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp
  Analysis.Fourier.WeightedSobolev.FastSob ContDiff

local notation "H" => Sobolev 3 R3

variable {ν T : ℝ} {f : H}

lemma hw : SobolevSolution.Good (.polynomial 3) := SobolevSolution.good_polynomial (by decide)

lemma spatial (hν : 0 < ν) (all : ∀ j, MemSob (.polynomial j) f)
    (h : T < SobolevSolution.lifespan ν 1 f) (k : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, JetBoundOn k 1 1 (SobolevSolution.solution ν 1 f t) univ C := by
  let g := HartleySpace.ofFn (.polynomial (k + 2)) f
  have high : SobolevSolution.Good (.polynomial (k + 2)) := SobolevSolution.good_polynomial (by omega)
  have eq : (g : R3 → R3) = f := HartleySpace.coe_ofFn (all _) (HartleySpace.continuous hw.1 f)
  obtain ⟨life, cmp⟩ := SobolevSolution.compatible hw high hν 1 (congrFun eq.symm)
  obtain ⟨B, hB⟩ := ((SobolevSolution.lwp ℝ high.1 hν 1).solves (h.trans_eq life)).bdd
  obtain ⟨C, hc, embed⟩ := HartleySpace.jetOn_bound R3 (w := .polynomial (k + 2)) (k := k) le_rfl
  refine ⟨C * B, fun t ht => ?_⟩
  have lt := (EReal.coe_le_coe ht.2).trans_lt h
  rw [funext (cmp t ht.1 lt).2]
  exact (embed _).weaken (mul_le_mul_of_nonneg_left (hB ht) hc.le)

/-- A smooth launch meets the GH trajectory requirements. -/
theorem regular (hν : 0 < ν) (hf : VectorCalculus.Solenoidal f)
    (all : ∀ j, MemSob (.polynomial j) f) (k : ℕ) {σ} (hs : 0 ≤ σ) :
    StableCascade.DriftRegular ν k σ (SobolevSolution.lifespan ν 1 f)
      (fun t => (SobolevSolution.solution ν 1 f t : R3 → R3)) 0 := by
  refine ⟨(SobolevSolution.lwp ℝ hw.1 hν 1).lifespan_pos f, ?_, fun _ C _ => SobolevSolution.continue_of_speed hw hν C⟩
  intro T _ h
  let v (t : ℝ) : R3 → R3 := SobolevSolution.solution ν 1 f t
  have smooth (t) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (v t) :=
    contDiff_infty.mpr fun j =>
      (spatial hν all h j).elim fun _ jets => (jets t ht).contDiff
  -- Translate via bounded mild solutions.
  let g := f.toLp ⊤
  have sol : VectorCalculus.Solenoidal g := hf.congr (HartleySpace.toLp_ae hw.1 le_top f).symm
  have lt {t} (ht : t ∈ Icc 0 T) := (EReal.coe_le_coe ht.2).trans_lt h
  have life {t} (ht : t ∈ Icc 0 T) : t < lifespan ν g :=
    (lt ht).trans_eq (lifespan_toLp hw hν f).symm
  have eq {t} (ht : t ∈ Icc 0 T) : v t = velocity ν g t :=
    (velocity_toLp hw hν ht.1 (lt ht)).symm
  have ae {t} (ht : t ∈ Icc 0 T) : v t =ᵐ[volume] BoundedMild.solution ν g t := by
    rw [solution_toLp hw hν ht.1 (lt ht)]
    exact (HartleySpace.toLp_ae hw.1 le_top _).symm
  change StableCascade.DriftRegularOn ν k σ v 0 0 T
  refine ⟨⟨smooth, ?_⟩, spatial hν all h k, fun _ _ _ _ => JetBoundAt.zero.weaken hs, ?_, ?_⟩
  · intro s hs t ht hst x
    rw [eq ht]
    simp only [Pi.zero_apply, add_zero]
    exact (slab hν hs.1 hst ⟨hs.1.trans_lt hst, life ht⟩).pointwise (ae hs)
      (fun _ hr => ae ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩) x
  · intro t ht
    have ht' := (solenoidal_solution hν sol ht.1 (life ht)).congr (ae ht).symm
    rw [(VectorCalculus.solenoidal_iff_coordDivergence ((smooth t ht).of_le (by simp))).mp ht']
    exact fun _ => rfl
  · intro t ht x
    have inT := Ioc_subset_Icc_self ht
    rw [StableCascade.drivenCurlRhs, Pi.zero_apply, add_zero, eq inT]
    refine (curl_pde hν sol ⟨ht.1, life inT⟩ x).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE_of_mem ht] with s hs
      rw [eq hs]
    · rw [eq inT]

end

/-! ## Smooth launch neighborhood -/

open Analysis.AsymptoticField StableCascade.Certificate StableCascade.PhysicalCascade StableCascade.Mesh
open scoped Analysis.VectorCalculus.FastVector Analysis.Fourier.WeightedSobolev.FastSob

@[expose] public section

open StableCascade.Board

variable [Scale] [rates : Params] [StableCascade.Calendar] [StableCascade.Width] [Engine] [Almanac] [Markers] [Cinema]

/-- Deployment on the smooth launch neighborhood (V §8.1).
See also `Machine.Works`. -/
structure Machine (i : ℕ) (p : StableCascade.GeoBudget) where
  wins : Wins p (forecast i)
  seed : Seed
  good : seed.Good p
  initial (cs) : seed.a = StableCascade.Board.model p (forecast i cs 0) 0
  center : Sobolev (p.k + 2) R3
  eq : (center : R3 → R3) = seed.a
  sol : VectorCalculus.Solenoidal center
  radius : ℝ
  pos : 0 < radius

namespace Machine

variable {i : ℕ} {p : StableCascade.GeoBudget} (d : Machine i p)

theorem smooth : ∀ j, MemSob (.polynomial j) d.center := by
  rw [d.eq]
  exact StableCascade.Launch.memSob_seed d.good

structure Input where
  f : Sobolev (p.k + 2) R3
  sol : VectorCalculus.Solenoidal f
  near : dist f d.center < d.radius
  smooth : ∀ j, MemSob (.polynomial j) f

namespace Input
variable {d} (x : d.Input)

/-- Entry in H³. -/
def datum : Sobolev 3 R3 :=
  HartleySpace.toWeight (.polynomial 3) x.f

theorem coe_datum : (x.datum : R3 → R3) = x.f :=
  HartleySpace.coe_toWeight (Weight.polynomial_le (p.k_lb.trans (Nat.le_add_right ..))) _

theorem solenoidal : VectorCalculus.Solenoidal x.datum := by
  rw [x.coe_datum]; exact x.sol

def life : EReal := SobolevSolution.lifespan p.ν 1 x.datum

def v (t : ℝ) : Flow := SobolevSolution.solution p.ν 1 x.datum t

def play : Controls Ctrl :=
  drive p (forecast i) (Engine.slot i).blank x.v

def execution : Execution i :=
  execute i p x.play x.life x.v

end Input

/-- The play is a successful run and the execution recorded from it
is sound. We also retain certification and stability at this index. -/
structure Works : Prop where
  sep : Separated rates
  funded : Tropical.Funded i
  cost : Cost i p
  snapshots : Snapshots i
  shown : Shown i
  guarded : Guarded i
  certified : Certified i
  bounds : ∃ η, (Engine.slot i).Bounds (StableCascade.Mesh.outer i) (scalePower (-3 * StableCascade.ControllerOperation.radiusLog / 2) i) η i
  plays (x : d.Input) :
    Run p (forecast i) 0 x.life x.v x.play ∧ x.execution.Sound p

end Machine

class Launched : Prop where
  good : Ev i, ∃ (p : StableCascade.GeoBudget) (d : Machine i p), d.Works

end

/-- At an index meeting all price, calibration and engine warranties,
take the high-Sobolev ball. -/
lemma starter [Scale] [rates : Params] [Separated rates]
    [StableCascade.Calendar] [StableCascade.Width] [Engine] [Almanac] [Markers] [Cinema]
    {i : ℕ} [Tropical.Funded i] [Certified i] [Snapshots i] [Shown i] [Guarded i]
    {p : StableCascade.GeoBudget} (c : Cost i p)
    {η} (b : (Engine.slot i).Bounds (StableCascade.Mesh.outer i) (scalePower (-3 * StableCascade.ControllerOperation.radiusLog / 2) i) η i)
    (de : StableCascade.Board.Deploys p) :
    ∃ d : Machine i p, d.Works := by
  have win : StableCascade.Board.Wins p (forecast i) := b.strategy Certified.causal (Certified.legal c)
  obtain ⟨s, good, first, deploy⟩ := de win (Engine.slot i).blank
  obtain ⟨σ, hs, -, play⟩ := deploy 0 ⟨le_rfl, p.ε_pos.le⟩
  obtain ⟨seed, eq, sol⟩ := StableCascade.Launch.sob_seed good
  obtain ⟨C, hc, embed⟩ := HartleySpace.jetOn_bound R3 (w := .polynomial (p.k + 2)) (k := p.k) le_rfl
  let dev : Machine i p :=
    ⟨win, s, good, first, seed, eq, sol, s.ρ / C, div_pos good.pos hc⟩
  refine ⟨dev, inferInstance, inferInstance, c, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨_, b⟩, fun x => ?_⟩
  -- Strong trajectory.
  have reg := Locking.regular p.ν_pos x.solenoidal (by rw [x.coe_datum]; exact x.smooth)
  -- Entry: distance pays the deployment radius.
  have zero : x.v 0 = x.f := by
    rw [← x.coe_datum]
    exact congrArg (fun z : Sobolev 3 R3 => (z : Flow))
      ((SobolevSolution.lwp ℝ (by decide) p.ν_pos 1).solution_zero x.datum)
  have accept : s.Accepts p.k (x.v 0) := by
    unfold StableCascade.Certificate.Seed.Accepts
    have sub : _ = (x.f : Flow) - seed :=
      funext (HartleySpace.sub_apply (show 2 ≤ p.k + 2 by omega) x.f seed)
    rw [zero, ← eq, ← sub]
    refine (embed _).weaken ?_
    rw [← dist_eq_norm, mul_comm, ← le_div_iff₀ hc]
    exact x.near.le
  have run := play _ _ _ (reg p.k hs) accept
  exact ⟨run, sound_of_run c (b.script Certified.causal _) run (reg _ le_rfl)⟩

public theorem launch :
    WStep (Ready StableCascade.PhysicalCascade.Recorded StableCascade.PhysicalCascade.Rendered StableCascade.PhysicalCascade.Patrolled) (: Launched) := by
  obtain ⟨N, de⟩ := StableCascade.Board.cascade
  have budget : Earlier 950 (fun _ => N (m + 8)) := fun _ _ _ => rfl
  filter_upwards [eventually_isSeparated, budget.eventually_lt_K] with rates _ big
  intros
  constructor
  filter_upwards [eventually_funded, Ready.good, Ready.calibration.certified, priced,
    Recorded.good, Rendered.good, Patrolled.good] with i _ _ ⟨_, b⟩ ⟨p, c⟩ _ _ _
  exact ⟨p, starter c b (de p (c.finance big.le))⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

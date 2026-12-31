module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DensityOfSmoothInputs
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.VectorCalculus.Solenoidal
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real

/-!
# Running an instruction: uniqueness, closure and holomorphy

Reduce these questions about the coupled system (`Runs`) to the
corresponding results in `Flux` on passive and active equations.
We will use closure to handle rougher data and disturbances.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Arithmetic
open scoped FastVector

/-! ## The uninterrupted run

A `Wake` certifies the coupled operation by solving just one active
equation and one passive equation per register. Useful also for dark
components (zero weight), and for passing to the limit in the equations.
We show this implies success for the whole coupled system; the latter
is unique even without imposing growth hypotheses.
-/

section
variable {ι : Type} [Fintype ι]

section
variable (p : Cell) (d : ι → R3) (a b : ℝ) (H : Command) (e : Env)
  (m : ι → ℂ) (X : ι → VF)

structure Background : Prop where
  pos : 0 < p.L
  le : a ≤ b
  visc : Flux.parabolic e.ν
  reg : MeasPer 0 p.L (imposed p H e) (Icc a b)
  sol : ∀ t ∈ Icc a b, Solenoidal (imposed p H e t)
  near : ∃ η ε, Chamber.Near e.ν univ η ε
  bdd : ∃ M, ∀ t ∈ Icc a b, SupLe (imposed p H e t) M

def current (w : ι → ℝ → VF) : ℝ → VF :=
  fun t => ∑ i, (p.unit * m i) • w i t

abbrev streaming (W : ℝ → VF) := induced p.L (imposed p H e) W

/-- The components passively evolving in a given velocity. -/
structure Fleet (V : ℝ → VF) (w : ι → ℝ → VF) : Prop where
  moves (i) : Flux.Solution p.L e.ν V (w i) (Icc a b)
  start (i) : w i a = p.pack (d i) (X i)

/-- Decoupled witnesses of execution. `W` is the weighted aggregate
predicted by a single *active* equation; `w`, the individual component
trajectories, each solving a passive equation. We prove this actually
solves `Runs`. Also record a bound for closure. -/
structure Wake (M : ℝ) (W : ℝ → VF) (w : ι → ℝ → VF) : Prop
    extends Fleet p d a b e X (streaming p H e W) w where
  active : Flux.Solution p.L e.ν (streaming p H e W) W (Icc a b)
  initial : W a = blend p d m X
  bulk : ∀ t ∈ Icc a b, SupLe (W t) M
  speed (i) : ∀ t ∈ Icc a b, SupLe (w i t) M

end

variable {p : Cell} {d : ι → R3} {a b : ℝ} {H : Command} {e : Env}
  {m : ι → ℂ} {X : ι → VF} {w : ι → ℝ → VF} {M : ℝ} {V W : ℝ → VF}

theorem current_sum :
    current p m w = ∑ i, (p.unit * m i) • w i := by
  funext t; rw [Finset.sum_apply]; rfl

theorem Runs.fleet (h : Runs p d a b H e m X w) :
    Fleet p d a b e X (flowVelocity p H e m w) w :=
  ⟨fun i => (h i).1, fun i => (h i).2⟩

namespace Fleet
variable (h : Fleet p d a b e X V w)
include h

theorem blend_eq : current p m w a = blend p d m X := by
  simp only [current, blend, h.start]

theorem reg : CxPer 0 p.L (current p m w) (Icc a b) := by
  rw [current_sum]
  refine Finset.sum_induction _ (fun u => CxPer 0 p.L u _) (fun _ _ => CxPer.add)
    CxPer.zero (fun i _ => ?_)
  exact (h.moves i).reg.smul_time (c := fun _ => p.unit * m i) continuousOn_const

theorem summed [KernelTheory] (bg : Background p a b H e)
    (hv : MeasPer 0 p.L V (Icc a b)) :
    Flux.Solution p.L e.ν V (current p m w) (Icc a b) := by
  rw [current_sum]
  exact Flux.Solution.sum bg.pos bg.visc hv _ (fun i _ => h.moves i)

end Fleet

theorem Runs.reg [KernelTheory] (h : Runs p d a b H e m X w)
    (bg : Background p a b H e) :
    MeasPer 0 p.L (flowVelocity p H e m w) (Icc a b) :=
  bg.reg.induced (h.fleet.reg.measPer bg.pos isCompact_Icc) bg.pos measurableSet_Icc

namespace Wake
variable [KernelTheory] (h : Wake p d a b H e m X M W w)
  (bg : Background p a b H e)
include h bg

theorem reg : MeasPer 0 p.L (streaming p H e W) (Icc a b) :=
  Flux.Solution.induced_meas h.active bg.pos bg.reg

/-- Summing the component vorticities with their weights gives the
predicted aggregate: passive uniqueness along that very flow.
Hence the velocities agree. -/
theorem velocity :
    EqOn (flowVelocity p H e m w) (streaming p H e W) (Icc a b) := by
  have eq := Flux.unique .passive bg.pos bg.le bg.visc (h.reg bg)
    (h.toFleet.summed bg (h.reg bg)) h.active
    ((h.toFleet.blend_eq (m := m)).trans h.initial.symm)
  intro t ht
  exact congrArg (fun f => imposed p H e t + biotSavart p.L f) (eq ht)

theorem run : Runs p d a b H e m X w :=
  fun i => ⟨(h.moves i).congr ordConnected_Icc (h.velocity bg), h.start i⟩

theorem blank (i) (hi : X i = 0) :
    ∀ t ∈ Icc a b, w i t = 0 := by
  have h0 : w i a = 0 := by rw [h.start, hi]; exact periodize_zero p.L
  intro t ht
  have reg := h.reg bg
  exact Flux.unique .passive bg.pos bg.le bg.visc reg (h.moves i)
    (Flux.Solution.zero bg.pos bg.visc reg) h0 ht

theorem success : Successful p d a b H e m X w where
  run := h.run bg
  unique u hu i := by
    -- The competing run has to have the same weighted aggregate
    -- (active uniqueness); then we use passive uniqueness again.
    have eq := Flux.unique .active bg.pos bg.le bg.visc bg.reg
      (hu.fleet.summed bg (hu.reg bg)) h.active
      ((hu.fleet.blend_eq (m := m)).trans h.initial.symm)
    have vel : EqOn (streaming p H e W) (flowVelocity p H e m u) (Icc a b) :=
      fun t ht => congrArg (fun f => imposed p H e t + biotSavart p.L f) (eq ht).symm
    exact Flux.unique .passive bg.pos bg.le bg.visc (h.reg bg)
      ((hu i).1.congr ordConnected_Icc vel) (h.moves i)
      ((hu i).2.trans (h.start _).symm)
  regular := (h.run bg).reg bg
  incompressible t ht := by
    rw [h.velocity bg ht]
    exact (bg.sol t ht).add (Flux.solenoidal_bs bg.pos (h.active.slice t ht))

theorem real (hr : RealWeather (Icc a b) e)
    (hm : ∀ i, (m i).im = 0) (hX : ∀ i, RealVF (X i)) :
    ∀ i, ∀ t ∈ Icc a b, RealVF (w i t) := by
  have rimposed (t) (ht : t ∈ Icc a b) : RealVF (imposed p H e t) :=
    RealVF.add (fun _ => imVec_ofRealVec ..) (hr.2 t ht)
  have pack i : RealVF (p.pack (d i) (X i)) :=
    RealVF.periodize (fun _ => hX i _) _
  have rW := Flux.real .active bg.pos bg.le bg.visc bg.reg h.active hr.1 rimposed (by
    rw [h.initial]
    exact RealVF.sum fun i _ => (pack i).smul (by simp [hm]))
  exact fun i => Flux.real .passive bg.pos bg.le bg.visc (h.reg bg) (h.moves i) hr.1
    (fun t ht => (rimposed t ht).add ((rW t ht).bs _)) (by rw [h.start]; exact pack i)

end Wake

end

/-! ## Closure and holomorphy

In extending the computation by limits we needn't take limits of cut
records. The PDE arguments here are all at the level of the uninterrupted
operation itself.

We also check holomorphy with respect to variations in the array state,
which will be needed for stable storage. -/

section
section
variable {f : ℕ → VF} {g : VF} {p : Cell} {c : R3} {R : ℝ}

theorem tu_iff :
    TendstoUniformly f g atTop ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, SupLe (f n - g) ε := by
  rw [Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn x
    rw [Pi.sub_apply, ← dist_eq_norm']
    exact (hn x).le
  · intro h ε hε
    filter_upwards [h _ (half_pos hε)] with n hn x
    rw [dist_eq_norm']
    exact (hn x).trans_lt (half_lt_self hε)

theorem tu_const (g : VF) : TendstoUniformly (fun _ : ℕ => g) g atTop :=
  tu_iff.mpr fun _ h => .of_forall fun _ => sub_self g ▸ SupLe.zero.mono h.le

theorem tu_via {u : ℕ → VF} {v : VF} (C : ℝ) (hc : 0 ≤ C)
    (h : TendstoUniformly f g atTop)
    (he : ∀ n A, SupLe (f n - g) A → SupLe (u n - v) (C * A)) :
    TendstoUniformly u v atTop := by
  refine tu_iff.mpr fun ε hε => ?_
  filter_upwards [tu_iff.mp h (ε / (C + 1)) (by positivity)] with n hn
  refine (he n _ hn).mono ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem tu_smul (h : TendstoUniformly f g atTop) (z : ℂ) :
    TendstoUniformly (fun n => z • f n) (z • g) atTop :=
  tu_via _ (norm_nonneg z) h fun n _ hb => smul_sub z (f n) g ▸ hb.smul z

theorem tu_pack (h : TendstoUniformly f g atTop)
    (hp : p.Fits c R) (hf : ∀ n, Confined R (f n)) (hg : Confined R g) :
    TendstoUniformly (fun n => p.pack c (f n)) (p.pack c g) atTop :=
  tu_iff.mpr fun _ he => (tu_iff.mp h _ he).mono fun n => hp.sup_pack_sub (hf n) hg

theorem tu_limit (h : TendstoUniformly f g atTop) {M} (hb : ∀ n, SupLe (f n) M) :
    SupLe g M :=
  fun x => le_of_tendsto' (h.tendsto_at x).norm (fun n => hb n x)

theorem tu_sum {ι : Type*} (s : Finset ι) {f : ℕ → ι → VF} {g : ι → VF}
    (h : ∀ i, TendstoUniformly (fun n => f n i) (g i) atTop) :
    TendstoUniformly (fun n => ∑ i ∈ s, f n i) (∑ i ∈ s, g i) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tu_const 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end

namespace Wake
variable [KernelTheory] {ι : Type} [Fintype ι]
  {p : Cell} {d : ι → R3} {a b : ℝ} {H : Command} {e : Env}
  {m : ι → ℂ} {M : ℝ} (bg : Background p a b H e)
include bg

/-- Extend execution by limits; now get the canonical responses
(`evolve`, `travel`) even if we didn't start with canonical witnesses. -/
theorem closed {E : ℕ → Env} {x : ℕ → ι → VF} {X : ι → VF}
    {W : ℕ → ℝ → VF} {w : ℕ → ι → ℝ → VF}
    (hn : ∀ n, Background p a b H (E n))
    (h : ∀ n, Wake p d a b H (E n) m (x n) M (W n) (w n))
    (hv : ∀ n, (E n).ν = e.ν)
    (hb : ∃ A, ∀ n, ∀ t ∈ Icc a b, SupLe (imposed p H (E n) t) A)
    (he : ∀ᵐ t ∂volume.restrict (Icc a b),
      TendstoUniformly (fun n => imposed p H (E n) t) (imposed p H e t) atTop)
    (hx : ∀ i, TendstoUniformly (fun n => p.pack (d i) (x n i)) (p.pack (d i) (X i)) atTop) :
    Wake p d a b H e m X M (response p d a b H e m X) (components p d a b H e m X) ∧
      ∀ i, ∀ t ∈ Icc a b,
        TendstoUniformly (fun n => w n i t) (components p d a b H e m X i t) atTop := by
  have hx0 : TendstoUniformly (fun n => W n a) (blend p d m X) atTop := by
    rw [funext fun n => (h n).initial]
    exact tu_sum _ fun i => tu_smul (hx i) _
  -- First active closure; then with induced velocities now known
  -- to converge, can pass data onward to passive closure.
  obtain ⟨⟨sol, ini⟩, lim⟩ := Flux.closed .active bg.pos bg.le bg.visc bg.reg
    (fun n => (hn n).reg) hb (fun n => hv n ▸ (h n).active)
    ⟨_, fun n => (h n).bulk⟩ he hx0
  obtain ⟨A, hA⟩ := hb
  have rode := fun i => Flux.closed .passive bg.pos bg.le bg.visc
    (Flux.Solution.induced_meas sol bg.pos bg.reg) (fun n => (h n).reg (hn n))
    ⟨_, fun n t ht => (hA n t ht).add ((h n).bulk t ht |>.bs_chamber bg.pos)⟩
    (fun n => hv n ▸ (h n).moves i)
    ⟨_, fun n => (h n).speed i⟩ (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, he] with t ht ht'
      exact ht'.add (Flux.bs_tendsto bg.pos (fun n => (h n).active.slice t ht)
        (sol.slice t ht) (lim t ht)))
    (f := p.pack (d i) (X i)) (by rw [funext fun n => (h n).start i]; exact hx i)
  exact ⟨{
    active := sol
    initial := ini
    bulk := fun t ht => tu_limit (lim t ht) (fun n => (h n).bulk t ht)
    moves := fun i => (rode i).1.1
    start := fun i => (rode i).1.2
    speed := fun i t ht => tu_limit ((rode i).2 t ht) (fun n => (h n).speed i t ht)
  }, fun i => (rode i).2⟩

theorem hol {U : Set ℂ} (hU : IsOpen U)
    {X : ℂ → ι → VF} {W : ℂ → ℝ → VF} {w : ℂ → ι → ℝ → VF}
    (h : ∀ z ∈ U, Wake p d a b H e m (X z) M (W z) (w z))
    (hd : ∀ i x, DifferentiableOn ℂ (fun z => p.pack (d i) (X z i) x) U)
    (i : ι) :
    ∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (fun z => w z i t x) U := by
  have ha := left_mem_Icc.mpr bg.le
  have hi : Flux.HolInputs p.L (fun _ => e.ν) (fun _ => imposed p H e) (Icc a b) U := {
    isOpen := hU
    visc := let ⟨_, _, hv⟩ := bg.near; ⟨_, _, fun _ _ => hv⟩
    reg := fun _ _ => bg.reg
    bdd_H := let ⟨_, hb⟩ := bg.bdd; ⟨_, fun _ _ => hb⟩
    hol_ν := fun _ => differentiableOn_const _
    hol_H := fun _ _ _ => differentiableOn_const _
  }
  have hh := hi.flow bg.pos bg.le (fun z hz => (h z hz).active)
    (fun z hz => (h z hz).initial) (fun z hz => (h z hz).bulk) (fun x => by
      simp only [blend, Finset.sum_apply, Pi.smul_apply]
      exact .fun_sum fun j _ => (hd j x).const_smul (p.unit * m j))
  exact Flux.hol .passive bg.pos bg.le hh.1 (fun z hz => (h z hz).moves i)
    (fun z hz => (h z hz).start i)
    (fun z hz => (h z hz).start i ▸ (h z hz).speed i _ ha) (hd i)

end Wake

end

/-! ## Putting commands on the torus; disturbance budgets -/

section
abbrev periodic (L : ℝ) (H : Command) (t : ℝ) := periodize L (H t)
abbrev broadcast (L : ℝ) (H : Command) (t : ℝ) : VF :=
  fun x => ofRealVec ℂ (periodic L H t x)

/-- Estimates on the periodized command. Cost parameters:
`P` controlling jet radius, `M` controlling size. Also useful
before rescaling (see `Signal.lean`). -/
structure Wave (L : ℝ) (H : Command) (P M : ℝ) : Prop where
  pos : 0 < L
  cx : CxPer ∞ L (periodic L H) univ
  div (t) : coordDivergence (periodic L H t) = 0
  jet (t k) : JetBoundOn k 2 P⁻¹ (periodic L H t) univ M

variable {p : Cell} {a b L P M : ℝ} {H : Command}

theorem wave_of {R} (pos : 0 < L) (hr : R < L / 2)
    (supp : ∀ t x, R < ‖x‖ → H t x = 0)
    (div : ∀ t, coordDivergence (H t) = 0)
    (smooth : ContDiff ℝ ∞ (Function.uncurry H))
    (jet : ∀ k z, JetBoundAt k 2 P⁻¹ (Function.uncurry H) z M) :
    Wave L H P M := by
  have s (t) : Function.support (H t) ⊆ Metric.closedBall 0 R :=
    fun x hx => mem_closedBall_zero_iff.mpr (not_lt.mp (mt (supp t x) hx))
  refine ⟨pos,
    ⟨SpatialContDiffOn.periodize (cxOn_of_contDiff smooth) pos hr (fun _ _ => s _),
      fun _ _ => isPer_periodize _ _⟩,
    fun t => by rw [periodic, coordDivergence_periodize pos hr (s t), div, periodize_zero],
    fun t k => JetBoundOn.periodize pos hr (s t) fun x _ => (jet k (t, x)).slice_right⟩

theorem Train.wave {β W} (t : Train β W P a b H)
    (pos : 0 < L) (space : 8 * W < L / 2) : Wave L H P P :=
  wave_of pos space t.supported t.div t.smooth t.cost

namespace Wave
variable (h : Wave L H P M)
include h

theorem cxB : CxPer ∞ L (broadcast L H) (Icc a b) :=
  (h.cx.mono (subset_univ _)).lin0 h.pos (.map (ofRealVec ℂ))

theorem sup (t : ℝ) : SupLe (broadcast L H t) M := by
  intro x
  rw [broadcast, norm_ofRealVec]
  exact ((h.jet t 0).everywhere x).norm_le

theorem divB (t : ℝ) : coordDivergence (broadcast L H t) = 0 := by
  funext x
  simp [coordDivergence_ofRealVec, h.div]

end Wave

variable {e : Env} {δ : ℝ}

theorem light_of_small (hL : 0 < p.L) (he : e.Small p.toRoom δ (Icc a b)) :
    Light p δ (Icc a b) e :=
  ⟨(he.reg.of_le (nat_le_infty 1)).measPer hL measurableSet_Icc,
    he.div, he.w, he.ν, he.viscosity⟩

theorem Wave.bound (h : Wave p.L H P M) (he : Light p δ (Icc a b) e) :
    ∀ t ∈ Icc a b, SupLe (imposed p H e t) (M + δ / p.V) :=
  fun t ht => (h.sup t).add
    (fun x => ((he.meas.slice t ht).norm_le h.pos x).trans (he.bound t ht))

theorem Wave.bg (h : Wave p.L H P M) (hle : a ≤ b) (hV : 0 < p.V) (hδ : δ ≤ 1 / 2)
    (he : Light p δ (Icc a b) e) :
    Background p a b H e := by
  have bcx : CxPer 1 p.L (broadcast p.L H) (Icc a b) :=
    h.cxB.of_le (by simp)
  have near := near_of_ζ he.cont he.visc hV hδ
  refine ⟨h.pos, hle, near.visc,
    (((show CxPer (1 : ℕ) _ _ _ from bcx).measPer h.pos isCompact_Icc).add
      he.meas h.pos).of_le h.pos (Nat.zero_le _), fun t ht => ?_,
    ⟨_, _, near⟩, ⟨_, h.bound he⟩⟩
  exact ((solenoidal_iff_coordDivergence (bcx.slice t ht).smooth).mpr (h.divB t)).add
    ((solenoidal_iff_coordDivergence (he.meas.slice t ht).smooth).mpr (he.div t ht))

/-- Approximate the disturbance by more regular ones
(smooth in space; right-continuous in time). -/
theorem Weather.approx {B : ℝ} (he : Weather p B (Icc a b) e)
    (hle : a ≤ b) (hL : 0 < p.L) :
    ∃ E : ℕ → Env, (∀ n, (E n).Small p.toRoom (calm p B) (Icc a b)) ∧
      (∀ n, (E n).ν = e.ν) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        TendstoUniformly (fun n => (E n).w t) (e.w t) atTop := by
  obtain ⟨w, reg, div, bound, lim⟩ := Flux.approx_env hL hle he.meas he.div he.bound
  exact ⟨fun n => {w := w n, ν := e.ν},
    fun n => ⟨⟨reg n, div n, he.cont⟩, he.visc, bound n⟩, fun _ => rfl, lim⟩

end

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes

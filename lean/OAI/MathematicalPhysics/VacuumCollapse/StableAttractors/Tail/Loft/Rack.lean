module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Secure
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.CoreLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform

/-!
# Wedge upgrade: nonlinear equation

* Puts regular core metric `M` into the cold-shell `Cribs` framework.
  Uses this for energy prerequisites and pointwise residual estimates.
* Gets wave-axis indicial growth for both equations from station safety.
* Proves the deep estimate on the nonlinear metric; also
  obtains the wave-input models.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW Source.Config

open Wedge Cyl ER Set Aug Gauge
open Source (Config)
open scoped Accelerate

-- Uniform assumption of `Ready`.

set_option linter.unusedSectionVars false

variable {c : Config} [c.Ready] {B : Loft c}

section
open scoped VDom

variable {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {g : ℋ (E → F)} {x : ℋ E}

lemma unit_word (hg : G.Sym ⊤ g x 1 1) (w : List ι) :
    G.Sym ⊤ (pds w g) x 1 1 := by
  simpa only [Pi.one_def, List.prod_map_one, mul_one] using hg.pds w (l := ⊤) le_top

lemma gap_cv [Fintype ι] {y : ℋ E} (hy : ¬ G.Dom (1 : ℋ ℝ) (dist y x))
    (hg : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Sym ⊤ g z 1 1) :
    Cv (g y - g x) 0 := by
  have : G.Dom (g y - g x) (1 * ‖y - x‖) :=
    dom_segment fun z hz => ⟨(hg z hz).uc.diff le_top, fun i => (hg z hz).bound_one [i] le_top⟩
  rw [cv_zero_iff]
  simp_rw [dist_eq_norm] at hy
  intro a
  vdom [this, hy, (show G.Dom _ _ from a.of_ordinary)]

end
/-! ## Mild bounds for core

We need low shifts with **ordinary** prices (and temporal
margins) also along the chord to the core point. Use the
original mild bounds at the axis and closeness: at a cold spot
the distance is small even after gauge losses.
-/

abbrev ice (B : Loft c) := (B.p.par.base : ℋ Frozen)
abbrev desk (B : Loft c) : ℋ (Wedge.Desk c) := ⟨B.ice, B.p.slots⟩

variable {y : ℋ (X 4)}

namespace Good

variable (h : B.Good)
include h

lemma mild_phi (y : ℋ (X 4)) : ordinary.Fits c.W B.p.phi y 1 1 :=
  (Source.chart_drift (x := y) (h.slots_low _).fst.fst (h.pose _)).1.fits_one

lemma mild_data (hy : Ev (y ∈ tube 1)) : ordinary.Sym c.W B.desk.data y 1 1 :=
  (h.mild_phi y).postSym ((h.ice_sym hy).lower le_top)

lemma data_sym (hy : Ev (y ∈ tube 1)) : B.G.Sym ⊤ B.desk.data y 1 1 :=
  h.chart.align Dom.refl (h.ice_sym hy).of_ordinary

lemma mild_ray (t : ℋ ℝ) : ordinary.Sym c.W B.A (B.p.ray t) 1 1 := by
  refine ⟨((h.A_sym _).lower le_top).uc, fun w hw _ => ?_⟩
  evrw [(h.A_ray t).mono fun g => g.jets w hw]
  exact (h.g_low (h.ray t)).bound _ hw

lemma mild_axis (t : ℋ ℝ) : ordinary.Sym c.W B.M (X.cons t focus) 1 1 :=
  (h.mild_phi (X.cons t focus)).postSym (h.mild_ray t)

end Good

variable {P : Room B}

abbrev Axis (z : P.pool.Spot) : ℋ (X 4) := X.cons z.t focus
abbrev Chord (z : P.pool.Spot) (y : ℋ (X 4)) := z.soft.On y

namespace Scene

variable (h : Scene P) (z : P.pool.Spot)
include h

lemma in_tube : Ev (z.y ∈ tube 1) := by
  evt [h.cove z, h.sound] with hy g
  exact mem_of_mem_nhds (g.tube_nhds (interior_subset (g.cove_full
    (g.cove_mono (by linarith only [g.tail_pos]) hy.1))))

lemma chord_tube (hy : Chord z y) : Ev (y ∈ tube 1) := by
  change Ev (y ∈ segment ℝ (Axis z) z.y) at hy
  evt [hy, h.axis_tube z.t, h.in_tube z] with g a b
  exact (tube_convex _).segment_subset a b g

lemma gap (hy : Chord z y) (w : List (Fin 4)) :
    Cv (pds w B.M y - pds w B.M (Axis z)) 0 :=
  gap_cv ((z.cradle h.pool).toOk.cold hy z.cold) (fun _ _ => unit_word (h.M_sym _) w)

lemma mild (hy : Chord z y) : ordinary.Sym c.W B.M y 1 1 := by
  refine .of_one_cost ((h.M_sym _).uc.lower le_top) (fun w hw _ => ?_)
  simpa using! (h.gap z hy w).dom.add ((h.mild_axis z.t).bound_one w hw)

lemma core_safe (hy : Chord z y) : ordinary.Safe {v | Temporal (unpack v)} (B.M y) := by
  obtain ⟨a, e, ha⟩ := h.gLimit (h.ray z.t)
  have e' : Cv (B.M (Axis z)) a :=
    e.congr_ev ((h.A_ray z.t).mono fun g => g.value.symm)
  apply Cv.safe _ (Desk.open_temporal.mem_nhds ha)
  simpa using (show Cv (B.M y - B.M (Axis z)) 0 from h.gap z hy []).add e'

end Scene

/-! ## Exact motion -/

namespace Good

variable (h : B.Good)
include h

lemma cancel {F : Type} (f : ℋ (X 4 → F)) :
    Ev ((f ∘ B.p.phi) ∘ B.desk.psi = f) :=
  h.charts.mono fun g => funext fun _ => congrArg f (g.phi_psi _)

lemma lab_M : Ev (B.M ∘ B.desk.psi = B.A) := h.cancel _
lemma lab_G : Ev (B.p.G ∘ B.desk.psi = B.p.g) := h.cancel _

lemma exact_core : Ev (∀ t, B.desk.ExactAt B.M B.b t) := by
  evt [h.lab_M, h.rates, h.velocity_all, h.solves] with e r g s
  rw [← r]
  exact fun t =>
    ⟨by rw [e]; exact g t, (s.1.sol.ok.pose t trivial).scale_cov s.2.1.scale t⟩

lemma aligned (y : ℋ (X 4)) : Ev (∀ᶠ x in 𝓝 y, B.desk.Aligned x) := by
  evt [Ev.forall_iff.mpr (fun t => (h.full_slots t).fst.fst.uc 2 le_top), h.charts] with g e
  exact Eventually.of_forall fun x => ⟨by simpa using! g (x 0), e.pose_valid _⟩

lemma axis_trace : Ev (∀ t, B.M (X.cons t focus) = B.p.g (B.p.ray t)) :=
  Ev.forall_iff.mpr fun t => (h.A_ray t).mono fun g => g.value

lemma cusp_desk : Ev (B.desk.cusp B.M B.b B.p.L B.p.profile = B.p.cusp) := by
  evt [h.axis_trace, h.rates] with e g
  funext y
  rw [← g, Desk.cusp, Play.cusp, e]

end Good

/-! ## Supplying frozen core -/

lemma clocks : c.N + 4 ≤ c.W := by budget c []

lemma static_supply {G : Gauge} {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {g : ℋ (E → F)} {x : ℋ E}
    {pc : ℋ (X 1)} {R : ℋ ℝ}
    (hr : G.Dom (1 : ℋ ℝ) R) (hg : G.Sym ⊤ g x 1 1)
    {n : ℕ} (ht : ordinary.Sym n g x 1 1) (hk : k ≤ n) :
    Supplied G k (fun _ => g) (0 : ℋ (X 1)) x pc R .simple :=
  ⟨fun w _ => Shell.sym_lift ((unit_word hg w).cost (fun _ => hr)),
   fun w hw => ht.bound_one w (by exact_mod_cast hw.trans hk)⟩

abbrev table (z : P.pool.Spot) (R : ℋ ℝ) (pc : ℋ (X 1)) (cap : ℋ (X 4)) :=
  { z.soft with R, pc, cap }

namespace Scene

variable (h : Scene P) (z : P.pool.Spot)
include h

lemma static_cribs {R : ℋ ℝ} (hr : B.G.Dom (1 : ℋ ℝ) R) (pc : ℋ (X 1)) (a : ℋ (X 4)) :
    (table z R pc a).Cribs (fun _ => B.desk) (fun _ => B.M) where
  slots := static_supply hr (h.full_slots _) (h.slots_low _) (clocks (c := c))
  fields y hy := static_supply hr (h.M_sym y) (h.mild z hy) (clocks (c := c))
  data y hy := static_supply hr (h.data_sym (h.chord_tube z hy))
    (h.mild_data (h.chord_tube z hy)) (le_trans (by omega) clocks)
  pose := h.pose _
  temporal y hy := h.core_safe z hy
  germ := h.exact_core.mono fun g => Eventually.of_forall fun _ => g _

lemma soft_cribs : z.soft.Cribs (fun _ => B.desk) (fun _ => B.M) :=
  h.static_cribs z Dom.refl _ _

lemma hard_cribs : (z.hard 1).Cribs (fun _ => B.desk) (fun _ => B.M) :=
  h.static_cribs z h.pay _ _

lemma plays : z.soft.Plays B.p.L (fun _ => B.p.profile) where
  range := ⟨_, h.cue_zero.stage, Ev.all (Eventually.of_forall fun _ => subset_union_left)⟩
  sym x := Shell.sym_lift (h.profile x)

lemma soft : z.soft.Cradle := z.cradle h.pool
lemma hard (pc : ℋ ℝ) : (z.hard pc).Cradle := z.hard_cradle h.pool pc

end Scene

/-! ## Indicial growth

Using the slot evolution as a conductor, here of unit amplitude.
This gives the growth rates by station safety; the axis wave coefficients
are for the actual solution, or equivalently for the regular core.
We do this both for E (main equation) and C (subsidiary).
-/

abbrev axisE (B : Loft c) := (B.desk.eAxis B.p.G : ℋ (ℝ → Wave.Coeff IdS))
abbrev axisC (B : Loft c) := (B.desk.cAxis B.p.G : ℋ (ℝ → Wave.Coeff (Fin 4)))

namespace Good

variable (h : B.Good)
include h

lemma ind_e : Ev (Pool.ind B.b B.axisE = B.runner.axialE) := by
  evt [h.lab_G] with e
  funext t
  dsimp only [Pool.ind, axisE, Desk.eAxis, Desk.eWave]
  rw [e]
  rfl

lemma ind_c : Ev (Pool.ind B.b B.axisC = B.runner.axialC) := by
  evt [h.lab_G] with e
  funext t
  dsimp only [Pool.ind, axisC, Desk.cAxis, Desk.cWave]
  rw [e]
  rfl

omit h in
lemma relax {s t : ℋ ℝ} (hst : Ev (s ≤ t)) {a b : ℝ} (hab : a ≤ b) :
    B.G.Dom (Real.exp (a * (t - s))) (Real.exp (b * (t - s))) := by
  have e := hst.mono fun g => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr g))
  dominance only [e, show Ev (0 < Real.exp (a * (t - s))) from Ev.all (Real.exp_pos _)]

lemma growthE {a : ℝ} (ha : B.b.κ * Source.m B.b ≤ a) :
    P.pool.Growth B.axisE a := by
  intro s t ht
  have hs := ht.mono fun g => g.1
  obtain ⟨_, g⟩ := h.secure hs
  change B.G.Dom (Ode.prop (Pool.ind B.b B.axisE) s t) _
  evrw [h.ind_e]
  exact (g.dom_axialE (h.mu.mono fun e r _ => e r)).of_ordinary.trans (relax hs ha)

lemma growthC {a : ℝ} (ha : -80 ≤ a) : P.pool.Growth B.axisC a := by
  intro s t ht
  have hs := ht.mono fun g => g.1
  obtain ⟨_, g⟩ := h.secure hs
  change B.G.Dom (Ode.prop (Pool.ind B.b B.axisC) s t) _
  evrw [h.ind_c]
  exact (g.dom_axialC (h.mu.mono fun e r _ => e r)).of_ordinary.trans (relax hs ha)

lemma rateE : P.pool.Growth B.axisE ((contactN c - 1) * B.b.κ) := by
  apply h.growthE
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold contactN; linarith [h.m_range.2]) h.src.pos.le

lemma rateC : P.pool.Growth B.axisC ((auxN c - 1) * B.b.κ) :=
  h.growthC ((by norm_num : (-80 : ℝ) ≤ 0).trans
    (mul_nonneg (by unfold auxN; linarith [r_big (c := c)]) h.src.pos.le))

lemma box : Ev (∀ t, B.desk.inbox B.M (X.cons t focus) = B.desk.inbox B.p.G (X.cons t focus)) := by
  apply Ev.forall_iff.mpr
  intro t
  evt [h.A_ray t, h.lab_M, h.lab_G] with e m g
  rw [Desk.inbox, Desk.inbox, m, g]
  exact Frozen.input_eq_of_jets (fun w hw => e.jets w (hw.trans c.two_W)) rfl

lemma axis_e : Ev (B.desk.eAxis B.M = B.axisE) :=
  h.box.mono fun e => funext fun t =>
    congrArg (fun j : Inp ℝ => j.eCoeff.pull _) (e t)

lemma axis_c : Ev (B.desk.cAxis B.M = B.axisC) :=
  h.box.mono fun e => funext fun t =>
    congrArg (fun j : Inp ℝ => j.cCoeff.pull _) (e t)

end Good

variable {R s : ℋ ℝ}

/-! ## Germ algebra in the lab and on the desk -/

section
variable {f g v w : TenF} {y : X 4} {D : Wedge.Desk c}

lemma F_congr (he : f =ᶠ[𝓝 y] g) (i : Frozen) : i.F f =ᶠ[𝓝 y] i.F g := by
  exact he.eventually_nhds.mono fun _ hx => Frozen.F_congr_at hx rfl

lemma lin_congr (he : f =ᶠ[𝓝 y] g) (hv : v =ᶠ[𝓝 y] w) (i : Frozen) :
    i.linF f v =ᶠ[𝓝 y] i.linF g w := by
  filter_upwards [he.eventually_nhds, hv.eventually_nhds] with z hz ev
  exact Frozen.linF_congr_at hz rfl ev

lemma c_congr {u v : VecF} (he : f =ᶠ[𝓝 y] g) (hv : u =ᶠ[𝓝 y] v) (i : Frozen) :
    i.cF f u =ᶠ[𝓝 y] i.cF g v := by
  filter_upwards [he.eventually_nhds, hv.eventually_nhds] with z hz ev
  rw [Frozen.cF, Frozen.cF, Frozen.input_congr_at (s := i) hz rfl, ev.self_of_nhds,
    grad4_congr ev, hes4_congr ev]

lemma split_e (hy : D.Aligned y) (ht : Temporal (unpack (f y)))
    (hv : CAt 2 v y) (hw : CAt 2 w y) (he : g = v + w) :
    D.linF f g y = D.linF f v y + Pool.lhs (D.eWave f) w y := by
  rw [he, hy.linF ht (show CAt _ (v+w) y from hv.add hw), hy.linF ht hv]
  exact Wave.Coeff.lhs_add _ hv hw

lemma split_c (hy : D.Aligned y) (ht : Temporal (unpack (f y))) {u v w : VecF}
    (hv : CAt 2 v y) (hw : CAt 2 w y) (he : u = v + w) :
    D.cF f u y = D.cF f v y + Pool.lhs (D.cWave f) w y := by
  rw [he, hy.cF ht (show CAt _ (v+w) y from hv.add hw), hy.cF ht hv]
  exact Wave.Coeff.lhs_add _ hv hw

end

/-! ## Comoving bounds, shell operations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞}

/-- Estimate on a comoving field at a spot. The soft version uses unit
derivative costs. Its hard analogue is `Pool.Spot.At`. These agree (up to
gauge) if using the plain stripe parameters R=1. -/
abbrev SoftAt (z : P.pool.Spot) (k : ℕ∞) (f : ℋ (X 4 → E)) (s : ℋ ℝ) :=
  B.G.Sym k (f ∘ z.map) z.x 1 s

variable {z : P.pool.Spot} {f g : ℋ (X 4 → E)}

lemma barter {r : ℋ (X 4 → E)} (hr : z.At k r s) (e : Ev ((f - g) =ᶠ[𝓝 z.y] r)) :
    z.At k f s ↔ z.At k g s := by
  have t := spot_congr hr e
  constructor
  · intro hf
    exact Sym.congr (Sym.sub hf t) (Ev.all (Eventually.of_forall fun _ =>
      (sub_sub_cancel _ _).symm))
  · intro hg
    exact Sym.congr (Sym.add t hg) (Ev.all (Eventually.of_forall fun _ =>
      (sub_add_cancel _ _).symm))

lemma Prep.reg {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {n : ℕ}
    (h : B.Prep I R w n f) (hy : B.Open I y) : Ev (∀ᶠ x in 𝓝 y, CAt 2 f x) := by
  simpa using ((h.rough _ hy).uc 2 le_top).mono (fun e => e.ev (by simp))

lemma SoftAt.lift (hf : SoftAt z k f s) : z.soft.At k (fun _ => f) s :=
  Shell.sym_lift hf

lemma spot_lift (hf : z.At k f s) (pc : ℋ ℝ) : (z.hard pc).At k (fun _ => f) s :=
  Shell.sym_lift hf

lemma soft_freeze (hf : z.soft.At k (fun _ => f) s) : SoftAt z k f s :=
  without_expected_type Shell.sym_freeze hf

lemma hard_freeze {pc : ℋ ℝ} (hf : (z.hard pc).At k (fun _ => f) s) : z.At k f s :=
  without_expected_type Shell.sym_freeze hf

lemma Scene.harder (h : Scene P) (hf : SoftAt z k f s) : z.At k f s :=
  hf.cost (h.cheap z)

lemma Scene.shifts_hard (h : Scene P) (hf : z.soft.Shifts k (fun _ => f) s)
    (pc : ℋ ℝ) : (z.hard pc).Shifts k (fun _ => f) s :=
  ⟨hf.uc, fun w hw => spot_lift (h.harder (soft_freeze (hf.bound w hw))) pc⟩

lemma temporal_near {f : ℋ (E → Ten ℝ)} {x : ℋ E} (hf : UCAt ⊤ f x)
    (hs : ordinary.Safe {v | Temporal (unpack v)} (f x)) :
    Ev (∀ᶠ y in 𝓝 x, Temporal (unpack (f y))) := by
  evt [hf.continuous, hs.mem] with g v
  exact g.eventually (Desk.open_temporal.mem_nhds v)

/-! ## At spots in the actual wedge solution -/

structure Actual (P : Room B) (z : P.pool.Spot) : Prop extends Scene P where
  open_spot : z.Open

lemma Scene.actual (h : Scene P) (hz : z.Open) : Actual P z := ⟨h, hz⟩

lemma Actual.closed (h : Actual P z) : z.Closed := incl _ h.open_spot

lemma Actual.uc (h : Actual P z) : UCAt ⊤ B.p.g (B.p.phi z.y) :=
  (h.warm.crude _ (inside z h.open_spot).univ).uc

lemma Actual.eqn (h : Actual P z) :
    Ev (B.ice.F B.p.g =ᶠ[𝓝 (B.p.phi z.y)] 0) := by
  have hz := h.open_spot
  unfold Pool.Spot.Open at hz
  evt [h.quiet (h.focus_cv z), h.interior_iff, hz, h.solves] with g e hz s
  filter_upwards [g, mem_interior_iff_mem_nhds.mp ((e _).mpr hz)] with y g hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact g.2.1.symm.trans ((s.1.sol.wave ⟨x, ⟨hx, trivial⟩, rfl⟩).trans
    (congrFun s.2.2.2 _))

lemma Actual.lab_temporal (h : Actual P z) :
    Ev (∀ᶠ y in 𝓝 (B.p.phi z.y), Temporal (unpack (B.p.g y))) :=
  temporal_near h.uc (h.temporal (h.domain (h.toScene.closed z h.closed)))

lemma Actual.cut (h : Actual P z) : Ev (∀ᶠ y in 𝓝 z.y, Temporal (unpack (B.p.G y))) := by
  evt [h.lab_temporal, h.through_phi (y := z.y)] with a b
  exact b.eventually a

lemma Actual.zeroF (h : Actual P z) : Ev (B.desk.F B.p.G =ᶠ[𝓝 z.y] 0) := by
  evt [h.eqn, h.lab_G, h.through_phi (y := z.y)] with a e b
  rw [Desk.F, e]
  exact a.comp_tendsto b

lemma rem_all (B : Loft c) [Cur] : B.p.G - B.M = B.p.cusp + B.rem := by
  unfold rem Play.tail
  abel

/-- Smallness budget for shifts, sufficient for all quadratic estimates. -/
def chip (z : P.pool.Spot) : ℋ ℝ := z.d ^ ((c.r : ℝ) - 10)

lemma chip_small (z : P.pool.Spot) : B.G.Dom (chip z) (z.d ^ 2) := by
  unfold chip
  dominance only [z.d_pos, d_small z, r_big (c := c)]

lemma chip_sq (z : P.pool.Spot) : B.G.Dom (chip z ^ 2) (z.d ^ order c) := by
  unfold chip
  dominance only [z.d_pos, d_small z, r_big (c := c), order_hi (c := c)]

namespace Scene

variable (h : Scene P)
include h

lemma cusp_at (z : P.pool.Spot) : SoftAt z ⊤ B.p.cusp (z.d ^ Source.m B.b) := by
  have b := (h.soft_cribs z).cusp (h.soft z) z.lit (h.plays z)
  have g := soft_freeze b
  evrw [← h.cusp_desk]
  simpa [Pool.Spot.soft] using! g

lemma chip_shifts (hf : SoftAt z (k + 2) f (z.d ^ Source.m B.b)) :
    z.soft.Shifts k (fun _ => f) (chip z) := by
  apply ((h.soft z).shifts hf.lift).monoSize
  change B.G.Dom (_ * (1 / z.d) ^ 2) _
  unfold chip
  dominance only [z.d_pos, d_small z, h.m_range.1]

lemma chips (hr : SoftAt z (k + 2) B.rem (z.d ^ Source.m B.b)) :
    z.soft.Shifts k ((fun _ => B.p.G) - (fun _ => B.M)) (chip z) := by
  apply h.chip_shifts (f := B.p.G - B.M)
  evrw [show Ev (B.p.G - B.M = B.p.cusp + B.rem) from Ev.all B.rem_all]
  exact Sym.add ((h.cusp_at z).lower le_top) hr

lemma model_core (z : P.pool.Spot) : z.Models (B.desk.eWave B.M) B.axisE := by
  have q := (h.soft_cribs z).eWave (h.soft z) .refl
  evrw [← h.axis_e]
  exact ⟨_, _, q⟩

end Scene

/-! ## Nonlinear residual and upgrade -/

lemma Scene.zero_under (h : Scene P) (hz : z.Open) (hl : B.Under z.y) :
    Ev (B.ice.F B.A =ᶠ[𝓝 (B.p.phi z.y)] 0) := by
  evt [h.under_actual B.p.g (inside z hz) hl, (h.actual hz).eqn] with e f
  exact (F_congr e _).trans f

/-- Regular residual small at unit cost: regular core agrees with actual
solution under barrier, so this error is flat there. -/
lemma Good.quiet_core (h : B.Good) {z : B.unit.pool.Spot} (hz : z.Open) :
    z.At ⊤ (B.desk.F B.M) (z.d ^ order c) := by
  have u := h.unit_scene
  have q := u.flat_at z hz (f := B.desk.F B.M)
    (fun r _ _ => without_expected_type Shell.sym_freeze ((u.soft_cribs r).regular_F (u.soft r)))
    (fun r hr _ hl => by
      evt [u.zero_under hr hl, h.lab_M, h.through_phi (y := r.y)] with e m g
      rw [Desk.F, m]
      exact e.comp_tendsto g)
  simpa only [unit, plain, one_pow, mul_one, one_mul] using! q

/-- Estimate wave operator at regular part applied to the remainder.
Use the local residue bound to decompose as

* actual equation, hence zero at open spots,
* regular residual (flat),
* high-order error from cancellation on the cusp and quadratics. -/
lemma unit_rhs (h : Scene B.unit) {z : B.unit.pool.Spot} (hz : z.Open)
    (hv : SoftAt z (k + 2) B.rem (z.d ^ Source.m B.b)) :
    z.At k (Pool.lhs (B.desk.eWave B.M) B.rem) (z.d ^ order c) := by
  have q : SoftAt z k
      (B.desk.F B.p.G - B.desk.F B.M - B.desk.linF B.M B.rem) (z.d ^ order c) := by
    refine soft_freeze ((h.soft_cribs z).residue (h.soft z) z.lit (h.plays z)
      (h.chips hv) (chip_small z) ?_ (chip_sq z) ?_)
    · exact h.cusp_desk.mono fun e _ => B.rem_all.trans (congrArg (· + B.rem) e.symm)
    · change B.G.Dom (1 ^ _ * z.d ^ (Source.m B.b + c.α * c.D / 20)) _
      dominance only [z.d_pos, d_small z, h.quiet_order]
  refine (barter (f := -B.desk.F B.M) (h.harder q) ?_).mp
    (Sym.neg ((h.quiet_core hz).lower le_top))
  evt [(h.actual hz).zeroF, temporal_near (h.M_sym _).uc (h.core_safe z z.soft.on_y),
    h.aligned z.y, h.prep.reg (inside z hz)] with f t g r
  filter_upwards [f, t, g, r] with y fy ty gy ry
  simp only [Pi.sub_apply, Pi.neg_apply, fy, Pi.zero_apply, gy.linF ty ry, zero_sub]
  rfl

/-- Nonlinear deep estimate. The pricing hypothesis allotted by `boost`
permits `unit_rhs`; the conclusion fits the target price at order−1,
even slightly better. -/
lemma Good.sharp (h : B.Good) : Sharp B.unit 1 (order c) B.rem := by
  have u := h.unit_scene
  apply u.boost range h.unit_envelope h.prep
    (fun z _ => u.model_core z) h.rateE
  intro z hz k hv
  have e : SoftAt z (k + 2) B.rem (z.d ^ Source.m B.b) := by
    apply Sym.mono (Sym.cost hv (unit_cap z))
    change B.G.Dom ((1 : ℝ) * 1 ^ _ * 1 ^ _ * _) _
    unfold contactN
    dominance only [h.m_range.2, z.d_pos, d_small z]
  apply Sym.mono (unit_rhs u hz e)
  change B.G.Dom _ (1 * 1 ^ _ * _)
  dominance only [z.d_pos, d_small z]

/-! ## Consequences for the linear estimates -/

namespace Actual
variable (h : Actual P z)
include h

lemma deep : SoftAt z ⊤ B.rem (z.d ^ order c) := by
  have q : (back z).At ⊤ B.rem (1 * 1 ^ (7 * c.r) * z.d ^ order c) :=
    h.sharp (back z) h.open_spot
  simp only [one_pow, one_mul] at q
  exact Sym.cost q (unit_cap _)

lemma residual : SoftAt z ⊤ B.rem (z.d ^ Source.m B.b) := by
  apply h.deep.mono
  dominance only [z.d_pos, d_small z, h.order_gt]

lemma soft_chips : z.soft.Shifts ⊤ ((fun _ => B.p.G) - (fun _ => B.M)) (chip z) :=
  h.chips (h.residual.lower le_top)

lemma hard_chips : (z.hard 1).Shifts ⊤ ((fun _ => B.p.G) - (fun _ => B.M)) (chip z) :=
  h.shifts_hard (f := B.p.G - B.M) h.soft_chips 1

lemma models_shifts : z.soft.Shifts ⊤ ((fun _ => B.p.G) - (fun _ => B.M)) (z.d ^ 2) :=
  h.soft_chips.monoSize (chip_small z)

lemma model_e : z.Models (B.desk.eWave B.p.G) B.axisE := by
  have q := (h.soft_cribs z).eWave (h.soft z) h.models_shifts
  evrw [← h.axis_e]
  exact ⟨_, _, q⟩

lemma model_c : z.Models (B.desk.cWave B.p.G) B.axisC := by
  have q := (h.soft_cribs z).cWave (h.soft z) h.models_shifts
  evrw [← h.axis_c]
  exact ⟨_, _, q⟩

end Actual

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

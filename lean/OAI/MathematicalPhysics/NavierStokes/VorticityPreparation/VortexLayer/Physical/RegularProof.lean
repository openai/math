module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.PhysicalEstimatesForReading
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Chamber.Variation.EstimatesAtHighRegularity
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Tactic.Cost.PolynomialLoss
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Barrier.PhysicalBoundsForFamilyAndGauge


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace VorticityPreparation.VortexLayer.Physical

open scoped FastVector FastVorticity
open Chamber

namespace Coeff

/-- Geometry factor of longitude source: see `LonCoeff`. -/
def field (p : Param) (s : Schedule) :=
  LonCoeff.field s.c s.L (p.cut 40 60)

/-- Source, on periodic input b. -/
def source (p : Param) (s : Schedule) (t ν : ℝ) (b : R3 → R3) (x : R3) : ℝ :=
  LonCoeff.apply (field p s t x) (p.R t) ν (b x)

variable {p : Param} {s : Schedule} {t : ℝ}

variable (hs : s.Good p)
include hs

lemma mask :
    LonCoeff.Masked s.c s.L (p.cut 40 60) (Icc 0 1) (p.strip 60) where
  fits := hs.fits
  interior := hs.interior (by norm_num)
  smooth := p.contDiff_cut _ _
  descends := p.cut_descends ..
  supported _ _ hx := p.cut_zero (by norm_num) (by norm_num) hx

lemma source_eq {b : R3 → R3} (ν : ℝ) (hb : IsPer s.L b) :
    s.c.push s.L t (fun x => p.lonMask x * s.c.lonSrc t ν b x) = source p s t ν b := by
  funext y
  unfold source field LonCoeff.apply LonCoeff.field Chart.push
  split
  · next hx =>
      have he : b y = b (s.c.F t hx.choose) := by
        obtain ⟨k, hk⟩ := hx.choose_spec.2
        exact (congrArg b hk).trans (hb.perShift _ _)
      simp only [he, Prod.smul_snd, Prod.smul_fst, smul_apply]
      rw [smul_comm ν, ← smul_sub, ← hs.depth]
      exact mul_left_comm _ _ _
  · simp

lemma source_F (ht : t ∈ Icc 0 1) {x : R3} (hx : x ∈ p.strip 10)
    (ν : ℝ) (b : R3 → R3) :
    source p s t ν b (s.c.F t x) = s.c.lonSrc t ν b x := by
  rw [source, ← hs.depth]
  exact (mask hs).eq ht (hs.strip_subset_dom (by norm_num) hx)
    (p.cut_one (by norm_num) (p.strip_mono (by norm_num) hx)) _ _

lemma source_out (ht : t ∈ Icc 0 1) {x : R3}
    (hx : x ∉ s.c.inside s.L t (p.strip 70)) (ν : ℝ) (b : R3 → R3) :
    source p s t ν b =ᶠ[𝓝 x] 0 := by
  have h : x ∉ s.c.inside s.L t (p.strip 60) := by
    rintro ⟨y, hy, he⟩
    exact hx ⟨y, p.strip_mono (by norm_num) hy, he⟩
  filter_upwards [(mask hs).out ht h] with y hy
  simp [source, field, hy, LonCoeff.apply]

variable {M : ℝ} [hr : Rich p M]
include hr

lemma jet_field (ht : t ∈ Icc 0 1) (k : ℕ) :
    JetBoundOn k 2 (p.G * p.R t)⁻¹ (field p s t) univ p.G := by
  have hc := hs.jet_cut_ax (by norm_num : (0 : ℝ) ≤ 40)
    (by norm_num : (40 : ℝ) + 1 ≤ 60) ht k
  refine (((mask hs).jet hs.chart ht (by positivity) ?_ (by positivity) hc).shrink ?_).weaken ?_
  all_goals pay [p.range ht]

end Coeff

/-! ## High geometry budget

All costs for the crude high derivative estimates at a given order will be polynomial
in `bank`, with the exponent allowed to depend on that order.
-/

/-- Basic high-order cost scale. -/
def bank (p : Param) : ℝ := (p.eps 2)⁻¹

/-- Funds after converting jets at an available radius to unit jets. -/
def funds (p : Param) (k : ℕ) : ℝ := (bank p * (k + 1)) ^ k * bank p

@[local trop_rule]
lemma bank_eq (p : Param) : bank p = (p.eps 2)⁻¹ := rfl

section
variable {p : Param} {M : ℝ}

lemma bank_two (p : Param) [Rich p M] : 2 ≤ bank p := by pay []

variable [rich : Rich p M]
include rich

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}
  {x : R3} {r A : ℝ} {k : ℕ}

lemma upgrade (h : JetBoundAt k 2 r f x A) (hr : (bank p)⁻¹ ≤ r) (hA : A ≤ bank p) :
    JetBoundAt k 1 1 f x (funds p k) := by
  have hb := one_le_two.trans (bank_two p)
  have j := ((h.shrink hr).weaken hA).lower 1
  refine (j.scale (a := bank p * (k + 1)) (one_le_mul_of_one_le_of_one_le hb ?_)).shrink ?_
  · exact le_add_of_nonneg_left (by positivity)
  · have : 0 < bank p := zero_lt_one.trans_le hb
    field_simp
    exact le_rfl

end

namespace High
variable {s : Schedule} (hs : s.Good p) {t : ℝ}
include hs

lemma H (ht : t ∈ Icc 0 1) (k : ℕ) : JetBoundOn k 1 1 (s.H t) univ (funds p k) :=
  fun x hx => upgrade (hs.H_jet t ht k x hx) (by pay []) (by pay [])

lemma chart (ht : t ∈ Icc 0 1) (k : ℕ) :
    JetBoundOn k 1 1 (s.c.F t) s.c.dom (funds p k) ∧
    JetBoundOn k 1 1 (s.c.L t) s.c.dom (funds p k) ∧
    JetBoundOn k 1 1 (fun x => (s.c.L t x).inverse) s.c.dom (funds p k) := by
  refine ⟨fun _ hx => upgrade (hs.chart.from_axis ht (hs.chart.gev _ ht _ hx k) ?_ ?_) le_rfl ?_,
    fun _ hx => upgrade (hs.chart.from_axis ht (hs.chart.jet_L ht hx k) ?_ ?_) le_rfl ?_,
    fun _ hx => upgrade (hs.chart.from_axis ht (hs.chart.jet_inverse_L ht hx k) ?_ ?_) le_rfl ?_⟩
  all_goals (try rw [hs.depth]); pay [p.range ht]

lemma coeff (ht : t ∈ Icc 0 1) (k : ℕ) :
    JetBoundOn k 1 1 (Coeff.field p s t) univ (funds p k) :=
  fun x hx => upgrade (Coeff.jet_field hs ht k x hx) (by pay [p.range ht]) (by pay [])

end High

end

/-- Source variation: only varies through velocity. -/
lemma source_slopes (k D : ℕ) :
    ∃ C : ℕ, ∀ {p M} [Rich p M] {s : Schedule} {t} (f : Fluid)
        {v : ℝ → R3 → R3},
      s.Good p → t ∈ Icc 0 1 → Slopes k v univ (bank p ^ D) →
      Slopes k (fun a => Coeff.source p s t (p.nu f) (v a - s.H t)) univ (bank p ^ C) := by
  costs C =>
    intro p M rich s t f v hs ht hv
    have hb := hv.sub (Slopes.fixed (High.H hs ht k))
    have hf := High.coeff hs ht k
    have ha := hb.bilin (ContinuousLinearMap.apply ℝ R3) (.fixed hf.fst)
    have hd := (Slopes.const (p.nu f)).smul (.fixed hf.snd)
    have hz := (hd.sub ha).map (EuclideanSpace.proj 2)
    refine ((Slopes.const ((p.R t ^ 2)⁻¹)).smul hz).weaken ?_
    have hk := bank_two p
    have hn : ‖p.nu f‖ ≤ 1 := by pay [Param.nu_range p f]
    have hr : ‖(p.R t ^ 2)⁻¹‖ ≤ 1 := by pay [p.range ht]
    unfold funds
    cost [hn, hr]

/-!
## Single run: the graph state

A `Single` represents a safe run with good ambient bounds. `Passenger` is additional
data that will follow by passive PDE theory. We show that such runs are `Regular`.
In particular:

* estimate the source and its gradient using the coefficient bounds;
* thus estimate longitude displacement and invert the longitude change;
* estimate the components in flat labels, hence also on the graph.

Similarly, high derivative variation bounds on physical fields lift to the graph.
-/

/-- A run of the family, on either fluid. -/
structure Single (r : Run) (f : Fluid) (h : ℕ) (M : ℝ) : Prop where
  rich : Rich r.p M
  safe : r.Safe f h (M ^ 5)
  ok : r.OK f h M

/-- A line with admissibility and safety. -/
structure Family (l : Line) (h : ℕ) (M : ℝ) : Prop where
  rich : Rich l.p M
  safe : l.Safe h (M ^ 5)
  ok : l.RunsOK h M

/-- Construction of longitude and differentiation of its equation. -/
structure Passenger (r : Run) (f : Fluid) (h : ℕ) : Prop where
  src_reg : CxRPer (h + 64 : ℕ) r.s.L (r.lonSrc f) (r.p.I f)
  reg : CxPer (h + 40 : ℕ) r.s.L (r.δ f) (r.p.I f)
  initial : r.δ f (r.p.start f) = 0
  passive : Passive (r.ν f) (r.vel f) (r.lonSrc f) (r.δ f) (r.p.I f)
  j_reg : CxPer (h + 39 : ℕ) r.s.L (fun t => grad (r.δ f t)) (r.p.I f)
  gradient : Impulses (r.ν f) (r.vel f) (fun t => grad (r.lonSrc f t))
    (fun t => grad (r.δ f t)) (r.p.I f)

variable {r : Run} {f : Fluid} {l : Line} {h : ℕ} {M t : ℝ}

lemma length (p : Param) (f : Fluid) : 1 - p.start f ≤ 4 := by
  linarith only [p.start_nonneg f]

lemma Family.single (s : Family l h M) (f : Fluid) {a : ℝ} (ha : |a| ≤ 1) :
    Single (l.atPar a) f h M :=
  ⟨s.rich, s.safe.runs _ (abs_le.mp ha) f, s.ok.run _ (abs_le.mp ha) f⟩

lemma Family.schedule (s : Family l h M) : l.s.Good l.p :=
  (s.single .visc (a := 0) (by simp)).ok.schedule

namespace Single

variable (s : Single r f h M)
include s

lemma lonSrc (ht : t ∈ r.p.I f) :
    r.lonSrc f t = Coeff.source r.p r.s t (r.p.nu f) (r.b f t) :=
  Coeff.source_eq s.ok.schedule _ ((s.safe.vel_reg.per t ht).sub
    (s.ok.schedule.H_reg.per _ (r.p.I_subset _ ht)))

lemma drift : Barrier.Drift r.p r.s f 1 (r.vel f) :=
  ⟨⟨(r.p.start_lt_one f).le, le_rfl⟩, s.ok.schedule, s.safe.jet_b⟩

/-- Sharp longitude source estimate up to one derivative. -/
lemma jet_source (ht : t ∈ r.p.I f) :
    JetBoundOn 1 2 (r.p.G * r.p.R t)⁻¹ (r.lonSrc f t) univ (r.p.R t ^ (-3.22 : ℝ)) := by
  have := s.rich
  rw [s.lonSrc ht]
  exact (LonCoeff.jet_apply (Coeff.jet_field s.ok.schedule (r.p.I_subset _ ht) 1)
    (s.safe.jet_b t ht) _).weaken (by pay [r.p.rangeI ht, Param.nu_range r.p f])

lemma source_reg :
    CxRPer (h + 64 : ℕ) r.s.L (r.lonSrc f) (r.p.I f) := by
  have hg := s.ok.schedule
  have hL := hg.L_pos
  have hc : IsCompact (r.p.I f) := isCompact_Icc
  have hi := r.p.I_subset f
  have hk : ((h + 64 : ℕ) : ℕ∞ω) ≤ ∞ := by per_order
  have hz := (((Coeff.mask hg).reg.mono hi).of_le hk).cxRPer hL hc
  have hb := s.safe.vel_reg.sub (((hg.H_reg.mono hi).of_le hk).cxRPer hL hc) hL
  have ha := hb.bil0 (hz.lin0 hL (.map (ContinuousLinearMap.fst ℝ _ _))) hL
    (.bilin (ContinuousLinearMap.apply ℝ R3))
  have hd := (hz.lin0 hL (.map (ContinuousLinearMap.snd ℝ _ _))).smul_time
    (.const (r.p.nu f)) hL
  have hr : ContinuousOn (fun t => (r.p.R t ^ 2)⁻¹) (r.p.I f) := by
    apply Continuous.continuousOn
    fun_prop (disch := intro; positivity)
  exact (((hd.sub ha hL).lin0 hL (.map (EuclideanSpace.proj 2))).smul_time
    (.of_continuousOn hr hc) hL).congr (fun _ ht => s.lonSrc ht)

lemma passenger [Chamber.RealTheory] : Passenger r f h := by
  have hL := s.ok.schedule.L_pos
  have hv := s.safe.vel_reg
  have hq := s.source_reg
  obtain ⟨hd, he⟩ := Chamber.solve_passive_real (by omega : 2 ≤ h + 40)
    hL (r.p.start_lt_one f).le (length ..) (r.p.nu_nonneg f)
    (hv.of_le (by norm_cast; omega)) (hq.of_le (by norm_cast; omega)) SpatiallyPeriodic.zero
  exact ⟨hq, hd, passive_initial, he, hd.lin hL .grad (by norm_cast),
    he.grad hL (.const _) (hv.of_le (by norm_cast; omega))
      (hq.of_le (by norm_cast; omega)) (hd.of_le (by norm_cast; omega))⟩

variable [Chamber.RealTheory]

/-! ### Smallness at low order -/

lemma δ_bound (ht : t ∈ r.p.I f) (x : R3) :
    ‖r.δ f t x‖ ≤ r.p.R t ^ (-3.2 : ℝ) := by
  have := s.rich
  refine s.drift.scalar (s.passenger.reg.of_le (by norm_cast; omega))
    s.passenger.passive s.passenger.initial ?_ _ ht x
  intro t ht x
  exact (s.jet_source ht x trivial).norm_le.trans (by pay [r.p.rangeI ht])

lemma grad_bound (ht : t ∈ r.p.I f) (x : R3) :
    ‖grad (r.δ f t) x‖ ≤ r.p.R t ^ (-2.2 : ℝ) := by
  have := s.rich
  refine s.drift.covector (s.passenger.j_reg.of_le (by norm_cast; omega))
    s.passenger.gradient ?_ ?_ ?_ _ ht x
  · rw [s.passenger.initial]
    exact grad_op.zero
  · intro t ht x
    rw [norm_grad_real]
    exact ((s.jet_source ht x trivial).fderiv_le (by positivity) le_rfl).trans
      (by pay [r.p.rangeI ht])
  · intro t ht y hy
    by_contra he
    have hz : r.lonSrc f t =ᶠ[𝓝 y] 0 := by
      rw [s.lonSrc ht]
      exact Coeff.source_out s.ok.schedule (r.p.I_subset _ ht) he _ _
    apply hy
    rw [grad_op.congr hz, grad_op.zero]; rfl

/-! ### Thus we can pass to graph coordinates -/

lemma small (ht : t ∈ r.p.I f) :
    Vertical.Small (r.δ f t ∘ r.s.c.F t) r.s.c.dom := by
  have := s.rich
  have hs := s.ok.schedule
  have ht' := r.p.I_subset _ ht
  have hd (y : R3) := s.passenger.reg.diff (by norm_cast; omega) (x := y) ⟨ht, trivial⟩
  refine ⟨⟨hs.chart.dom_open, ?_, ?_⟩,
    fun x hx => (hd _).comp x (hs.chart.diff ht' hx), ?_⟩
  · rw [hs.dom]
    have hc := (convex_ball (0 : R2) (100 * Real.sqrt r.p.κ)).linear_preimage hor.toLinearMap
    simp only [Metric.ball, dist_zero_right] at hc
    exact hc
  · rw [hs.dom]
    intro x hx z
    simpa using hx
  intro x hx
  rw [fderiv_comp x (hd _) (hs.chart.diff ht' hx), hs.chart.fderiv_eq ht' x]
  have hL := hs.chart.norm_L ht' hx
  have hA := hs.chart.norm_inverse_ax ht'
  rw [hs.depth] at hA
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [← norm_grad_real]
  pay [hL, hA, r.p.rangeI ht, s.grad_bound ht (r.s.c.F t x),
    ContinuousLinearMap.opNorm_comp_le (r.s.c.L t x) (r.s.c.ax t).inverse]

lemma flat_reg : SpatialContDiffOn (h + 4 : ℕ) (r.flat f) (r.p.I f ×ˢ r.s.c.dom) := by
  refine Vertical.cx (by omega) (s.small (r.p.start_mem_I f)).toStrip ?_
    (fun _ ht => s.small ht)
  exact (s.passenger.reg.toSpatialContDiffOn.of_le (by norm_cast; omega)).comp
    ((s.ok.schedule.chart.smooth.mono (prod_mono (r.p.I_subset _) .rfl)).of_le
      (WithTop.coe_le_coe.mpr le_top)) (fun _ hx => ⟨hx.1, trivial⟩)

lemma graphed : r.Graphed f h where
  δ_reg := s.passenger.reg.of_le (by norm_cast; omega)
  δ_initial := s.passenger.initial
  passive := s.passenger.passive
  source t ht x hx := by
    rw [s.lonSrc ht]
    exact Coeff.source_F s.ok.schedule (r.p.I_subset _ ht) hx _ _
  graphing t ht := by
    have e := Vertical.graphing (s.small ht)
      (fun _ _ => s.passenger.reg.diff (by norm_cast; omega) ⟨ht, trivial⟩)
      (fun x hx => s.flat_reg.diff (by norm_cast; omega) ⟨ht, hx⟩)
    have sub := s.ok.schedule.strip_subset_dom (by norm_num : (10 : ℝ) < 100)
    exact ⟨fun x hx => e.diff_delta x (sub hx), fun x hx => e.diff_theta x (sub hx),
      fun x hx => e.inverse_delta x (sub hx), fun x hx => e.inverse_theta x (sub hx)⟩

lemma state_reg : SpatialContDiffOn (h + 4 : ℕ) (r.flatState f) (r.p.I f ×ˢ r.s.c.dom) := by
  let k := h + 4
  have hc := s.ok.schedule.chart.of_subset (r.p.I_subset f)
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact Frame.readState_cx (q := r.frame .visc) hc.toIsChart (by intro; contradiction) hk
    (s.safe.m_reg.toSpatialContDiffOn.of_le (by norm_cast; omega))
    (s.safe.ω_reg.toSpatialContDiffOn.of_le (by norm_cast; omega))
    (s.passenger.reg.toSpatialContDiffOn.of_le (by norm_cast; omega))

lemma state_bound (ht : t ∈ r.p.I f) {x : R3} (hx : x ∈ r.s.c.dom) :
    ‖r.flatState f t x‖ ≤ M ^ 8 := by
  have := s.rich
  have hr := r.p.rangeI ht
  have ht' := r.p.I_subset _ ht
  have hL := s.ok.schedule.chart.norm_L ht' hx
  have hI := s.ok.schedule.chart.norm_inverse_L ht' hx
  let y := r.s.c.F t x
  rw [Run.flatState]
  refine (Frame.norm_state_graph (q := r.frame .visc) rfl
    (s.ok.schedule.chart.R_pos ht').ne' ..).trans ?_
  simp only [Run.frame, Param.frame, s.ok.schedule.depth]
  rw [show M ^ 8 = M * M ^ 7 from pow_succ' _ _]
  refine mul_le_mul (by pay [r.p.cash]) ?_ (by positivity) (by pay [r.p.cash])
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · pay [hr, hL, s.safe.m_size t ht y, r.p.cash]
  · pay [hr, hI, s.safe.ω_size t ht y, r.p.cash]
  · pay [hr, s.δ_bound ht y]
  · pay [hr, hL, s.grad_bound ht y]

omit [Chamber.RealTheory] in
lemma maps (t : ℝ) : MapsTo (r.flat f t) (r.p.strip 10) r.s.c.dom :=
  fun _ hx => s.ok.schedule.strip_subset_dom (by norm_num : (10 : ℝ) < 100)
    ((r.p.strip_add_smul_ez _).mpr hx)

lemma regular
    (hd : ∀ t ∈ r.p.I f, JetBoundOn (h + 4) 1 1 (r.δ f t) univ (r.p.eps 4)⁻¹) :
    r.Regular f h (M ^ 8) where
  toSafe := s.safe.mono (pow_le_pow_right₀ s.rich.M_one (by decide))
  toGraphed := s.graphed
  src_reg := s.passenger.src_reg.of_le (by norm_cast; omega)
  gradient := s.passenger.gradient
  g_reg := s.state_reg.comp
    (s.flat_reg.mono (prod_mono .rfl (s.ok.schedule.strip_subset_dom (by norm_num))))
    (fun p hx => ⟨hx.1, s.maps p.1 hx.2⟩)
  g_size _ ht _ hx := s.state_bound ht (s.maps _ hx)
  δ_crude := hd
  src_size _ ht x := by
    have := s.rich
    exact (s.jet_source ht x trivial).norm_le.trans (by pay [r.p.rangeI ht])

end Single

/-! ## Secant estimates -/

/-- Inputs needed for high variation on the graph. -/
structure PhysicalSlopes (l : Line) (f : Fluid) (h : ℕ) (A : ℝ) : Prop where
  vortex : ∀ t ∈ l.p.I f,
    Slopes (h + 8) (fun a => (l.atPar a).ω f t) univ A
  impulse : ∀ t ∈ l.p.I f,
    Slopes (h + 8) (fun a => (l.atPar a).m f t) univ A
  disp : ∀ t ∈ l.p.I f,
    Slopes (h + 8) (fun a => (l.atPar a).δ f t) univ A

/-!
After constructing the passive longitude solution and its differentiated equation,
we invoke the abstract high-norm secant estimates. This is triangular:

* vorticity and velocity together, using chamber stability;
* longitude and impulse passively.

We conclude the regularity interface via the graph estimates.
-/

/-! ### Affine data estimates -/

/-- Cost for the affine data. -/
def purse (p : Param) := bank p + bank p

namespace Family

section
open Chamber.Variation
variable (s : Physical.Family l h M) (f : Fluid)
include s

lemma two : 2 ≤ bank l.p := by
  have := s.rich
  exact bank_two _

lemma initial :
    Slopes (h + 64) (fun a => (l.atPar a).m f (l.p.start f)) univ (purse l.p) :=
  affine (l.init f) (l.dinit f) (fun _ ha =>
    (s.single f ha).safe.m_crude _ (l.p.start_mem_I f)) (fun _ ha => (s.single f ha).safe.initial)

lemma source {t} (ht : t ∈ l.p.I f) :
    Slopes (h + 64) (fun a => (l.atPar a).source f t) univ (purse l.p) := by
  refine affine (l.source f t) (l.dsource f t) ?_
    (fun a _ => congrFun (l.atPar_source a f) t)
  intro a ha
  exact (((s.single f ha).ok.source_tiny t ht).order (by unfold din; omega)).weaken
    ((l.p.eps_lt_one _).le.trans (one_le_two.trans s.two))

lemma envelope {t} (ht : t ∈ l.p.I f) :
    Slopes (h + 64) (fun a => (l.atPar a).ambient f t) univ (purse l.p) := by
  refine affine (l.ambient f t) (l.dambient f t) ?_
    (fun a _ => congrFun (l.atPar_ambient a f) t)
  intro a ha
  have := s.rich
  exact (((s.single f ha).ok.ambient_high t ht).order (by unfold din; omega)).weaken
    (by pay [] : (l.p.eps 1)⁻¹ ≤ bank l.p)

/-! ### Budget and background data -/

/-- Parameter translation; K can be any sufficiently large budget. -/
abbrev slab (f : Fluid) {K : ℝ} (hk : bank l.p ≤ K) : Slab where
  start := l.p.start f
  stop := 1
  L := l.s.L
  ν := l.p.nu f
  K := K
  G := l.p.G
  order := (l.p.start_lt_one f).le
  length := length ..
  positive := s.schedule.L_pos
  viscosity := l.p.nu_nonneg f
  budget := s.two.trans hk
  one := by
    have := s.rich
    pay []
  size := by
    have := s.rich
    exact s.schedule.cost.trans (le_trans (by pay []) hk)
  inverse := by
    have hL : 1 ≤ l.s.L := by linarith only [s.schedule.r_one, s.schedule.room]
    exact (inv_le_one_of_one_le₀ hL).trans (one_le_two.trans (s.two.trans hk))
  growth := by
    refine le_trans ?_ hk
    unfold bank Param.eps
    rw [← Real.exp_neg, neg_neg, Real.exp_le_exp]
    have := s.rich
    pay []

lemma drift {K : ℝ} (hk : bank l.p ≤ K) {a : ℝ} (ha : |a| ≤ 1) :
    Drift (s.slab f hk) (h + 64) ((l.atPar a).vel f) := by
  have ha' := s.single f ha
  have := ha'.rich
  exact ⟨ha'.safe.vel_reg, fun t ht => (ha'.safe.vel_crude t ht).weaken hk,
    fun t ht => ha'.drift.deriv t ht⟩

lemma vorticity {K : ℝ} (hk : bank l.p ≤ K) {a : ℝ} (ha : |a| ≤ 1) :
    Background vortex (s.slab f hk) (h + 64) ((l.atPar a).ω f) := by
  have hw := (s.single f ha).safe
  have := (s.single f ha).rich
  refine ⟨hw.ω_reg, fun t ht => (hw.ω_crude t ht).weaken hk, fun t ht => ⟨?_, ?_⟩⟩
  · rw [← hw.curl_eq t ht]
    funext x
    exact coordDivergence_curl (((hw.m_reg.slice t ht).smooth.of_le (by norm_cast; omega)).contDiffAt)
  · intro x
    change ‖_‖ ≤ (l.atPar a).p.G
    exact (hw.ω_size t ht x).trans (by pay [(l.atPar a).p.rangeI (f := f) ht, (l.atPar a).p.cash])

omit s

/-! ### Thus controlling all physical fields -/

/-- High slope bounds for the chamber. -/
structure Core (l : Line) (f : Fluid) (h : ℕ) (A : ℝ) : Prop where
  vel : ∀ t ∈ l.p.I f, Slopes (h + 38) (fun a => (l.atPar a).vel f t) univ A
  vortex : ∀ t ∈ l.p.I f, Slopes (h + 38) (fun a => (l.atPar a).ω f t) univ A

lemma core [Chamber.RealTheory] [KernelTheory] (h : ℕ) :
    ∃ D : ℕ, ∀ {l M}, Physical.Family l h M →
      ∀ f, Core l f h (bank l.p ^ D) := by
  let k := h + 38 + 25
  have hk : k ≤ h + 64 := by omega
  obtain ⟨d, hd⟩ := slopes vortex_stable (h + 38)
  costs D =>
    intro l M s f
    have hb := s.two
    -- Choose slab budget allowing for the curl of the data.
    let K := max (purse l.p) (3 * ((k + 1) * purse l.p))
    have hp : purse l.p ≤ K := le_max_left _ _
    have hK := (show bank l.p ≤ purse l.p from le_add_of_nonneg_right (by positivity)).trans hp
    have H : Variation.Family vortex (s.slab f hK) k (fun a => (l.atPar a).vel f)
        (fun a t => curl ((l.atPar a).source f t)) (fun a => (l.atPar a).ω f) := by
      refine ⟨fun _ ha => (s.drift f hK ha).order hk,
        fun _ ha => (s.single f ha).ok.source_reg.lin s.schedule.L_pos .curl ?_,
        fun _ ha => (s.vorticity f hK ha).order hk, fun _ ha => (s.single f ha).safe.vorts,
        ?_, ?_, ?_⟩
      · unfold din; norm_cast; omega
      · have hi := curling ((s.initial f).order (by omega : k + 1 ≤ _))
        refine (hi.weaken (le_max_right _ _)).congr (fun a ha _ _ => ?_)
        exact EventuallyEq.of_eq ((s.single f ha).safe.curl_eq _ (l.p.start_mem_I f)).symm
      · exact fun t ht => (curling ((s.source f ht).order (by omega))).weaken (le_max_right _ _)
      · intro t ht
        refine (((s.envelope f ht).order hk).weaken hp).congr (fun a _ _ _ => ?_)
        exact EventuallyEq.of_eq (add_sub_cancel_right _ _)
    have hcost : K ^ d ≤ bank l.p ^ D := by unfold K purse; cost
    exact ⟨fun t ht => (hd H t ht).1.weaken hcost, fun t ht => (hd H t ht).2.weaken hcost⟩

variable [Chamber.RealTheory] [KernelTheory]

/-- Triangular secant argument for the full set of fields. -/
lemma all_fields (h : ℕ) :
    ∃ C : ℕ, ∀ {l M}, Physical.Family l h M →
      ∀ f, PhysicalSlopes l f h (bank l.p ^ C) := by
  let k := h + 8 + 25
  obtain ⟨d, hd⟩ := core h
  obtain ⟨e, he⟩ := source_slopes (k + 5) d
  obtain ⟨g, hg⟩ := scalar_high k
  obtain ⟨u, hu⟩ := slopes scalar_stable (h + 8)
  obtain ⟨v, hv⟩ := slopes covector_stable (h + 8)
  have hk : k ≤ h + 64 := by omega
  costs C =>
    intro l M s f
    have hb := s.two
    have := s.rich
    have hw := hd s f
    have pass a (ha : |a| ≤ 1) := (s.single f ha).passenger
    let A := bank l.p ^ e
    have hA : 0 ≤ A := by unfold A; positivity
    -- Source variation follows from velocity variation.
    have src t (ht : t ∈ l.p.I f) :
        Slopes (k + 5) (fun a => (l.atPar a).lonSrc f t) univ A :=
      (he f s.schedule (l.p.I_subset _ ht) (hw.vel t ht)).congr
        (fun _ ha _ _ => EventuallyEq.of_eq ((s.single f ha).lonSrc ht))
    have zi : Slopes (k + 5) (fun a => (l.atPar a).δ f (l.p.start f)) univ A := by
      refine (Slopes.fixed (u := 0) (fun _ _ => JetBoundAt.zero.weaken hA)).congr ?_
      exact fun _ ha _ _ => EventuallyEq.of_eq (pass _ ha).initial
    -- High norm of longitude.
    have zh a (ha : |a| ≤ 1) :=
      hg ((s.drift f le_rfl ha).order (by omega))
        ((pass a ha).src_reg.of_le (by norm_cast; omega))
        ((pass a ha).reg.of_le (by norm_cast; omega))
        (pass a ha).passive (zi.slice ha) (fun t ht => (src t ht).slice ha)
    -- Take a slab budget covering data, velocity variation, longitude source and high norm.
    let K := max (max (purse l.p) (bank l.p ^ d)) (max A (bank l.p ^ g * A))
    have hp : purse l.p ≤ K := le_max_of_le_left (le_max_left ..)
    have hK := (show bank l.p ≤ purse l.p from le_add_of_nonneg_right (by positivity)).trans hp
    have hs : A ≤ K := le_max_of_le_right (le_max_left ..)
    have dr a (ha : |a| ≤ 1) := (s.drift f hK ha).order hk
    have vel t (ht : t ∈ l.p.I f) :=
      ((hw.vel t ht).order (by omega : k ≤ _)).weaken
        (le_max_of_le_left (le_max_right ..) : _ ≤ K)
    let velFn := fun a => (l.atPar a).vel f
    -- Thus both passively transported families satisfy the variation hypotheses.
    have hd : Variation.Family scalar (s.slab f hK) k velFn
        (fun a => (l.atPar a).lonSrc f) (fun a => (l.atPar a).δ f) :=
      ⟨dr, fun _ ha => (pass _ ha).src_reg.of_le (by exact_mod_cast hk),
        fun _ ha => ⟨(pass _ ha).reg.of_le (by norm_cast; omega),
          fun t ht => (zh _ ha t ht).weaken (le_max_of_le_right (le_max_right ..)),
          fun _ _ => trivial⟩,
        fun _ ha => (pass _ ha).passive, (zi.order (by omega)).weaken hs,
        fun t ht => ((src t ht).order (by omega)).weaken hs, vel⟩
    have hm : Variation.Family covector (s.slab f hK) k velFn
        (fun a => (l.atPar a).source f) (fun a => (l.atPar a).m f) :=
      ⟨dr, fun _ ha => (s.single f ha).ok.source_reg.of_le (by unfold din; norm_cast; omega),
        fun _ ha => ⟨(s.single f ha).safe.m_reg.of_le (by exact_mod_cast hk),
          fun t ht => (((s.single f ha).safe.m_crude t ht).order hk).weaken hK,
          fun _ _ => trivial⟩,
        fun _ ha => (s.single f ha).safe.impulse, ((s.initial f).order hk).weaken hp,
        fun _ ht => ((s.source f ht).order hk).weaken hp, vel⟩
    have cu : K ^ u ≤ bank l.p ^ C := by unfold K A purse; cost
    have cv : K ^ v ≤ bank l.p ^ C := by unfold K A purse; cost
    exact ⟨fun t ht => ((hw.vortex t ht).order (by omega)).weaken (by cost),
      fun t ht => (hv hm t ht).2.weaken cv, fun t ht => (hu hd t ht).2.weaken cu⟩

end

/-! ### Graph coordinates and conclusion -/

lemma flat_slopes (h D : ℕ) :
    ∃ C : ℕ, ∀ {l M f t}, Family l h M → t ∈ l.p.I f →
      PhysicalSlopes l f h (bank l.p ^ D) →
      Slopes (h + 4 + 2) (fun a x => (l.atPar a).δ f t (l.s.c.F t x)) l.s.c.dom (bank l.p ^ C) ∧
      Slopes (h + 4 + 2) (fun a => (l.atPar a).flatState f t) l.s.c.dom (bank l.p ^ C) ∧
      2 ≤ bank l.p ^ C := by
  let k := h + 4 + 2
  obtain ⟨_, hg⟩ := Frame.readState_slopes k
  costs C =>
    intro l M f t s ht hp
    have := s.rich
    have hb := bank_two l.p
    have ht' := l.p.I_subset _ ht
    obtain ⟨hF, hL, hI⟩ := High.chart s.schedule ht' k
    have hk : k ≤ h + 8 := by omega
    have hd := ((hp.disp t ht).order hk).pull hF (mapsTo_univ ..)
    refine ⟨hd.weaken (by unfold funds; cost), ?_, by cost⟩
    have r : l.s.c.R t ≤ bank l.p := by
      rw [s.schedule.depth]
      pay [l.p.rangeI ht]
    let K := max (funds l.p k) (max (bank l.p) (bank l.p ^ D))
    have hz : bank l.p ≤ K := le_max_of_le_right (le_max_left ..)
    have u : funds l.p k ≤ K := le_max_left ..
    have v : bank l.p ^ D ≤ K := le_max_of_le_right (le_max_right ..)
    exact (hg (q := (l.atPar 0).frame .visc) rfl (hb.trans hz)
      (s.schedule.chart.R_one t ht') (r.trans hz)
      (hF.weaken u) (hL.weaken u) (hI.weaken u)
      (((hp.impulse t ht).order hk).weaken v)
      (((hp.vortex t ht).order hk).weaken v)
      (((hp.disp t ht).order (by omega)).weaken v)).weaken (by unfold K funds; cost)

/-- In `flat_slopes` we package the estimates on flat labels for any
supplied bound as in `all_fields`; now invoke both, and pass to graphs.
Once the separation between eps 2 and eps 4 can pay the resulting cost,
we get all the bounds. -/
lemma complete [Chamber.RealTheory] [KernelTheory] (h : ℕ) :
    ∃ C : ℕ, ∀ {l M}, Family l h M →
      bank l.p ^ C ≤ (l.p.eps 4)⁻¹ →
      l.Regular h (M ^ 8) := by
  obtain ⟨D, hD⟩ := all_fields h
  obtain ⟨k, hk⟩ := flat_slopes h D
  obtain ⟨k', hk'⟩ := Vertical.slopes GS (h + 4)
  costs C =>
    intro l M s hbound
    have hp := hD s
    have := s.rich
    have hb := bank_two l.p
    exact {
      toSafe := s.safe.mono (pow_le_pow_right₀ s.rich.M_one (by decide))
      regular a ha f := (s.single f (abs_le.mpr ha)).regular
        (fun t ht => ((((hp f).disp t ht).slice (abs_le.mpr ha)).order (by omega)).weaken
          (le_trans (by cost) hbound))
      ω_slopes f t ht := (((hp f).vortex t ht).order (by omega)).weaken
        (le_trans (by cost) hbound)
      g_slopes f t ht := by
        obtain ⟨hd, hu, hK⟩ := hk s ht (hp f)
        have hg := hk' hK (fun _ ha => (s.single f ha).small ht) hd hu
        exact (hg.subset (s.schedule.strip_subset_dom (by norm_num))).weaken
          (le_trans (by cost) hbound)
    }

end Family

open Analysis.AsymptoticField

/-- Finish by the separation between the crude budget and the error thresholds. -/
public theorem regularity [Chamber.RealTheory] [ImpulseTheory] :
    PhysicalRegularity where
  regular {h σ _ l} good := by
    obtain ⟨M, hM, ok⟩ := good.runs
    obtain ⟨C, hC⟩ := Family.complete h
    refine ⟨_, SoftCost.pow hM 8, ?_⟩
    filter_upwards [ok, Barrier.ledger good.scales h,
      good.scales.eps_pow (by norm_num : (2 : ℝ) < 4) C] with i hb ho hc
    obtain ⟨hr, hb⟩ := hb
    refine hC ⟨hr, Barrier.safe hb ho, hb⟩ ?_
    rw [bank, inv_pow]
    exact inv_anti₀ (by positivity) (by simpa using hc)

end VorticityPreparation.VortexLayer.Physical

end

end OAI.MathematicalPhysics.NavierStokes

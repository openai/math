module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Ir.Return
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBLease
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Burner
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Scene
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI

/-!
# Ward arguments in a periodic chamber

For Ir. Ultimately we establish `GuardR` from the following:

* `Still`: past uniqueness on both auxiliary equations for fields
  with support margin, for our reverse system;
* `Kick`: estimates forward for the auxiliary equations, in the
  original (shrinking) system;
* `Pull`: existence of controlled solutions with prescribed
  forcing, for the linearized shrinking system.

As a result, the system can be used for rolling through arbitrarily
long periods of expansion, as required in `Fuel`.

* We begin with quantitative properties of the operators on a
  periodic background. `Warp.divergence` is a linear Ward identity.
* Then the reverse estimate: vanishing of a past `Pulse`, from
  `Still` and the duality hypothesis `Test`. We clear first
  the constraint, obtaining a physical mode; `Return` gives
  a gauge generator, itself cleared by `Still` applied again.
* The hypothesis `Test` is obtained afterwards using the
  shrinking system. We construct forward solutions realizing
  prescribed stress-density perturbations up to a controlled
  error in terms of the defect of stress conservation; this is
  what `Return` needs for the duality argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Ir

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Ha EAlg
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "X" => V 4

open PDE (CBall)

variable {P : ℝ} {z : X}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jet_zero : WJ.j1 (0 : X → E) z = 0 := by
  refine Prod.ext rfl (funext fun i => ?_)
  change pd i (fun _ => (0:E)) z = 0
  simp [pd]

private theorem price {k n : ℕ} {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (hP : 0 < P)
    (m) {r : ℕ → Ground (V n)} {s : ℕ → Ground E}
    (cr : ∀ i, Profile k (r i)) (pr : ∀ i, Function.Periodic (r i) P)
    (fr : ∀ i, footprint (r i) ⊆ chamber)
    (cs : ∀ i, Profile k (s i)) (ps : ∀ i, Function.Periodic (s i) P)
    (late : ∀ i, Late a p (s i)) :
    ∃ C ≥ 0, ∀ (v : Ground (V n)) (z : X) (d : ℝ), 0 ≤ d →
      (∀ y ∈ chamber, y 0 ≤ z 0 → ‖v.uncurry y‖ ≤ d) →
      jnorm k (push a m s (senses a r v)).uncurry z ≤ C * d := by
  choose A hA using (fun i => Burner.ball_period (cr i) (pr i) hP)
  choose B hB using (fun i => Burner.ball_period (cs i) (ps i) hP)
  refine ⟨∑ i ∈ Finset.range m, n * A i * (a/2) * B i, Finset.sum_nonneg (fun i _ => ?_), ?_⟩
  · have := (hA i).nonneg
    have := (hB i).nonneg
    positivity
  intro v z d hd bd
  rw [push_eq_sum]
  let ci i := senses a r v (slabNo a (z 0)) i
  let fi (i) := poke a (s i) (fun j => senses a r v j i)
  change jnorm k (Ground.uncurry (∑ i ∈ Finset.range m, fi i)) z ≤ _
  rw [show Ground.uncurry (∑ i ∈ Finset.range m, fi i) =
      ∑ i ∈ Finset.range m, (fi i).uncurry from funext (fun _ => by
        simp [Ground.uncurry, Finset.sum_apply]),
    Finset.sum_mul]
  refine (jnorm_sum (fun i _ =>
    ((cs i).poke (late i) ha hp _).cd.contDiffAt)).trans (Finset.sum_le_sum ?_)
  intro i _
  have ep : (fi i).uncurry =ᶠ[𝓝 z] ci i • (s i).uncurry :=
    (late i).poke_germ ha hp
  have Ar := (hA i).nonneg
  have Bs := (hB i).nonneg
  rw [jnorm_congr ep, jnorm_const_smul _ (hB i).contDiff.contDiffAt]
  obtain lt|le := lt_or_ge (a/2) (z 0 - slabNo a (z 0) * a)
  · rw [show n * A i * (a/2) * B i * d = n * A i * d * (a/2) * B i by ring]
    refine mul_le_mul (sample_bound ha ?_) ((hB i).bound _ trivial)
      (jnorm_nonneg ..) (by positivity)
    intro t ht x hx
    rw [← Ground.uncurry_tx (r i), ← Ground.uncurry_tx v]
    by_cases e : (r i).uncurry (tx t x) = 0
    · rw [e, zero_dotProduct, norm_zero]; positivity
    refine (norm_dotProduct_le ..).trans ?_
    gcongr
    · exact (hA i).norm_le trivial
    · exact bd _ (fr i ⟨subset_tsupport _ e, by simpa using hx⟩) (by
        simpa using ht.2.trans (show _ ≤ z 0 by linarith))
  · have ez := (late i).eventually_zero ha hp le
    have eq : (s i).uncurry =ᶠ[𝓝 z] 0 := by
      filter_upwards [((continuous_apply 0).tendsto z).eventually ez] with y hy
      rw [Ground.uncurry, hy]; rfl
    rw [jnorm_congr eq, show jnorm k (0 : X → E) z = _ from jnorm_const k 0 z, norm_zero, mul_zero]; positivity

private theorem cylinder_ball {f : X → E} {n : ℕ} (hp : 0 < P)
    (cd : ∀ z ∈ chamber, ContDiffAt ℝ n f z)
    (per : Function.Periodic f (tx P 0)) :
    ∃ C, CBall n chamber f C := by
  obtain ⟨C, h⟩ := PDE.exists_cBall (compact_box 0 P 0.133) (fun z hz => cd z hz.2)
  refine ⟨C, h.nonneg, cd, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp (z 0) 0).exists
  rw [← show (fun y => f (y + m • tx P 0)) = f from funext (per.zsmul m),
    jnorm_comp_add_right]
  refine h.bound _ ⟨?_, ?_⟩
  · simpa using Ico_subset_Icc_self hm
  · change R (z + m • tx P 0) ≤ 0.133
    rw [R, ← Int.cast_smul_eq_zsmul ℝ, sp_add, sp_smul, sp_tx, smul_zero, add_zero]
    exact hz

end

/-- Common station hypotheses, either time direction. -/
structure Warp (s : Scene) (c : Cyl.Ch) (u : U) (P : ℝ) : Prop where
  profile : Profile 3000 u
  per : Function.Periodic u P
  shape : Shape 3000 s
  paint : s.paint = Paint.basic c.sgn
  periodic : s.Periodic P
  locus : s.setup.locus ⊆ {z | R z < 0.120}
  no : s.setup.na = 0
  good ⦃z : X⦄ : z ∈ chamber → Reduced.Good (u.uncurry z)
  fit : EqOn (s.C u).uncurry 0 chamber
  vacuum : EqOn (weft c u) 0 chamber
  sol : EqOn (s.F u).uncurry 0 chamber

variable {s : Scene} {c : Cyl.Ch} {u v : U}

namespace Warp
open WJ (Jet1 j1)

def reading (s : Scene) (v : U) :=
  push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX v)

def coef (s : Scene) (u : U) (z : X) :=
  fderiv ℝ Reduced.C ((s.auxState u).uncurry z)

def stress (s : Scene) (u : U) (z : X) :=
  Reduced.B ((s.env u).uncurry z, u.uncurry z)

variable (h : Warp s c u P)
include h

theorem sensors : s.setup.sensors ⊆ chamber :=
  fun _ hz => (show R _ < 0.120 from h.locus (.inl hz)).le.trans (by norm_num)

theorem desk_good (g : Reduced.Good (u.uncurry z)) : s.Desk c u z :=
  ⟨h.shape.of_le (by decide), h.paint, h.profile.cd.contDiffAt.of_le (by decide), g⟩

theorem desk (hz : z ∈ chamber) : s.Desk c u z := h.desk_good (h.good hz)

theorem environment : Profile 500 (s.env u) :=
  (h.shape.of_le (by decide : (500 : ℕ∞)+1 ≤ 3000)).env _ _

theorem state : ContDiffAt ℝ 500 (s.auxState u).uncurry z :=
  h.environment.cd.contDiffAt.prodMk (show ContDiffAt ℝ 500 u.j1.uncurry z by
    rw [Ground.uncurry_j1]
    exact WJ.j1_cd h.profile.cd.contDiffAt (by decide))

theorem coef_cd (hz : z ∈ chamber) : ContDiffAt ℝ 200 (coef s u) z := by
  have cd := Reduced.C_cd (n := 201)
    (contDiffAt_id (x := (s.auxState u).uncurry z)) (h.good hz)
  exact (cd.fderiv_right (by decide : (200 : ℕ∞ω)+1 ≤ 201)).comp _
    (h.state.of_le (by decide))

theorem stress_cd (hz : z ∈ chamber) : ContDiffAt ℝ 200 (stress s u) z :=
  Reduced.B_cd ((h.environment.cd.contDiffAt.of_le (by decide)).prodMk
    (h.profile.cd.contDiffAt.of_le (by decide))) (h.good hz)

theorem fit_jet (hz : z ∈ chamber) : (s.C u).j1.uncurry z = 0 := by
  have cd : ContDiffAt ℝ 500 (s.C u).uncurry z := Reduced.C_cd h.state (h.good hz)
  rw [Ground.uncurry_j1, j1_closure (cd.of_le (by decide)) contDiffAt_const
    (closure_sp_ki hz) h.fit]
  exact jet_zero

theorem reading_profile : Profile 3000 (reading s v) := by
  obtain ⟨p, hp, t⟩ := h.shape.timed
  exact Profile.push h.shape.smooth.setup.sendX t.setup.sendX h.shape.span_pos hp _ _

variable [WardAPI]

theorem form (hz : z ∈ chamber) :
    (s.dC u v).uncurry =ᶠ[𝓝 z] fun y =>
      coef s u y (0, v.j1.uncurry y) + (reading s v).uncurry y := by
  filter_upwards [h.profile.cd.continuous.continuousAt
    (Reduced.isOpen_good.mem_nhds (h.good hz))] with y hy
  exact (h.desk_good hy).dC_eq v

theorem constraint_cd (hz : z ∈ chamber) (cv : ContDiffAt ℝ 201 v.uncurry z) :
    ContDiffAt ℝ 200 (s.dC u v).uncurry z := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (h.form hz)
  refine ((h.coef_cd hz).clm_apply (contDiffAt_const.prodMk ?_)).add
    (h.reading_profile.cd.contDiffAt.of_le (by decide))
  rw [Ground.uncurry_j1]
  exact WJ.j1_cd cv (by decide)

theorem ward (hz : z ∈ chamber) (cv : ContDiffAt ℝ 2 v.uncurry z) :
    (NE u (s.dF u v)).uncurry z =
      dWeft c u v z + (s.B u (s.dC u v)).uncurry z := by
  have e := (h.desk hz).dward cv 0 (h.fit_jet hz) (h.sol hz)
  rw [Scene.alloc_eq_zero h.no] at e
  exact e.trans (sub_zero _)

theorem correction_cd (hz : z ∈ chamber) (cv : ContDiffAt ℝ 201 v.uncurry z) :
    ContDiffAt ℝ 120 (s.B u (s.dC u v)).uncurry z := by
  have hs := h.shape.of_le (by decide : (120 : ℕ∞) ≤ 3000)
  obtain ⟨_, hp, t⟩ := hs.timed
  exact Scene.B_cd hs.smooth.setup hs.span_pos ⟨_, hp, t.setup⟩
    (h.environment.cd.contDiffAt.of_le (by decide))
    (h.profile.cd.contDiffAt.of_le (by decide)) (h.good hz)
    ((h.constraint_cd hz cv).of_le (by decide))

theorem charge_cd (hz : z ∈ chamber) (cv : ContDiffAt ℝ 201 v.uncurry z) :
    ContDiffAt ℝ 100 (NC u (s.aux .c u (s.dC u v))).uncurry z := by
  have hc := (h.constraint_cd hz cv).of_le (by decide : (2 : ℕ∞ω) ≤ _)
  refine (rip_cd c (h.profile.cd.contDiffAt.of_le (by decide))
    ((h.correction_cd hz cv).of_le (by decide)) (h.good hz)).congr_of_eventuallyEq ?_
  filter_upwards [h.profile.cd.continuous.continuousAt
    (Reduced.isOpen_good.mem_nhds (h.good hz)), hc.eventually (by decide)] with y hy cd
  exact (h.desk_good hy).aux_c cd

/-- The C auxiliary equation driven by the divergence of the stress-normalized
forcing, here only needed on the chamber (or its past part). -/
theorem divergence [GeometryAPI] {f : U} {K : Set X}
    (hk : K ⊆ chamber) (hz : z ∈ K) (hz' : z ∈ closure (interior K))
    (cv : ∀ y ∈ K, ContDiffAt ℝ 201 v.uncurry y)
    (cf : ContDiffAt ℝ 1 f.uncurry z)
    (eqn : EqOn (NE u (s.dF u v)).uncurry f.uncurry K) :
    (NC u (s.aux .c u (s.dC u v))).uncurry z = rip c u f z := by
  have cb := (h.correction_cd (hk hz) (cv _ hz)).of_le (by decide : (1 : ℕ∞ω) ≤ _)
  have e : EqOn (dWeft c u v) (Ground.uncurry (f - s.B u (s.dC u v))) K :=
    fun _ hy => (eq_sub_iff_add_eq).mpr
      ((h.ward (hk hy) ((cv _ hy).of_le (by decide))).symm.trans (eqn hy))
  have b := dWeft_bianchi (f := f - s.B u (s.dC u v)) hz' (h.profile.cd.contDiffAt.of_le (by decide))
    ((cv _ hz).of_le (by decide)) (h.good (hk hz)) (cf.sub cb)
    (h.vacuum (hk hz)) e
  rw [rip_sub _ _ cf cb] at b
  rw [sub_eq_zero.mp b, (h.desk (hk hz)).aux_c
    ((h.constraint_cd (hk hz) (cv _ hz)).of_le (by decide))]

omit [WardAPI] in
theorem stress_cost :
    ∃ C ≥ 0, ∀ (w : Ground X) (z : X) (d : ℝ), 0 ≤ d → z ∈ chamber →
      (∀ y ∈ chamber, y 0 ≤ z 0 → ‖w.j1.uncurry y‖ ≤ d) →
      ‖(s.B u w).uncurry z‖ ≤ C*d := by
  have p := h.periodic.setup
  have r := (h.shape.of_le (by decide : (0 : ℕ∞) ≤ 3000)).smooth.setup
  obtain ⟨_, hp, t⟩ := h.shape.timed
  obtain ⟨C, cn, pushCost⟩ := price (k := 0) h.shape.span_pos hp p.pos s.setup.nc
    r.recvC p.recvC (fun i => (s.setup.recvC_subset i).trans h.sensors)
    r.sendC p.sendC t.setup.sendC
  have pe : Function.Periodic (s.env u) P := h.periodic.env _ h.per
  have ps : Function.Periodic (stress s u) (tx P 0) := by
    intro z
    rw [stress, Mantle.uncurry_shift pe, Mantle.uncurry_shift h.per]
    rfl
  obtain ⟨B, b⟩ := cylinder_ball (n := 200) p.pos (fun _ => h.stress_cd) ps
  refine ⟨B+C, add_nonneg b.nonneg cn, ?_⟩
  intro w z d hd hz hw
  rw [add_mul]
  refine (norm_add_le ((stress s u z) (w.j1.uncurry z)) _).trans (add_le_add ?_ ?_)
  · exact ((stress s u z).le_opNorm _).trans
      (mul_le_mul (b.norm_le hz) (hw _ hz le_rfl) (norm_nonneg _) b.nonneg)
  · have e := pushCost w z d hd (fun _ hy le =>
      (norm_fst_le _).trans (hw _ hy le))
    rw [jnorm_zero] at e
    exact e

theorem cost :
    ∃ C ≥ 0, ∀ (w : U) (z : X) (d : ℝ), 0 ≤ d → z ∈ chamber →
      CBall 100 {y : X | y ∈ chamber ∧ y 0 ≤ z 0} w.j1.uncurry d →
      jnorm 100 (s.dC u w).uncurry z ≤ C*d := by
  have p := h.periodic.setup
  have r := (h.shape.of_le (by decide : (100 : ℕ∞) ≤ 3000)).smooth.setup
  obtain ⟨_, hp, t⟩ := h.shape.timed
  obtain ⟨C, cn, pushCost⟩ := price (k := 100) h.shape.span_pos hp p.pos s.setup.nx
    r.recvX p.recvX (fun i => (s.setup.recvX_subset i).trans h.sensors)
    r.sendX p.sendX t.setup.sendX
  have pe : Function.Periodic (s.env u) P := h.periodic.env _ h.per
  have pj : Function.Periodic u.j1 P := fun _ =>
    (j1_shift u _ _).trans (by rw [funext h.per])
  have pc : Function.Periodic (coef s u) (tx P 0) := by
    intro z
    unfold coef
    congr 1
    exact Prod.ext (Mantle.uncurry_shift pe _) (Mantle.uncurry_shift pj _)
  obtain ⟨B, b⟩ := cylinder_ball (n := 100) p.pos
    (fun _ hz => (h.coef_cd hz).of_le (by decide)) pc
  have bn := b.nonneg
  refine ⟨2^100 * B + C, by positivity, ?_⟩
  intro w z d hd hz hw
  have hw' := ((CBall.zero (F := Reduced.Param)).prodMk hw).mono (max_le hd le_rfl)
  have cw := hw'.contDiffAt z ⟨hz, le_rfl⟩
  rw [jnorm_congr (h.form hz), add_mul]
  refine (jnorm_add ((b.contDiffAt _ hz).clm_apply cw)
    (h.reading_profile.cd.contDiffAt.of_le (by decide))).trans (add_le_add ?_ ?_)
  · refine (jnorm_clm_apply (b.contDiffAt _ hz) cw).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (b.bound _ hz) (by positivity))
      (hw'.bound _ ⟨hz, le_rfl⟩) (jnorm_nonneg ..) (by positivity)
  · exact pushCost w z d hd (fun _ hy le =>
      (norm_fst_le _).trans (hw.norm_le ⟨hy, le⟩))

end Warp

section

/-! ## Clearing modes -/

def past (T : ℝ) : Set X := {z | z 0 < T}

theorem open_past {T} : IsOpen (past T) := isOpen_lt (continuous_apply _) continuous_const

theorem closure_past {T} (ht : z ∈ past T) (hz : z ∈ chamber) :
    z ∈ closure (interior (past T ∩ chamber)) := by
  rw [interior_inter, open_past.interior_eq]
  exact open_past.inter_closure (by exact ⟨ht, closure_sp_ki hz⟩)

/-- An ancient mode of the linearized wave equation with support margin. -/
structure Pulse (s : Scene) (u w : U) : Prop where
  ball : ∃ L, CBall 5000 (past 0) w.uncurry L
  rim (z : X) : z ∈ past 0 → R z ∈ Ioo 0.127 0.14 → w.uncurry z = 0
  sol : EqOn (s.dF u w).uncurry 0 (past 0 ∩ chamber)

-- Version of the past uniqueness hypothesis adapted to the open time domain.

def Still (s : Scene) (u : U) : Prop :=
  ∀ a (w : Ground X) (T B : ℝ), CBall 100 (past T ∩ chamber) w.uncurry B →
    (∀ z : X, z ∈ past T → R z ∈ Icc 0.128 0.133 → w.uncurry z = 0) →
    EqOn (s.aux a u w).uncurry 0 (past T ∩ chamber) →
    ∃ t ≤ T, EqOn w.uncurry 0 (past t ∩ chamber)

variable {w : U}

theorem Pulse.constraints [WardAPI] [GeometryAPI]
    (pw : Pulse s u w) (h : Warp s c u P) (hs : Still s u) :
    ∃ T ≤ 0, EqOn (s.dC u w).uncurry 0 (past T ∩ chamber) := by
  obtain ⟨L, b⟩ := pw.ball
  have cv z (ht : z ∈ past 0) := (b.contDiffAt z ht).of_le (by decide : (201 : ℕ∞ω) ≤ _)
  obtain ⟨C, c, cost⟩ := h.cost
  refine hs .c _ 0 (C*L) ⟨mul_nonneg c b.nonneg,
    fun _ hz => (h.constraint_cd hz.2 (cv _ hz.1)).of_le (by decide), ?_⟩ ?_ ?_
  · intro z hz
    apply cost _ _ _ b.nonneg hz.2
    rw [Ground.uncurry_j1]
    exact ball_j1 ((b.lower (by decide)).restrict fun _ hy => lt_of_le_of_lt hy.2 hz.1)
  · intro z ht hz
    have bx : sp z ∈ cube :=
      Metric.mem_closedBall.mp (mem_closedBall_zero_iff.mpr
        ((norm_le_rad _).trans (hz.2.trans (by norm_num))))
    have van : w.uncurry =ᶠ[𝓝 z] 0 := by
      have hz' : R z ∈ Ioo 0.127 0.14 :=
        ⟨lt_of_lt_of_le (by norm_num) hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩
      filter_upwards [open_past.mem_nhds ht,
        continuous_R.continuousAt (isOpen_Ioo.mem_nhds hz')] with y hyv hyr
        using pw.rim _ hyv hyr
    have jet : w.j1.uncurry z = 0 := by
      rw [Ground.uncurry_j1, WJ.j1_congr van]
      exact jet_zero
    rw [(h.form (v := w) hz.2).eq_of_nhds, jet, Prod.mk_zero_zero, map_zero, zero_add]
    have sub : footprint (Warp.reading s w) ⊆ s.setup.senders :=
      footprint_push s.setup.sendX_subset
    by_contra ne
    have lt : R z < 0.120 := h.locus (.inr (sub ⟨subset_tsupport _ ne, bx⟩))
    exact not_le_of_gt (lt.trans (by norm_num)) hz.1
  · rintro z ⟨ht, hz⟩
    refine (Aux.N_eq_zero .c (h.good hz)).mp ?_
    change (NC u _).uncurry z = 0
    rw [h.divergence (f := 0) inter_subset_right ⟨ht, hz⟩ (closure_past ht hz)
      (fun _ hy => cv _ hy.1) contDiffAt_const, rip_zero]
    intro y hy
    exact (NE_eq_zero (h.good hy.2)).mpr (pw.sol hy)

theorem Pulse.vac [WardAPI] [GeometryAPI] (pw : Pulse s u w) (h : Warp s c u P)
    (hs : Still s u) :
    ∃ T ≤ 0, EqOn (dWeft c u w) 0 (past T ∩ chamber) := by
  obtain ⟨T, t, van⟩ := pw.constraints h hs
  obtain ⟨C, -, cost⟩ := h.stress_cost
  obtain ⟨_, b⟩ := pw.ball
  have sub : past T ⊆ past 0 := fun _ ht => lt_of_lt_of_le ht t
  refine ⟨T, t, ?_⟩
  rintro z ⟨ht, hz⟩
  have zero : (s.B u (s.dC u w)).uncurry z = 0 := by
    apply norm_le_zero_iff.mp
    rw [← mul_zero C]
    refine cost _ _ _ le_rfl hz ?_
    intro y hy le
    have ty : y ∈ past T := lt_of_le_of_lt le ht
    have cd := h.constraint_cd hy ((b.contDiffAt _ (sub ty)).of_le (by decide))
    rw [Ground.uncurry_j1, j1_closure (cd.of_le (by decide)) contDiffAt_const
      (closure_past ty hy) van]
    exact norm_le_zero_iff.mpr jet_zero
  have e := (NE_eq_zero (h.good hz)).mpr (pw.sol ⟨sub ht, hz⟩)
  rw [h.ward hz ((b.contDiffAt _ (sub ht)).of_le (by decide)), zero, add_zero] at e
  exact e

variable {r : ℝ}
variable [WardAPI] [GeometryAPI] [CovarianceAPI] [Weak.API] [Coord.KillingAPI]

/-- The mode is pure gauge on a shorter past. To apply the return
argument, shift it by whole periods into the part on which we have
cleared the constraint. -/
theorem Pulse.generator (pw : Pulse s (back u) w) (h : Warp s .e (back u) P)
    (hs : Still s (back u)) (a : Air P r u) (test : Test P r u) :
    ∃ (T B : ℝ) (y : Ground X), CBall 100 (past T ∩ chamber) y.uncurry B ∧
      (∀ z ∈ past T, R z ∈ Icc 0.128 0.133 → y.uncurry z = 0) ∧
      (∀ z ∈ past T, R z < r → w.uncurry z = drape .e (back u) y z) := by
  obtain ⟨T, t, van⟩ := pw.vac h hs
  obtain ⟨L, b⟩ := pw.ball
  obtain ⟨n, hn⟩ := exists_nat_gt ((-T)/P)
  let d := n • P
  have hd : -d ≤ T := neg_le.mp (by simpa [d] using (div_lt_iff₀ a.pos).mp hn |>.le)
  have per : Function.Periodic (back u) d := h.per.nsmul n
  have mode : Mode u (earlier P w n) L := by
    have sub {z : X} (hz : z 0 < 0) : z + tx (-d) 0 ∈ past T := by
      change (_ : X) 0 < T
      rw [Pi.add_apply, tx_zero]
      linarith
    constructor
    · rw [← funext (earlier_uncurry P w n)]
      exact (b.comp_add_right _).restrict (fun _ hz => lt_of_lt_of_le (sub hz) t)
    · intro z hz hr
      rw [← earlier_uncurry]
      exact pw.rim _ (lt_of_lt_of_le (sub hz) t) (by simpa [R, sp_add] using hr)
    · intro z hz hr
      rw [← dWeft_shift _ per.neg (du := w) (dv := earlier P w n) (fun _ => rfl)
        (h.good hr)]
      exact van ⟨sub hz, show sp _ ∈ ki from by simpa [sp_add] using hr⟩
  obtain ⟨y, B, ball, rim, eq⟩ := Ir.pure a test mode a.room.1
  let y' : Ground X := fun t => y (t + d)
  have ey := Mantle.uncurry_shift (w := y) (w' := y') (P := d) (fun _ => rfl)
  have le {z} (hz : z ∈ past (-(2*P)-d)) : (z + tx d 0 : X) 0 ≤ -(2*P) := by
    rw [Pi.add_apply, tx_zero]
    exact (lt_sub_iff_add_lt.mp hz).le
  have rad' z : R (z + tx d 0) = R z := by simp [R, sp_add]
  refine ⟨_, B, y', ?_, fun z hz hr => (ey z).symm.trans (rim _ (le hz)
    (by rw [rad']; exact ⟨lt_of_lt_of_le (by norm_num) hr.1, a.through hr.2⟩)), ?_⟩
  · rw [← funext ey]
    exact (ball.comp_add_right _).restrict fun _ hz =>
      ⟨le hz.1, by rw [rad']; exact hz.2⟩
  · intro z hz hr
    have ew (t) : earlier P w n (t + d) = w t := by
      rw [earlier, show n • P = d from rfl, add_neg_cancel_right]
    rw [← drape_shift _ per (a := y) (b := y') (fun _ => rfl),
      ← Mantle.uncurry_shift ew]
    exact eq _ (le hz) (by rwa [rad'])

/-- Apply past uniqueness to the gauge generator. -/
theorem Pulse.zero (pw : Pulse s (back u) w) (h : Warp s .e (back u) P)
    (hs : Still s (back u)) (a : Air P r u) (test : Test P r u) :
    ∃ T ≤ 0, EqOn w.uncurry 0 (past T ∩ chamber) := by
  obtain ⟨U', hu, van⟩ := pw.constraints h hs
  obtain ⟨T, B, y, b, rim, eq⟩ := pw.generator h hs a test
  let S := min U' (T - s.setup.span)
  have st : S ≤ T := (min_le_right ..).trans (sub_le_self _ h.shape.span_pos.le)
  have sub : past S ⊆ past T := fun _ ht => lt_of_lt_of_le ht st
  have sol : EqOn (s.aux .x (back u) y).uncurry 0 (past S ∩ chamber) := by
    let v := Ground.curry (drape .e (back u) y)
    have e {z} (ht : z ∈ past T) (hz : R z < r) :
        w.uncurry z = v.uncurry z := by
      rw [eq _ ht hz]; simp [v]
    rintro z ⟨ht, hz⟩
    have jet : w.j1.uncurry z = v.j1.uncurry z := by
      rw [Ground.uncurry_j1, Ground.uncurry_j1]
      refine WJ.j1_congr ?_
      filter_upwards [open_past.mem_nhds (sub ht),
        continuous_R.continuousAt (Iio_mem_nhds (a.through hz))] with _ hp hr using e hp hr
    have sig : (Warp.reading s w).uncurry z = (Warp.reading s v).uncurry z := by
      let n := slabNo s.setup.span (z 0)
      have he : s.setup.readX w n = s.setup.readX v n := by
        apply s.setup.readX_congr
        intro p hp
        refine e ?_ (a.through (h.sensors hp.2))
        have ht' : z 0 + s.setup.span < T :=
          lt_sub_iff_add_lt.mp (lt_of_lt_of_le ht (min_le_right ..))
        exact lt_of_le_of_lt hp.1.1.2
          ((add_le_add (slabNo_le h.shape.span_pos (z 0)) (half_lt_self h.shape.span_pos).le).trans_lt ht')
      unfold Warp.reading Ground.uncurry push
      rw [he]
    refine (Aux.N_eq_zero .x (h.good hz)).mp ?_
    have cd := b.contDiffAt z ⟨sub ht, hz⟩
    rw [(h.desk hz).aux_x' (cd.of_le (by decide)) (h.fit_jet hz)
      (fun _ hx => h.desk (h.sensors hx))]
    change (s.dC (back u) v).uncurry z = 0
    rw [(h.form hz).eq_of_nhds, ← jet, ← sig, ← (h.form hz).eq_of_nhds]
    exact van ⟨show z 0 < U' from lt_of_lt_of_le ht (min_le_left ..), hz⟩
  obtain ⟨t, ts, zero⟩ := hs .x y S B
    (b.restrict fun _ hz => ⟨sub hz.1, hz.2⟩) (fun _ ht => rim _ (sub ht)) sol
  refine ⟨t, ts.trans ((min_le_left ..).trans hu), ?_⟩
  rintro z ⟨ht, hz⟩
  have ht' := sub (lt_of_lt_of_le ht ts)
  have cd := h.profile.cd.contDiffAt (x := z) |>.of_le (by decide : (1 : ℕ∞ω) ≤ _)
  rw [eq _ ht' (a.through hz),
    drape_congr _ (closure_past ht hz) cd cd (fun _ _ => rfl)
      ((b.contDiffAt _ ⟨ht', hz⟩).of_le (by decide))
      (b := 0) contDiffAt_const zero, drape_zero]
  rfl

open Ground in
theorem guard {θ : Turf} {i : Ha.Setup} (h : Warp (i.expand 0) .e (back u) P)
    (hs : Still (i.expand 0) (back u)) (a : Air P r u) (test : Test P r u)
    (d : (i.expand 0).Damped P (back u) ki)
    (hz : ∃ ν < (1.1 : ℝ)/θ.S, Gear.Zephyr P ν (met (back u)) ki) :
    GuardR θ i (back u) P := by
  refine ⟨d, hz, ?_⟩
  rintro w hw ⟨B, b⟩ - supp eqn
  have b' : Iso (5000+1) (Iio 0) w B := Iso_of_le (Iso_mono b Iio_subset_Iic_self) (by decide)
  have pulse : Pulse (i.expand 0) (back u) w := by
    refine ⟨⟨B, Iso_valid.nonneg b', ?_, fun z hz => Iso_jnorm b' isOpen_Iio hz⟩, ?_,
      fun z h => eqn _ (show z 0 < 0 from h.1).le _ h.2⟩
    · intro z hz
      simpa using Iso_class b' isOpen_Iio (z 0) hz (sp z)
    · intro z ht hr
      have bx : sp z ∈ cube := mem_closedBall_zero_iff.mpr
        ((norm_le_rad _).trans (hr.2.le.trans (by norm_num)))
      refine supp _ (show z 0 < 0 from ht).le _ (fun hc => not_le_of_gt hr.1 ?_)
      exact (mem_copies (fun _ hy => ((norm_le_rad _).trans hy).trans_lt (by norm_num)) bx).mp hc
  obtain ⟨T, tn, van⟩ := pulse.zero h hs a test
  have lt : T-1 < T := sub_lt_self _ zero_lt_one
  refine ⟨_, lt.le.trans tn, ?_⟩
  intro t ht
  have tt := ht.trans_lt lt
  have tv := tt.le.trans tn
  funext x
  by_cases hc : x ∈ copies {x | rad x ≤ 0.127}
  · obtain ⟨k, hk⟩ := hc
    rw [← hw t tv x k, ← Ground.uncurry_tx w]
    apply van
    refine ⟨?_, ?_⟩
    · simpa [past] using tt
    · rw [chamber, Set.mem_preimage, sp_tx]
      exact le_trans (a := rad _) (b := 0.127) hk (by norm_num : (0.127 : ℝ) ≤ 0.133)
  · exact supp t tv x hc

end

/-! ## Forward estimates -/

variable {r : ℝ}

private theorem tend_div {f : X → G} {fn : ℕ → X → G} {g : X → G}
    (cg : ContDiffAt ℝ 101 g z) (det : (mat (g z)).det ≠ 0)
    (t : TendsCAt 101 atTop fn f z) :
    TendsCAt 100 atTop (fun n => Weak.D g (fn n)) (Weak.D g f) z := by
  let p (a : X →L[ℝ] G) := fun i => a (Pi.single i 1)
  have cp : ContDiff ℝ 100 p :=
    contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const
  have jet : TendsCAt 100 atTop (fun n => WJ.j1 (fn n)) (WJ.j1 f) z :=
    (t.of_le (by decide)).prodMk
      ((t.fderiv_right (by decide)).andThen cp.contDiffAt.tendsCAt)
  have jg := WJ.j1_cd cg (by decide : (100 : ℕ∞ω)+1 ≤ _)
  have cd := dvg_cd (n := (100 : ℕ∞ω)) (x := (WJ.j1 g z, WJ.j1 f z))
    contDiffAt_fst contDiffAt_snd det
  exact (jg.tendsCAt.prodMk jet).andThen cd.tendsCAt

/-- Convert a test stress density `g` to an approximate wave forcing.
Use smooth approximation in case the smoothness required by the solution
theorem exceeds that of the background (so that multiplying by the
inverse normalizer does not directly give sufficiently regular data). -/
private theorem drive (a : Air P r u) {g : X → G} (cg : ContDiff ℝ ∞ g)
    (inside : Weak.Inside (window P r) g) {d : ℝ} (hd : 0 < d)
    (bound : ∀ z ∈ window P r ∩ chamber,
      jnorm 500 (Weak.D (gland .i u) g) z ≤ d) :
    ∃ f : U, ContDiff ℝ ∞ f.uncurry ∧
      Function.support f.uncurry ⊆ window P r ∧
      (∀ z ∈ chamber, ‖g z - (NE u f).uncurry z‖ ≤ d) ∧
      (∀ z ∈ chamber, jnorm 100 (rip .i u (NE u f)) z ≤ 2*d) := by
  have hk : IsCompact (tsupport g) := inside.1
  have good z (hz : z ∈ tsupport g) := a.good (inside.2 hz).2
  obtain ⟨v, cv, t, -⟩ := PDE.smoothApprox (n := 101) (a.cd.of_le (by decide))
  have ev : ∀ᶠ i in atTop, ∀ z ∈ tsupport g, Reduced.Good (v i z) :=
    hk.eventually_all fun z hz => (t z trivial).tendsto (Reduced.isOpen_good.mem_nhds (good z hz))
  let b i z := (Reduced.normE (v i z))⁻¹ *ᵥ g z
  let f i := Ground.curry (b i)
  let p (z : G × G × G) := Reduced.normE z.1 *ᵥ ((Reduced.normE z.2.1)⁻¹ *ᵥ z.2.2)
  have limit : g = fun z => p (u.uncurry z, u.uncurry z, g z) := by
    funext z
    by_cases hz : g z = 0
    · simp [p, hz]
    · exact (mv_inv (good _ (subset_tsupport _ hz)).normE_det _).symm
  have conv z (hz : z ∈ tsupport g) :
      TendsCAt 101 atTop (fun i => (NE u (f i)).uncurry) g z := by
    have gg := good _ hz
    let x := (u.uncurry z, u.uncurry z, g z)
    have snd : ContDiffAt ℝ 101 Prod.snd x := contDiffAt_snd
    have fst : ContDiffAt ℝ 101 Prod.fst x := contDiffAt_fst
    have cp : ContDiffAt ℝ 101 p x :=
      (Reduced.normE_cd fst gg).matrix_mulVec
        (((Reduced.normE_cd snd.fst gg).matrix_inv gg.normE_det).matrix_mulVec snd.snd)
    have eq (i) : (NE u (f i)).uncurry = fun y => p (u.uncurry y, v i y, g y) := by
      funext y
      simp [NE, Ground.uncurry, f, p, b, Ground.curry]
    rw [limit, funext eq]
    exact (((a.cd.of_le (by decide)).contDiffAt.tendsCAt).prodMk
      ((t z trivial).prodMk (cg.contDiffAt.of_le (by decide)).tendsCAt)).andThen cp.tendsCAt
  have sim : ∀ᶠ i in atTop, ∀ z ∈ tsupport g, ‖g z - (NE u (f i)).uncurry z‖ ≤ d :=
    hk.eventually_all fun z hz =>
      (((cg.continuous.tendsto z).comp tendsto_snd).sub (conv _ hz).tendsto).norm.eventually_le_const
        (by simpa using hd)
  have div : ∀ᶠ i in atTop, ∀ z ∈ tsupport g ∩ chamber,
      jnorm 100 (rip .i u (NE u (f i))) z ≤ 2*d := by
    refine (hk.inter_right closed_chamber).eventually_all ?_
    intro z hz
    have td := tend_div (gland_cd .i (a.cd.contDiffAt.of_le (by decide)))
      (gland_det _ (good _ hz.1)) (conv _ hz.1)
    have le := (jnorm_mono (by decide : 100 ≤ 500)).trans
      (bound _ ⟨inside.2 hz.1, hz.2⟩)
    unfold rip
    exact (td.tendsto_jnorm le_rfl).eventually_le_const (le.trans_lt (by linarith))
  obtain ⟨i, vg, sm, bd⟩ := (ev.and (sim.and div)).exists
  have bz (y) (e : g y = 0) : b i y = 0 := by simp [b, e]
  have nz (y) (e : g y = 0) : (NE u (f i)).uncurry y = 0 := by
    simp [NE, Ground.uncurry, f, Ground.curry, bz _ e]
  refine ⟨f i, ?_, ?_, ?_, ?_⟩
  · rw [show (f i).uncurry = b i by simp [f]]
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport g
    · exact ((Reduced.normE_cd (cv i).contDiffAt (vg _ hy)).matrix_inv
        (vg _ hy).normE_det).matrix_mulVec cg.contDiffAt
    · refine (contDiffAt_const (c := (0:G))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with _ hz using bz _ hz
  · rw [show (f i).uncurry = b i by simp [f]]
    exact fun y hy => inside.2 (subset_tsupport _ (fun e => hy (bz _ e)))
  · intro z _
    by_cases hz : g z = 0
    · simpa [hz, nz _ hz] using hd.le
    · exact sm _ (subset_tsupport _ hz)
  · intro z hz
    by_cases hy : z ∈ tsupport g
    · exact bd _ ⟨hy, hz⟩
    have eq : rip .i u (NE u (f i)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hy).eventuallyEq_nhds] with x hx
      rw [← rip_zero .i u x]
      unfold rip
      rw [WJ.j1_congr (g := (0 : U).uncurry) (hx.mono (fun _ => nz _))]
    rw [jnorm_congr eq, jnorm_const, norm_zero]
    positivity

def Pull (s : Scene) (u : U) (P : ℝ) : Prop :=
  ∀ f : U, ContDiff ℝ ∞ f.uncurry →
    Function.support f.uncurry ⊆ window P 0.14 →
    ∃ (v : U) (B : ℝ), CBall 201 univ v.uncurry B ∧
      (∀ z : X, z 0 ≤ P → v.uncurry z = 0) ∧
      EqOn (s.dF u v).uncurry f.uncurry chamber

theorem forward [WardAPI] [GeometryAPI] (a : Air P r u) (h : Warp s .i u P)
    (pull : Pull s u P) {C β} (kick : s.Kick u P C β) (hc : 0 < C) :
    Forward P r u := by
  obtain ⟨M, hm, cost⟩ := h.stress_cost
  refine ⟨1 + M * C * 2, by positivity, ?_⟩
  intro g cg inside d hd bound
  obtain ⟨f, cf, support, sim, bd⟩ := drive a cg inside hd bound
  have su : Function.support f.uncurry ⊆ window P 0.14 :=
    support.trans fun _ hz => ⟨hz.1, lt_of_lt_of_le hz.2 a.room.2⟩
  obtain ⟨v, B, b, early, eqn⟩ := pull f cf su
  have e : EqOn (NE u (s.dF u v)).uncurry (NE u f).uncurry chamber :=
    fun _ hz => (NE_eq (h.good hz)).mpr (eqn hz)
  have cv z := b.contDiffAt z trivial
  let w := s.dC u v
  have charge : EqOn (NC u (s.aux .c u w)).uncurry (rip .i u (NE u f)) chamber := by
    intro z hz
    refine h.divergence subset_rfl hz (closure_sp_ki hz) (fun _ _ => cv _) ?_ e
    exact (Reduced.normE_cd (a.cd.contDiffAt.of_le (by decide)) (h.good hz)).matrix_mulVec
      (cf.contDiffAt.of_le (by decide))
  have fee (z) (hz : z ∈ chamber) :
      jnorm 100 (NC u (s.aux .c u w)).uncurry z ≤ 2*d := by
    have cont := (h.charge_cd hz (cv z)).continuousAt_jnorm
    by_contra! gt
    obtain ⟨y, gty, hi⟩ := mem_closure_iff_nhds.mp (closure_sp_ki hz) _
      (cont (Ioi_mem_nhds gt))
    have ev : (NC u (s.aux .c u w)).uncurry =ᶠ[𝓝 y] (rip .i u (NE u f)) :=
      by
        filter_upwards [mem_interior_iff_mem_nhds.mp hi] with _ hy using charge hy
    change 2*d < jnorm 100 (NC u (s.aux .c u w)).uncurry y at gty
    apply not_le_of_gt gty
    rw [jnorm_congr ev]
    exact bd y (interior_subset hi)
  have small (y : X) (hy : y ∈ chamber) : ‖w.j1.uncurry y‖ ≤ C * (2*d) := by
    obtain ⟨m, mp⟩ := exists_int_lt (min P (y 0) / P)
    obtain ⟨mt, my⟩ := lt_min_iff.mp ((lt_div_iff₀ a.pos).mp mp)
    suffices init : ∀ x, rad x ≤ 0.133 → jnorm 100 w.uncurry (tx (m*P) x) ≤ 0 by
      simpa [Ground.uncurry] using kick .c w (.inr rfl) my
        (fun _ _ hz => h.constraint_cd hz (cv _)) init (.inr (fun _ _ => fee _)) _ hy
    obtain ⟨D, -, pay⟩ := h.cost
    intro x hx
    rw [← mul_zero D]
    refine pay _ _ _ le_rfl (show sp (tx _ x) ∈ ki from by simpa) ?_
    rw [Ground.uncurry_j1]
    refine ball_j1 ⟨le_rfl, fun z _ => (cv z).of_le (by decide), ?_⟩
    rintro z ⟨-, tz⟩
    rw [tx_zero] at tz
    have ev : v.uncurry =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(continuous_apply 0).continuousAt
        (Iio_mem_nhds (tz.trans_lt mt))] with _ ht using early _ (le_of_lt ht)
    rw [jnorm_congr ev, jnorm_const, norm_zero]
  refine ⟨v, ⟨B, b.lower (by decide)⟩, early, fun z hz => ?_⟩
  have sm := cost w z _ (by positivity : 0 ≤ C * (2*d)) hz (fun _ hy _ => small _ hy)
  refine (norm_sub_le_norm_sub_add_norm_sub (g z) ((NE u f).uncurry z) _).trans ?_
  have err := sim z hz
  refine (add_le_add_left err _).trans ?_
  rw [← e hz, h.ward hz ((cv _).of_le (by decide)), add_sub_cancel_left]
  exact (add_le_add_right sm _).trans (by apply le_of_eq; ring)

open Ground in
theorem pull_of_solve
    (solve : ∀ f : U, f.Per univ → ContDiff ℝ ∞ f.uncurry →
      EqOn f 0 (Iic P) → EqOn f 0 (Ici (4*P)) →
      ∃ v : U, (Iso 202 univ).mem v ∧ EqOn v 0 (Iic P) ∧
        ∀ t, EqOn (s.dF u v t) (f t) ki) :
    Pull s u P := by
  intro f cf supp
  let g := Ground.curry (PDE.periodize4 f.uncurry)
  have tzero (t) (ht : t ∉ Ioo P (4*P)) : g t = 0 := by
    funext x
    by_contra e
    have := (supp (show PDE.reduce4 (tx t x) ∈ Function.support f.uncurry from e)).1
    exact ht (by simpa [PDE.reduce4] using this)
  have zero z (hz : 0.14 < ‖sp z‖) : f.uncurry z = 0 := by
    by_contra e
    exact not_le_of_gt (supp e).2 (hz.le.trans (norm_le_rad _))
  have cg : ContDiff ℝ ∞ g.uncurry := by
    rw [show g.uncurry = _ from Ground.uncurry_curry _]
    exact PDE.contDiff_periodize4 cf (by norm_num : (0.14:ℝ) < 1/2) zero
  have per : g.Per univ := PDE.perOn_periodize4 _
  obtain ⟨v, ⟨B, b⟩, early, eq⟩ := solve g per cg
    (fun t ht => tzero _ (fun h => not_le_of_gt h.1 ht))
    (fun t ht => tzero _ (fun h => not_le_of_gt h.2 ht))
  refine ⟨v, B, ⟨Iso_valid.nonneg b, ?_, fun _ _ => Iso_jnorm b isOpen_univ trivial⟩, ?_, ?_⟩
  · intro z _
    simpa using Iso_class (k := 201) b isOpen_univ (z 0) trivial (sp z)
  · intro z ht
    exact congrFun (early (x := z 0) ht) _
  · intro z hz
    change s.dF u v (z 0) (sp z) = f.uncurry z
    rw [eq _ hz]
    simp only [g, Ground.curry, tx_sp]
    exact PDE.periodize4_eq _ ((norm_le_rad _).trans_lt (lt_of_le_of_lt hz (by norm_num)))

/-! ## End-to-end -/

variable {i : Ha.Setup} {k : ℕ∞}
variable [WardAPI] [GeometryAPI] [CovarianceAPI] [Weak.API] [Coord.KillingAPI]

omit [CovarianceAPI] [Weak.API] [Coord.KillingAPI] in
/-- The duality estimate needed in `pure`, before making the reverse system. -/
theorem return_test [SiegeAPI] {θ : Turf} (hi : HallI i u k P)
    (hk : 1000000 ≤ k) (ha : ArmorI θ i u P) (valid : θ.Valid)
    (fit : ∀ t x, x ∈ ki → i.shrink.C u t x = 0)
    (sol : ∀ t x, x ∈ ki → i.shrink.F u t x = 0)
    (vac : ∀ z ∈ chamber, weft .i u z = 0) (hp : Pull i.shrink u P) :
    ∃ r, Air P r u ∧ Test P r u := by
  have lo : 3000 ≤ k := le_trans (by decide) hk
  have warp : Warp i.shrink .i u P := by
    obtain ⟨_, h, t⟩ := hi.setup.timed
    refine ⟨hi.profile.of_le lo, hi.periodic, ?_, rfl, hi.setup.periodic.shrink,
      hi.setup.supp, hi.setup.no_alloc, fun _ hz => hi.good _ _ hz,
      fun _ hz => fit _ _ hz, fun _ hz => vac _ hz, fun _ hz => sol _ _ hz⟩
    exact ⟨(hi.setup.smooth.of_le lo).shrink, ⟨_, h, t.shrink⟩, hi.setup.periodic.span_pos⟩
  have pos := hi.setup.periodic.pos
  have profile := hi.profile.of_le (show 5000 ≤ k from le_trans (by decide) hk)
  obtain ⟨r, a⟩ := air pos hi.periodic hi.good
    (Burner.ball_period profile hi.periodic pos)
    (Burner.ball_period (profile_back profile) (periodic_back hi.periodic) pos)
  obtain ⟨_, -, _, hc, _, -, kick, -⟩ := hi.kick hk ha valid
  exact ⟨r, a, test_of_forward a (forward a warp hp kick hc)⟩

/-- With reverse system and auxiliary stability, deduce stability
for the wave equation in the expanding direction. -/
theorem guard_back {θ : Turf} (a : Air P r u) (test : Test P r u)
    (profile : Profile 3000 (back u))
    (vac : ∀ z ∈ chamber, weft .e (back u) z = 0)
    (hi : i.RightI k P) (hk : 3000 ≤ k)
    (fit : ∀ t x, x ∈ ki → (i.expand 0).C (back u) t x = 0)
    (sol : ∀ t x, x ∈ ki → (i.expand 0).F (back u) t x = 0)
    (d : (i.expand 0).Damped P (back u) ki)
    (hs : Still (i.expand 0) (back u))
    (hz : ∃ ν < (1.1 : ℝ)/θ.S, Gear.Zephyr P ν (met (back u)) ki) :
    GuardR θ i (back u) P := by
  obtain ⟨_, h, t⟩ := hi.timed
  refine guard ⟨profile, periodic_back a.period, ?_, rfl, hi.periodic.expand ?_,
    hi.supp, hi.no_alloc, fun _ h => a.rev_good (a.through h),
    fun _ h => fit _ _ h, fun _ h => vac _ h, fun _ h => sol _ _ h⟩ hs a test d hz
  · exact ⟨(hi.smooth.of_le hk).expand, ⟨_, h, t.expand⟩, hi.periodic.span_pos⟩
  · exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Ir

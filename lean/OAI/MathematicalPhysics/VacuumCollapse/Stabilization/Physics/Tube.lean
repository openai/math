module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementSound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStepDomain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB.Skirmish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Classical uniqueness for wave-with-delay on a chamber

Package a compact convex disk and an inflow collar; away from
the collar the disk is past-invariant for the wave cone. On
the disk × time slab, impose equality of values and velocities
at the initial time and equality of values on the collar.
Use `Ha.Delay.unique` for the causal and delayed dependence.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Stabilization.Public _root_.Set _root_.Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology _root_.ContDiff ENat Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Domain} {T : ℝ} {z : V 4}

@[expose] public section

abbrev tube (D : Domain) (T : ℝ) := slabOn (Icc 0 T) D.disk

abbrev collar (D : Domain) (T : ℝ) :=
  tube D T ∩ {z | sp z ∈ D.blank}

abbrev edge (D : Domain) : Set (V 4) :=
  {z | z 0 = 0 ∨ sp z ∈ D.blank}

structure Disk (D : Domain) : Prop where
  compact : IsCompact D.disk
  convex : Convex ℝ D.disk
  thick : (interior D.disk).Nonempty
  blank : ∀ x ∈ D.disk, x ∈ D.blank → D.blank ∈ 𝓝 x

def Past (D : Domain) (g : V 4 → Mat 4 4) : Prop :=
  ∀ z, sp z ∈ D.disk → sp z ∉ D.blank → PDE.PastStep g (sp ⁻¹' D.disk) z

end

lemma Disk.box (h : Disk D) : IsCompact (tube D T) :=
  ((isCompact_Icc.prod h.compact).image (txCLE 3).continuous).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply _)).inter (h.compact.isClosed.preimage continuous_sp))
    fun z hz => ⟨(z 0, sp z), hz, tx_sp z⟩

namespace Disk

lemma convex_tube (h : Disk D) : Convex ℝ (tube D T) :=
  convex_slabOn (convex_Icc _ _) h.convex

lemma interior_tube (h : Disk D) (ht : 0 < T) :
    (interior (tube D T)).Nonempty :=
  let ⟨x, hx⟩ := h.thick
  let ⟨t, ht⟩ := exists_between ht
  ⟨tx t x, interior_maximal (s := tube D T)
    (fun _ hy => ⟨Ioo_subset_Icc_self hy.1, interior_subset hy.2⟩)
    (isOpen_slabOn isOpen_Ioo isOpen_interior) (tx_mem_slabOn.mpr ⟨ht, hx⟩)⟩

public lemma dense (h : Disk D) (ht : 0 < T) :
    tube D T ⊆ closure (interior (tube D T)) := by
  rw [h.convex_tube.closure_interior_eq_closure_of_nonempty_interior (h.interior_tube ht)]
  exact subset_closure

end Disk

lemma Past.step {g} (h : Past D g) (hz : z ∈ tube D T) :
    PDE.PastStep g (tube D T) z ∨ z ∈ edge D := by
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have ht := lt_of_le_of_ne hz.1.1 (Ne.symm fun e => hn (.inl e))
  exact (PDE.PastStep.times ht hz.1.2).inter (h _ hz.2 (fun e => hn (.inr e)))

public lemma Disk.depends (h : Disk D) {g} (hp : Past D g) :
    PDE.Depends g (tube D T) (edge D) :=
  .forward h.box (fun _ => hp.step)

/-! ## Recovering jets -/

variable {v w : Ground E}

lemma slice_diff (hv : v.ClassOn 1 (Icc 0 T) D.disk)
    {t} (ht : t ∈ Icc 0 T) {x} (hx : x ∈ D.disk) :
    DifferentiableAt ℝ (v t) x := by
  rw [show v t = v.uncurry ∘ tx t from funext fun _ => (uncurry_tx ..).symm]
  exact ((hv _ ht _ hx).comp _ (contDiffAt_const.tx contDiffAt_id)).differentiableAt (by decide)

lemma same_iff (h : Disk D)
    (hv : v.ClassOn 1 (Icc 0 T) D.disk) (hw : w.ClassOn 1 (Icc 0 T) D.disk)
    {t} (ht : t ∈ Icc 0 T) :
    D.Same (v.pair t) (w.pair t) ↔ EqOn (v.j1 t) (w.j1 t) D.disk := by
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    refine Prod.ext (h₁ hx) (funext fun i => ?_)
    rw [hv.grad ht hx, hw.grad ht hx]
    cases i using Fin.cases with
    | zero => exact h₂ hx
    | succ i =>
      rw [derivSlice_succ, derivSlice_succ]
      change pd _ _ _ = pd _ _ _
      rw [pd, pd, (uniqueDiffOn_convex h.convex h.thick _ hx).eq
        (slice_diff hv ht hx).hasFDerivAt.hasFDerivWithinAt
        ((slice_diff hw ht hx).hasFDerivAt.hasFDerivWithinAt.congr h₁ (h₁ hx))]
  · intro he
    refine ⟨fun _ hx => congrArg Prod.fst (he hx), fun x hx => ?_⟩
    exact (hv.grad ht hx 0).symm.trans (by rw [he hx]; exact hw.grad ht hx 0)

public lemma Disk.collar_jet (h : Disk D) (ht : 0 < T)
    (hv : v.ClassOn 1 (Icc 0 T) D.disk) (hw : w.ClassOn 1 (Icc 0 T) D.disk)
    (he : EqOn v.uncurry w.uncurry (collar D T)) :
    EqOn v.j1.uncurry w.j1.uncurry (collar D T) := by
  rw [uncurry_j1, uncurry_j1]
  intro z hz
  have e : v.uncurry =ᶠ[𝓝[tube D T] z] w.uncurry := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((continuous_sp.tendsto z) (h.blank _ hz.1.2 hz.2))]
      with y hy hb
    exact he ⟨hy, hb⟩
  refine Prod.ext (he hz) (funext fun i => ?_)
  change pd _ _ _ = pd _ _ _
  rw [pd, pd, (uniqueDiffOn_convex h.convex_tube (h.interior_tube ht) _ hz.1).eq
    ((hv.at hz.1).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
    (((hw.at hz.1).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      e (he hz))]

public lemma Disk.edge_jet (h : Disk D) (ht : 0 < T)
    (hv : v.ClassOn 1 (Icc 0 T) D.disk) (hw : w.ClassOn 1 (Icc 0 T) D.disk)
    (he : EqOn v.uncurry w.uncurry (collar D T))
    (hi : D.Same (v.pair 0) (w.pair 0)) :
    EqOn v.j1.uncurry w.j1.uncurry (tube D T ∩ edge D) := by
  rintro z ⟨hz, e|e⟩
  · exact (same_iff h hv hw hz.1).mp (by rw [e]; exact hi) hz.2
  · exact h.collar_jet ht hv hw he ⟨hz, e⟩

/-! ## Uniqueness -/

@[expose] public def Uniqueness (D : Domain) (T : ℝ) (residual : Ground E → Ground E) : Prop :=
  ∀ v w : Ground E,
  v.ClassOn 2 (Icc 0 T) D.disk → w.ClassOn 2 (Icc 0 T) D.disk →
  EqOn v.uncurry w.uncurry (collar D T) →
  D.Same (v.pair 0) (w.pair 0) →
  EqOn (residual v).uncurry (residual w).uncurry (tube D T) →
  ∀ t ∈ Icc 0 T, D.Same (v.pair t) (w.pair t)

variable {I : Type} [Fintype I] {l : Ground (LC I ℝ)} {d : Delay I}

public theorem Disk.unique [PDE.FinitePropagation]
    (h : Disk D) (ht : 0 < T)
    (hg : ∀ z ∈ tube D T, (l.uncurry z).good)
    (hl : ∀ z ∈ tube D T, ContDiffAt ℝ 1 l.uncurry z)
    (hp : Past D fun z => (l.uncurry z).a⁻¹)
    (hd : d.count ≠ 0 → 0 < d.span ∧ ∃ p > 0, d.Timed p)
    (hc : ∀ i, footprint (d.sensor i) ⊆ sp ⁻¹' D.disk) :
    Uniqueness D T (d.plus l) := by
  intro v w hv hw hb hi he
  have cv := hv.of_le (by decide : 1 ≤ 2)
  have cw := hw.of_le (by decide : 1 ≤ 2)
  have jet : EqOn v.j1.uncurry w.j1.uncurry (tube D T) := by
    refine d.unique h.box hg (fun z hz => (hl _ hz).continuousAt.continuousWithinAt)
      (fun _ hz => (hl _ hz).fst.matrix_inv (hg _ hz).1.det_ne)
      (fun h => (hd h).2) ?_ (fun _ => hv.at) (fun _ => hw.at)
      (fun _ => hp.step) he (h.edge_jet ht cv cw hb hi)
    intro _ hz i hi hn _ ht _ hx hx'
    obtain ⟨hs, _, hp, hd⟩ := hd ((Nat.zero_le _).trans_lt hi).ne'
    exact ⟨(hd.sender i).first hp (.Icc_zero hs T) hz.1 hn ht, hc i (tx_mem_footprint hx hx')⟩
  intro t ht
  refine (same_iff h cv cw ht).mpr fun x hx => ?_
  simpa only [uncurry_tx] using jet (tx_mem_slabOn.mpr ⟨ht, hx⟩)

/-! ## The two disks -/

lemma mk_disk {r : ℝ} (hr : 0 < r) (hD : D.disk = {x | rad x ≤ r})
    (hb : ∀ x ∈ D.disk, x ∈ D.blank → D.blank ∈ 𝓝 x) : Disk D := by
  refine ⟨?_, ?_, ?_, hb⟩ <;> rw [hD]
  · exact isCompact_rad_le _
  · exact convex_rad_le _
  · exact ⟨0, mem_interior_iff_mem_nhds.mpr ((continuous_rad.tendsto _) (ge_mem_nhds (by simpa)))⟩

public lemma disk_i : Disk DI :=
  mk_disk (by norm_num) rfl (fun _ _ => False.elim)

/-- Bridge from statement convention to chamber convention. -/
public lemma disk_e_eq : DE.disk = ke 0.196 := by
  ext x
  exact ⟨fun h => ⟨h, (radF_lt _).le.trans (by norm_num)⟩, And.left⟩

lemma disk_e_ball {x} : x ∈ DE.disk ↔ rad x ≤ rflip 0.123 :=
  le_radF_iff (by norm_num) (by norm_num)

lemma disk_e_cube {x} (hx : x ∈ DE.disk) : cube ∈ 𝓝 x :=
  Metric.closedBall_mem_nhds_of_mem (by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((norm_le_rad _).trans (disk_e_ball.mp hx)).trans_lt (by norm_num [rflip]))

public lemma disk_e : Disk DE :=
  mk_disk (rflip_pos (by norm_num)) (Set.ext fun _ => disk_e_ball)
    (fun _ hx hb => inter_mem (disk_e_cube hx) ((continuous_radF.tendsto _) (gt_mem_nhds hb.2)))

/-- No cone condition needed in E given the fixed collar. -/
public lemma past_e (g) : Past DE g := by
  intro z hz hb
  have h : 0.130 ≤ radF (sp z) :=
    not_lt.mp fun e => hb ⟨mem_of_mem_nhds (disk_e_cube hz), e⟩
  exact .of_mem_nhds (((continuous_radF.comp continuous_sp).tendsto z)
    (le_mem_nhds (lt_of_lt_of_le (by norm_num) h)))

public lemma blank_subset_ball : DE.blank ⊆ ballE 0.130 :=
  fun _ hx => mem_ballE.mpr (by rw [torRadF_eq hx.1]; exact hx.2)

public lemma safe_e {F : Type} [NormedAddCommGroup F] {f : V 3 → F}
    (hf : TPer f) (t r : ℝ) :
    (shopE r).Safe t f ↔ EqOn f 0 DE.blank := by
  refine ⟨fun h _ hx => h _ (blank_subset_ball hx), fun h x hx => ?_⟩
  obtain ⟨k, hk, he⟩ := torRadF_cube x
  rw [← hf x k]
  exact h ⟨hk, he ▸ mem_ballE.mp hx⟩

/-! ## Uniqueness for the physical metric linearization -/

variable {u : Ground (Ten ℝ)}

public theorem lc_cd {k : ℕ} {s : Scene} (shape : Shape (k+1) s)
    (cd : u.Class (k+2) univ) (good : Reduced.Good (u.uncurry z)) :
    ContDiffAt ℝ k (orthodox.lc s u).uncurry z := by
  have hs : ContDiffAt ℝ k (orthodox.state s u).uncurry z := by
    have e : ContDiffAt ℝ k (orthodox.env s u).uncurry z := by
      simpa using (shape.env orthodox u).cd.contDiffAt (x := z)
    exact e.prodMk
      (show ContDiffAt ℝ k u.j2.uncurry z by
        rw [uncurry_j2]
        exact WJ.j2_cd (cd.at (mem_univ _)) (by norm_cast))
  have hg : ContDiffAt ℝ ∞ Reduced.form.lin ((orthodox.state s u).uncurry z) :=
    WJ.Form.smoothAt.lin (Reduced.form_smoothAt good)
  exact (hg.of_le (WithTop.coe_le_coe.mpr le_top)).comp z hs

public theorem Disk.metric [PDE.FinitePropagation]
    (h : Disk D) (ht : 0 < T) {s : Scene} (shape : Shape 4 s)
    (cd : u.Class 3 univ)
    (good : ∀ t x, x ∈ D.disk → Reduced.Good (u t x))
    (sensors : s.sensors ⊆ sp ⁻¹' D.disk)
    (past : Past D (met u)) :
    Uniqueness D T (s.dF u) := by
  obtain ⟨_, hq, timed⟩ := shape.timed
  have lc z (hz : z ∈ tube D T) :
      ContDiffAt ℝ 1 (orthodox.lc s u).uncurry z := by
    simpa using lc_cd (k := 1) (z := z) (shape.of_le (by decide)) cd (good _ _ hz.2)
  intro v w hv hw he hi eq
  refine h.unique (d := orthodox.delay s u) (l := orthodox.lc s u) ht
    (fun _ hz => Reduced.form_good (good _ _ hz.2))
    lc
    (fun _ hz hb => PB.psym_past rfl (good _ _ hz) (past _ hz hb))
    (fun _ => ⟨shape.span_pos, _, hq, Duty.delay_timed _ timed shape.span_pos hq⟩)
    (fun i => (Duty.delay_sensor_subset _ _ i).trans sensors)
    v w hv hw he hi ?_
  intro z hz
  have e v : (s.dF u v).uncurry z =
      ((orthodox.delay s u).plus (orthodox.lc s u) v).uncurry z :=
    Doctrine.deval_split _ (Reduced.form_smoothAt (good _ _ hz.2))
  rw [← e, ← e]
  exact eq hz

variable {j : ℕ∞} {P : ℝ} {e : Setup}

public lemma subset_i : DI.disk ⊆ DI.full :=
  fun x hx => (show rad x ≤ 0.130 from hx).trans (by norm_num)

public lemma sensors_i (h : HallI e u j P) :
    e.sensors ⊆ sp ⁻¹' DI.disk := by
  intro z hz
  exact (show rad (sp z) < 0.120 from h.setup.supp (.inl hz)).le.trans (by norm_num)

public lemma past_i (h : HallI e u j P) : Past DI (met u) := by
  intro z hz _
  refine PDE.PastStep.sublevel (f := fun y => rad (sp y)) hz
    (continuous_rad.comp continuous_sp).continuousAt ?_
  intro eq
  have d : DifferentiableAt ℝ sp z := (txCLE 3).symm.differentiableAt.snd
  refine ⟨(differentiableAt_rad (rad_pos_iff.mp (by rw [eq]; norm_num))).comp z d, ?_⟩
  have hg : Sliced (met u z) := (Reduced.sliced_decode _).mpr (h.good _ _ (subset_i hz))
  intro v h₀ hv
  rw [← grad_dot]
  exact h.out z (by rw [eq]; constructor <;> norm_num) v
    (hg.good.causal_of_time ⟨hv, h₀⟩) (hg.good.ne_zero ⟨hv, h₀⟩)

public theorem metric_i [PDE.FinitePropagation]
    (h : HallI e u j P) (hj : 4 ≤ j) (ht : 0 < T) :
    Uniqueness DI T (e.shrink.dF u) :=
  disk_i.metric ht ((PB.stationI h).shape.of_le hj)
    (fun _ _ _ => (h.profile.of_le hj).cd.contDiffAt.of_le (by decide))
    (fun _ _ hx => h.good _ _ (subset_i hx))
    (by rw [Setup.shrink_sensors]; exact sensors_i h)
    (past_i h)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics

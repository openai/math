module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Therm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.TransportAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.HeatProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics.Tube
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB.Skirmish
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Physical stations: proofs

Supplies `Physics.API`. For classical uniqueness in the
two chamber domains see also `Physics.Tube`.

## Constraint propagation on each chamber

Given a classical solution on the finite tube, non-linear or linearized,
derive a wave equation with delay for its constraint. As for entire
solutions (cf. `Ha.PB.Palace`), use Ward identities and Bianchi
on a set with dense interior; here the send windows matter for clearing
the correction since we localize in time. Apply classical uniqueness
with zero initial constraint data and agreement on the inflow collar.
This propagates both the constraint and the physical equation.

The auxiliary uniqueness argument also applies directly to the other
auxiliary equation; both will be used in stating exponential stability.

We also supply these reference properties on each chamber, and the
vacuum/constraint clearing results needed when making the branch.

## From canonical chambers to Cauchy evolution

We present the one-period spectral conclusions for solutions with
data on the disk. Use the shop problem:
* I: first cut to a *larger* disk, using a fixed stencil to fill outside;
* E: data supported away from inflow, so no change.

For estimates on the whole Cauchy scale, the regular core here
is level 32. Below it we use the `Low` estimates; above it we
use that the splitting on the core agrees with the splitting at
high levels. Strict stability (for depleted spectra, or for
index-zero actions at a negative cut) follows directly from
block power estimates.

`Model` relates a spectral station's shop and equation to a
physical domain and equation; `Matches` encodes a solver extension
correct on core data.
-/

set_option autoImplicit false

noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Stabilization.Public Set Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff ENat Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Propagation -/

section

/-- Spatial and sensor geometry, regularity. Delay does not send
to the collar, so there the constraint is local. -/
structure Plan (D : Domain) (c : Cyl.Ch) (s : Scene) : Prop where
  disk : Disk D
  shape : Shape 4 s
  paint : s.paint = Paint.basic c.sgn
  off : s.setup.na = 0
  sensors : s.setup.sensors ⊆ sp ⁻¹' D.disk
  outside : ∀ z, sp z ∈ D.blank → sp z ∈ cube ∧ z ∉ s.senders

def AuxPast (D : Domain) (s : Scene) (u : Ground (Ten ℝ)) : Prop :=
  ∀ a, Past D (fun z => ((s.auxLC a u).uncurry z).a⁻¹)

/-- The solved background on the disk. -/
structure Reference (D : Domain) (c : Cyl.Ch) (s : Scene) (u : Ground (Ten ℝ)) : Prop
    extends Plan D c s where
  subset : D.disk ⊆ D.full
  cd : u.Class 3 univ
  good : ∀ t x, x ∈ D.full → Reduced.Good (u t x)
  vacuum : ∀ z, sp z ∈ D.full → weft c u z = 0
  solves : ∀ t x, x ∈ D.full → s.C u t x = 0 ∧ s.F u t x = 0
  past : AuxPast D s u

structure Segment (D : Domain) (c : Cyl.Ch) (s : Scene) (u : Ground (Ten ℝ)) (T : ℝ) : Prop
    extends Plan D c s where
  pos : 0 < T
  cd : u.Class 3 (Icc 0 T)
  good : ∀ z ∈ tube D T, Reduced.Good (u.uncurry z)
  solves : EqOn (s.F u).uncurry 0 (tube D T)
  past : AuxPast D s u

variable {D : Domain} {c : Cyl.Ch} {s : Scene} {u v : Ground (Ten ℝ)} {T : ℝ} {z : V 4}

lemma zero_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : V 4) :
    (0 : Ground E).j1.uncurry z = 0 :=
  Prod.ext rfl (funext fun _ => pd_zero)

/-! ## Collar -/

lemma Plan.C_congr (h : Plan D c s) (hz : sp z ∈ D.blank)
    (he : v.j1.uncurry z = u.j1.uncurry z) :
    (s.C v).uncurry z = (s.C u).uncurry z := by
  obtain ⟨hc, hb⟩ := h.outside _ hz
  exact congrArg Reduced.C (Prod.ext
    ((orthodox.env_outside v hc hb).trans (orthodox.env_outside u hc hb).symm).eq_of_nhds he)

lemma Plan.dC_zero (h : Plan D c s) (hz : sp z ∈ D.blank)
    (he : v.j1.uncurry z = 0) :
    (s.dC u v).uncurry z = 0 := by
  obtain ⟨hc, hb⟩ := h.outside _ hz
  have E : (orthodox.denvξ s u v 0).uncurry z = 0 := by
    by_contra hn
    exact hb (orthodox.denvξ_subset _ _ _ _ (mem_footprint hc hn))
  change fderiv ℝ Reduced.C _ ((orthodox.denvξ s u v 0).uncurry z, v.j1.uncurry z) = 0
  rw [E, he]
  exact map_zero _

/-! ## The constraint principle -/

namespace Segment

variable {w : Ground (Vec ℝ)} (h : Segment D c s u T)
include h

lemma desk (hz : z ∈ tube D T) : s.Desk c u z :=
  ⟨h.shape, h.paint, h.cd.at hz.1, h.good _ hz⟩

lemma constraint (hz : z ∈ tube D T) :
    ContDiffAt ℝ 2 (s.C u).uncurry z :=
  PB.C_cd (l := 2) (h.shape.of_le (by decide)) (h.cd.at hz.1) (h.good _ hz)

lemma unique [PDE.FinitePropagation] (a : Aux) :
    Uniqueness D T (s.aux a u) := by
  obtain ⟨_, hp, ht⟩ := h.shape.timed
  exact h.disk.unique (l := s.auxLC a u) (d := s.auxDelay a u) h.pos
    (fun _ hz => by cases a <;> exact (h.good _ hz).goodA)
    (fun _ hz => a.wave_cd (PB.auxState_cd (l := 1) (h.shape.of_le (by decide))
      ((h.cd.at hz.1).of_le (by decide))) (h.good _ hz))
    (h.past a) (fun _ =>
      ⟨by cases a <;> exact h.shape.span_pos, _, hp, a.delay_timed ht.setup h.shape.span_pos hp⟩)
    (fun _ => a.sensors.trans h.sensors)

lemma same_jet (hz : z ∈ tube D T) (hw : ContDiffAt ℝ 2 w.uncurry z)
    (he : EqOn w.uncurry 0 (tube D T)) :
    w.j1.uncurry z = (0 : Ground (Vec ℝ)).j1.uncurry z := by
  rw [uncurry_j1, uncurry_j1]
  exact j1_closure (hw.of_le (by decide)) contDiffAt_const (h.disk.dense h.pos hz) he

lemma B_clear (hz : z ∈ tube D T) (hw : ContDiffAt ℝ 2 w.uncurry z)
    (he : EqOn w.uncurry 0 (tube D T)) :
    (s.B u w).uncurry z = 0 := by
  obtain ⟨_, hp, ht⟩ := h.shape.timed
  refine Eq.trans (b := (s.B u 0).uncurry z) ?_ (by rw [Scene.B_zero]; rfl)
  have j := h.same_jet hz hw he
  unfold Ground.uncurry at j
  simp only [Scene.B_eq, Scene.localB, Scene.pushC, push, Ground.uncurry, Pi.add_apply, j]
  refine congrArg (_ + ·) (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  by_cases ha : s.setup.sendC i (z 0) (sp z) = 0
  · rw [ha, smul_zero, smul_zero]
  congr 1
  apply sample_dot_congr
  exact fun _ hy hs => he
    ⟨(ht.setup.sendC i).first hp (.Icc_zero h.shape.span_pos T) hz.1 ha hy.1,
      h.sensors (s.setup.recvC_subset i hs)⟩

variable [PDE.FinitePropagation] [WardAPI]

lemma propagate {f : V 4 → Ten ℝ}
    (hw : ∀ z ∈ tube D T, ContDiffAt ℝ 2 w.uncurry z)
    (he : ∀ z ∈ tube D T, 0 = f z + (s.B u w).uncurry z)
    (hb : ∀ g : Ground (Ten ℝ), EqOn f g.uncurry (tube D T) →
      ∀ z ∈ tube D T, ContDiffAt ℝ 1 g.uncurry z → rip c u g z = 0)
    (hc : EqOn w.uncurry 0 (collar D T)) (hi : D.Same (w.pair 0) 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ D.disk, w t x = 0 ∧ f (tx t x) = 0 := by
  have eq : EqOn f (uncurry ((-1 : ℝ) • s.B u w)) (tube D T) := by
    rw [neg_one_smul]
    exact fun _ hz => eq_neg_of_add_eq_zero_left (he _ hz).symm
  have wave : EqOn (s.aux .c u w).uncurry (s.aux .c u 0).uncurry (tube D T) := by
    intro z hz
    obtain ⟨_, hp, ht⟩ := h.shape.timed
    have cd := Scene.B_cd (k := 1) (h.shape.of_le (by decide)).smooth.setup
      h.shape.span_pos ⟨_, hp, ht.setup⟩
      ((h.shape.of_le (by decide)).env (k := 1) ..).cd.contDiffAt
      ((h.cd.at hz.1).of_le (by decide)) (h.good _ hz) (hw _ hz)
    have bi := hb _ eq _ hz (cd.const_smul (-1 : ℝ))
    rw [rip_smul, neg_one_smul, neg_eq_zero] at bi
    apply (Aux.c.N_eq (h.good _ hz)).mp
    rw [(h.desk hz).aux_c (hw _ hz), bi,
      (h.desk hz).aux_c (w := 0) contDiffAt_const, Scene.B_zero, rip_zero]
  have same := h.unique .c w 0 (fun _ ht _ hx => hw _ (tx_mem_slabOn.mpr ⟨ht, hx⟩))
    Class.zero.onSpace hc (by rw [pair_zero]; exact hi) wave
  have zero : EqOn w.uncurry 0 (tube D T) := fun _ hz => (same _ hz.1).1 hz.2
  intro t ht x hx
  have hz := tx_mem_slabOn.mpr ⟨ht, hx⟩
  exact ⟨(same _ ht).1 hx,
    by simpa only [h.B_clear hz (hw _ hz) zero, add_zero] using (he _ hz).symm⟩

end Segment

namespace Reference

lemma segment (h : Reference D c s u) (ht : 0 < T) : Segment D c s u T :=
  ⟨h.toPlan, ht, h.cd.mono (subset_univ _),
    fun _ hz => h.good _ _ (h.subset hz.2), fun _ hz => (h.solves _ _ (h.subset hz.2)).2, h.past⟩

lemma unique [PDE.FinitePropagation] (h : Reference D c s u)
    (ht : 0 < T) (a : Aux) :
    Uniqueness D T (s.aux a u) :=
  (h.segment ht).unique a

variable [PDE.FinitePropagation] [WardAPI] [GeometryAPI]

theorem linear (h : Reference D c s u) : Propagates D c s u := by
  intro T ht v hv hb hf hi
  have hs := h.segment ht
  refine hs.propagate (fun _ hz => PB.dC_cd (l := 2) (h.shape.of_le (by decide))
    (hs.cd.at hz.1) (hs.good _ hz) (hv.at hz.1)) ?_
    (fun _ he _ hz hg => dWeft_bianchi (h.disk.dense ht hz) (hs.cd.at hz.1)
      (hv.at hz.1) (hs.good _ hz) hg (h.vacuum _ (h.subset hz.2)) he) ?_ hi
  · intro z hz
    have j := hs.same_jet hz (hs.constraint hz) (fun _ hz => (h.solves _ _ (h.subset hz.2)).1)
    have e := (hs.desk hz).dward ((hv.at hz.1).of_le (by decide)) 0
      (j.trans (zero_jet z)) (hs.solves hz) (fun _ hz => (h.solves _ _ (h.subset (h.sensors hz))).1)
    rw [(NE_eq_zero (f := s.dFξ u v 0) (hs.good _ hz)).mpr (hf _ hz.1 _ hz.2),
      Scene.alloc_eq_zero h.off] at e
    exact e.trans (sub_zero _)
  · intro z hz
    have j := h.disk.collar_jet ht (hv.of_le (by decide)).onSpace Class.zero.onSpace
      (fun _ hz => hb _ hz.1.1 hz.2) hz
    exact h.dC_zero hz.2 (j.trans (zero_jet z))

theorem nonlinear {e : Setup} (h : Reference DE .e (e.expand 0) u) :
    NLPropagates e u := by
  intro T ht v hsol hv hi
  have cu := h.cd.mono (subset_univ (Icc 0 T))
  have hs : Segment DE .e (e.expand 0) (u+v) T :=
    ⟨h.toPlan, ht, cu.add hv, fun _ hz => hsol.good _ hz.1 _ hz.2,
      fun _ hz => hsol.solves _ hz.1 _ hz.2, fun _ => past_e _⟩
  refine hs.propagate (fun _ => hs.constraint) ?_
    (fun _ he _ hz hg => weft_bianchi (h.disk.dense ht hz)
      (hs.cd.at hz.1) (hs.good _ hz) hg he) ?_ hi
  · intro z hz
    have eq := (hs.desk hz).ward
    rw [(NE_eq_zero (f := (e.expand 0).F (u+v)) (hs.good _ hz)).mpr (hs.solves hz),
      Scene.alloc_eq_zero h.off] at eq
    exact eq.trans (sub_zero _)
  · intro z hz
    have j := h.disk.collar_jet ht (hs.cd.of_le (by decide)).onSpace
      (cu.of_le (by decide)).onSpace
      (fun _ hz => add_eq_left.mpr (hsol.blank _ hz.1.1 hz.2)) hz
    exact (h.C_congr hz.2 j).trans (h.solves _ _ hz.1.2).1

end Reference

/-! ## Reference backgrounds and constraint clearing -/

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {e : Setup}

theorem reference_i [BarrierAPI] [PanelAPI] {j : ℕ∞}
    (h : HallI e u j P) (hj : 1000000 ≤ j) (ha : ArmorI θ e u P)
    (hf : ∀ t x, x ∈ ki → e.shrink.F u t x = 0) :
    Reference DI .i e.shrink u := by
  obtain ⟨hc, hv⟩ := h.clear hj ha.stable hf
  have lo : 4 ≤ j := le_trans (by decide) hj
  refine ⟨⟨disk_i, (PB.stationI h).shape.of_le lo, rfl, h.setup.no_alloc,
    sensors_i h, fun _ => False.elim⟩,
    subset_i, fun _ _ _ => (h.profile.of_le lo).cd.contDiffAt.of_le (by decide),
    h.good, hv, fun _ _ hx => ⟨hc _ _ hx, hf _ _ hx⟩, ?_⟩
  intro a z hz hb
  exact PB.psym_past (by cases a <;> rfl) (h.good _ _ (subset_i hz)) (past_i h z hz hb)

lemma full_e_eq : DE.full = East.core := disk_e_eq

namespace E

variable (h : East.Base θ γ P k e u)
include h

lemma enough : 500 ≤ (k : ℕ∞) := by
  exact_mod_cast (le_trans (by decide : 500 ≤ _) h.low)

lemma station : PB.Station (e.expand 0) u 500 P :=
  { PB.stationE h.hall with
    shape := (PB.stationE h.hall).shape.of_le (enough h)
    profile := h.hall.profile.of_le (enough h) }

lemma cls : u.Class 3 univ :=
  fun _ _ _ => (station h).profile.cd.contDiffAt.of_le (by decide)

lemma plan : Plan DE .e (e.expand 0) where
  disk := disk_e
  shape := (station h).shape.of_le (by decide)
  paint := rfl
  off := h.no_alloc
  sensors _ hz := le_trans (by norm_num) (h.hall.studio.setup.supp (.inl hz)).1.le
  outside z hz := by
    rw [Setup.expand_senders]
    exact ⟨hz.1, fun hs => hz.2.not_ge
      (le_trans (by norm_num) (h.hall.studio.setup.supp (.inr hs)).1.le)⟩

theorem solve_iff [WardAPI] (hc : (e.expand 0).C u = 0) :
    ReducedEq e u ↔ Vacuum u := by
  have eq {z} (hz : sp z ∈ East.core) :
      ((e.expand 0).F u).uncurry z = 0 ↔ weft .e u z = 0 := by
    have hd : (e.expand 0).Desk .e u z :=
      ⟨(plan h).shape, rfl, (cls h).at (mem_univ _), h.hall.studio.good _ _ hz⟩
    rw [← NE_eq_zero hd.good, hd.ward, hc, Scene.B_zero, Scene.alloc_eq_zero (plan h).off]
    change _ + 0 - 0 = _ ↔ _
    rw [add_zero, sub_zero]
  refine ⟨fun hf _ hz => (eq hz).mp (hf _ _ hz), fun hv t x hx => ?_⟩
  have hz : sp (tx t x) ∈ East.core := by simpa
  rw [← uncurry_tx ((e.expand 0).F u)]
  exact (eq hz).mpr (hv _ hz)

theorem reference [WardAPI] (hc : (e.expand 0).C u = 0) (hf : ReducedEq e u) :
    Reference DE .e (e.expand 0) u where
  toPlan := plan h
  subset := subset_rfl
  cd := cls h
  good := by rw [full_e_eq]; exact h.hall.studio.good
  vacuum := by rw [full_e_eq]; exact (solve_iff h hc).mp hf
  solves := by rw [full_e_eq, hc]; exact fun _ _ hx => ⟨rfl, hf _ _ hx⟩
  past _ := past_e _

lemma palace (hf : ReducedEq e u) :
    PB.Palace (e.expand 0) .e u East.core where
  shape := (station h).shape
  paint := rfl
  cloak := .periodic (station h).profile (station h).periodic (zero_lt_one.trans_le h.one)
  good _ := h.hall.studio.good _ _
  dense _ := closure_sp_ke (by norm_num)
  sensors z hz := disk_e_eq.subset ((plan h).sensors hz)
  eq := hf
  off := Scene.alloc_eq_zero h.no_alloc _

lemma periodic : Function.Periodic ((e.expand 0).C u) P :=
  (station h).period.Cfull orthodox (station h).periodic

lemma cloak [ClipAPI] : PB.Cloak 33 ((e.expand 0).C u) := by
  have hu := (station h).profile.of_le (by decide : 33 + 1 ≤ (500 : ℕ∞))
  have hs := (station h).shape.of_le (by decide : 33 + 1 ≤ (500 : ℕ∞))
  refine .periodic ⟨contDiff_iff_contDiffAt.mpr (fun z =>
    PB.C_cd hs hu.cd.contDiffAt (ClipAPI.safe_good (h.ready _ _ trivial))), ?_⟩
    (periodic h) (zero_lt_one.trans_le h.one)
  exact fun t x n => congrArg Reduced.C
    (Prod.ext ((hs.env orthodox u).per t x n) (hu.j1.per t x n))

end E

lemma static_e [PanelAPI] : PB.Static East.shop East.core :=
  PB.staticE ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

variable [PanelAPI] [RegAPI] [ParaPhysAPI]

lemma clear_e {w : Ground (Vec ℝ)} (hp : 0 < P)
    (ha : s.Armored u East.core East.shop) (hw : PB.Cloak 33 w)
    (per : Function.Periodic w P)
    (he : ∀ t x, x ∈ East.core → s.aux .c u w t x = 0)
    (hb : ∀ t, EqOn (w t) 0 DE.blank) :
    w = 0 := by
  have cu := hw.cls.of_le (by decide : 2 ≤ 33)
  obtain ⟨A, wave⟩ : (Wave 32 univ).mem w := by
    convert hw.wave (n := 31) using 2; norm_num
  have fits : East.shop.FitsOn univ w :=
    static_e.fits .univ cu
      (fun _ ht => ⟨_, Phase.gauge_of_le (wave.pair _ ht) (by norm_num)⟩)
      (fun _ ht => funext fun _ =>
        static_e.shop.out.eqOn_extendPhys (by norm_num) ⟨_, (wave.pair _ ht).1⟩ trivial)
      (fun _ ht => (safe_e (hw.per _ ht) _ _).mpr (hb _))
  have zero := ha .c w (cu.mono (subset_univ _)) (fun _ _ => fits _ trivial) (fun _ _ => he _)
    ⟨A, fun _ ht => Phase.gauge_valid.mono (wave.pair _ trivial)
      (le_mul_of_one_le_right wave.nonneg
        (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by norm_num) ht)))⟩
  funext t
  obtain ⟨n, hn⟩ := exists_nat_gt (t / P)
  rw [← (per.nsmul n).sub_eq, nsmul_eq_mul]
  exact zero _ (sub_nonpos.mpr ((div_lt_iff₀ hp).mp hn).le)

theorem clears [WardAPI] [GeometryAPI] [ClipAPI]
    (hv : East.Stable θ γ P k e v)
    (hc : (e.expand 0).C u = 0)
    (he : ∀ t, EqOn (v t) (u t) (ballE 0.130))
    (hf : ReducedEq e v) :
    (e.expand 0).C v = 0 := by
  have h := hv.toBase
  refine clear_e (zero_lt_one.trans_le h.one) hv.armored (E.cloak h) (E.periodic h)
    (E.palace h hf).bundle.eq ?_
  intro t x hx
  have hz : sp (tx t x) ∈ DE.blank := by simpa
  have jet : v.j1.uncurry (tx t x) = u.j1.uncurry (tx t x) := by
    rw [uncurry_j1, uncurry_j1]
    exact j1_congr (((continuous_torRadF.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds (mem_ballE.mp (blank_subset_ball hz)))).mono
      (fun _ hy => he _ (mem_ballE.mpr hy)))
  rw [← uncurry_tx ((e.expand 0).C v), (E.plan h).C_congr hz jet, hc]
  rfl

end

/-! ## Shop bridge -/

section

variable {I : Type} [Fintype I]

structure Bridge (D : Domain) (c : Shop) : Prop where
  shop : c.Good
  subset : D.disk ⊆ closure c.out
  safe {F : Type} [NormedAddCommGroup F] {f : V 3 → F} (hf : TPer f) (t : ℝ) :
    c.Safe t f ↔ EqOn f 0 D.blank

structure Model (x : Return I) (D : Domain) (residual : Ground (I → ℝ) → Ground (I → ℝ)) : Prop
    extends Bridge D x.c where
  raw (w t y) (hy : y ∈ D.disk) : x.m.raw w t y = residual w t y
  unique : Uniqueness D x.P residual

def Matches (x : Return I) (D : Domain) (s : Step (I → ℝ)) : Prop :=
  ∀ p : Phase (I → ℝ), D.Core p →
    ∀ t, s t p = Ground.trace t (x.solve (x.c.cutPair p, 0))

lemma bridge_e [PanelAPI] : Bridge DE East.shop where
  shop := static_e.shop
  subset := by rw [disk_e_eq]; exact static_e.subset
  safe hf t := safe_e hf t _

lemma bridge_i [PanelAPI] : Bridge DI shopI where
  shop := PB.staticI.shop
  subset := subset_i.trans PB.staticI.subset
  safe _ _ := ⟨fun _ _ => False.elim, fun _ _ => False.elim⟩

variable {x : Return I} {r : ℝ} {p : Phase (I → ℝ)}
  {D : Domain} {c : Shop} {f : Ground (I → ℝ) → Ground (I → ℝ)} {s : Step (I → ℝ)}

namespace Bridge

lemma core (h : Bridge D c) {t}
    (hp : (c.state 32 t).mem p) : D.Core p :=
  let ⟨⟨a, b⟩, _, l, r⟩ := Shop.state_mem.mp hp
  ⟨⟨_, l, r⟩, (h.safe l.per t).mp a.2, (h.safe r.per t).mp b.2⟩

variable [StateAPI]

lemma cut (h : Bridge D c) (hp : D.Core p) :
    (c.state 32 0).mem (c.cutPair p) :=
  let ⟨_, l, r⟩ := hp.1
  StateAPI.cut_mem h.shop (by norm_num [coreLevel]) hp.1
    ((h.safe l.per 0).mpr hp.2.1) ((h.safe r.per 0).mpr hp.2.2)

lemma agree (h : Bridge D c) (hp : D.Core p) :
    EqOn (c.cutPair p).1 p.1 (closure c.out) ∧ EqOn (c.cutPair p).2 p.2 (closure c.out) := by
  have hc := h.cut hp
  have hm := (Shop.state_mem.mp hc).2
  have eq := (StateAPI.cut_congr h.shop
    (Phase.gauge_mem_of_le hm (by norm_num))
    (Phase.gauge_mem_of_le hp.1 (by norm_num [coreLevel]))).mp (Shop.cutPair_of_state hc)
  obtain ⟨_, l, r⟩ := hm
  obtain ⟨_, l', r'⟩ := hp.1
  exact ⟨eq.1.closure l.continuous l'.continuous, eq.2.closure r.continuous r'.continuous⟩

lemma cut_id (h : Bridge D c) (ho : c.out = univ) (hp : D.Core p) :
    c.cutPair p = p :=
  let ⟨hl, hr⟩ := h.agree hp
  have g : ∀ x, x ∈ closure c.out := fun x => subset_closure (by rw [ho]; trivial)
  Prod.ext (funext fun _ => hl (g _)) (funext fun _ => hr (g _))

end Bridge

/-! ## Evolution -/

section

variable [RegAPI]

lemma tri {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : Ground E} (h : (Cake r).mem u) (T : Set ℝ) : (Tri (32-2) 2 T).mem u :=
  let ⟨_, g⟩ := Cake_mem_iso h
  let ⟨_, _, ht⟩ := Iso_tri (E := E) 30
  ⟨_, Tri_of_le (ht (Iso_mono (Iso_of_le g (by decide)) (subset_univ T))
      (fun _ _ => Cake_mem_per h _ trivial)) (by norm_num) (by decide)⟩

variable [ThermAPI] [LabelAPI]

lemma warm (b : x.Base r) {w} (hw : x.m.Sol x.c 32 x.slab 0 w) :
    ∃ v : Ground (I → ℝ), EqOn v w x.slab ∧ v.Class 3 x.slab := by
  classical
  obtain ⟨_, ht⟩ := ThermAPI.boot (j := 2) (.Icc b.pos)
    (Delay.window_Icc Machine.aligned_zero) (by norm_num) (by norm_num)
    b.ready b.est.layout.choice b.est.layout.k hw
    (tri b.est.lc _) (fun i hi => tri (b.est.sender i hi) _) Tri_valid.zero_mem
  exact Tri_class_rep (k := 3) ht (by norm_num) (by decide) (.Icc b.pos)

variable [StateAPI] [RunAPI]

theorem Model.laws (h : Model x D f) (b : x.Base r) (m : Matches x D s) :
    s.Laws D x.P r f := by
  let w p := x.solve (x.c.cutPair p, 0)
  have sol (p) (hp : D.Core p) :
      x.m.Sol x.c 32 x.slab 0 (w p) ∧ (w p).pair 0 = x.c.cutPair p :=
    b.solve (by norm_num) b.high (h.cut hp) Shop.force_valid.zero_mem
  have path p (hp : D.Core p) t (ht : t ∈ x.slab) : s t p = (w p).pair t :=
    (m p hp t).trans ((sol p hp).1.class_one.trace_eq ht)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun v w hv hw eq => ?_, fun j hj => ?_⟩
  · have hw := (sol p hp).1
    obtain ⟨v, ev, cv⟩ := warm b hw
    have pair {t} := hw.class_one.pair_congr (t := t) (cv.of_le (by decide)) (.Icc b.pos) ev.symm
    refine ⟨v, ⟨cv, ?_, ?_⟩, fun _ ht => (pair ht).symm.trans (path p hp _ ht).symm⟩
    · intro t ht
      rw [← pair ht]
      exact h.core (hw.pair_mem ht)
    · intro t ht y hy
      rw [← h.raw _ _ _ hy]
      refine (PB.Service.of_station b.est b.fit).eq_closure
        (Delay.window_Icc Machine.aligned_zero) (cv.of_le (by decide)) (f := 0) ?_
        ht continuous_const (h.subset hy)
      intro t ht
      rw [← b.ready.op_congr (Delay.window_Icc Machine.aligned_zero)
        hw.smooth (cv.of_le (by decide))
        (hw.smooth.j2_congr (cv.of_le (by decide)) (.Icc b.pos) ev.symm) ht]
      exact hw.eqn t ht
  · rw [path p hp 0 b.left, (sol p hp).2]
    exact ⟨(h.agree hp).1.mono h.subset, (h.agree hp).2.mono h.subset⟩
  · refine h.unique v w (hv.regular.of_le (by decide)).onSpace
      (hw.regular.of_le (by decide)).onSpace ?_ eq ?_
    · exact fun _ hz => ((hv.slices _ hz.1.1).2.1 hz.2).trans ((hw.slices _ hz.1.1).2.1 hz.2).symm
    · exact fun _ hz => (hv.solves _ hz.1 _ hz.2).trans (hw.solves _ hz.1 _ hz.2).symm
  · obtain ⟨C, hc⟩ := (b.can hj.2).estimate
      b.pos Machine.aligned_zero hj.1
    obtain ⟨K, _, hk⟩ := StateAPI.cut_bound I x.c.st j
    refine ⟨C*K, fun p A hp hA _ ht => ?_⟩
    rw [mul_assoc, path p hp _ ht]
    refine (hc.hom ((sol p hp).1.of_le (by norm_num)) ?_).pair _ ht
    rw [(sol p hp).2]
    exact hk h.shop rfl (Phase.gauge_mem_of_le hp.1 (by norm_num [coreLevel])) hA

end

/-! ## Strict stability -/

lemma split_all (sp : x.Split r) {j} (hj : j ∈ Icc 1 r) : ∃ C, x.Low j C := by
  rcases le_total j 32 with l|l
  · exact sp.low hj.1 l
  have u := hj.2.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C, hc⟩ := sp.split_high l u
  refine ⟨C, fun {_ _} hp hA => ?_, fun n {_ _} hp hA => ?_⟩
  · have g : (x.X j) _ _ := ⟨(Shop.state_mem.mp hp).1, hA⟩
    rw [← sp.proj_high l u ⟨_, g⟩]
    exact Shop.state_of_le (hc.proj_bound.2 g) l
  · have g : (x.X j) _ _ := ⟨(Shop.state_mem.mp hp).1, hA⟩
    rw [← sp.proj_high l u ⟨_, g⟩, mul_right_comm C]
    exact (hc.stable_bound g n).2

def Powers (x : Return I) (r γ : ℝ) : Prop :=
  ∀ j ∈ Icc 1 r, ∃ C, ∀ p A, (x.X 32).mem p → Phase.gauge j p A → ∀ n : ℕ,
    Phase.gauge j ((x.A ^ n) p) (C * Real.exp (-γ * n) * A)

lemma exp_rate (b : ℝ) (n : ℕ) : Green.weight b n = Real.exp (b * n) := by
  simp only [Green.weight, Int.cast_natCast, mul_comm b]

lemma powers_bot (sp : x.Split r) (bot : x.past = ⊥) :
    Powers x r (-x.rate) := by
  intro j hj
  obtain ⟨_, split⟩ := sp.split
  obtain ⟨C, hC⟩ := split_all sp hj
  refine ⟨C, fun p _ hp hA n => ?_⟩
  have z : x.proj p = 0 := bot.le (split.projects.mem p)
  simpa only [z, sub_zero, exp_rate, neg_neg] using hC.power n hp hA

lemma Bridge.transfer [StateAPI] [LabelAPI] [RunAPI] (h : Bridge D x.c) (b : x.Base r)
    (m : Matches x D s) {γ} (stab : Powers x r γ) :
    s.Powers D x.P r γ := by
  obtain ⟨_, cost⟩ := b.cost (by norm_num) b.high
  have match_end p (hp : D.Core p) : s x.P p = x.A (x.c.cutPair p) := m p hp x.P
  have step {p} (hp : D.Core p) : (x.X 32).mem (s x.P p) := by
    rw [match_end p hp]
    obtain ⟨_, g⟩ := h.cut hp
    exact ⟨_, cost.A.2 g⟩
  have pow (n : ℕ) {p} (hp : D.Core p) :
      (s x.P ^ (n+1)) p = (x.A ^ (n+1)) (x.c.cutPair p) := by
    induction n generalizing p with
    | zero => simpa using match_end p hp
    | succ n ih =>
      rw [pow_succ, pow_succ x.A (n+1), Module.End.mul_apply, Module.End.mul_apply,
        ih (h.core (step hp)), Shop.cutPair_of_state (step hp), match_end p hp]
  intro j hj
  obtain ⟨C, hc⟩ := stab j hj
  obtain ⟨K, _, hk⟩ := StateAPI.cut_bound I x.c.st j
  refine ⟨max (C*K) 1, fun p A hp hA n => ?_⟩
  have nn := Phase.gauge_valid.nonneg hA
  cases n with
  | zero =>
    simpa only [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using
      Phase.gauge_valid.mono hA (le_mul_of_one_le_left nn (le_max_right (C*K) 1))
  | succ n =>
    rw [pow n hp]
    refine Phase.gauge_valid.mono (hc _ _ (h.cut hp) (hk h.shop rfl
      (Phase.gauge_mem_of_le hp.1 (by norm_num [coreLevel])) hA) _) ?_
    rw [← mul_assoc _ K, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) nn

theorem Model.empty [RegAPI] [ThermAPI] [StateAPI] [LabelAPI] [RunAPI]
    (h : Model x D f) (b : x.Base r) (sp : x.Split r)
    (bot : x.past = ⊥) :
    ∃ s : Step (I → ℝ), s.Laws D x.P r f ∧ s.Powers D x.P r (-x.rate) := by
  let s : Step (I → ℝ) :=
    fun t => Ground.trace t ∘ₗ x.solve ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ x.c.cutPair
  have m : Matches x D s := fun _ _ _ => rfl
  exact ⟨s, h.laws b m, h.transfer b m (powers_bot sp bot)⟩

/-! ## Supported return with finite block -/

variable {d : ℕ} {R : Phase (I → ℝ) →ₗ[ℝ] V d}

section

variable (sp : x.AtGap r) (read : x.Reads R)
include sp read

lemma projected (p : Phase (I → ℝ)) : x.emb R (x.get R p) = x.proj p :=
  let ⟨_, split⟩ := sp.split
  read.emb_read (split.projects.mem p)

lemma action (a : V d) : x.A (x.emb R a) = x.emb R (x.action R a) := by
  rw [← (sp.frame read).auto]
  exact ((sp.frame read).frames.action a).symm

/-- Bound the finite block, measured from core data with norms down
to level one; allow applying an arbitrary matrix with a size bound. -/
lemma block_bound {j} (hj : j ∈ Icc 1 r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p A B} (_ : (x.X 32).mem p) (_ : Phase.gauge j p A)
      (_ : 0 ≤ B) (y : V d) (_ : ‖y‖ ≤ B * ‖x.get R p‖),
      Phase.gauge j (x.emb R y) (K * B * A) := by
  obtain ⟨C, hC⟩ := split_all sp.toSplit hj
  obtain ⟨M, hM⟩ := (sp.frame read).bound
  obtain ⟨N, hN⟩ := read.bound
  refine ⟨M * (N * |C|), mul_nonneg hM.emb.1 (mul_nonneg hN.1 (abs_nonneg _)),
    fun {p A B} hp hA hb y hy => ?_⟩
  have get : ‖x.get R p‖ ≤ N * (|C| * A) :=
    hN.2 (Shop.state_valid.mono (hC.projection hp hA)
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Phase.gauge_valid.nonneg hA)))
  rw [show M * (N * |C|) * B * A = M * (B * (N * (|C| * A))) from by ring]
  exact Phase.gauge_of_le (hM.emb.2 (hy.trans (mul_le_mul_of_nonneg_left get hb))).2
    (hj.2.trans (le_add_of_nonneg_right zero_le_one))

lemma stable_frame (neg : x.rate < 0) (idx : ReturnIndex 0 (x.action R)) :
    ∃ γ > 0, Powers x r γ := by
  obtain ⟨α, hα, B, hB, pow⟩ := idx.power_decay
  let b := max x.rate α
  have bn : b < 0 := max_lt neg hα
  refine ⟨-b, neg_pos.mpr bn, fun j hj => ?_⟩
  obtain ⟨C, hC⟩ := split_all sp.toSplit hj
  obtain ⟨K, hK, bound⟩ := block_bound sp read hj
  refine ⟨|C| + K * B, fun p A hp hA n => ?_⟩
  have slow (i : ℕ) :
      (x.A ^ i) (x.proj p) = x.emb R ((x.action R ^ i) (x.get R p)) := by
    induction i with
    | zero => simpa using (projected sp read p).symm
    | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply,
        mul_apply_eq_comp, ih, action sp read]
  rw [show (x.A ^ n) p = (x.A ^ n) (p - x.proj p) + (x.A ^ n) (x.proj p) from
    by rw [← map_add, sub_add_cancel], slow]
  have block := bound hp hA (mul_nonneg hB.le (Real.exp_pos _).le) _
    ((x.action R ^ n).le_of_opNorm_le (pow n) _)
  refine Phase.gauge_valid.mono (Phase.gauge_valid.add (hC.power n hp hA) block) ?_
  have rate {β : ℝ} (h : β ≤ b) : Real.exp (β * n) ≤ Real.exp (b * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))
  rw [exp_rate, neg_neg, ← add_mul, add_mul |C|, ← mul_assoc K]
  exact mul_le_mul_of_nonneg_right
    (add_le_add
      (mul_le_mul (le_abs_self _) (rate (le_max_left ..)) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (rate (le_max_right ..)) (by positivity)))
    (Phase.gauge_valid.nonneg hA)

end

theorem Model.block [RegAPI] [ThermAPI] [StateAPI] [LabelAPI] [RunAPI]
    (h : Model x D f) (ho : x.c.out = univ) (b : x.Base r)
    (sp : x.AtGap r) (neg : x.rate < 0) (read : x.Reads R) :
    let s : Step (I → ℝ) := fun t => Ground.trace t ∘ₗ x.solve ∘ₗ LinearMap.inl ℝ _ _
    s.Laws D x.P r f ∧
    Block.Laws ⟨x.emb R, x.get R, x.action R⟩ s D x.P r (-x.rate) ∧
    (ReturnIndex 0 (x.action R) → s.Stable D x.P r) := by
  intro s
  have m : Matches x D s := fun p hp _ => by rw [h.cut_id ho hp]; rfl
  have core p (hp : D.Core p) : (x.X 32).mem p := by
    rw [← h.cut_id ho hp]
    exact h.cut hp
  refine ⟨h.laws b m, ⟨?_, (sp.frame read).frames.left, action sp read, ?_, ?_, ?_⟩,
    fun idx =>
      let ⟨γ, hγ, pow⟩ := stable_frame sp read neg idx
      ⟨γ, hγ, h.transfer b m pow⟩⟩
  · intro y
    obtain ⟨_, bounds⟩ := (sp.frame read).bound
    have high := bounds.emb.2 (le_refl ‖y‖)
    exact ⟨h.core ⟨_, Shop.state_of_le high b.high⟩,
      _, Phase.gauge_of_le high.2 (le_add_of_nonneg_right zero_le_one)⟩
  · intro p hp
    obtain ⟨_, split⟩ := sp.split
    change R (x.proj (x.A p)) = R (x.A (x.emb R (x.get R p)))
    rw [projected sp read]
    exact congrArg R (split.comm (core p hp))
  · intro j hj
    obtain ⟨K, _, bound⟩ := block_bound sp read hj
    exact ⟨K * 1, fun p _ hp hA => bound (core p hp) hA zero_le_one _ (by rw [one_mul])⟩
  · intro j hj
    obtain ⟨C, hC⟩ := split_all sp.toSplit hj
    refine ⟨C, fun p _ hp hz hA n => ?_⟩
    have z : x.proj p = 0 := by
      change x.get R p = 0 at hz
      rw [← projected sp read, hz, map_zero]
    rw [show s x.P = x.A from rfl]
    simpa only [z, sub_zero, exp_rate, neg_neg] using hC.power n (core p hp) hA

end

/-! ## Station assembly -/

variable {θ : Turf} {S P β : ℝ} {k γ : ℕ} {s : Setup} {u : Ground (Ten ℝ)}

namespace Height

variable (h : Height θ S k)
include h

lemma lo : Machine.threshold ≤ 0.01 * S := by
  unfold Machine.threshold
  linarith only [h.large]

lemma hi : 0.01 * S + 20 ≤ k := by linarith only [h.low, h.large]

lemma order : (↑⌈0.02 * S⌉₊ : ℕ∞) ≤ k :=
  Nat.cast_le.mpr (Nat.ceil_le.mpr (by linarith only [h.low, h.large]))

lemma level : 1000000 ≤ k := by
  exact_mod_cast (by linarith only [h.low, h.large] : (1000000 : ℝ) ≤ k)

lemma budget : 0.01 * S + 1 ≤ 2 * θ.S := by
  linarith only [h.large, h.high]

lemma zephyr {K : Set (V 3)}
    (hz : ∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met u) K) :
    Gear.Zephyr P (1.1 / S) (met u) K :=
  let ⟨_, hn, hz⟩ := hz
  hz.mono (hn.le.trans (div_le_div_of_nonneg_left (by norm_num)
    (by linarith only [h.large]) h.high))

end Height

lemma timelike {c : Scene} {D : Domain} (hd : c.Damped P u D.full)
    (z) (hz : sp z ∈ D.full) :
    (Cone.ofSlice (met u z)).time ((c.setup.localS.uncurry z).2.1) := by
  have eq : ((c.env u).uncurry z).1.1.2.1 = (c.setup.localS.uncurry z).2.1 := by
    rw [Ground.uncurry, Scene.env, Doctrine.env_S]
    exact add_zero _
  obtain ⟨_, _, _, h⟩ := hd
  rw [← eq, met, Reduced.decode, Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_time]
  exact (h z hz).timelike

variable [PDE.FinitePropagation] [WardAPI] [GeometryAPI] [ClipAPI]
variable [LabelAPI] [RunAPI] [StateAPI] [Return.API]

lemma station [RegAPI] [ThermAPI] [Reduced.TransportAPI] [ThermostatAPI]
    {c : Scene} {D : Domain} {a : Cyl.Ch} {R : ℝ}
    (ht : Height θ S k) (h : Reference D a c u)
    (prof : Profile k u) (per : Function.Periodic u P)
    (damp : c.Damped P u D.full)
    (period : c.Periodic P)
    (hz : Gear.Zephyr P (1.1 / S) (met u) D.full)
    (inside : Inside P R a u c.setup.locus)
    {shop : Shop} (bridge : Bridge D shop) (ready : Ready γ D.disk u)
    (cert : ∀ i : Aux, let x : Return Ix := ⟨c.auxMach γ i u, shop, P, -4⟩
      x.Frozen (0.01 * S) ∧ x.gap ∧ x.past = ⊥) :
    Station P S R D a c u where
  regular := prof.of_le ht.order
  periodic := per
  good := h.good
  vacuum := h.vacuum
  solves := h.solves
  timelike := timelike damp
  inside := inside
  frequency := hz.mild
  damping i := by
    have season : Season c P u D.full :=
      ⟨h.shape.of_le (by decide), period, h.cd.of_le (by decide), per, hz.basin.compact⟩
    have hp := season.primed (v := - a.sgn) damp.dry (by rw [neg_neg]; exact h.paint)
    have le : 1.1 / S ≤ 1 :=
      (div_le_one (by linarith only [ht.large])).mpr (by linarith only [ht.large])
    have sg : -a.sgn ≤ 1 := by cases a <;> norm_num [Cyl.Ch.sgn]
    rw [← Ground.curry_uncurry (c.auxLC i u)]
    cases i
    · have H := Gear.rated_aux hp hz le sg le_rfl (.inl rfl)
      rw [← Ground.uncurry_j1] at H
      exact H.thermal
    · have H := Gear.rated_aux hp hz le sg le_rfl (.inr rfl)
      rw [← Ground.uncurry_j1] at H
      exact H.thermal
  propagation := h.linear
  aux i := by
    let x : Return Ix := ⟨c.auxMach γ i u, shop, P, -4⟩
    obtain ⟨frozen, gap, bot⟩ := cert i
    have b := frozen.toBase
    have model : Model x D (c.aux i u) :=
      ⟨bridge, fun w t _ => ready.windRaw (s := c) (fun _ hz => h.sensors hz) i w t, h.unique b.pos i⟩
    rw [show 4 * P = -x.rate from (neg_neg _).symm.trans (congrArg Neg.neg (neg_mul _ _).symm)]
    exact model.empty b (frozen.spectral.atGap gap).toSplit bot

variable [PanelAPI]

omit [WardAPI] [GeometryAPI] [RunAPI] [StateAPI] [Return.API] in
lemma model {r} (b : (East.ret γ P β s u).Base r)
    (ready : Ready γ univ u) (ref : Reference DE .e (s.expand 0) u) :
    Model (East.ret γ P β s u) DE ((s.expand 0).dF u) := by
  let x := East.ret γ P β s u
  have match_clip := ClipAPI.match_ready (s := s.expand 0) ready (fun _ _ => trivial)
  have raw : x.m.raw = (s.expand 0).dF u := by
    funext v
    change (((s.expand 0).realMach γ 0 0 u).raw v) = _
    rw [LabelAPI.raw_eq, He.Damp.op_off, add_zero]
    exact funext fun _ => funext fun _ => match_clip.deval (v := v) (ξ := 0) (ready _ _ trivial)
  refine ⟨bridge_e, ?_, disk_e.metric b.pos ref.shape ref.cd ref.good ?_ (past_e _)⟩
  · rw [← raw]
    exact fun _ _ _ _ => rfl
  · rw [Setup.expand_sensors]
    exact ref.sensors

public theorem makeAPI [ThermAPI] [West.BaseAPI] [East.BaseAPI] [BarrierAPI] [RegAPI]
    [ParaPhysAPI] [Reduced.TransportAPI] [ThermostatAPI] : API where
  solve_iff base := E.solve_iff base
  clears stable := clears stable
  west {θ S P k s u} ht valid one hall armor solves inside := by
    obtain ⟨γ, ready⟩ := PB.readyI hall
    have level := ht.level
    have ref := reference_i hall (by exact_mod_cast level) armor solves
    have stable : West.Stable θ γ P k s u :=
      ⟨⟨valid, le_trans (by decide) level, one, hall, ready, armor.damped, armor.zephyr⟩, armor.stable⟩
    exact station ht ref hall.profile hall.periodic armor.damped hall.setup.periodic.shrink
      (ht.zephyr stable.zephyr) inside bridge_i
      (fun _ _ hx => ready _ _ (subset_i hx)) fun i =>
      ⟨stable.toBase.auxFrozen i ht.lo ht.hi ht.budget, stable.auxGap i, stable.auxPast i⟩
  east ht frame neg hc hf inside := by
    have stable := frame.toStable
    have base := stable.toBase
    have ref := E.reference base hc hf
    have spectral := base.frozen frame.rate ht.lo ht.hi
    have b := spectral.toBase
    obtain ⟨laws, block, stab⟩ := (model b base.ready ref).block rfl b
      (spectral.spectral.atGap frame.gap) (mul_neg_of_neg_of_pos neg b.pos) frame.reads
    refine ⟨?_, ref.nonlinear, laws, block, stab⟩
    exact station ht ref base.hall.profile base.hall.periodic
      (by rw [full_e_eq]; exact base.damped)
      (base.hall.studio.setup.periodic.expand base.hall.studio.valid)
      (by rw [full_e_eq]; exact ht.zephyr base.zephyr) inside bridge_e
      (fun _ _ _ => base.ready _ _ trivial) fun i =>
      ⟨base.auxFrozen i ht.lo ht.hi, stable.auxGap i, stable.auxPast i⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Physics.makeAPI
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics

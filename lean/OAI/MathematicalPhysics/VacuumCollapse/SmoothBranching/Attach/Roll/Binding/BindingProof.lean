module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Binding.Binding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MiddlePatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.KID
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Local vacuum splice

This implements the band splice. We place on the spatial torus
two extensions, a reference vacuum (on the band; outside, an
arbitrary sliced metric) and the metric to be repaired, also
sliced. Gauge settings are adapted to the latter; it needn't be
vacuum in the center of the band. We make a data repair and
evolve by the compact solver of the middle construction
(setting the forcing to cancel the residual on the patch).
This gives us the reduced equation in the center too.

Estimates by contradiction. In the sequences the two metrics
are close to first order (using the weight notation from
`Middle.Patch`).

We do this uniformly for a *path* of metrics to repair, using a
uniform-tail filter rather than the sequence filter, which hardly
changes the estimates. To have continuity of the repairs along
each path:

* The supported constraint solve is continuous with loss.
* After evolution take a spare derivative. Ascoli gives compactness;
  locally at the slice this upgrades to continuity via uniqueness
  (`Scene.local_cont`).
* Restrict the support of the final taper to where we have continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Binding

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set PDE PDE.Ein Middle
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "M" => Mat 4 4

/-- Sequence of paths, with uniformity along each path. -/
abbrev ι := ℕ × unitInterval

abbrev ℓ : Filter ι := comap Prod.fst atTop

lemma late {P : ι → Prop} (h : ∀ᶠ i in ℓ, P i) : ∀ᶠ i in ℓ, ∀ᶠ j in 𝓝 i, P j := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun _ hi => ((isOpen_discrete s).preimage continuous_fst).eventually_mem hi |>.mono
    fun _ hj => h hj⟩

variable {g : Met} {u : ι → Met} {w : ι → ℝ} {n : ℕ∞ω}
  {p : V 4} {z : V 3} {k : ℕ}

/-! ## Constraint residual as a smooth operation on Ricci and the metric -/

def traceReverse (y : M × M) : M :=
  y.2 - (2⁻¹ * (∑ i, ∑ j, y.1⁻¹ i j * y.2 i j)) • y.1

open scoped _root_.Matrix in
def codazzi (y : M × M) : ℝ × V 3 :=
  let h := sliceMetric y.1
  let ν := sliceNormal y.1
  let e := traceReverse y
  (-h.det * (2 * bil e ν ν),
    h⁻¹ *ᵥ fun i => bil e ν (Pi.single i.succ 1))

theorem codazzi_cd {y : M × M} (hs : Sliced y.1) :
    ContDiffAt ℝ ∞ codazzi y := by
  have hg : ContDiffAt ℝ ∞ Prod.fst y := contDiffAt_fst
  have hr : ContDiffAt ℝ ∞ Prod.snd y := contDiffAt_snd
  have hi := hg.matrix_inv hs.toLorentz.det_ne
  have e : ContDiffAt ℝ ∞ traceReverse y := hr.sub ((contDiffAt_const.mul
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hi.matrix_elem i j).mul (hr.matrix_elem i j))).smul hg)
  have ν := hg.sliceNormal hs
  have h := hg.sliceMetric
  exact (h.matrix_det.neg.mul (contDiffAt_const.mul (e.bil ν ν))).prodMk
    ((h.matrix_inv ((Matrix.isUnit_iff_isUnit_det _).mp hs.sliceMetric_posDef.isUnit).ne_zero).matrix_mulVec
      (contDiffAt_pi.mpr fun _ => e.bil ν contDiffAt_const))

open Constraint in
theorem gc [SecondAPI] (hg : Middle.Reg 3 g (tx 0 z)) :
    Res 0 (Coord.sliceData g 0) z = codazzi (g (tx 0 z), Coord.ricci g (tx 0 z)) := by
  obtain ⟨ch, cm⟩ := SecondAPI.slice_gc
    (h := fst (Coord.sliceData g 0)) (k := snd (Coord.sliceData g 0))
    (hg.metric.of_le (by norm_num)) hg.sliced
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  rw [Res, ch, funext cm, mul_zero, sub_zero]
  rfl

/-! ## Two background sequences on the torus

`g` fixed vacuum reference over an annulus. `u` varies and need
not solve in the central region.
-/

open Constraint (Res)
open Constraint.Repair

def R (p : V 4) := rad (sp p)

theorem continuous_R : Continuous R := continuous_rad.comp continuous_sp

def field : Set (V 4) :=
  {p | |p 0| ≤ 0.01 ∧ R p ∈ Icc 0.06 0.19}

def high (k : ℕ) : ℕ := k + 1000

structure Scene (k : ℕ) (w : ι → ℝ) (g : Met) (u : ι → Met) : Prop where
  low : 100 ≤ k
  weight : Weight ℓ w
  size (i : ι) : 1 ≤ w i
  pair (p : V 4) : Pair (high k) ℓ w (fun _ => g) u g p
  ref (p : V 4) : Sliced (g p)
  reg (i : ι) (p : V 4) : Middle.Reg (high k) (u i) p
  vac : ∀ p ∈ field, Coord.ricci g p = 0
  vac_u (i : ι) : ∀ p ∈ field, R p ∉ Icc 0.12 0.13 → Coord.ricci (u i) p = 0
  clear : Clear 0.11 0.14 (Coord.sliceData g 0)
  cont (i p) : TendsCAt (high k) (𝓝 i) u (u i) p

namespace Scene

variable (s : Scene k w g u)
include s

theorem base (p) : Middle.Reg (high k) g p :=
  ⟨(s.pair p).left.contDiffAt, Eventually.of_forall s.ref⟩

omit s in
theorem three_high : (3:ℕ∞ω) ≤ high k := by unfold high; norm_cast; omega

theorem ref3 (p) : Middle.Reg 3 g p := (s.base p).of_le three_high

theorem reg3 (i) (p) : Middle.Reg 3 (u i) p := (s.reg i p).of_le three_high

theorem error [SecondAPI] (z) :
    Tracks (↑k+20) ℓ w (fun _ => Res 0 (Coord.sliceData g 0))
      (fun i => Res 0 (Coord.sliceData (u i) 0)) z := by
  have hn : (k:ℕ∞ω)+20 ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h := (s.pair (tx 0 z)).of_le
    (show (↑k:ℕ∞ω)+20+1+1 ≤ high k by unfold high; norm_cast; omega)
  replace h := ((h.of_le (le_self_add.trans le_self_add)).prod
    (h.ricci (s.ref _) hn)).post (codazzi_cd (s.ref _)) hn
  simp only [Tracks, gc (s.ref3 _), gc (s.reg3 _ _)]
  exact (TendsCAt.mid_slice h.track)

end Scene

abbrev diskPart := ring 0.07 0.18
abbrev core := ring 0.11 0.14

structure Repaired (g : Met) (d : Data) : Prop where
  vac : ∀ z ∈ diskPart, d.VacAt z
  eq : ∀ z ∈ diskPart, z ∉ core → d z = Coord.sliceData g 0 z

theorem disk_field (hz : z ∈ diskPart) : tx 0 z ∈ field :=
  ⟨by norm_num, by rw [R, sp_tx]; exact
    ⟨le_trans (by norm_num) hz.1, hz.2.trans (by norm_num)⟩⟩

/-- Weighted constraint correction, using the witness for the fixed
reference. -/
theorem repair_data [SecondAPI] [Constraint.API] [Constraint.Adj.API]
    (s : Scene k w g u) :
    ∃ d, (∀ z, Tracks (k+12 : ℕ) ℓ w (fun i => Coord.sliceData (u i) 0) d z) ∧
      (∀ᶠ i in ℓ, TendsCOn (k+12 : ℕ) (𝓝 i) d (d i) univ) ∧
      ∀ᶠ i in ℓ, Repaired (u i) (d i) := by
  have L : Layout 0.11 0.14 0.18 := by constructor <;> norm_num
  have href : Constraint.Repair.Patch 0.11 0.14 0.18 (Coord.sliceData g 0) :=
    ⟨fun _ _ => Coord.validAt_sliceData ((s.ref3 _).metric.of_le (by norm_num)) (s.ref _),
      fun _ _ => Coord.contDiffAt_sliceData ((s.base _).metric.of_le (by
        unfold high; norm_cast; omega)) (s.ref _), s.clear⟩
  have base : EqOn (Res 0 (Coord.sliceData g 0)) 0 diskPart := fun _ hx =>
    res_zero_of (Coord.vacAt_sliceData ((s.ref3 _).metric.of_le (by norm_num))
      (s.ref _) (s.vac _ (disk_field hx)))
  have cc (i) (z) : TendsCAt ((k+12)+8 : ℕ) (𝓝 i)
      (fun i => Coord.sliceData (u i) 0) (Coord.sliceData (u i) 0) z :=
    ((s.cont i _).of_le (by unfold high; norm_cast; omega)).sliceData
      tendsto_const_nhds (s.reg3 i _).sliced
  refine (fun res => ?_) (band_repair (fun _ => late) L (c := 0.07) (by norm_num)
    (k := k+12) (v := fun i => Coord.sliceData (u i) 0)
    (t := fun i => (w i)⁻¹) (l := ℓ) href ?_ ?_ ?_ ?_ ?_ ?_)
  · obtain ⟨h, ht, ev⟩ := res
    refine ⟨fun i => Coord.sliceData (u i) 0 + h i, ?_, ?_, ?_⟩
    · intro z; simpa [Tracks] using! ht z trivial
    · exact ev.mono fun i hi z hz => ((cc i z).of_le (by norm_cast; omega)).add (hi.1 z hz)
    · filter_upwards [ev] with i ⟨_, sup, vac⟩
      refine ⟨vac, fun z _ hoff => ?_⟩
      rw [Pi.add_apply, show h i z = 0 from not_ne_iff.mp (fun hn =>
        hoff (sup hn)), add_zero]
  · exact Eventually.of_forall fun i _ _ =>
      Coord.validAt_sliceData ((s.reg3 i _).metric.of_le (by norm_num)) (s.reg3 i _).sliced
  · exact fun _ _ => ((s.pair _).right.of_le (by unfold high; norm_cast; omega)).sliceData
      tendsto_const_nhds (s.ref _)
  · exact .of_forall fun i z _ => cc i z
  · refine Eventually.of_forall fun i z hz =>
      res_zero_of (Coord.vacAt_sliceData ((s.reg3 i _).metric.of_le (by norm_num))
        (s.reg3 i _).sliced (s.vac_u i _ (disk_field hz.1) ?_))
    rw [R, sp_tx]
    exact fun hr => hz.2 ⟨le_trans (by norm_num) hr.1, hr.2.trans (by norm_num)⟩
  · exact Eventually.of_forall fun i => ⟨inv_pos.mpr (zero_lt_one.trans_le (s.size i)),
      inv_le_one_of_one_le₀ (s.size i)⟩
  · intro z hz
    have hx : diskPart ∈ 𝓝 z := continuous_rad.continuousAt <| Icc_mem_nhds
      (lt_of_lt_of_le (by norm_num) hz.1) (hz.2.trans_lt (by norm_num))
    refine TendsCAt.congr ((s.error z).of_le (by norm_cast; omega)) ?_ .rfl
    filter_upwards [tendsto_snd.eventually (base.eventuallyEq_of_mem hx)] with p he
    rw [he, Pi.zero_apply, sub_zero, inv_inv]; rfl

/-! ## Weighted solution -/

open Middle.Patch

def cone (a r t : ℝ) : Set (V 4) := {p | |p 0| ≤ t ∧ R p ∈ Icc a r}

theorem closed_cone {a r t : ℝ} : IsClosed (cone a r t) :=
  (isClosed_le (continuous_apply 0).abs continuous_const).inter
    (isClosed_Icc.preimage continuous_R)

theorem compact_cone (a r t) : IsCompact (cone a r t) := by
  refine (((isCompact_Icc (a := -t) (b := t)).prod (isCompact_rad_le r)).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset closed_cone ?_
  exact fun p hp => ⟨(p 0, sp p), ⟨abs_le.mp hp.1, hp.2.2⟩, tx_sp p⟩

theorem cone_nhds {a r t} (ha : a < R p) (hr : R p < r) (ht : |p 0| < t) :
    cone a r t ∈ 𝓝 p :=
  inter_mem ((continuous_apply 0).abs.continuousAt (Iic_mem_nhds ht))
    (continuous_R.continuousAt (Icc_mem_nhds ha hr))

abbrev zone := cone 0.08 0.17 0.009

theorem zone_field : zone ⊆ interior field := fun _ hp =>
  mem_interior_iff_mem_nhds.mpr (cone_nhds
    (lt_of_lt_of_le (by norm_num) hp.2.1) (hp.2.2.trans_lt (by norm_num))
    (hp.1.trans_lt (by norm_num)))

theorem zone_sub : zone ⊆ field := zone_field.trans interior_subset

open Middle.Patch.Mask

namespace Scene

variable (s : Scene k w g u)
include s

omit s in
theorem high13 : (k:ℕ∞ω)+1+10+1+1 ≤ high k := by unfold high; norm_cast; omega

theorem solve [SecondAPI] [Constraint.API] [Constraint.Adj.API] [CauchyAPI] [Reduction] [Evolution] :
    ∃ (d : ι → Data) (v : ι → Met),
      (∀ p ∈ zone, Tracks (k+1 : ℕ) ℓ w u v p) ∧
      (∀ᶠ i in ℓ, TendsCOn (k+12 : ℕ) (𝓝 i) d (d i) univ) ∧
      ∀ᶠ i in ℓ, Repaired (u i) (d i) ∧ ∀ p ∈ zone, Reduced (u i) (v i) (d i) p := by
  obtain ⟨d, track, cont, ok⟩ := repair_data s
  let U := interior field ∩ R ⁻¹' Ioo 0.07 0.18
  have sub : zone ⊆ U := fun _ hp =>
    ⟨zone_field hp,
      lt_of_lt_of_le (by norm_num) hp.2.1, hp.2.2.trans_lt (by norm_num)⟩
  have cp : IsCompact zone := compact_cone ..
  have hn : (k:ℕ∞ω)+1+10+1+1 < ∞ := WithTop.coe_lt_coe.mpr
    (show (k:ℕ∞)+1+10+1+1 < ⊤ by exact_mod_cast (WithTop.coe_lt_top (a := k+1+10+1+1)))
  have src (p) (hp : p ∈ U) : Middle.Input (↑k+1+10+1) ℓ w u g d p := by
    refine ⟨⟨(s.pair p).right.of_le high13, s.ref _, .of_forall fun _ => s.reg3 _ _, ?_⟩,
      fun _ => ⟨(track _).of_le (by norm_cast), ?_⟩⟩
    · intro m hm
      have hm' : m ≤ ∞ :=
        le_self_add.trans (le_self_add.trans (hm.trans hn.le))
      have t := ((s.pair p).of_le (hm.trans high13)).ricci (s.ref _) hm'
      refine TendsCAt.congr t.track ?_ .rfl
      have near := mem_interior_iff_mem_nhds.mp hp.1
      filter_upwards [tendsto_snd.eventually (eventually_mem_set.mpr near)] with j hj
      rw [s.vac _ hj, sub_zero]
    · have near : ∀ᶠ x in 𝓝 (sp p), x ∈ diskPart :=
        continuous_rad.continuousAt (Icc_mem_nhds hp.2.1 hp.2.2)
      filter_upwards [tendsto_fst.eventually ok, tendsto_snd.eventually near]
        with j h hx using (h.vac _ hx).toValidAt
  obtain ⟨m⟩ := mask cp (isOpen_interior.inter (isOpen_Ioo.preimage continuous_R)) sub
    (fun _ hp => ((norm_le_rad _).trans hp.2.2).trans_lt (by norm_num))
  obtain ⟨v,hv⟩ := m.solve
    (by have := s.low; norm_cast; omega) hn s.weight cp sub src
  refine ⟨d, v, fun p hp => (hv p hp).track, cont, ok.and ?_⟩
  exact cp.eventually_all (fun p hp => (hv p hp).ev)

end Scene

/-! ## Finite propagation in a uniform neighborhood -/

/-- Dependence region near a point on the slice, for a converging
sequence (cone with a locally uniform speed bound). -/
theorem local_tent {v : ι → Met} (hp : p 0 = 0)
    (lim : Tendsto (fun a => v a.1 a.2) (ℓ ×ˢ 𝓝 p) (𝓝 (g p)))
    (hs : Sliced (g p)) {U : Set (V 4)} (hU : U ∈ 𝓝 p) :
    ∃ K ∈ 𝓝 p, K ⊆ U ∧ ∀ᶠ i in ℓ, Depends (v i) K {y | y 0 = 0} := by
  obtain ⟨C, hC, ev⟩ := hs.eventually_speed
  obtain ⟨A, hA, B, hB, h⟩ := mem_prod_iff.mp (lim.eventually ev)
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hB)
  let f := fun y : V 4 => dist y p + C * |y 0|
  have hf : Continuous f := (continuous_id.dist continuous_const).add
    (continuous_const.mul (continuous_apply 0).abs)
  let K := {y | f y ≤ r}
  have ball : K ⊆ Metric.closedBall p r :=
    fun _ hy => le_trans (le_add_of_nonneg_right (mul_nonneg hC.le (abs_nonneg _))) hy
  have hK : IsCompact K := (isCompact_closedBall ..).of_isClosed_subset
    (isClosed_le hf continuous_const) ball
  refine ⟨K, hf.continuousAt (Iic_mem_nhds (by simpa [f,hp] using hr)),
    fun _ hy => (sub (ball hy)).1, ?_⟩
  filter_upwards [hA] with i hi
  refine Depends.compact hK 0 ?_
  intro y hy
  have speed := @h (i,y) ⟨hi, (sub (ball hy)).2⟩
  have step (x : V 4) (d : ℝ) (hd : dist x y ≤ C * d) (hx : |x 0| + d = |y 0|) :
      x ∈ K := by
    show dist x p + C * |x 0| ≤ r
    refine le_trans ?_ hy
    show _ ≤ dist y p + C * |y 0|
    rw [← hx, mul_add]
    linarith only [hd, dist_triangle x y p]
  rcases lt_trichotomy 0 (y 0) with ht|ht|ht
  · refine .inl (.inl ⟨ht, fun a ha hc => ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT (div_pos ht ha)] with t htt
    refine step _ (t * a 0) ?_ ?_
    · rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos htt.1, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (speed a ha.le hc.le) htt.1.le
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        abs_of_pos (sub_pos.mpr ((lt_div_iff₀ ha).mp htt.2)), abs_of_pos ht, sub_add_cancel]
  · exact .inr ht.symm
  · refine .inl (.inr ⟨ht, fun a ha hc => ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT (div_pos (neg_pos.mpr ht) ha)] with t htt
    refine step _ (t * a 0) ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos htt.1, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (speed a ha.le hc.le) htt.1.le
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        abs_of_neg (by linarith only [(lt_div_iff₀ ha).mp htt.2] : y 0 + t * a 0 < 0),
        abs_of_neg ht]; ring

variable {K : Set (V 4)} {d : Data}

theorem zone_disk (hp : p ∈ zone) : diskPart ∈ 𝓝 (sp p) :=
  continuous_rad.continuousAt <| Icc_mem_nhds
    (lt_of_lt_of_le (by norm_num) hp.2.1) (hp.2.2.trans_lt (by norm_num))

section
variable [Evolution] [CauchyAPI]

theorem vac_region [SecondAPI] {v : Met}
    (dep : Depends v K {y | y 0 = 0}) (sub : K ⊆ interior zone)
    (sol : ∀ p ∈ zone, Reduced g v d p) (data : Repaired g d) :
    ∀ p ∈ K, Coord.ricci v p = 0 := by
  have near : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Reduced g v d q :=
    fun _ hp => (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (sub hp))).mono sol
  have eq := Evolution.vanish 0
    (fun _ hp => (near _ hp).self_of_nhds.cmp.settings_cd2)
    (fun _ hp => (near _ hp).self_of_nhds.reg.cd)
    (fun _ hp => (near _ hp).self_of_nhds.reg.ev)
    (fun _ hp => (near _ hp).mono fun _ h => h.solves) dep
    (fun _ hp => fault_jet hp.2 (near _ hp.1)
      ((eventually_mem_set.mpr (zone_disk (interior_subset (sub hp.1)))).mono data.vac))
  exact fun _ hp => (eq _ hp).2.2.trans (zero_smul ..)

def off : Set (V 4) := interior zone \ sp ⁻¹' core

omit [Evolution] [CauchyAPI] in
theorem open_off : IsOpen off :=
  isOpen_interior.sdiff (closed_ring.preimage continuous_sp)

theorem unique_region {v v' : Met} (dep : Depends v K {y | y 0 = 0})
    {U : Set (V 4)} (openU : IsOpen U) (sub : K ⊆ U)
    (near : ∀ p ∈ U, Reduced g v d p ∧ Reduced g v' d p) :
    ∀ p ∈ K, v p = v' p := by
  have r := fun p hp => near p (sub hp)
  have eq := Evolution.unique 0
    (fun _ hp => (r _ hp).1.cmp.settings_cd2)
    (fun _ hp => (r _ hp).1.reg.cd.of_le (by norm_num))
    (fun _ hp => (r _ hp).2.reg.cd.of_le (by norm_num))
    (fun _ hp => (r _ hp).1.reg.sliced)
    (fun _ hp => (r _ hp).2.reg.sliced)
    (fun _ hp => (r _ hp).1.solves.trans (r _ hp).2.solves.symm)
    dep (by
      intro p hp
      have h := (openU.eventually_mem (sub hp.1)).mono near
      exact equal_jet hp.2 (h.mono fun _ h => h.1) (h.mono fun _ h => h.2))
  exact fun _ hp => (eq _ hp).1

theorem match_region [Reduction] {v : Met}
    (dep : Depends v K {y | y 0 = 0}) (sub : K ⊆ off)
    (sol : ∀ p ∈ zone, Reduced g v d p) (data : Repaired g d)
    (vac : ∀ p ∈ off, Coord.ricci g p = 0) :
    ∀ p ∈ K, v p = g p := by
  have near (p) (hp : p ∈ off) : Reduced g v d p ∧ Reduced g g d p := by
    have hp' := interior_subset hp.1
    have h := sol p hp'
    refine ⟨h, h.cmp, h.cmp, neg_eq_zero.mp ((residual_neg h.cmp).trans
      (by rw [vac p hp, smul_zero])), fun _ => ?_⟩
    have hm := Meets.self g (sp p)
    exact ⟨hm.row, (data.eq _ (mem_of_mem_nhds (zone_disk hp')) hp.2).symm, hm.ok⟩
  exact unique_region dep open_off sub near

end

/-! ## Continuity along the paths -/

lemma reduced_limit [Reduction]
    {f : Filter ι} [f.NeBot] {v : ι → Met} {data : ι → Data} {v₀ : Met}
    (hu : TendsCAt 3 f u g p) (hv : TendsCAt 3 f v v₀ p)
    (hd : Tendsto (fun i => data i (sp p)) f (𝓝 (d (sp p))))
    (rg : Middle.Reg 3 g p) (rv : Middle.Reg 3 v₀ p)
    (h : ∀ᶠ i in f, Reduced (u i) (v i) (data i) p) :
    Reduced g v₀ d p := by
  have hz : TendsCAt 2 f (fun i => fault (u i) (v i)) (fault g v₀) p := by
    simp only [fault_eq]
    exact (hv.boxGauge rv.sliced).sub (hu.boxGauge rg.sliced)
  refine ⟨rg, rv, (solves_iff rg rv).mpr ?_, fun hp => ?_⟩
  · let L := (IsLinearMap.mk' _ symGrad_linear).toContinuousLinearMap
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hv.ricci_flat (k := 0) (by decide) rv.sliced.det_ne).tendsto_apply tendsto_const_nhds)
      (L.continuous.continuousAt.tendsto.comp
        ((hz.mid_grad (k := 1)).tendsto_apply tendsto_const_nhds))
      (h.mono fun i hi => (solves_iff hi.cmp hi.reg).mp hi.solves)
  · have e : tx 0 (sp p) = p := by rw [← hp, tx_sp]
    have data_lim : TendsCAt 2 f (fun i => Coord.sliceData (v i) 0)
        (Coord.sliceData v₀ 0) (sp p) :=
      TendsCAt.sliceData (by rwa [e]) tendsto_const_nhds (by rw [e]; exact rv.sliced)
    constructor
    · rw [e]
      ext j
      refine tendsto_nhds_unique_of_eventuallyEq
        ((hv.matrix_elem 0 j).tendsto_apply tendsto_const_nhds)
        ((hu.matrix_elem 0 j).tendsto_apply tendsto_const_nhds) ?_
      filter_upwards [h] with i hi
      exact congrFun (by simpa only [e] using (hi.meets hp).row) _
    · exact tendsto_nhds_unique_of_eventuallyEq
        (data_lim.tendsto_apply tendsto_const_nhds) hd
        (h.mono fun _ hi => (hi.meets hp).data)
    · rw [e]
      refine tendsto_nhds_unique_of_eventuallyEq
        (hz.tendsto_apply tendsto_const_nhds) tendsto_const_nhds ?_
      exact h.mono fun i hi => by simpa only [e] using (hi.meets hp).ok

/-- Around each point of interest on the slice, the solutions of
the reduced system are continuous in the path parameter (for
sufficiently late paths). Work in a neighborhood where we have both
compactness of solutions, by Ascoli, and uniqueness, by restricting
to the domain of dependence. -/
lemma Scene.local_cont [Evolution] [CauchyAPI] [Reduction]
    (s : Scene k w g u) {d : ι → Data} {v : ι → Met} (hp : p 0 = 0)
    (hzone : p ∈ interior zone)
    (vt : TendsCAt (k+1 : ℕ) ℓ v g p)
    (cc : ∀ᶠ i in ℓ, TendsCOn (k+12 : ℕ) (𝓝 i) d (d i) univ)
    (ok : ∀ᶠ i in ℓ, ∀ q ∈ zone, Reduced (u i) (v i) (d i) q) :
    ∀ᶠ j in ℓ ×ˢ 𝓝 p, TendsCAt k (𝓝 j.1) v (v j.1) j.2 := by
  obtain ⟨W, hW, wc, ws⟩ := exists_mem_nhds_isClosed_subset (s.ref p).eventually_symm
  let B := jnorm (k+1) g p + 1
  obtain ⟨A, hA, Q, hQ, hb⟩ := mem_prod_iff.mp <|
    (vt.tendsto.eventually (eventually_mem_set.mpr hW)).and
      ((vt.eventually_contDiffAt le_rfl (by simp)).and
        ((vt.tendsto_jnorm le_rfl).eventually_le_const (lt_add_one _)))
  let U := interior Q ∩ interior zone
  have op : IsOpen U := isOpen_interior.inter isOpen_interior
  obtain ⟨K, hK, sub, dep⟩ := local_tent hp vt.tendsto (s.ref p)
    (op.mem_nhds ⟨mem_interior_iff_mem_nhds.mpr hQ, hzone⟩)
  have hl := late (ok.and (eventually_mem_set.mpr hA))
  filter_upwards [tendsto_fst.eventually (hl.and (dep.and cc)),
    tendsto_snd.eventually (eventually_mem_set.mpr hK).eventually_nhds]
  rintro ⟨i, q⟩ ⟨hi, dep, cc⟩ hq
  refine TendsCAt.of_ultrafilter fun f hf => ?_
  let y := fun x => limUnder f (fun i => v i x)
  have lim (x) (hx : x ∈ U) : TendsCAt k f v y x := by
    apply TendsCAt.ascoli (B := B)
    filter_upwards [tendsto_fst.eventually (hi.filter_mono hf),
      tendsto_snd.eventually (op.eventually_mem hx)] with j hj hx
    exact (hb ⟨hj.2, interior_subset hx.1⟩).2
  have slice (x) (hx : x ∈ U) : Sliced (y x) := by
    have hmem := (wc.inter isClosed_isSymm).mem_of_tendsto
      ((lim x hx).tendsto_apply tendsto_const_nhds)
      ((hi.filter_mono hf).mono fun i hi =>
        ⟨(@hb (i, x) ⟨hi.2, interior_subset hx.1⟩).1,
          (hi.1 x (interior_subset hx.2)).reg.sliced.isSymm⟩)
    exact ws hmem.1 hmem.2
  have two (x) (hx : x ∈ U) :
      Reduced (u i) (v i) (d i) x ∧ Reduced (u i) y (d i) x := by
    have hx' := interior_subset hx.2
    have ty := (lim x hx).of_le (show (3:ℕ∞ω) ≤ k by have := s.low; norm_cast; omega)
    exact ⟨hi.self_of_nhds.1 x hx', reduced_limit
      (((s.cont i x).of_le three_high).reindex (tendsto_id.mono_left hf)) ty
      (((cc _ trivial).tendsto_apply tendsto_const_nhds).mono_left hf)
      (s.reg3 i x)
      ⟨ty.contDiffAt, (op.eventually_mem hx).mono slice⟩
      ((hi.filter_mono hf).mono fun _ h => h.1 x hx')⟩
  exact (lim q (sub hq.self_of_nhds)).congr (.of_forall fun _ => rfl)
    ((hq.mono (unique_region dep op sub two)).mono fun _ h => h.symm)

/-! ## Taper -/

def center : Set (V 4) := {p | p 0 = 0 ∧ sp p ∈ core}

theorem closed_center : IsClosed center :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter (closed_ring.preimage continuous_sp)

theorem center_zone : center ⊆ interior zone := fun p hp =>
  mem_interior_iff_mem_nhds.mpr (cone_nhds
    (lt_of_lt_of_le (by norm_num) hp.2.1) (hp.2.2.trans_lt (by norm_num)) (by rw [hp.1]; norm_num))

theorem Scene.vac_away (s : Scene k w g u) (i) (hp : p ∈ field) (hx : sp p ∉ core) :
    Coord.ricci (u i) p = 0 :=
  s.vac_u i p hp fun hr => hx ⟨le_trans (by norm_num) hr.1, hr.2.trans (by norm_num)⟩

variable {v : ι → Met} {χ : V 4 → ℝ}

def taper (χ : V 4 → ℝ) (g v : Met) : Met :=
  fun p => χ p • (v p - g p)

theorem taper_vac [Evolution] [CauchyAPI] [Reduction] [SecondAPI]
    (s : Scene k w g u)
    {d : ι → Data}
    (vt : ∀ p ∈ zone, Tracks k ℓ w u v p)
    (ok : ∀ᶠ i in ℓ, Repaired (u i) (d i) ∧ ∀ p ∈ zone, Reduced (u i) (v i) (d i) p)
    (one : ∀ᶠ p in 𝓝ˢ center, χ p = 1)
    (zero : ∀ᶠ p in 𝓝ˢ (interior zone)ᶜ, χ p = 0)
    (hp : p 0 = 0) :
    ∀ᶠ j in ℓ ×ˢ 𝓝 p, j.2 ∈ field → Coord.ricci (u j.1 + taper χ (u j.1) (v j.1)) j.2 = 0 := by
  by_cases hz : p ∈ interior zone
  · have hg := (s.pair p).right.of_le (show (k:ℕ∞ω) ≤ high k by unfold high; norm_cast; omega)
    have lim := ((vt p (interior_subset hz)).tends s.weight hg).tendsto
    by_cases hc : sp p ∈ core
    · obtain ⟨K, hK, sub, dep⟩ := local_tent hp lim (s.ref p) (isOpen_interior.mem_nhds hz)
      have hχ := one.filter_mono (nhds_le_nhdsSet (show p ∈ center from ⟨hp,hc⟩))
      filter_upwards [tendsto_fst.eventually (ok.and dep), tendsto_snd.eventually hχ.eventually_nhds,
        tendsto_snd.eventually (eventually_mem_set.mpr hK)] with j ⟨⟨data,sol⟩,dep⟩ hχ hx _
      refine (Coord.ricci_congr ?_).trans (vac_region dep sub sol data _ hx)
      filter_upwards [hχ] with x he
      rw [Pi.add_apply, taper, he, one_smul, add_sub_cancel]
    · obtain ⟨K, hK, sub, dep⟩ := local_tent hp lim (s.ref p) (open_off.mem_nhds ⟨hz,hc⟩)
      filter_upwards [tendsto_fst.eventually (ok.and dep),
        tendsto_snd.eventually (eventually_mem_set.mpr hK).eventually_nhds]
        with j ⟨⟨data,sol⟩,dep⟩ hx _
      have vac : ∀ p ∈ off, Coord.ricci (u j.1) p = 0 :=
        fun _ hx => s.vac_away _ (zone_sub (interior_subset hx.1)) hx.2
      refine (Coord.ricci_congr ?_).trans (vac _ (sub hx.self_of_nhds))
      filter_upwards [hx] with x hx
      rw [Pi.add_apply, taper, match_region dep sub sol data vac _ hx, sub_self, smul_zero, add_zero]
  · have away : sp p ∉ core := fun h => hz (center_zone ⟨hp, h⟩)
    have hχ := zero.filter_mono (nhds_le_nhdsSet (show p ∈ (interior zone)ᶜ from hz))
    filter_upwards [tendsto_snd.eventually hχ.eventually_nhds,
      (continuous_sp.continuousAt.tendsto.comp tendsto_snd).eventually
        (closed_ring.isOpen_compl.eventually_mem away)]
      with j hχ away hx
    refine (Coord.ricci_congr ?_).trans (s.vac_away j.1 hx away)
    filter_upwards [hχ] with x he
    rw [Pi.add_apply, taper, he, zero_smul, add_zero]

theorem Scene.edit [Evolution] [Reduction] [SecondAPI] [Constraint.API]
    [Constraint.Adj.API] [CauchyAPI] (s : Scene k w g u)
    {h : ι → ℝ} (hh : Tendsto h ℓ (𝓝 0)) :
    ∃ f, ∀ᶠ i in ℓ, TendsCOn k (𝓝 i) f (f i) univ ∧
      (∀ p, (f i p).IsSymm) ∧ CBall k univ (f i) (w i)⁻¹ ∧ Function.support (f i) ⊆ zone ∧
      ∀ p ∈ field, |p 0| ≤ h i → Coord.ricci (u i + f i) p = 0 := by
  obtain ⟨d, v, vt, cd, ok⟩ := s.solve
  have kc : IsCompact center := (compact_cone ..).of_isClosed_subset closed_center
    (center_zone.trans interior_subset)
  have cc : ∀ᶠ j in ℓ ×ˢ 𝓝ˢ center, TendsCAt k (𝓝 j.1) v (v j.1) j.2 :=
    kc.mem_prod_nhdsSet_of_forall fun p hp => s.local_cont hp.1 (center_zone hp)
      ((vt p (interior_subset (center_zone hp))).tends s.weight
        ((s.pair p).right.of_le (by unfold high; norm_cast; omega)))
      cd (ok.mono fun _ => And.right)
  replace vt : ∀ p ∈ zone, Tracks k ℓ w u v p :=
    fun p hp => (vt p hp).of_le (by norm_cast; omega)
  obtain ⟨A, hA, Q, hQ, cont⟩ := mem_prod_iff.mp cc
  have sub : center ⊆ interior Q ∩ interior zone :=
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr hQ) center_zone
  obtain ⟨χ, hχ, -, one, hz⟩ := exists_contDiff_cutoff_of_isClosed closed_center
    (isOpen_interior.inter isOpen_interior).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr sub)
  replace hχ : ContDiff ℝ k χ := hχ.of_le (WithTop.coe_le_coe.mpr le_top)
  have zero := hz.filter_mono (nhdsSet_mono (compl_subset_compl.mpr inter_subset_right))
  let f i := taper χ (u i) (v i)
  have lim : TendsCOn k ℓ (fun i => w i • f i) 0 zone := by
    intro p hp
    refine (hχ.contDiffAt.tendsCAt.smul (vt p hp)).congr ?_ ?_
    · exact Eventually.of_forall fun _ => smul_comm _ _ _
    · exact Eventually.of_forall fun p => smul_zero _
  have vac : ∀ᶠ i in ℓ, ∀ p ∈ field, |p 0| ≤ h i → Coord.ricci (u i + f i) p = 0 := by
    suffices ∀ᶠ i in ℓ, ∀ p ∈ field,
        p ∈ field → |p 0| ≤ h i → Coord.ricci (u i + f i) p = 0 from
      this.mono fun _ hv p hp => hv p hp hp
    apply (show IsCompact field from compact_cone ..).eventually_all
    intro p _
    by_cases hp : p 0 = 0
    · exact (taper_vac s vt ok one zero hp).mono fun _ h hx _ => h hx
    · have ht := (hh.comp (@tendsto_fst _ _ ℓ (𝓝 p))).eventually_lt
        ((continuous_apply 0).abs.continuousAt.tendsto.comp tendsto_snd) (abs_pos.mpr hp)
      exact ht.mono fun _ h _ ht => (h.not_ge ht).elim
  refine ⟨f, ?_⟩
  filter_upwards [lim.shrinks_cBall (k := k) le_rfl (compact_cone ..) 1 one_pos, vac, ok, hA]
    with i cb hv ⟨_, sol⟩ hi
  have off : ∀ p ∉ zone, f i p = 0 := by
    intro p hp
    have hc : p ∈ (interior zone)ᶜ := fun h => hp (interior_subset h)
    rw [show f i p = χ p • _ from rfl,
      (zero.filter_mono (nhds_le_nhdsSet hc)).self_of_nhds, zero_smul]
  have sup : Function.support (f i) ⊆ zone := fun p hp => by
    by_contra hz
    exact hp (off p hz)
  refine ⟨?_, ?_, ?_, sup, hv⟩
  · intro p _
    by_cases hp : p ∈ Q
    · exact hχ.contDiffAt.tendsCAt.smul ((@cont (i, p) ⟨hi, hp⟩).sub
        ((s.cont i p).of_le (by unfold high; norm_cast; omega)))
    · have hp' : p ∈ (interior Q ∩ interior zone)ᶜ := fun e => hp (interior_subset e.1)
      have e := hz.filter_mono (nhds_le_nhdsSet hp')
      have vanish {q} (hq : χ q = 0) (i) : f i q = 0 := by rw [show f i q = χ q • _ from rfl, hq, zero_smul]
      exact tendsCAt_fixed.congr ((tendsto_snd.eventually e).mono fun _ h => (vanish h _).symm)
        (e.mono fun _ h => (vanish h _).symm)
  · intro p
    by_cases hp : p ∈ zone
    · exact ((sol p hp).reg.sliced.isSymm.sub (sol p hp).cmp.sliced.isSymm).smul _
    · rw [off p hp]; exact Matrix.isSymm_zero
  · refine CBall.of_singleton (inv_nonneg.mpr (zero_le_one.trans (s.size i))) fun p _ => ?_
    have hw : 0 < w i := zero_lt_one.trans_le (s.size i)
    have hc := cb.smul (w i)⁻¹
    rw [inv_smul_smul₀ hw.ne', abs_of_pos (inv_pos.mpr hw), mul_one] at hc
    by_cases hp : p ∈ zone
    · exact hc.singleton hp
    exact (CBall.zero.mono hc.nonneg).congr_nhds (by
      rintro _ rfl
      exact (closed_cone.isOpen_compl.eventually_mem hp).mono off)

/-! ## Periodization -/

abbrev Cover := Mask field (interior band)

theorem field_band : field ⊆ interior band := fun p hp =>
  mem_interior_iff_mem_nhds.mpr <| show cone 0.04 0.2 0.02 ∈ 𝓝 p from cone_nhds
    (lt_of_lt_of_le (by norm_num) hp.2.1) (hp.2.2.trans_lt (by norm_num))
    (hp.1.trans_lt (by norm_num))

theorem cover_exists : Nonempty Cover :=
  mask (compact_cone ..) isOpen_interior field_band
    (fun _ hp => ((norm_le_rad _).trans hp.2.2).trans_lt (by norm_num))

theorem extend_lim (m : Cover) (hn : n ≤ ∞) {l : Filter ι}
    (hu : TendsCOn n l u g band) (hs : ∀ p ∈ band, Sliced (g p)) (p) :
    TendsCAt n l (m.extend ∘ u) (m.extend g) p ∧ Sliced (m.extend g p) := by
  suffices ∀ p, TendsCAt n l (cut m.χ ∘ u) (cut m.χ g) p ∧ Sliced (cut m.χ g p) from
    ⟨(wrap_cd (m.ψcd.of_le hn)).contDiffAt.tendsCAt.andThen (this _).1, (this _).2⟩
  intro p
  by_cases hp : p ∈ band
  · exact ⟨((tendsCAt_fixed.sub (m.χcd.of_le hn).contDiffAt.tendsCAt).prodMk
      (hu p hp)).post (flatten_smooth.of_le hn).contDiffAt, (hs _ hp).flatten _⟩
  have he : p ∉ interior band ∩ m.floor := fun h => hp (interior_subset h.1)
  refine ⟨tendsCAt_fixed.congr ?_ (m.cut_off g he).symm,
    by rw [(m.cut_off g he).eq_of_nhds]; exact sliced_eta _⟩
  filter_upwards [tendsto_snd.eventually (m.off p he)] with j hj
  simp [cut, hj]

theorem extend_track (m : Cover) (hn : n ≤ ∞)
    (h : ∀ p ∈ interior band, Pair n ℓ w (fun _ => g) u g p) :
    Tracks n ℓ w (fun _ => m.extend g) (fun i => m.extend (u i)) p := by
  suffices ∀ p, Tracks n ℓ w (fun _ => cut m.χ g) (fun i => cut m.χ (u i)) p from
    (wrap_cd (m.ψcd.of_le hn)).contDiffAt.tendsCAt.andThen (this _)
  intro p
  by_cases hp : p ∈ interior band
  · exact (((Pair.refl
      (tendsCAt_fixed.sub (m.χcd.of_le hn).contDiffAt.tendsCAt)).prod
        (h p hp)).post flatten_smooth.contDiffAt hn).track
  · refine tendsCAt_fixed.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [tendsto_snd.eventually (m.off p (fun hx => hp hx.1))] with j hj
    simp [cut, hj]
    rfl

theorem rad_near {x y : V 3} (hx : rad x = 0.125)
    (hy : dist y x < 0.001) : rad y ∈ Ioo 0.11 0.14 := by
  have h : |rad y - rad x| < 2 * 0.001 :=
    ((abs_rad_sub_rad_le ..).trans (rad_le _)).trans_lt <|
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (Real.sqrt_le_iff.mpr (by constructor <;> norm_num))
        ((dist_eq_norm y x) ▸ hy)
        (norm_nonneg _) (by norm_num)
  rw [hx, abs_lt] at h
  constructor <;> linarith only [h.1,h.2]

theorem clear [SecondAPI] [Constraint.KID_API] (m : Cover)
    (hg : ∀ p ∈ band, ContDiffAt ℝ (high k) g p)
    (hs : ∀ p ∈ band, Sliced (g p))
    (hv : ∀ p ∈ band, Coord.ricci g p = 0)
    (hw : ∃ y, rad y = 0.125 ∧ Coord.WBall g (tx 0 y) 0.001) :
    Clear 0.11 0.14 (Coord.sliceData (m.extend g) 0) := by
  obtain ⟨x,hx,w⟩ := hw
  have sq : ∀ z ∈ Metric.ball (tx 0 x) 0.001, z ∈ field := by
    intro z hz
    have hd := (dist_sp_le z (tx 0 x)).trans_lt hz
    rw [sp_tx] at hd
    have hr := rad_near hx hd
    refine ⟨?_, le_trans (by norm_num) hr.1.le, hr.2.le.trans (by norm_num)⟩
    have ht := (dist_le_pi_dist z (tx 0 x) 0).trans_lt hz
    simpa [Real.dist_eq] using ht.le.trans (by norm_num : (0.001:ℝ) ≤ 0.01)
  have sub := fun z hz => interior_subset (field_band (sq z hz))
  have reg (z) (hz : z ∈ Metric.ball (tx 0 x) 0.001) : Middle.Reg 40 g z :=
    ⟨(hg z (sub z hz)).of_le (by unfold high; norm_cast; omega),
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (field_band (sq z hz)))).mono hs⟩
  refine ⟨Metric.ball x 0.001, ⟨x, Metric.mem_ball_self (by norm_num)⟩, Metric.isOpen_ball,
    fun _ hz => rad_near hx hz, ?_⟩
  intro y hy
  refine Constraint.KID_API.witness_of_wBall (Λ := 0) (by constructor <;> norm_num)
    (fun z hz => (reg z hz).metric) (fun z hz => hs z (sub z hz))
    (fun z hz => by rw [hv z (sub z hz), zero_smul]) w y (hy.congr Metric.isOpen_ball ?_)
  intro z hz
  have hr := rad_near hx hz
  have h : z ∈ diskPart :=
    ⟨le_trans (by norm_num) hr.1.le, hr.2.le.trans (by norm_num)⟩
  exact Coord.sliceData_congr (m.agree g (m.near _ (disk_field h)))

section
variable [Evolution] [Reduction] [SecondAPI] [Constraint.KID_API]
  [Constraint.API] [Constraint.Adj.API] [CauchyAPI]

theorem edit_band (hk : 100 ≤ k)
    (hg : ∀ p ∈ band, ContDiffAt ℝ (high k) g p)
    (hs : ∀ p ∈ band, Sliced (g p))
    (hv : ∀ p ∈ band, Coord.ricci g p = 0)
    (hw : ∃ y, rad y = 0.125 ∧ Coord.WBall g (tx 0 y) 0.001)
    (uc : ∀ i, TendsCOn (high k) (𝓝 i) u (u i) band)
    (us : ∀ i, ∀ p ∈ band, Sliced (u i p))
    (uv : ∀ i, ∀ p ∈ band, R p ∉ Icc 0.12 0.13 → Coord.ricci (u i) p = 0)
    (tr : ∀ p ∈ interior band, Tracks (high k) ℓ w (fun _ => g) u p)
    (wt : Weight ℓ w) (size : ∀ i, 1 ≤ w i)
    {h : ι → ℝ} (hh : Tendsto h ℓ (𝓝 0)) :
    ∃ f, ∀ᶠ i in ℓ, TendsCOn k (𝓝 i) f (f i) univ ∧ Edit k (h i) (w i)⁻¹ (u i) (f i) := by
  obtain ⟨m⟩ := cover_exists
  have hn : (high k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have ref := extend_lim m hn (l := ℓ) (fun p hp => (hg p hp).tendsCAt) hs
  have cont i := extend_lim m hn (uc i) (us i)
  have scene : Scene k w (m.extend g) (fun i => m.extend (u i)) := by
    refine ⟨hk, wt, size, ?_, fun p => (ref p).2,
      fun i p => ⟨(cont i p).1.contDiffAt, .of_forall fun _ => (cont i _).2⟩,
      ?_, ?_, clear m hg hs hv hw, fun i p => (cont i p).1⟩
    · intro p
      have xt := extend_track m hn (fun z hz =>
        let l := (hg z (interior_subset hz)).tendsCAt (l := ℓ)
        Pair.mk l ((tr z hz).tends wt l) (tr z hz)) (p := p)
      exact ⟨(ref p).1, xt.tends wt (ref p).1, xt⟩
    · exact fun p hp => (Coord.ricci_congr (m.agree _ (m.near _ hp))).trans
        (hv p (interior_subset (field_band hp)))
    · exact fun i p hp hx => (Coord.ricci_congr (m.agree _ (m.near _ hp))).trans
        (uv i p (interior_subset (field_band hp)) hx)
  obtain ⟨f, ev⟩ := scene.edit hh
  refine ⟨f, ?_⟩
  filter_upwards [ev, hh.eventually_le_const (by norm_num : (0:ℝ)<0.01)]
    with i ⟨cc,sym,cb,sup,vac⟩ ht
  have zero : ∀ p ∉ zone, f i p = 0 :=
    fun p hp => not_ne_iff.mp (fun hn => hp (sup hn))
  refine ⟨cc, sym, cb, fun _ hp => zero _ fun h =>
    hp (interior_subset (field_band (zone_sub h))), ?_⟩
  intro p hp h
  by_cases hx : p ∈ field
  · exact (Coord.ricci_congr ((m.agree _ (m.near _ hx)).symm.add (.refl _ (f i)))).trans (vac p hx h)
  · have hz : p ∈ (zone)ᶜ := fun he => hx (zone_sub he)
    have hu : u i + f i =ᶠ[𝓝 p] u i := by
      filter_upwards [closed_cone.isOpen_compl.eventually_mem hz] with x hx
      rw [Pi.add_apply, zero _ hx, add_zero]
    exact (Coord.ricci_congr hu).trans (uv i p hp (fun hr =>
      hx ⟨h.trans ht, le_trans (by norm_num) hr.1, hr.2.trans (by norm_num)⟩))

public theorem makeAPI : API := by
  constructor
  intro k hk g hg hs hv witness
  by_contra! neg
  let c := fun i : ℕ => (i:ℝ)+1
  have cpos (i) : 0 < c i := by unfold c; positivity
  have limit : Tendsto (fun i => (c i)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have lim := limit.comp (show Tendsto Prod.fst ℓ atTop from tendsto_comap)
  choose δ hd a ac us ub uv fail using fun i =>
    neg (c i)⁻¹ (inv_pos.mpr (cpos i)) ((c i)⁻¹ * (c i)⁻¹)
      (mul_pos (inv_pos.mpr (cpos i)) (inv_pos.mpr (cpos i))) (c i) (cpos i)
  let w i := (c i * δ i)⁻¹
  have pos (i) := mul_pos (cpos i) (hd i).1
  have up (i) : c i * δ i ≤ (c i)⁻¹ := (mul_le_mul_of_nonneg_left (hd i).2 (cpos i).le).trans
    (by rw [← mul_assoc, mul_inv_cancel₀ (cpos i).ne', one_mul])
  have size (i) : 1 ≤ w i := (one_le_inv₀ (pos i)).mpr ((up i).trans
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))))
  have wt : Weight ℓ (fun i => w i.1) := by
    refine ⟨Eventually.of_forall fun i => (zero_lt_one.trans_le (size i.1)).ne', 0, ?_⟩
    simp only [w, inv_inv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun i => (pos i.1).le) (fun i => up i.1)
  let u (i : ι) := a i.1 i.2
  have tr (p) (hp : p ∈ interior band) :
      Tracks (high k) ℓ (fun i => w i.1) (fun _ => g) u p := by
    have cb (i : ι) : CBall (high k) band (w i.1 • (u i - g)) (c i.1)⁻¹ := by
      refine ((ub i.1 i.2).smul _).mono ?_
      rw [abs_of_pos (zero_lt_one.trans_le (size i.1)), show w i.1 = (c i.1)⁻¹ * (δ i.1)⁻¹ by simp [w, mul_comm],
        mul_assoc, inv_mul_cancel₀ (hd i.1).1.ne', mul_one]
    have ev := tendsto_snd (f := ℓ) |>.eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hp))
    exact TendsCAt.of_tendsto_jnorm (f := fun i => w i.1 • (u i - g))
      (ev.mono fun _ h => (cb _).contDiffAt _ h)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim.comp tendsto_fst)
        (Eventually.of_forall fun _ => jnorm_nonneg ..) (ev.mono fun _ h => (cb _).bound _ h))
  have uc (i : ι) : TendsCOn (high k) (𝓝 i) u (u i) band := by
    intro p hp
    refine ((ac i.1 i.2 p hp).reindex continuous_snd.continuousAt).congr ?_ .rfl
    have near : ∀ᶠ j in 𝓝 i, j.1 = i.1 := (isOpen_discrete {i.1} |>.preimage continuous_fst).mem_nhds rfl
    filter_upwards [tendsto_fst.eventually near] with j hj
    simp [u, hj]
  obtain ⟨f, ev⟩ := edit_band hk hg hs hv witness uc
    (fun i => us i.1 i.2) (fun i => uv i.1 i.2) tr wt (fun i => size i.1) lim
  obtain ⟨s, hs, good⟩ := ev
  obtain ⟨n, hn⟩ := (eventually_mem_set.mpr hs).exists
  obtain ⟨x, hx⟩ := fail n (fun y => f (n,y))
  obtain ⟨cc, edit⟩ := @good (n,x) hn
  simp only [w, inv_inv] at edit
  exact hx (fun p hp => (cc p hp).reindex (continuousAt_const.prodMk continuousAt_id)) edit

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Roll.Binding.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Binding

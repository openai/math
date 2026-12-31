module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Drain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WallBoundaryFGRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Faint
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact PEC sweeps for wall records

ADn3. From the bottom controls of a Foundation, construct solutions
on a common neighborhood of the triangle. Restore original conformal
scale and arrange agreement with reference fields even through-wall
at the seam. Control dependence in finite regularity; regular solutions on
the pasts of points that we use; full CEFE propagation.

Here and in Estimate the PDE arguments take place directly on drained
compacts via the Sweep API. We upgrade regularity locally by taking the
entire past of a point. All higher order and secant estimates will use
this localization too; we do not need a separate smooth comparison
solution on an irregular past boundary.

* `Setting.exists_ensemble`: solutions and pane fields
* `Venue`: setting for estimates at a usable point
* `Ensemble.perfect`: geometric conclusions after restoring scale
* `Ensemble.send`, `Ensemble.correct`: observation formulas
* `Ensemble.support`: invisibility outside the causal future
* `Ensemble.uniform`: uniform control of the observed values
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PayGrade

open _root_.Filter _root_.Set Ultra CEFE Sweep
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar

/-! ## Setting -/

variable {E : Type} [AddCommGroup E] [Module ℝ E] (F : Foundation E) (L : Lens)

/-- Range for continuity estimates over the triangle. -/
def span := 10^8 * L.mode.w

/-- Regularity needed for these estimates. -/
def paid := Sweep.price (span L)

/-- Regularity on a Venue: with the localized smooth upgrade when applicable. -/
def peak := L.mode.level (paid L)

attribute [fees] span paid peak
attribute [local fees] Sweep.price

lemma paid_order : (paid L : ℕ∞ω) ≤ Foundation.order L := by paygrade

lemma span_four : (4 : ℕ∞ω) ≤ span L := by paygrade

abbrev room : Room := ⟨drum, F.P, F.mother⟩

/-- The joint construction (sweep family and its corresponding Pane family). -/
structure Company (E : Type) where
  U : Set E
  O : Set (V 4)
  y : E → Wave
  pane : E → Pane

variable (C : Company E)

abbrev Company.g (C : Company E) (u : E) : Met := (C.pane u).g

structure Works (O : Set (V 4)) (u : E) (y : Wave) : Prop where
  mem : u ∈ F.U
  solve : Solution (room F) O (F.bottom u) y
  high : ∀ p ∈ O, ContDiffAt ℝ (paid L) y p

def Facing (Y : Pane) : Prop :=
  ∀ p ∈ L.B.K,
    (depth p = 0 → Y.z p = 0) ∧ (0 < depth p → 0 < Y.z p)

variable [TopologicalSpace E]

structure Setting : Prop where
  ready : F.Ready L
  focus : L.Focus

structure Ensemble : Prop extends Setting F L where
  open_control : IsOpen C.U
  zero : 0 ∈ C.U
  nbd : C.O ∈ 𝓝ˢ L.B.K
  start : C.y 0 = F.mother
  start_g : C.g 0 = L.B.g₀
  works : ∀ u ∈ C.U, Works F L C.O u (C.y u)
  fits : ∀ u ∈ C.U, L.B.Fits 4 (C.g u)
  /-- Near the triangle the conformal change holds through the wall. -/
  drawn : ∀ p ∈ L.B.K, ∀ᶠ q in 𝓝 p, ∀ u,
    F.P.metric (C.y u) q = (F.scale q)^2 • (C.pane u).g q ∧
      (C.y u q).I.Ω = F.scale q * (C.pane u).z q
  facing : ∀ u ∈ C.U, Facing L (C.pane u)

/-! ## Construction -/

def cutPane (χ : V 4 → ℝ) (y : Wave) : Pane where
  g p := L.B.g₀ p +
    (χ p * (F.scale p ^ 2)⁻¹) • (F.P.metric y p - F.P.metric F.mother p)
  z p := (F.scale p)⁻¹ * (y p).I.Ω

variable {F L C} {χ : V 4 → ℝ}

variable {p : V 4} {y : E → Wave}

namespace Setting

omit [TopologicalSpace E] in
private lemma start_cut (F : Foundation E) (L : Lens) (χ : V 4 → ℝ) :
    (cutPane F L χ F.mother).g = L.B.g₀ := by
  simp [cutPane]

variable (s : Setting F L)
include s

lemma scale_cd {k : ℕ∞ω} (hk : k ≤ ∞) : ContDiffAt ℝ k F.scale p :=
  s.ready.scale_cd.contDiffAt.of_le hk

private lemma tends_cut (hp : p ∈ band L.B.R)
    (hy : TendsCAt 4 (𝓝 0) y F.mother p) (hc : ContDiffAt ℝ 4 χ p) :
    TendsCAt 4 (𝓝 0) (fun u => (cutPane F L χ (y u)).g) L.B.g₀ p := by
  have ha : ContDiffAt ℝ 4 F.P.a p :=
    (s.ready.regular p hp).2.reg.self_of_nhds.of_le (by paygrade)
  have hm : TendsCAt 4 (𝓝 0) (fun u => F.P.metric (y u)) (F.P.metric F.mother) p :=
    ((hy.prodMk ha.tendsCAt).post cd_coframe.contDiffAt).post cd_compactMetric.contDiffAt
  rw [← start_cut F L χ]
  exact (s.focus.safe.cd p hp).tendsCAt.add <|
    (hc.mul (((s.scale_cd (by decide)).pow 2).inv
      (pow_ne_zero _ (s.ready.scale_pos p).ne'))).tendsCAt.smul
        (hm.sub hm.contDiffAt.tendsCAt)

private lemma fits_cut (hc : ContDiff ℝ 4 χ)
    {A : Set (V 4)} (hA : IsCompact A)
    (hin : ∀ p ∈ A, p ∈ band L.B.R ∧ TendsCAt 4 (𝓝 0) y F.mother p)
    (hout : ∀ p, p ∉ A → χ =ᶠ[𝓝 p] 0) :
    ∀ᶠ u in 𝓝 0, L.B.Fits 4 (cutPane F L χ (y u)).g := by
  let g u := (cutPane F L χ (y u)).g
  let Good u p := ContDiffAt ℝ 4 (g u) p ∧ jnorm 4 (g u - L.B.g₀) p ≤ L.B.eps
  have ev : ∀ᶠ u in 𝓝 0, ∀ p ∈ A, Good u p :=
    hA.eventually_all fun p hp => by
      have h := s.tends_cut (hin p hp).1 (hin p hp).2 hc.contDiffAt
      exact (h.eventually_contDiffAt le_rfl (by decide)).and
        ((h.tendsto_jnorm_sub (by decide : ((4 : ℕ) : ℕ∞ω) ≤ 4)).eventually
          (ge_mem_nhds s.focus.safe.eps_pos))
  filter_upwards [ev] with u hu
  have ok (p) (hp : p ∈ band L.B.R) : Good u p := by
    by_cases h : p ∈ A
    · exact hu p h
    have eq : g u =ᶠ[𝓝 p] L.B.g₀ := by
      filter_upwards [hout p h] with _ eq
      simp [g, cutPane, eq]
    refine ⟨(s.focus.safe.cd p hp).congr_of_eventuallyEq eq, ?_⟩
    rw [jnorm_congr (eq.sub .rfl), sub_self, jnorm_zero_fun]
    exact s.focus.safe.eps_pos.le
  refine ⟨fun p hp => (ok p hp).1, fun p hp => ?_, fun p hp => (ok p hp).2⟩
  have sym v : (F.P.metric v p).IsSymm := (isSymm_eta 4).pull _
  exact (s.focus.safe.symm p hp).add (((sym _).sub (sym _)).smul _)

private lemma cut_eq (hp : p ∈ band L.B.R) (h : χ p = 1) (v : Wave) :
    F.P.metric v p = (F.scale p)^2 • (cutPane F L χ v).g p ∧
    (v p).I.Ω = F.scale p * (cutPane F L χ v).z p := by
  have hn := (s.ready.scale_pos p).ne'
  dsimp [cutPane]
  rw [h, one_mul, smul_add, smul_inv_smul₀ (pow_ne_zero 2 hn),
    ← s.ready.metric p hp, add_sub_cancel, mul_inv_cancel_left₀ hn]
  exact ⟨rfl, rfl⟩

private lemma tends_z (hy : TendsCAt 4 (𝓝 0) y F.mother p) (hb : band L.B.R ∈ 𝓝 p) :
    TendsCAt 4 (𝓝 0) (fun u => (cutPane F L χ (y u)).z) depth p := by
  have h := ((s.scale_cd (by decide)).inv (s.ready.scale_pos p).ne').tendsCAt.mul
    hy.fst.fst.fst
  refine h.congr (.of_forall fun _ => rfl) ?_
  filter_upwards [hb] with q hq
  change (F.scale q)⁻¹ * (F.mother q).I.Ω = _
  rw [s.ready.factor q hq, inv_mul_cancel_left₀ (s.ready.scale_pos q).ne']

omit s [Module ℝ E] in
private lemma side {z : E → V 4 → ℝ} (hz : TendsCAt 4 (𝓝 0) z depth p)
    (hd : 0 ≤ depth p) (hn : depth p = 0 → fderiv ℝ depth p ≠ 0)
    (h0 : ∀ᶠ a in 𝓝 (0 : E) ×ˢ 𝓝 p, depth a.2 = 0 → z a.1 a.2 = 0) :
    ∀ᶠ a in 𝓝 (0 : E) ×ˢ 𝓝 p, (depth a.2 = 0 → z a.1 a.2 = 0) ∧
      (0 < depth a.2 → 0 < z a.1 a.2) := by
  refine h0.and ?_
  rcases hd.eq_or_lt with hd|hd
  · have cd := hz.contDiffAt.of_le (by decide : (1 : ℕ∞ω) ≤ 4)
    have hq := cd.tendsCAt.quot (n := 0) (hz.of_le (by decide)) (by decide) hn h0
      (.of_forall fun _ => id)
    have hp := Division.quot_pos cd cd (hn hd.symm) (hn hd.symm) hd.symm
      (.of_forall fun _ => ⟨1, one_pos, (one_mul _).symm⟩)
    filter_upwards [hq.tendsto.eventually (lt_mem_nhds hp), h0] with a ha he
    intro hd
    rw [← Division.quot_mul he]
    exact mul_pos ha hd
  · exact (hz.tendsto.eventually (lt_mem_nhds hd)).mono fun _ h _ => h

lemma compact : IsCompact L.B.K := s.focus.safe.compact_K

lemma band_nhd (hp : p ∈ L.B.K) : band L.B.R ∈ 𝓝 p :=
  open_band.mem_nhds (s.focus.safe.K_band hp)

lemma corner : ∀ x ∈ drum.rim, SmoothNear F.P.a (tx 0 x) := by
  intro x hx
  have h := mem_rim.mp hx
  have hp : tx 0 x ∈ L.B.K := by
    rw [s.focus.safe.bottom_iff, h]
    exact ⟨le_rfl, s.focus.safe.Z_pos.le⟩
  have hn : L.B.gap (tx 0 x) < 0 := by
    rw [Box.gap_tx, zero_add]
    exact s.focus.safe.wall_neg h
  exact (s.ready.smooth _ (s.focus.pre _ hp hn)).2.reg

lemma drained : Drained drum (F.P.lor F.mother) L.B.K :=
  (s.focus.safe.ready s.focus.safe.agrees.toFits.three).drained_K fun _ hp =>
    ((eventually_mem_set.mpr (s.band_nhd hp)).mono fun _ h =>
      ⟨_, pow_pos (s.ready.scale_pos _) 2, s.ready.metric _ h⟩).filter_mono nhdsWithin_le_nhds

omit s in
lemma depth_ne (h : depth p = 0) : fderiv ℝ depth p ≠ 0 := by
  intro he
  refine grad_depth_ne (h.trans_lt (pow_pos radius_pos 2)) (funext fun i => ?_)
  rw [grad, pd, he]
  rfl

lemma in_band (hp : p ∈ L.B.K) : p ∈ band L.B.R :=
  mem_of_mem_nhds (s.band_nhd hp)

omit s [TopologicalSpace E] in
private lemma zero_wall {v : Wave} (hp : p ∈ drum.wall) (h : F.P.Sol drum v p) :
    (cutPane F L χ v).z p = 0 := by
  have e : (v p).I = (F.P.shadow p).I :=
    sub_eq_zero.mp (congrArg State.I (h.bc hp))
  dsimp [cutPane]
  rw [e, (h.valid.wallLaw hp).law.adap.Ω, mul_zero]

variable {O : Set (V 4)}

private lemma facing (ho : O ∈ 𝓝ˢ L.B.K)
    (hy : ∀ᶠ u in 𝓝 0, Works F L O u (y u))
    (ht : TendsCOn 4 (𝓝 0) y F.mother L.B.K) :
    ∀ᶠ u in 𝓝 0, Facing L (cutPane F L χ (y u)) := by
  refine s.compact.eventually_all fun p hp =>
    side (s.tends_z (ht p hp) (s.band_nhd hp)) hp.2.1 depth_ne ?_
  filter_upwards [tendsto_fst.eventually hy, tendsto_snd.eventually
      (eventually_mem_set.mpr (mem_nhdsSet_iff_forall.mp ho p hp))]
    with ⟨u, q⟩ hu hq
  intro h
  exact zero_wall (mem_wall.mpr h)
    (hu.solve.sol q ⟨hq, drum.wall_subset_tube (mem_wall.mpr h)⟩)

open scoped Manifold in
private lemma exists_cut (ho : O ∈ 𝓝ˢ L.B.K)
    (hy : ∀ᶠ u in 𝓝 0, Works F L O u (y u))
    (hs : y 0 = F.mother)
    (ht : ∀ p ∈ L.B.K, ∀ᶠ q in 𝓝 p, TendsCAt 4 (𝓝 0) y F.mother q) :
    ∃ C, Ensemble F L C := by
  obtain ⟨A, ⟨hn, hc⟩, hin⟩ :=
    s.compact.nhdsSet_basis_isCompact.mem_iff.mp <|
      eventually_nhdsSet_iff_forall.mpr fun p hp =>
        (eventually_mem_set.mpr (s.band_nhd hp)).and (ht p hp)
  have hsub : L.B.K ⊆ interior A := subset_interior_iff_mem_nhdsSet.mpr hn
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V 4)
    (n := 4) isOpen_interior.isClosed_compl s.compact.isClosed
    (disjoint_compl_left.mono_right hsub)
  have cd : ContDiff ℝ 4 χ := contMDiff_iff_contDiff.mp χ.contMDiff
  have fit := s.fits_cut cd hc (fun _ hp => hin hp)
    (fun p hp => h0.filter_mono (nhds_le_nhdsSet (show p ∈ (interior A)ᶜ from fun h => hp (interior_subset h))))
  have ht' : TendsCOn 4 (𝓝 0) y F.mother L.B.K := fun p hp => (ht p hp).self_of_nhds
  obtain ⟨U, hu, op, hz⟩ := mem_nhds_iff.mp
    (hy.and (fit.and (s.facing (χ := χ) ho hy ht')))
  refine ⟨⟨U, O, y, fun u => cutPane F L χ (y u)⟩,
    s, op, hz, ho, hs, ?_,
    fun _ h => (hu h).1, fun _ h => (hu h).2.1, ?_, fun _ h => (hu h).2.2⟩
  · change (cutPane F L χ (y 0)).g = _
    rw [hs, start_cut]
  · intro p hp
    filter_upwards [s.band_nhd hp, h1.filter_mono (nhds_le_nhdsSet hp)]
      with _ h hχ _ using s.cut_eq h hχ _

/-! ## Compact solutions -/

lemma reg (hp : p ∈ L.B.K) :
    ContDiffAt ℝ (Foundation.order L) F.mother p ∧ ContDiffAt ℝ (Foundation.order L) F.P.a p :=
  let h := s.ready.regular p (s.in_band hp)
  ⟨h.1, h.2.reg.self_of_nhds⟩

lemma nice (hp : p ∈ L.B.K) :
    ∀ᶠ q in 𝓝[drum.tube] p, F.P.Nice drum q :=
  eventually_nhdsWithin_iff.mpr
    ((eventually_mem_set.mpr (s.band_nhd hp)).mono fun q h h' => (s.ready.exact q ⟨h, h'⟩).2)

lemma site {D : Set (V 4)} (hd : D ⊆ L.B.K)
    (ho : O ∈ 𝓝ˢ L.B.K) {b v} (hv : Solution (room F) O b v)
    (hdr : Drained drum (F.P.lor v) D) {k} (hk : 2 ≤ k)
    (hc : ∀ p ∈ D,
      ContDiffAt ℝ (Sweep.price k) F.mother p ∧
      ContDiffAt ℝ (Sweep.price k) F.P.a p ∧ ContDiffAt ℝ (Sweep.price k) v p) :
    Site (room F) D v k :=
  ⟨hk, rfl, s.corner, hc,
   fun p hp =>
    (hv.near_sol (mem_nhdsSet_iff_forall.mp ho p (hd hp))).and (s.nice (hd hp)), hdr⟩

private lemma reference :
    ∃ O ∈ 𝓝ˢ L.B.K, Works F L O 0 F.mother := by
  let O := {p ∈ band L.B.R | p 0 = 0 → F.mother p = F.bottom 0 (sp p)}
  refine ⟨O, mem_nhdsSet_iff_forall.mpr fun p hp => ?_, s.ready.zero,
    ⟨normed_m _, fun p hp => (s.ready.exact p ⟨hp.1.1, hp.2⟩).1, ?_⟩,
    fun p hp => (s.ready.regular p hp.1).1.of_le (paid_order L)⟩
  · by_cases h : p 0 = 0
    · have hx : tx 0 (sp p) ∈ L.B.K := by rw [← h, tx_sp]; exact hp
      filter_upwards [s.band_nhd hp, continuous_sp.continuousAt.eventually
          (s.ready.start (sp p) hx)]
        with q hb he
      refine ⟨hb, fun h => ?_⟩
      rw [he, Function.comp_apply, show tx 0 (sp q) = q by rw [← h, tx_sp]]
    · filter_upwards [s.band_nhd hp, (continuous_apply 0).continuousAt.eventually_ne h]
        with _ hb hn using ⟨hb, fun h => (hn h).elim⟩
  · intro x hx
    simpa only [sp_tx] using hx.1.2 (tx_zero ..)

lemma corners {u : E} (hu : u ∈ F.U) :
    ∀ᶠ w in 𝓝 u, Corners (room F) (F.bottom w) :=
  (eventually_mem_set.mpr (s.ready.open_control.mem_nhds hu)).mono fun _ h => s.ready.corner _ h

lemma low {u : E} (hu : u ∈ F.U) {k : ℕ} (hk : k ≤ Foundation.order L) :
    ∀ x, tx 0 x ∈ L.B.K → ∀ᶠ z in 𝓝 x, TendsCAt k (𝓝 u) F.bottom (F.bottom u) z :=
  fun x hx => (s.ready.low u hu x hx).mono fun _ h => h.of_le (Nat.cast_le.mpr hk)

variable [WP] [Propagation] [Seeley.Theory]

lemma tends_span {u : E}
    (ho : O ∈ 𝓝ˢ L.B.K) (hy : ∀ᶠ v in 𝓝 u, Works F L O v (y v))
    (hd : Drained drum (F.P.lor (y u)) L.B.K) :
    ∀ p ∈ L.B.K, ∀ᶠ q in 𝓝 p, TendsCAt (span L) (𝓝 u) y (y u) q := by
  have hu := hy.self_of_nhds
  have hs := s.site Subset.rfl ho hu.solve hd (by paygrade : 2 ≤ span L)
    fun p hp => ⟨(s.reg hp).1.of_le (paid_order L), (s.reg hp).2.of_le (paid_order L),
      hu.high p (subset_of_mem_nhdsSet ho hp)⟩
  exact (hs.perturb ho hu.solve (s.corners hu.mem) (s.low hu.mem (by paygrade))).2 y
    (hy.mono fun _ h => h.solve)

/-- Existence of the common solutions and panes. -/
lemma exists_ensemble : ∃ C, Ensemble F L C := by
  classical
  obtain ⟨O, ho, hw⟩ := s.reference
  have cap : (Sweep.price (paid L) : ℕ∞ω) ≤ Foundation.order L := by paygrade
  have hs := s.site Subset.rfl ho hw.solve s.drained (by paygrade : 2 ≤ paid L)
    fun _ hp => ⟨(s.reg hp).1.of_le cap, (s.reg hp).2.of_le cap,
      (s.reg hp).1.of_le cap⟩
  obtain ⟨V, hv, ex⟩ :=
    (hs.perturb ho hw.solve (s.corners hw.mem) (s.low hw.mem (by paygrade))).1
  let P u := Works F L (V ∩ O) u
  let y u := if u = 0 then F.mother else Classical.epsilon (P u)
  have start : y 0 = F.mother := ite_eq_left rfl
  have hy : ∀ᶠ u in 𝓝 0, P u (y u) := by
    filter_upwards [ex, s.ready.open_control.mem_nhds hw.mem]
      with u ⟨z, hz, h⟩ hu
    by_cases e : u = 0
    · rw [e, start]
      exact ⟨hw.mem, hw.solve.mono inter_subset_right, fun _ hp => hw.high _ hp.2⟩
    · rw [show y u = Classical.epsilon (P u) from ite_eq_right e]
      exact Classical.epsilon_spec (p := P u)
        ⟨z, hu, hz.mono inter_subset_left, fun _ hp => h _ hp.1⟩
  refine s.exists_cut (inter_mem hv ho) hy start ?_
  rw [← start]
  intro p hp
  exact (s.tends_span (inter_mem hv ho) hy (start.symm ▸ s.drained) p hp).mono
    fun _ h => h.of_le (span_four L)

end Setting

/-! ## Triangle, past and dependence -/

namespace Ensemble

variable (s : Ensemble F L C) {u v : E} (hu : u ∈ C.U)

include s

lemma nbd_K (hp : p ∈ L.B.K) : C.O ∈ 𝓝 p :=
  mem_nhdsSet_iff_forall.mp s.nbd _ hp

lemma draws (u : E) (p : V 4) (hp : p ∈ L.B.K) :
    ∀ᶠ q in 𝓝 p, F.P.metric (C.y u) q = (F.scale q)^2 • (C.pane u).g q ∧
      (C.y u q).I.Ω = F.scale q * (C.pane u).z q :=
  (s.drawn p hp).mono fun _ h => h u

include hu

lemma mem : u ∈ F.U := (s.works u hu).mem

lemma solve : Solution (room F) C.O (F.bottom u) (C.y u) := (s.works u hu).solve

lemma sol (hp : p ∈ L.B.K) : F.P.Sol drum (C.y u) p :=
  (s.solve hu).sol p ⟨mem_of_mem_nhds (s.nbd_K hp), mem_tube.mpr hp.2.1⟩

lemma ev_works : ∀ᶠ v in 𝓝 u, Works F L C.O v (C.y v) :=
  (eventually_mem_set.mpr (s.open_control.mem_nhds hu)).mono fun _ h => s.works _ h

lemma ev_solution : ∀ᶠ v in 𝓝 u, Solution (room F) C.O (F.bottom v) (C.y v) :=
  (s.ev_works hu).mono fun _ h => h.solve

omit hu in
lemma scale (u : E) (hp : p ∈ L.B.K) :
    ∀ᶠ q in 𝓝 p, ∃ c : ℝ, 0 < c ∧ F.P.metric (C.y u) q = c • C.g u q :=
  (s.draws u p hp).mono fun _ h => ⟨_, pow_pos (s.ready.scale_pos _) _, h.1⟩

lemma box : L.B.Ready (C.g u) :=
  s.focus.safe.ready (s.fits _ hu).three

lemma drained_K : Drained drum (F.P.lor (C.y u)) L.B.K :=
  (s.box hu).drained_K fun _ hp => (s.scale u hp).filter_mono nhdsWithin_le_nhds

lemma tends_low [WP] [Propagation] [Seeley.Theory] :
    TendsCOn (span L) (𝓝 u) C.y (C.y u) L.B.K :=
  fun _ hp => (s.tends_span s.nbd (s.ev_works hu) (s.drained_K hu) _ hp).self_of_nhds

lemma tends_g [WP] [Propagation] [Seeley.Theory] :
    TendsCOn 4 (𝓝 u) C.g (C.g u) L.B.K := by
  intro p hp
  have ha := (s.reg hp).2.of_le (m := 4) (by paygrade)
  have hy := (s.tends_low hu p hp).of_le (span_four L)
  have hm : TendsCAt 4 (𝓝 u) (fun v => F.P.metric (C.y v)) (F.P.metric (C.y u)) p :=
    ((hy.prodMk ha.tendsCAt).post cd_coframe.contDiffAt).post cd_compactMetric.contDiffAt
  have eq : ∀ᶠ q in 𝓝 p, ∀ v,
      ((F.scale q)^2)⁻¹ • F.P.metric (C.y v) q = C.g v q :=
    (s.drawn _ hp).mono fun q h v => by
      rw [(h v).1, inv_smul_smul₀ (pow_ne_zero _ (s.ready.scale_pos _).ne')]
  exact (((((s.scale_cd (by decide)).pow 2).inv
    (pow_ne_zero _ (s.ready.scale_pos p).ne')).tendsCAt.smul hm)).congr
      ((tendsto_snd.eventually eq).mono fun z h => h z.1) (eq.mono fun _ h => h u)

variable [Geometry.TubeAPI]

lemma drained_past (q : V 4) :
    Drained drum (F.P.lor (C.y u)) (L.B.Past (C.g u) q) :=
  (s.box hu).drained_past q fun _ hp =>
    (s.scale u (Lor.Causal.left_mem hp)).filter_mono nhdsWithin_le_nhds

section
variable [Propagation]

lemma unique (hv : v ∈ C.U) (hp : p ∈ L.B.K)
    (hb : ∀ x, tx 0 x ∈ L.B.Past (C.g u) p → F.bottom v =ᶠ[𝓝 x] F.bottom u) :
    C.y v =ᶠ[𝓝 p] C.y u :=
  ((s.solve hu).uniqueness (s.solve hv) rfl (s.drained_past hu p)
    (fun _ h => s.nbd_K (Lor.Causal.left_mem h))
    (fun _ h => s.nbd_K (Lor.Causal.left_mem h))
    (fun _ h => (hb _ h).symm.filter_mono nhdsWithin_le_nhds) p (Lor.Causal.refl hp)).symm

lemma pre_y (hp : p ∈ L.B.K) (hg : L.B.gap p < 0) :
    C.y u =ᶠ[𝓝 p] F.mother := by
  rw [← s.start]
  refine s.unique s.zero hu hp ?_
  rw [s.start_g]
  intro x hx
  have hn := s.focus.safe.past hx hg
  rw [Box.gap_tx, zero_add] at hn
  exact s.ready.pre _ (s.mem hu) _ (Lor.Causal.left_mem hx) hn

lemma pre (hp : p ∈ L.B.K) (hg : L.B.gap p < 0) :
    C.g u =ᶠ[𝓝 p] L.B.g₀ ∧ (C.pane u).z =ᶠ[𝓝 p] depth := by
  refine eventually_and.mp ?_
  filter_upwards [s.pre_y hu hp hg, s.band_nhd hp, s.draws u p hp]
    with q he hb hd
  have hn := (s.ready.scale_pos q).ne'
  constructor
  · apply smul_right_injective _ (pow_ne_zero 2 hn)
    dsimp only
    rw [Company.g, ← hd.1, ← s.ready.metric q hb]
    unfold Problem.metric Problem.raw
    rw [he]
  · apply mul_left_cancel₀ hn
    rw [← hd.2, he, s.ready.factor q hb]

lemma agrees : L.B.Agrees 4 (C.g u) := by
  refine ⟨s.fits _ hu, fun p hp hg => ?_⟩
  exact tendsto_nhds_unique_of_frequently_eq
    ((s.fits _ hu).cd p (s.in_band hp)).continuousAt
    (s.focus.safe.cd p (s.in_band hp)).continuousAt
    ((mem_closure_iff_frequently.mp (s.focus.safe.pre_dense hp hg)).mono fun _ h =>
      (s.pre hu h.1 h.2).1.self_of_nhds)

lemma seam (hd : depth p = 0) (ht : p 0 = L.seam) :
    C.g u =ᶠ[𝓝 p] L.B.g₀ ∧ (C.pane u).z =ᶠ[𝓝 p] depth :=
  let h := s.focus.seam_pre hd ht
  s.pre hu (Lens.inside_K h.1) h.2

end

end Ensemble

/-! ## Smooth upgrade on regular pasts -/

variable (F L C) (u : E) (q : V 4)

/-- A usable point, the setting for all observation and pulse estimates. -/
structure Venue : Prop extends Ensemble F L C where
  control : u ∈ C.U
  usable : q ∈ L.usable F.vent (C.g u)

abbrev past : Set (V 4) := L.B.Past (C.g u) q

variable {F L C u q} {x : V 3}

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
lemma past_sub : past L C u q ⊆ L.B.K :=
  fun _ h => Lor.Causal.left_mem h

namespace Venue

variable (s : Venue F L C u q)
include s

lemma center : q ∈ past L C u q :=
  Lor.Causal.refl (Lens.inside_K s.usable.1)

lemma center_K : q ∈ L.B.K := past_sub s.center

lemma lit (hx : tx 0 x ∈ past L C u q) : x ∈ F.lit L :=
  ⟨past_sub hx, s.usable.2 hx⟩

lemma nbd_past : C.O ∈ 𝓝ˢ (past L C u q) :=
  nhdsSet_mono past_sub s.nbd

lemma base (hp : p ∈ past L C u q) :
    Gauge.RegNear (peak L) F.mother p ∧ F.plate.Valid drum (peak L) p := by
  unfold peak Mode.level
  split
  · exact s.ready.smooth _ (s.ready.vent.subset ‹_› (s.usable.2 hp))
  · obtain ⟨h, v⟩ := s.ready.regular _ (s.in_band (past_sub hp))
    exact ⟨(h.of_le (paid_order L)).eventually (by simp), v.of_le (paid_order L)⟩

lemma valid (hp : p ∈ past L C u q) : F.plate.Valid drum (peak L) p :=
  (s.base hp).2

lemma memU : u ∈ F.U := s.mem s.control

lemma rises_bottom {k : ℕ} (hx : tx 0 x ∈ past L C u q) (hk : k ≤ peak L) :
    Rises k (𝓝 u) F.bottom (F.bottom u) x := by
  by_cases e : L.mode.smooth
  · exact s.ready.rises e k _ s.memU _ (s.lit hx)
  · exact s.low s.memU (by paygrade [hk, e]) _ (past_sub hx)

variable [Geometry.TubeAPI] [Propagation]

lemma full : F.P.Full (C.y u) 1 q := by
  have hd := s.drained_past s.control q
  change q ∈ {p | F.P.Full (C.y u) 1 p}
  refine mem_of_mem_nhdsWithin (hd.sub s.center)
    (Propagation.full (b := F.bottom u) rfl one_ne_zero hd.toEmpty ?_ ?_ (fun _ h => h.elim)
      _ s.center)
  · intro p hp
    exact ((s.solve s.control).near_sol (s.nbd_K (past_sub hp))).mono fun _ h => ⟨h, rfl⟩
  · intro x hx
    have cd := (s.rises_bottom hx (k := 1000) (by paygrade)).cd.eventually (by simp)
    filter_upwards [s.ready.initial _ s.memU _ (s.lit hx),
        (s.solve s.control).near_bottom (s.nbd_K (past_sub hx)),
        cd.filter_mono nhdsWithin_le_nhds]
      with _ hi he hc using ⟨hc.of_le (by decide), he, hi⟩

variable [Seeley.Theory]

lemma regular (hp : p ∈ past L C u q) : Gauge.RegNear (peak L) (C.y u) p := by
  have hi := fun y (h : y ∈ past L C u q) =>
    (s.works _ s.control).high _ (subset_of_mem_nhdsSet s.nbd_past h)
  unfold peak Mode.level
  split
  · rename_i e
    have le : ∞ ≤ peak L := by paygrade [e]
    exact (s.solve s.control).smooth rfl (s.drained_past s.control q)
      (fun _ h => s.nbd_K (past_sub h))
      (fun _ h => (hi _ h).of_le (by paygrade))
      (fun _ h => s.nice (past_sub h))
      (fun _ h => ((s.valid h).of_le le).reg)
      (fun _ h => (s.base h).1.of_le le)
      (fun _ h => s.ready.smooth_lit e _ s.memU _ (s.lit h))
      (s.ready.corner _ s.memU) _ hp
  · exact (hi _ hp).eventually (by simp)

lemma sat [Gauge.PlateAPI] : F.plate.Sat drum L.mode.wall (F.P.raw (C.y u)) q :=
  (Gauge.sat_of_full (s.valid s.center) (s.regular s.center)
    (s.sol s.control s.center_K) s.full).of_le (by paygrade)

lemma regular_g (hp : p ∈ past L C u q) : Gauge.RegNear (peak L) (C.g u) p := by
  have hd := s.draws u _ (past_sub hp)
  filter_upwards [s.regular hp, (s.valid hp).reg, eventually_eventually_nhds.mpr hd]
    with _ hc ha he
  have hm := Problem.cd_metric (P := F.P) hc ha
  refine ((((s.scale_cd (by paygrade)).pow 2).inv (pow_ne_zero _ (s.ready.scale_pos _).ne')).smul hm)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [he] with _ he
  dsimp only [Company.g, Pi.smul_apply', Pi.inv_apply]
  rw [he.1, inv_smul_smul₀ (pow_ne_zero _ (s.ready.scale_pos _).ne')]

lemma site_past {k} (hk : 2 ≤ k) (cap : Sweep.price k ≤ peak L) :
    Site (room F) (past L C u q) (C.y u) k :=
  s.site past_sub s.nbd (s.solve s.control) (s.drained_past s.control q) hk
    (fun _ hp => ⟨(s.base hp).1.self_of_nhds.of_le cap,
      (s.valid hp).reg.self_of_nhds.of_le cap, (s.regular hp).self_of_nhds.of_le cap⟩)

lemma rises [WP] (hp : p ∈ past L C u q) {n : ℕ} (hn : n ≤ L.mode.level (span L)) :
    Rises n (𝓝 u) C.y (C.y u) p := by
  have cap : Sweep.price (max n 2) ≤ peak L := by paygrade [hn]
  apply Rises.of_le (m := max n 2) _ (le_max_left ..)
  exact ((s.site_past (le_max_right _ _) cap).perturb
    s.nbd_past (s.solve s.control) (s.corners s.memU)
    (fun _ hx => s.rises_bottom hx cap)).2 C.y (s.ev_solution s.control) p hp

end Venue

/-! ## Recovery of the marked wall -/

variable (F L C u)

abbrev region := L.usable F.vent (C.g u)

def marked : Wall (flat 4) := F.plate.marked (F.P.raw (C.y u))

abbrev paneWall : Wall (flat 4) := L.wall (C.pane u)

abbrev targets := L.targets F.vent

def signal : Signal := L.report (C.pane u)

def studio : Studio E := ⟨C.U, C.pane, F.vent, F.σ, F.directions⟩

variable {F L C u}

namespace Ensemble

variable (s : Ensemble F L C) (hu : u ∈ C.U)

include s

lemma open_targets : IsOpen (targets F L) :=
  s.focus.open_targets s.ready.vent.isOpen

include hu

lemma venue (hp : p ∈ region F L C u) : Venue F L C u p := ⟨s, hu, hp⟩

lemma face (hp : p ∈ region F L C u) :
    (C.pane u).z p = 0 ↔ depth p = 0 :=
  let hk := (s.venue hu hp).center_K
  let h := s.facing _ hu _ hk
  ⟨fun e => by
    rcases hk.2.1.eq_or_lt with eq | lt
    · exact eq.symm
    · exact ((h.2 lt).ne' e).elim,
    h.1⟩

lemma marked_z (hp : p ∈ region F L C u) :
    (marked F C u).Ω p = F.scale p * (C.pane u).z p :=
  (s.draws u p (s.venue hu hp).center_K).self_of_nhds.2

lemma marked_face (hp : p ∈ region F L C u) :
    (marked F C u).Ω p = 0 ↔ depth p = 0 := by
  rw [s.marked_z hu hp, mul_eq_zero, or_iff_right (s.ready.scale_pos p).ne', s.face hu hp]

lemma mark (hp : p ∈ region F L C u) (hd : depth p = 0) :
    (marked F C u).mark p = L.mark p := by
  change Function.invFun cylMap (F.plate.z p) = _
  rw [s.ready.tag _ (s.in_band (s.venue hu hp).center_K) (mem_wall.mpr hd)]
  exact Function.leftInverse_invFun injective_cylMap _

lemma mark_left (hp : p ∈ (marked F C u).face (region F L C u)) :
    L.station ((marked F C u).mark p) = p := by
  have hd := (s.marked_face hu hp.1).mp hp.2
  rw [s.mark hu hp.1 hd, s.focus.station_mark p hd]

private lemma change_near (hp : p ∈ region F L C u) : ∀ᶠ q in 𝓝 p,
    (paneWall L C u).Ω q = (F.scale q)⁻¹ * (marked F C u).Ω q ∧
    (paneWall L C u).h.cone q =
      ((marked F C u).h.cone q).scale ((F.scale q)⁻¹ ^ 2) := by
  filter_upwards [s.draws u p (s.venue hu hp).center_K] with q h
  have hn := s.ready.scale_pos q
  constructor
  · exact (eq_inv_mul_iff_mul_eq₀ hn.ne').mpr h.2.symm
  · change Cone.ofSlice ((C.pane u).g q) =
      (Cone.ofSlice (F.P.metric (C.y u) q)).scale _
    rw [← Cone.ofSlice_smul (pow_pos (inv_pos.mpr hn) _), h.1, inv_pow,
      inv_smul_smul₀ (pow_ne_zero _ hn.ne')]

variable [Geometry.TubeAPI]

lemma region_open : RelOpen (region F L C u) drum.tube := by
  rw [tube_eq_half]
  exact Lens.open_usable (s.box hu) s.ready.vent.isOpen

lemma marked_pos (hp : p ∈ interior (region F L C u)) : 0 < (marked F C u).Ω p := by
  have hi := interior_mono (s.region_open hu).subset hp
  rw [drum.interior_tube, Set.mem_sdiff, mem_tube, mem_wall] at hi
  rw [s.marked_z hu (interior_subset hp)]
  have hk := (s.venue hu (interior_subset hp)).center_K
  exact mul_pos (s.ready.scale_pos p)
    ((s.facing _ hu p hk).2 (hi.1.lt_of_ne (Ne.symm hi.2)))

variable [Propagation] {z : cyl}

lemma region_station (hz : z ∈ targets F L) : L.station z ∈ region F L C u :=
  Lens.common_usable (s.agrees hu) hz

lemma station (hz : z ∈ targets F L) : Venue F L C u (L.station z) :=
  s.venue hu (s.region_station hu hz)

variable [Seeley.Theory] [Gauge.PlateAPI]

lemma marked_good : (marked F C u).Good L.mode.wall (region F L C u) :=
  ⟨Gauge.recover_local (by paygrade) (by paygrade) (s.region_open hu)
    (fun _ hp => (s.venue hu hp).sat) (fun _ hp => s.marked_pos hu hp),
    fun _ hp _ hq h => (s.mark_left hu hp).symm.trans
      ((congrArg L.station h).trans (s.mark_left hu hq))⟩

lemma change : (marked F C u).GaugeChange (paneWall L C u) L.mode.wall (region F L C u) := by
  have g := s.marked_good hu
  have c : Cd (flat 4) line L.mode.wall (fun p => (F.scale p)⁻¹) :=
    (cd_iff_contDiff (flat 4) line).mpr ((s.ready.scale_cd.inv fun _ => (s.ready.scale_pos _).ne').of_le (by paygrade))
  refine ⟨?_, ?_, fun _ hp =>
    ⟨_, inv_pos.mpr (s.ready.scale_pos _), (s.change_near hu hp).self_of_nhds⟩,
    fun _ hp => (s.mark hu hp.1 ((s.marked_face hu hp.1).mp hp.2)).symm⟩
  · exact (RegNear.scale g.regularNear (cdNear_of_cd (c.pow 2))
      (fun _ _ => pow_pos (inv_pos.mpr (s.ready.scale_pos _)) _)).congr
        fun _ hp => (s.change_near hu hp).mono fun _ => And.right
  · refine cdNear_iff.mpr fun _ hp => ?_
    filter_upwards [g.cdNear.eventually hp, eventually_eventually_nhds.mpr (s.change_near hu hp)]
      with _ hc he
    exact ((c _).mul hc).congr_of_eventuallyEq (he.mono fun _ => And.left)

lemma perfect [CurvatureAPI] : L.Perfect F.vent (C.pane u) where
  agrees := s.agrees hu
  pre _ hp hg := (s.pre hu hp hg).2.self_of_nhds
  good := (s.change hu).good (s.marked_good hu)
  face _ hp := s.face hu hp
  seam _ := s.seam hu

/-! ## Stress reader -/

lemma param : (marked F C u).IsParam L.mode.wall (region F L C u) (targets F L) L.station :=
  (s.marked_good hu).isParam_of_continuousOn s.open_targets
    s.focus.station_cd.continuous.continuousOn
    (fun z hz =>
      let h := s.region_station hu hz
      ⟨h, (s.marked_face hu h).mpr (s.focus.depth_zero z)⟩)
    (fun z hz => (s.mark hu (s.region_station hu hz) (s.focus.depth_zero z)).trans
      (s.focus.mark_station z))

lemma setup : Reader.Setting F.P drum (C.y u) (marked F C u)
    L.mode.wall (region F L C u) (targets F L) L.station where
  wall := (s.marked_good hu).toLocal
  high := by paygrade
  param := s.param hu
  maps _ _ := mem_wall.mpr (s.focus.depth_zero _)
  knob := one_ne_zero
  cd _ hp := (s.venue hu hp).sat.reg.self_of_nhds.of_le (by paygrade)
  sol _ hz := s.sol hu (s.station hu hz).center_K
  full _ hp := (s.venue hu hp).full
  metric _ _ := rfl
  omega _ _ := rfl

variable [CurvatureAPI] [Wall.FGAPI]

lemma report (hz : z ∈ targets F L) :
    signal L C u z = (marked F C u).stressIn L.station z :=
  ((s.change hu).emb (s.marked_good hu).toBasic).stressIn_comp
    (s.marked_good hu).toLocal (s.perfect hu).good.toLocal (by paygrade) (s.param hu) hz

variable [ReaderAPI]

lemma send (hz : z ∈ targets F L) :
    reader.send (F.P.port L.station z) (C.y u (L.station z)).spin = signal L C u z :=
  (reader_valid.port (s.setup hu) hz).send_eq.trans (s.report hu hz).symm

lemma correct {S : Screen} (hS : S.Valid) (hx : x ∈ S.D) (hz : S.e x ∈ targets F L) :
    reader.Correct (F.P.screenPort L.station S x)
      (C.y u (L.station (S.e x))).spin (S.read (signal L C u) x) := by
  rw [Screen.read, s.report hu hz]
  exact reader_valid.screenPort (s.setup hu) hS hx hz

lemma support {v : E} (hv : v ∈ C.U) {m} (hm : Box.Mask F.σ m)
    (hdir : v - u ∈ F.directions m) (hz : z ∈ targets F L)
    (hp : ∀ x, tx 0 x ∈ past L C u (L.station z) → L.B.A x < m x) :
    signal L C v z = signal L C u z := by
  rw [← s.send hu hz, ← s.send hv hz]
  have he := s.unique hu hv (s.station hu hz).center_K
    (fun _ hx => s.ready.support _ (s.mem hu) _ (s.mem hv) _ hm hdir _ (past_sub hx) (hp _ hx))
  rw [he.self_of_nhds]

end Ensemble

/-! ## Uniformity up to the edge of the target field

Although smooth regularity holds only locally in the usable region,
the actual values read are uniformly controlled, by the finite-order
estimates. For this we also check boundedness in the preferred frames
of the cylinder (not globally continuous frames).
-/

private lemma compact_jac {f : cyl → V 4} (hf : Cd cyl (flat 4) ∞ f)
    {Z : Set cyl} (hZ : IsCompact Z) :
    ∃ J, IsCompact J ∧ MapsTo (jac cyl (flat 4) f) Z J := by
  let B (b : Bool) := {z : cyl | 1 ≤ sph.denom b z.2.1}
  have cl b : IsClosed (B b) :=
    isClosed_le continuous_const
      ((sph.contDiff_denom b 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
  let o (b : Bool) : cyl := (0, sph.pole b)
  have chart b :
      cyl.chart (o b) =
        prodChart line (sph 2) (line.chart 0) (sph.stereo b) := by
    change prodChart line (sph 2) (line.chart 0) ((sph 2).chart (sph.pole b)) = _
    rw [sph.chart, sph.side_pole]
  let j b (z : cyl) :=
    (matCL 4 3).symm (fderiv ℝ (inCharts cyl (flat 4) f (o b) 0) (cyl.chart (o b) z))
  refine ⟨⋃ b, j b '' (Z ∩ B b), isCompact_iUnion fun b =>
    (hZ.inter_right (cl b)).image_of_continuousOn ?_, ?_⟩
  · intro z hz
    have hx : z ∈ (cyl.chart (o b)).source := by
      rw [chart]
      exact ⟨⟨trivial, (sph.mem_stereo_source b).mpr (zero_lt_one.trans_le hz.2).ne'⟩, trivial⟩
    have hc := (hf z).contDiffAt (b := 0) hx (by trivial)
    exact ((matCL 4 3).symm.continuous.continuousAt.comp
      ((hc.continuousAt_fderiv (by decide)).comp
        ((cyl.chart (o b)).continuousAt hx))).continuousWithinAt
  · intro z hz
    refine mem_iUnion.mpr ⟨sph.side z.2, z, ⟨hz, sph.denom_side _⟩, ?_⟩
    unfold j jac inCharts
    rw [chart]

lemma Ensemble.uniform [WP] [Propagation] [Geometry.TubeAPI] [Seeley.Theory]
    [Gauge.PlateAPI] [Wall.FGAPI] [CurvatureAPI] [ReaderAPI] (s : Ensemble F L C) :
    ContinuousOn (fun u => UniformFun.ofFun ((targets F L).domRestrict (signal L C u))) C.U := by
  have hk := s.compact.inter_right drum.isClosed_wall
  obtain ⟨J, hJ, hj⟩ := compact_jac s.focus.station_cd
    (s.compact.image_of_continuousOn
      (s.focus.mark_cd.continuousOn.mono s.focus.safe.K_band))
  let r (p : V 4 × Mat 4 3) := reader.send (F.P.c, F.P.shadow p.1, p.2)
  let out (u : E) p := r p (C.y u p.1).spin
  have co (u : E) (hu : u ∈ C.U) (p : V 4 × Mat 4 3) (hp : p.1 ∈ L.B.K ∩ drum.wall) :
      ContinuousAt (Function.uncurry out) (u, p) := by
    have cr : ContinuousAt r p :=
      reader_valid.continuous_send.continuousAt.comp <|
        continuousAt_const.prodMk <|
          (((s.sol hu hp.1).valid.cd_shadow hp.2).continuousAt.comp
            continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have cy : ContinuousAt (Function.uncurry C.y) (u, p.1) := by
      rw [ContinuousAt, nhds_prod_eq]
      exact (s.tends_low hu _ hp.1).tendsto
    exact (cr.comp continuous_snd.continuousAt).clm_apply
      (cy.comp (x := (u, p)) (f := fun t => (t.1, t.2.1))
        (continuous_fst.continuousAt.prodMk continuous_snd.continuousAt.fst)).snd
  intro u hu
  refine ContinuousAt.continuousWithinAt (UniformFun.tendsto_iff_tendstoUniformly.mpr
    (Metric.tendstoUniformly_iff.mpr fun ε hε => ?_))
  have ev : ∀ᶠ v in 𝓝 u, ∀ p ∈ (L.B.K ∩ drum.wall) ×ˢ J, dist (out u p) (out v p) < ε := by
    refine (hk.prod hJ).eventually_all fun p hp => ?_
    rw [← nhds_prod_eq]
    have cp := co u hu p hp.1
    have ct : ContinuousAt (fun a => out u a.2) (u, p) :=
      cp.comp (x := (u, p)) (f := fun t : E × (V 4 × Mat 4 3) => (u, t.2))
        (continuousAt_const.prodMk continuous_snd.continuousAt)
    have lt : dist (out u p) (out u p) < ε := by simpa using hε
    exact (ct.dist cp).eventually (gt_mem_nhds lt)
  filter_upwards [ev, s.open_control.mem_nhds hu] with v h hv
  rintro ⟨z, hz⟩
  have hc := (s.station hu hz).center_K
  change dist (signal L C u z) (signal L C v z) < ε
  rw [← s.send hu hz, ← s.send hv hz]
  exact h (L.station z, jac cyl (flat 4) L.station z)
    ⟨⟨hc, mem_wall.mpr (s.focus.depth_zero z)⟩, hj ⟨_, hc, s.focus.mark_station z⟩⟩

/-! ### Reader regularity also at limiting stations
Use not a limit argument on the packet regions, but the mother setting
on the entire band. The stress reader has fixed parameters.
-/

def allStations (L : Lens) : Set cyl := L.station ⁻¹' band L.B.R

namespace Setting

variable (s : Setting F L)
include s

lemma base_setup [Gauge.PlateAPI] :
    Reader.Setting F.P drum F.mother (F.plate.marked (F.P.raw F.mother))
      16 (band L.B.R ∩ drum.tube) (allStations L) L.station := by
  let U := band L.B.R ∩ drum.tube
  have op : RelOpen U drum.tube := ⟨inter_subset_right, fun _ h =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (open_band.mem_nhds h.1)) self_mem_nhdsWithin⟩
  have sat p (hp : p ∈ U) : F.plate.Sat drum 16 (F.P.raw F.mother) p :=
    (Gauge.sat_of_full (s.ready.regular _ hp.1).2
      ((s.ready.regular _ hp.1).1.eventually (by simp))
      (s.ready.exact _ hp).1 (s.ready.full _ hp)).of_le (by paygrade)
  have pos p (hp : p ∈ interior U) : 0 < (F.P.raw F.mother p).I.Ω := by
    have h := interior_mono op.subset hp
    rw [drum.interior_tube, Set.mem_sdiff, mem_tube, mem_wall] at h
    change 0 < (F.mother p).I.Ω
    rw [s.ready.factor _ (interior_subset hp).1]
    exact mul_pos (s.ready.scale_pos p) (h.1.lt_of_ne (Ne.symm h.2))
  have wall := Gauge.recover_local (by decide) (by decide) op sat pos
  have b z := mem_wall.mpr (s.focus.depth_zero z)
  have station z (hz : z ∈ allStations L) : L.station z ∈ U :=
    ⟨hz, drum.wall_subset_tube (b z)⟩
  refine ⟨wall, le_rfl, ?_, fun z _ => b z, one_ne_zero,
    fun _ hp => (sat _ hp).reg.self_of_nhds.of_le (by decide),
    fun z hz => (s.ready.exact _ (station z hz)).1, s.ready.full, fun _ _ => rfl, fun _ _ => rfl⟩
  have cont := s.focus.station_cd.continuous
  refine wall.isParam_of_continuousOn (open_band.preimage cont) cont.continuousOn
    (fun z hz => ⟨station z hz, ?_⟩) (fun z hz => ?_)
  · change (F.mother _).I.Ω = 0
    rw [s.ready.factor _ hz, s.focus.depth_zero, mul_zero]
  · change Function.invFun cylMap (F.plate.z _) = z
    rw [s.ready.tag _ hz (b z), s.focus.mark_station]
    exact Function.leftInverse_invFun injective_cylMap _

end Setting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver

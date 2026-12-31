module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RepairResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Shallow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Emission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# The signal mechanism

At stations and through merger, then placement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

section
namespace World.Signal

open Set Filter Graph Geometry Bichar Merger
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Local to global chamber tests -/

variable {g h : Met} {a b s D low high : ℝ} {p : V 4} {I : Set ℝ}

lemma regular_shift (r : Regular g (p + tx s 0)) :
    Regular (shift s g) p :=
  ⟨r.cd.comp p (by fun_prop), (continuous_id.add continuous_const).continuousAt.eventually
    r.sliced_near⟩

lemma regular_unscale {c : V 4 → ℝ} (pos : ∀ x, 0 < c x)
    (cd : ContDiffAt ℝ 2 c p)
    (r : Regular (fun x => c x • g x) p) : Regular g p :=
  ⟨((cd.inv (pos p).ne').smul r.cd).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (inv_smul_smul₀ (pos x).ne' (g x)).symm),
    r.sliced_near.mono fun x => (sliced_smul_iff (pos x)).mp⟩

lemma tube_congr (t : Tube g a b I)
    (reg : ∀ p ∈ tube a b I, Regular h p)
    (he : ∀ p ∈ tube a b I, ∃ c : ℝ, 0 < c ∧ h p = c • g p) :
    Tube h a b I :=
  have rad p hp (r : RadialAt g p) : RadialAt h p :=
    fun v hv => r v ((causal_of_scale he p hp v).mp hv)
  ⟨t.inner_nonneg, t.lt, reg, fun ha p hp hr => rad p hp (t.inflow ha p hp hr),
    fun p hp hr => rad p hp (t.outflow p hp hr)⟩

lemma tube_cover [TubeAPI] (ne : I.Nonempty)
    (h : ∀ s ∈ I, Tube (shift s g) a b {0}) : Tube g a b I := by
  have t s (hs : s ∈ I) : Tube g a b {s} := by
    simpa only [shift_shift, neg_add_cancel, shift_zero] using
      (h s hs).shift (s := -s) (J := {s}) (by simp)
  obtain ⟨s, hs⟩ := ne
  exact ⟨(t s hs).inner_nonneg, (t s hs).lt,
    fun p hp => (t _ hp.1).reg p ⟨rfl, hp.2⟩,
    fun ha p hp => (t _ hp.1).inflow ha p ⟨rfl, hp.2⟩,
    fun p hp => (t _ hp.1).outflow p ⟨rfl, hp.2⟩⟩

section
variable [FlashAPI] [TubeAPI] {P : ℝ}

lemma coverI (hP : 0 < P) (hD : 0 < D)
    (h : ∀ k : ℕ, TubeI (shift (k * P) g) (Icc 0 (D + P)) ∧
      Release (shift (k * P) g) (Icc 0 (D + P)) D) :
    TubeI g (Ici 0) ∧ Release g (Ici 0) D := by
  have loc s (hs : 0 ≤ s) :
      TubeI (shift s g) (Icc 0 D) ∧ Release (shift s g) (Icc 0 D) D := by
    have hn : 0 ≤ cycle P s := Int.floor_nonneg.mpr (div_nonneg hs hP.le)
    obtain ⟨t, f⟩ := h (cycle P s).toNat
    have he : ((cycle P s).toNat : ℝ) = (cycle P s : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    rw [he] at t f
    have sub : ∀ u ∈ Icc 0 D, u + SmoothBranching.phase P s ∈ Icc 0 (D + P) :=
      fun u hu => ⟨add_nonneg hu.1 (phase_mem hP s).1,
        add_le_add hu.2 (phase_mem hP s).2.le⟩
    rw [← cycle_add_phase P s, add_comm, ← shift_shift]
    exact ⟨t.shift sub, f.shift t ordConnected_Icc sub⟩
  have t : TubeI g (Ici 0) :=
    tube_cover nonempty_Ici fun s hs =>
      (loc s hs).1.mono (singleton_subset_iff.mpr (left_mem_Icc.mpr hD.le))
  exact ⟨t, Release.localize t ordConnected_Ici hD fun s hs _ =>
    ⟨_, right_mem_Ioc.mpr hD, (loc s hs).2⟩⟩

lemma coverE (hP : 0 < P) (hD : 0 < D)
    (h : ∀ k : ℤ, TubeE (shift (k * P) g) (Icc (-D) (D + P)) ∧
      Flash (shift (k * P) g) (Icc (-D) (D + P)) D low high) :
    TubeE g univ ∧ Flash g univ D low high := by
  have loc s :
      TubeE (shift s g) (Icc (-D) D) ∧ Flash (shift s g) (Icc (-D) D) D low high := by
    obtain ⟨t, f⟩ := h (cycle P s)
    have sub : ∀ u ∈ Icc (-D) D, u + SmoothBranching.phase P s ∈ Icc (-D) (D + P) :=
      fun u hu => ⟨hu.1.trans (le_add_of_nonneg_right (phase_mem hP s).1),
        add_le_add hu.2 (phase_mem hP s).2.le⟩
    rw [← cycle_add_phase P s, add_comm, ← shift_shift]
    exact ⟨t.shift sub, f.shift t ordConnected_Icc sub⟩
  have t : TubeE g univ :=
    tube_cover univ_nonempty fun s _ =>
      (loc s).1.mono (singleton_subset_iff.mpr ⟨neg_nonpos.mpr hD.le, hD.le⟩)
  exact ⟨t, Flash.localize t ordConnected_univ hD fun s _ _ =>
    ⟨_, right_mem_Ioc.mpr hD, (loc s).2⟩⟩

end

/-! ## The station -/

open Cyl in
/-- Join the tests at calibration. The canonical extension away from
the E annulus does not affect the tests. -/
public lemma station_bus [FlashAPI] (p : ℕ) {g : Fabric}
    (base : Base g) (cd : ContDiffOn ℝ 2 g X)
    (hi : HasRelease (gi g))
    (he : HasFlash (ge g) 0.137 0.183) :
    @Bus (station p g) := by
  have rim_mem : rim ∈ Icc 0.112 0.14 := by norm_num [rim]
  have t := base.setup_e cd rim_mem (show stop ∈ _ from by norm_num [stop])
  have germ x (hx : x ∈ tube rim stop univ) :
      extendE (ge g) =ᶠ[nhds x] ge g :=
    (extendE_germ (p := x)
      ⟨le_trans (by norm_num [rim]) hx.2.1, hx.2.2.trans (by norm_num [stop])⟩).mono
        fun _ h => h _
  have eq x (hx : x ∈ tube rim stop univ) :
      ∃ c : ℝ, 0 < c ∧ extendE (ge g) x = c • (ge g) x :=
    ⟨1, one_pos, (germ x hx).self_of_nhds.trans (one_smul _ _).symm⟩
  obtain ⟨D, hD, f⟩ := he
  let := station p g
  refine ⟨base.setup_i cd rim_mem, tube_congr t ?_ eq, hi, D, hD, f.congr eq⟩
  intro x hx
  change Bichar.Regular (extendE (ge g)) x
  have r := t.reg x hx
  exact ⟨r.cd.congr_of_eventuallyEq (germ x hx),
    (r.sliced_near.and (germ x hx)).mono fun _ h => h.2.symm ▸ h.1⟩

public theorem makeBus [FlashAPI]
    [Target] [Attach.Setup] [Attach.SetupOK]
    [BaseStation] [ECore] [Attach.Placement] : Bus := by
  rw [Attach.Placement.station]
  have h := Attach.SetupOK.stage.floor
  exact station_bus _ h.base h.cd₂ Attach.SetupOK.release h.flash

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.Signal.makeBus

/-! ## Using merger windows

Apply the fixed-window tests on normalized fields. This lets us invoke
the open tests without any tracking of scale factors in the comparison.
The actual signal assertions have no scale dependence.
-/

lemma marginI [IField] (hp : p ∈ tube 0 rim (Ici 0)) :
    -IField.margin < p 0 ∧ rad (sp p) < 0.1302 :=
  ⟨(neg_neg_of_pos IField.margin_pos).trans_le hp.1,
    hp.2.2.trans_lt (by norm_num [rim])⟩

open BaseStation (P)
open Stride (T)

variable [Run] [BaseStation] [IField]

section
variable {ι : Type} {l : Filter ι}

lemma limI [ITracks] {j : ι → ℕ × ℕ} (hj : Tendsto j l deepI) :
    TendstoLocallyUniformlyOn (fun i => shift ((j i).2 * P) (IField.i (j i).1))
      BaseStation.i l (tube 0 rim (Ici 0)) := by
  apply TendsCOn.tendstoLocallyUniformlyOn (n := order Run.r)
  intro p hp
  unfold shift
  simpa only [add_comm] using
    (ITracks.tends (marginI hp).1 (marginI hp).2).reindex hj

lemma limE [EField] [ETracks] {j : ι → ℕ × ℤ} (hj : Tendsto j l deep) :
    TendstoLocallyUniformlyOn (fun i => shift ((j i).2 * P) (EField.e (j i).1))
      BaseStation.e l (tube rim stop univ) := by
  apply TendsCOn.tendstoLocallyUniformlyOn (n := order Run.r)
  intro p _
  unfold shift
  simpa only [add_comm] using (ETracks.tends p).reindex hj

end

variable [IShallow]

lemma regI : ∀ᶠ n in atTop, ∀ p ∈ tube 0 rim (Ici 0),
    Regular (IField.phys n) p ∧ Regular (IField.i n) p := by
  filter_upwards [IShallow.smooth, IShallow.drift] with n hn hd p hp
  have hc := hd.2.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  obtain ⟨ht, hr⟩ := marginI hp
  have reg : Regular (IField.phys n) p := by
    refine ⟨(hn p ht hr).1.of_le (by decide), ?_⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht),
      (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hr)]
      with x hx hx'
    exact (hn x hx hx').2
  exact ⟨reg, regular_unscale (c := fun q => Real.exp (2 * stamp (IField.c n) (q 0)))
    (fun _ => Real.exp_pos _) (by unfold stamp; fun_prop) reg⟩

lemma regE [EField] [EShallow] : ∀ᶠ n in atTop, ∀ p,
    Regular (EField.phys n) p ∧ Regular (EField.e n) p := by
  have le : (2 : ℕ∞ω) ≤ order Run.r := by
    exact_mod_cast (show 2 ≤ order Run.r by unfold order; omega)
  filter_upwards [EShallow.reg, IShallow.drift] with n hn hd p
  have hc := hd.2.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  have reg : Regular (EField.phys n) p :=
    ⟨(hn.1.of_le le).contDiffAt, Eventually.of_forall hn.2⟩
  exact ⟨reg, regular_unscale (c := fun q => Real.exp (2 * stamp (IField.c n) (-q 0)))
    (fun _ => Real.exp_pos _) (by unfold stamp; fun_prop) reg⟩

section

variable [BaseOK] [Stride] [Bus] [BusStride]
variable [Lor.PathTheory] [TubeAPI] [FlashAPI]

lemma networkI :
    ∀ᶠ n in atTop, TubeI (IField.phys n) (Ici 0) ∧ Release (IField.phys n) (Ici 0) T := by
  let J := Icc 0 (T + P)
  let g (i : ℕ × ℕ) := shift (i.2 * P) (IField.i i.1)
  let l : Filter (ℕ × ℕ) := comap Prod.fst atTop
  have t := Bus.itube.mono (subset_univ J)
  have f := BusStride.moves.1.restrict Bus.itube ordConnected_Icc (subset_univ J)
  have lim : TendstoLocallyUniformlyOn g BaseStation.i l (tube 0 rim J) := by
    apply TendsCOn.tendstoLocallyUniformlyOn (n := order Run.r)
    intro p hp
    obtain ⟨ht, hx⟩ := marginI (show p ∈ tube 0 rim (Ici 0) from ⟨hp.1.1, hp.2⟩)
    unfold g shift
    simpa only [add_comm, shallowI, shallower, l] using IShallow.tends ht hx
  have tube_ev := t.persists isCompact_Icc lim (by
    filter_upwards [tendsto_comap.eventually regI] with i hi p hp
    exact regular_shift (hi _
      ⟨add_nonneg hp.1.1 (mul_nonneg (Nat.cast_nonneg _) BaseOK.P_pos.le),
        by simpa [sp_add] using hp.2⟩).2)
  have ev := tube_ev.and (f.persists t Stride.T_pos isCompact_Icc ordConnected_Icc tube_ev
    (by rwa [← tube_i]))
  filter_upwards [regI, eventually_comap.mp ev] with n reg hn
  obtain ⟨t, f⟩ := coverI BaseOK.P_pos Stride.T_pos (g := IField.i n)
    (fun k => hn (n, k) rfl)
  exact ⟨tube_congr t (fun _ hp => (reg _ hp).1) (fun _ _ => ⟨_, Real.exp_pos _, rfl⟩),
    f.congr fun _ _ => ⟨_, Real.exp_pos _, rfl⟩⟩

variable [EField] [EShallow]

lemma networkE :
    ∀ᶠ n in atTop, TubeE (EField.phys n) univ ∧ Flash (EField.phys n) univ T 0.137 0.183 := by
  let J := Icc (-T) (T + P)
  let g (i : ℕ × ℤ) := shift (i.2 * P) (EField.e i.1)
  let l : Filter (ℕ × ℤ) := comap Prod.fst atTop
  have t := Bus.etube.mono (subset_univ J)
  have f := BusStride.moves.2.restrict Bus.etube ordConnected_Icc (subset_univ J)
  have lim : TendstoLocallyUniformlyOn g BaseStation.e l (tube rim stop J) := by
    apply TendsCOn.tendstoLocallyUniformlyOn (n := order Run.r)
    intro p _
    unfold g shift
    simpa only [add_comm, shallow, shallower, l] using EShallow.tends p
  have tube_ev := t.persists isCompact_Icc lim (by
    filter_upwards [tendsto_comap.eventually regE] with i hi p _
    exact regular_shift (hi _).2)
  have ev := tube_ev.and (f.persists t Stride.T_pos isCompact_Icc ordConnected_Icc tube_ev lim)
  filter_upwards [regE, eventually_comap.mp ev] with n reg hn
  obtain ⟨t, f⟩ := coverE BaseOK.P_pos Stride.T_pos (g := EField.e n)
    (fun k => hn (n, k) rfl)
  exact ⟨tube_congr t (fun _ _ => (reg _).1) (fun _ _ => ⟨_, Real.exp_pos _, rfl⟩),
    f.congr fun _ _ => ⟨_, Real.exp_pos _, rfl⟩⟩

open scoped Assembly.Merger in
public theorem makeNetwork : Network where
  moves := (networkI.and networkE).mono fun _ h => ⟨h.1.2, h.2.2⟩
  tubes := (networkI.and networkE).mono fun _ h => ⟨h.1.1, h.2.1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.Signal.makeNetwork

end
end World.Signal

/-! ## Seam-to-seam beacons -/

open Set Filter Graph Geometry Bichar Merger World
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace World.Signal

lemma interior_rad {x : V 3} (hx : x ∈ interior disk) : rad x < rim := by
  have tends : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    have t : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using t.smul (tendsto_const_nhds (x := x))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ disk :=
    tends (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t, h, ht⟩ := (ev.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  rw [mem_disk, rad_smul] at h
  exact lt_of_not_ge fun le =>
    h.not_gt (le.trans_lt (lt_mul_of_one_lt_left (rim_pos.trans_le le)
      ((show 1 < t from ht).trans_le (le_abs_self _))))

lemma red_rad (wind : Bool) [Chambers] [EmitterStart] [EmitterGO wind] :
    rad EmitterStart.x < rim := by
  obtain ⟨_, _, h, -⟩ := (EmitterGO.engine (wind := wind)).exists
  have hx := h.stay.start
  rw [h.pos] at hx
  exact interior_rad hx

lemma shadows_lim {ι : Type} {l : Filter ι} {a : ι → ℝ} {X S : Set (V 4)}
    {g : Met} {G H : ι → Met}
    (cont : ContinuousOn g S)
    (lim : TendstoLocallyUniformlyOn (fun i => shift (a i) (G i)) g l S)
    (sub : X ⊆ S)
    (he : ∀ i p, ∃ c : ℝ, 0 < c ∧ H i p = c • G i p) :
    Shadows l a X H g := by
  intro p hp v hv
  obtain ⟨U, hU, W, hW, ev⟩ := window_time cont lim (sub hp) hv
  refine ⟨_, hU, _, hW, ?_⟩
  filter_upwards [ev] with i hi q hq w hw
  rw [time_of_scale (fun p _ => he i p) _ (mem_univ _) w, add_comm]
  exact hi q ⟨hq.1, sub hq.2⟩ w hw

open Stride (T reps)
open BaseStation (P)

lemma reps_mul [Stride] : Tendsto (fun k => k * reps) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k Stride.pos) tendsto_id

variable [BaseStation] [Stride] [Bus]

section
open SmoothBranching.Extensions
variable [Run] [IField]

lemma shadowsI [ITracks] (n : ℕ) :
    Shadows atTop (fun k : ℕ => k * T) (iBox T) (fun _ => IField.phys n) BaseStation.i := by
  have t := Bus.itube.mono (subset_univ (Ici 0))
  apply shadows_lim (G := fun _ => IField.i n) (regular_cont t.reg)
  · simpa only [Stride.T, Nat.cast_mul, mul_assoc] using
      limI (j := fun k => (n, k * reps)) (tendsto_deeper_of_snd reps_mul)
  · rw [tube_i]
    exact fun _ hp => ⟨hp.1.1, hp.2⟩
  · exact fun _ _ => ⟨_, Real.exp_pos _, rfl⟩

lemma shadowsE [EField] [ETracks] {ι : Type} {l : Filter ι} {n k : ι → ℕ}
    (hj : Tendsto (fun i => (n i, k i)) l deepI) :
    Shadows l (fun i => -(k i * T)) (eBox T) (fun i => EField.phys (n i)) BaseStation.e := by
  apply shadows_lim (G := fun i => EField.e (n i)) (regular_cont Bus.etube.reg)
  · have ht : Tendsto (fun k : ℕ => -((k * reps : ℕ) : ℤ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp reps_mul)
    simpa [Function.comp, Stride.T, mul_assoc] using limE (ht.deeper.comp hj)
  · exact fun _ hp => ⟨trivial, hp.2⟩
  · exact fun _ _ => ⟨_, Real.exp_pos _, rfl⟩

end

lemma inflow : Inflow BaseStation.e T := by
  intro p hp he v hv
  exact (Bus.etube.inner rim_pos.ne' p he).dot_pos (he.symm ▸ rim_pos)
    (Bus.etube.reg _ ⟨trivial, hp.2⟩) hv

variable [Lor.PathTheory] [BaseOK] [BusStride]

omit [BaseOK] [BusStride] in
lemma restrict_e {p q : V 4}
    (hp : -(2*T) ≤ p 0) (hq : q 0 ≤ 0)
    (h : (Lor.ofSlice BaseStation.e).Chron (chamber univ) p q) :
    (Lor.ofSlice BaseStation.e).Chron (eBox T) p q := by
  have le := (h.temporal_lt Bus.etube.good Bus.etube.temporal).le
  exact (Bus.etube.convex_time ordConnected_Icc).chron Bus.etube.good h
    ⟨⟨hp, le.trans hq⟩, h.left_mem.2⟩ ⟨⟨hp.trans le, hq⟩, h.right_mem.2⟩

/-- Combine the tests. Release does not need to arrive at any particular
angle or time ahead of the deadline: Flash works from the whole low
zone. We supply enough past of the target for the Flash test in the
full chamber; the resulting signal already works in the smaller box. -/
lemma relay {red z : V 3} (hr : rad red < rim) {a : V 4} (ha : a 0 = -(3 * T))
    (c : (Lor.ofSlice BaseStation.e).Causal (chamber univ) a (tx 0 z)) :
    Relay BaseStation.i BaseStation.e (iBox T) (eBox T) (tx T red) (tx 0 z) := by
  let J := Icc 0 (2 * T)
  have sub := subset_univ J
  have hp : rad (sp (tx T red)) < rim := by simpa
  have ht : (tx T red) 0 ∈ J :=
    ⟨Stride.T_pos.le, by rw [tx_zero, two_mul]; exact le_add_of_nonneg_right Stride.T_pos.le⟩
  obtain ⟨q, he, -, h⟩ := BusStride.moves.1.restrict Bus.itube ordConnected_Icc sub
    ⟨ht, hp.le⟩ hp (by simp [two_mul, Stride.T_pos.le])
  refine ⟨q 0, sp q, he, by rwa [tx_sp], ?_⟩
  have le := h.right_mem.1.2
  rw [← tube_i] at h
  have lo := h.temporal_lt (Bus.itube.mono sub).good (Bus.itube.mono sub).temporal
  rw [tx_zero] at lo
  refine restrict_e (neg_le_neg le) le_rfl
    (BusStride.moves.2.send ⟨trivial, ?_⟩ ?_ c ?_ ?_)
  · rw [sp_tx]; exact mem_annulus_of_rim he
  · rw [sp_tx, he]; norm_num [rim]
  · rw [tx_zero, ha]; linarith only [le]
  · simp; exact lo.le

variable [Run] [IField] [EField] [ITracks] [ETracks]

lemma beacon {red : V 3} (hr : rad red < rim) {target : Set (V 3)}
    (anc : ∀ z ∈ target, ∃ a : V 4, a 0 = -(3 * T) ∧
      (Lor.ofSlice BaseStation.e).Causal (chamber univ) a (tx 0 z)) (n : ℕ) :
    Beacon (IField.phys n) (EField.phys n) T red target := by
  refine ⟨_, _, shadowsI n, shadowsE (tendsto_deeper_mk n), inflow, ?_⟩
  intro z hz
  obtain ⟨_, ha, c⟩ := anc z hz
  exact relay hr ha c

end World.Signal
open World.Signal

namespace Crease

open Stride (T)
open scoped Assembly.Merger

variable [BaseStation] [ECore] [Orbital]

lemma src_causal (a b : ℝ) (hab : a ≤ b) :
    (Lor.ofSlice BaseStation.e).Causal (chamber univ)
      (tx a (ECore.src a)) (tx b (ECore.src b)) :=
  (Orbital.causal a b hab).change fun p hp v =>
    (causal_of_scale (fun _ _ => ⟨_, Real.exp_pos _, rfl⟩) p hp v).mp

variable [Stride]

lemma src_seam : ECore.src (-(2 * T)) = ECore.src 0 := by
  simpa [Stride.T] using ((Orbital.periodic.nat_mul Stride.reps).neg_nat_mul 2) 0

variable [BaseOK] [Bus] [BusStride] [Lor.PathTheory]

lemma stop_station (t) (ht : t ∈ Icc (-T) 0) (x : V 3) (hx : rad x = stop) :
    (Lor.ofSlice BaseStation.e).Chron (eBox T)
      (tx (-(2 * T)) (ECore.src 0)) (tx t x) := by
  rw [← src_seam]
  refine restrict_e le_rfl ht.2 (BusStride.moves.2.deliver ⟨trivial, ?_⟩ ?_
    (src_causal _ T (by linarith only [Stride.T_pos])) ?_ ?_)
  · rw [sp_tx]
    exact ⟨rim_lt_stop.le.trans hx.ge, hx.le⟩
  · rw [sp_tx, hx]; norm_num [stop]
  · simp only [tx_zero]; linarith only [ht.1]
  · exact add_le_of_nonpos_left ht.2

variable [Run] [IField] [EField] [ITracks] [ETracks]

public theorem makeBeacons [EmitterStart] [EmitterGO false] : Beacons where
  beacon := by
    apply Eventually.of_forall
    apply beacon (red_rad false)
    rintro _ rfl
    exact ⟨_, rfl, src_causal _ _ (by linarith only [Stride.T_pos])⟩
  stops :=
    ⟨Orbital.mem 0, _, shadowsE (tendsto_deeper_of_fst tendsto_comap), inflow, stop_station⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Crease.makeBeacons

end Crease

/-! ## Beacons to strip signals on actual chambers (passage A) -/

namespace World

variable {gi ge : V 4 → Mat 4 4} {T : ℝ} {red : V 3}

/-- Signal to a whole strip on each early seam, of uniform positive width.
Only uses station signals on a target seam and C⁰ convergence of the radii
at seams; we're still in the auxiliary metric. -/
theorem Beacon.strip [Lor.PathTheory] {h : RadGraph} {ρ : V 3 → ℝ}
    (b : Beacon gi ge T red ((fun x => ρ x • x) '' {x | rad x = 1}))
    (hT : 0 < T)
    (hr : ∀ {x}, rad x = 1 → Tendsto (fun p : ℕ × V 3 => h.r (-(p.1 * T), p.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (ρ x))) :
    ∃ ε > 0, ∃ U ∈ 𝓝 red, ∀ᶠ k : ℕ in atTop, ∀ x ∈ U ∩ disk, ∀ p ∈ eCoords,
      p 0 = -(k * T) → -h.gap p ∈ Icc 0 ε →
      Relay gi ge iCoords eCoords (tx ((k + 1 : ℝ) * T) x) p := by
  -- Collect the Transfer neighborhoods over the compact sphere.
  let Y (k : ℕ) (z : V 3) (d : ℝ) := (h.r (-(k * T), z) - d) • z
  let K := {x : V 3 | rad x = 1}
  let P k (q : V 3 × ℝ) z := q.1 ∈ disk → Y k z q.2 ∈ annulus →
    Relay gi ge iCoords eCoords (tx ((k + 1 : ℝ) * T) q.1) (tx (-(k * T)) (Y k z q.2))
  have uniform : ∃ N ∈ (𝓝 red ×ˢ 𝓝 0), ∀ᶠ k in atTop, ∀ q ∈ N, ∀ z ∈ K, P k q z := by
    apply bulk _ (isCompact_rad_eq 1) P
    intro z hz
    obtain ⟨U, hU, W, hW, ev⟩ := b.transfer hT ⟨z, hz, rfl⟩
    have near : Tendsto (fun q => Y q.1.1 q.1.2 q.2)
        ((atTop ×ˢ 𝓝 z) ×ˢ 𝓝 0) (𝓝 ((ρ z - 0) • z)) :=
      (((hr hz).comp tendsto_fst).sub tendsto_snd).smul (tendsto_snd.comp tendsto_fst)
    rw [sub_zero] at near
    obtain ⟨A, hA, D, hD, ha⟩ := mem_prod_iff.mp (near hW)
    obtain ⟨B, hB, R, hR, hb⟩ := mem_prod_iff.mp hA
    refine ⟨_, prod_mem_prod hU hD, R, hR, ?_⟩
    filter_upwards [ev, hB] with k hk hkb q hq z' _ hz' hx hy
    exact hk _ ⟨hq.1, hx⟩ _ ⟨@ha ((k, z'), q.2) ⟨hb ⟨hkb, hz'⟩, hq.2⟩, hy⟩
  obtain ⟨N, hN, ev⟩ := uniform
  obtain ⟨U, hU, D, hD, hn⟩ := mem_prod_iff.mp hN
  obtain ⟨ε, he, hd⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hD)
  refine ⟨ε, he, U, hU, ?_⟩
  filter_upwards [ev] with k hk x hx p hp ht hg
  have ey : Y k (angle (sp p)) (-h.gap p) = sp p := by
    dsimp only [Y, RadGraph.gap, RadGraph.base]
    rw [← ht, sub_neg_eq_add, add_sub_cancel, rad_smul_angle]
  have link := hk (x, -h.gap p) (hn ⟨hx.1, hd hg⟩) _ (rad_angle (sp p)) hx.2
  rw [ey, ← ht, tx_sp] at link
  exact link hp.2

end World

namespace Closed

open Helpers Passage

variable [Run] [BaseStation] [ECore] [BiGauge] [Helpers] [Passage] [Lor.PathTheory]

open Chambers in
public theorem makeChatters [Chambers] [PassageOK] [EmitterStart] [Beacons] [Network] :
    Chatters where
  chatter := by
    filter_upwards [Beacons.beacon, Network.moves, Network.tubes, PassageOK.graph.valid]
      with n b moves tubes v
    refine ⟨period_pos, moves.1, moves.2, tubes.1, tubes.2, b.strip period_pos ?_⟩
    intro x hx
    have ht : Tendsto (fun p : ℕ × V 3 => (p.1, (0, p.2)))
        (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 ((0 : ℝ), x)) :=
      tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
    simpa [Function.comp_def, HJ.shift, HJ.seam] using (v.tends 0 hx).tendsto.comp ht

/-! To supply station causal legs, we simply take limits of generators. -/

open Stride (T)
open scoped Assembly.Merger

variable [Stride] [IField] [EField] [ITracks] [ETracks]
variable [Bus] [BaseOK] [TubeAPI] [PassageOK]

lemma station_causal
    (t : ℝ) (ht : t ≤ 0) (x : V 3) (hx : rad x = 1) :
    ∃ a : V 4, a 0 = t ∧ (Lor.ofSlice BaseStation.e).Causal (chamber univ) a
      (tx 0 (model.r.r (0, x) • x)) := by
  have hk : (Run.seamOrder : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (show Run.seamOrder ≠ 0 by unfold Run.seamOrder; omega)
  have out : Output Run.seamOrder EField.o T lo L gate cap model EField.phys h := PassageOK.graph
  let K := tube rim stop (Icc t 0)
  let A n := (h n).cyl (t, x)
  let B n := (h n).pt (0, x)
  have ev : ∀ᶠ n in atTop,
      (Lor.ofSlice (EField.e n)).Causal K (A n) (B n) := by
    filter_upwards [out.valid] with n v
    have e : (h n).cyl (0, x) = B n := by
      unfold Horizon.cyl
      rw [v.basic.zero hx]
    have sub : Icc t 0 ⊆ Iio EField.o := fun _ hu => hu.2.trans_lt EField.o_pos
    rw [← e]
    refine Lor.Causal.of_deriv (q := fun u => (h n).cyl (u, x)) ht
      (fun _ hu => v.basic.diff_cyl hk (sub hu) hx)
      (fun _ hu => (v.basic.mono sub).cyl_mem hu hx)
      (fun _ hu => ?_)
    apply (causal_of_scale (g := EField.e n) (h := EField.phys n)
      (fun _ _ => ⟨_, Real.exp_pos _, rfl⟩) _ (mem_univ _) _).mp
    exact v.null.causal (sub hu) hx
  have compact : IsCompact K := isCompact_tube isCompact_Icc
  obtain ⟨a, -, φ, hφ, ha⟩ := compact.tendsto_subseq'
    (ev.mono (fun _ h => h.left_mem)).frequently
  refine ⟨a, tendsto_nhds_unique (((continuous_apply 0).tendsto a).comp ha)
    tendsto_const_nhds, ?_⟩
  have hr : Tendsto (fun i => (h (φ i)).r (0, x)) atTop (𝓝 (model.r.r (0, x))) := by
    have j : Tendsto (fun i => (φ i, (0 : ℕ))) atTop (comap Prod.fst atTop) :=
      tendsto_comap_iff.mpr hφ.tendsto_atTop
    simpa [Function.comp_def, HJ.shift, HJ.seam] using
      ((out.tends EField.o_pos hx).tendsto_apply tendsto_const_nhds).comp j
  have lim := limE (j := fun i => (φ i, 0)) (tendsto_deeper_of_fst hφ.tendsto_atTop)
  simp only [Int.cast_zero, zero_mul, World.Signal.shift_zero] at lim
  have sub := tube_mono (a := rim) (b := stop) (subset_univ (Icc t 0))
  have hb : Tendsto (B ∘ φ) atTop (𝓝 (tx 0 (model.r.r (0, x) • x))) :=
    ((txCLE 3).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (hr.smul tendsto_const_nhds))
  refine (TubeAPI.causal_closed compact (Bus.etube.mono (subset_univ (Icc t 0))).reg
    ?_ (lim.mono sub) ?_ ha hb).mono sub
  · exact (hφ.tendsto_atTop.eventually regE).mono fun _ r p _ => (r p).2
  · exact hφ.tendsto_atTop.eventually ev

public theorem makeBeacons [EmitterStart] [EmitterGO true] [BusStride] : Beacons where
  beacon := by
    apply Eventually.of_forall
    apply beacon (red_rad true)
    rintro _ ⟨x, hx, rfl⟩
    exact station_causal _ (by linarith only [Stride.T_pos]) x hx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Closed.makeChatters SmoothBranching.Closed.makeBeacons

end Closed
end

/-!
## Signals after placing the chambers

Both passages:
* Obtain a broadcast to all of the horizon. In passage C route through
  a seam neighborhood of the pin. In passage A route through the closed-pre
  side, reaching every ancestor on an early seam of the cylindrical horizon.
  (Ae1, An1, Xa, Ii)
* For a broadcasting emitter get strict timelike signals all along
  the emitter, and fill the `Signal` clause of the causal reduction.

In passage A we cover a whole thin strip of pre arrivals.
-/

open Set Filter World Graph
open scoped Topology

/-- Closure of a past set, when push-up holds. -/
public lemma Lor.PastSet.closure [Lor.PathTheory] {M : Mfd 4} {g : Lor M} {U S : Set M}
    (h : g.PastSet U S) (hg : g.GoodOn U) (ho : IsOpen U) (hp : g.PushUp U) :
    g.PastSet U (closure S) := by
  intro x y hxy hy
  apply mem_closure_iff_frequently.mpr
  refine (hg.frequent_chron (ho.mem_nhds hxy.left_mem)).2.mono fun z hz => ?_
  obtain ⟨_, hw, hzw⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    ((hp.left hz hxy).eventually_right hg ho)).exists
  exact h (hzw.causal hg) hw

namespace World

variable {w : Workspace} {B H : Set w.N}

lemma Workspace.Frame.push [Lor.PushAPI] (hw : w.Frame) : w.g.PushUp w.P :=
  (hw.regular.of_le (by decide)).pushUp

variable [Lor.PathTheory]

/-! ## From broadcast to physical signaling -/

section
variable [Lor.PushAPI]

/-- The physical part of the closure still traps the past. First work entirely
in P, where it's the usual closure lemma. Then localize in W: near the closure
we already stay within D, and thus within P going back from physical endpoints. -/
public lemma Workspace.Pre.pastSet_closure_P (hb : w.Pre B) (hw : w.Good) :
    w.h.PastSet w.W (closure B ∩ w.P) := by
  have past : w.h.PastSet w.P (closure B) :=
    (hb.pastSet.mono (hw.PD.trans hw.DW)).closure (hw.good.mono (subset_univ _))
      hw.regular.isOpen (hw.push.change hw.same)
  intro x y hxy
  refine hxy.of_local (fun x y => y ∈ closure B ∩ w.P → x ∈ closure B ∩ w.P)
    (fun h k => h ∘ k) ?_
  intro z _
  by_cases hz : z ∈ closure B
  · refine ⟨_, eventually_nhdsWithin_iff.mp (hw.open_D z (hb.closure_subset hz)), ?_⟩
    intro a b c hy
    have cd : w.h.Causal w.D a b := c.mono fun _ h => h.2 h.1
    have cp := hw.past_P.causal cd hy.2
    exact ⟨past cp hy.1, cp.left_mem⟩
  · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hz,
      fun _ _ c hy => False.elim (c.right_mem.2 hy.1)⟩

/-- Receive even if the broadcast was in the larger workspace; the target location
keeps the whole link physical. -/
lemma Workspace.Pre.receive (hb : w.Pre B) (hw : w.Good) {x y z : w.N}
    (h : w.h.Chron w.W x y) (k : w.h.Causal w.W y z) (hz : z ∈ closure B ∩ w.P) :
    w.g.Chron w.P x z := by
  have past := hb.pastSet_closure_P hw
  have kc := past.causal k hz
  have hc := past.chron (hw.good.mono (subset_univ _)) h kc.left_mem
  rw [hw.same.chron]
  exact (hw.push.change hw.same).left (hc.mono inter_subset_right) (kc.mono inter_subset_right)

lemma signal [Lor.LimitAPI] {p : Emitter.Profile} {winding massive a γ}
    (bc : w.Broadcast p.P p.x H)
    (hw : w.Good) (hb : w.Pre B)
    (hc : w.h.Cauchy (B ∩ w.P) (range w.σ)) (sub : H ⊆ closure B ∩ w.P)
    (dom : p.D = disk) (emit : w.g.IsEmitter (B ∩ w.P) winding massive a γ)
    (tip : Emitter.Tip p w.ic (fun t => (γ t).base) (𝓝[<] 0))
    (samples : Emitter.Samples p w.ic γ) :
    w.g.Signal (B ∩ w.P) w.σ w.P H B a γ := by
  have ht := (hw.tip_iff dom).mpr tip
  refine ⟨fun _ hK _ => hw.escape_tip ht _ hK, hb.late_tip hw hc ht, ?_⟩
  intro t ht y hy
  obtain ⟨U, hU, bc⟩ := bc y hy
  obtain ⟨s, x, hs, -, hx, ev⟩ := samples
  have after : ∀ᶠ n in atTop, s n ∈ Ioo t 0 := hs.eventually (Ioo_mem_nhdsLT ht.2)
  obtain ⟨n, ⟨q, hq, starts⟩, hs, hx, hd, he⟩ := (bc.and
    ((tendsto_add_atTop_nat 1).eventually (after.and ((hx.eventually hU).and ev)))).exists
  have subI := Icc_subset_Ioo ht.1 hs.2
  have earlier : w.g.Causal w.P (γ t).base (γ (s (n + 1))).base :=
    ((emit.geo.causalOn emit.causal).mono subI).causal hs.1.le fun _ hu =>
      (emit.mem _ (subI hu)).2
  apply hw.push.right earlier
  rw [he, Emitter.Profile.a, Nat.cast_add, Nat.cast_one]
  exact hb.receive hw (starts _ ⟨hx, dom ▸ hd⟩) hq (sub hy)

end

/-! ## Crossing the rim -/

open World.Signal

variable {gi ge rp : V 4 → Mat 4 4} {T : ℝ} {red pin : V 3}

lemma Workspace.Frame.across (hw : w.Frame)
    (ib : BoxMatch w.g w.ic iCoords gi)
    {S : Set w.N} (hs : w.I ⊆ S)
    {p q : V 4} (l : Relay gi ge iCoords eCoords p q)
    (arrive : ∀ r, (Lor.ofSlice ge).Chron eCoords r q →
      w.g.Chron S (w.ec.symm r) (w.ec.symm q)) :
    w.g.Chron S (w.ic.symm p) (w.ec.symm q) := by
  obtain ⟨t, _, hx, i, e⟩ := l
  apply ((ib.chron_symm hw.ibox i).mono hs).trans
  rw [(hw.rim_eq (show 0 ≤ t from i.right_mem.1) hx).2]
  exact arrive _ e

lemma broadcast_pin
    (b : Beacon gi ge T red {pin}) (hT : 0 < T) (hw : w.Good)
    (ib : BoxMatch w.g w.ic iCoords gi) (eb : BoxMatch w.g w.ec w.ann ge)
    (full : eCoords ⊆ w.ann)
    (ancestor : ∀ p ∈ H, ∀ W ∈ 𝓝 pin, ∀ᶠ k : ℕ in atTop, ∃ z ∈ W,
      z ∈ annulus ∧ w.h.Causal w.W (w.ec.symm (tx (-(k * T)) z)) p) :
    w.Broadcast T red H := by
  have e_sub : w.E ⊆ w.W := fun _ hx => (hw.e_union.subset (.inl hx)).1
  obtain ⟨U, hU, W, hW, ev⟩ := b.transfer hT (mem_singleton pin)
  intro p hp
  refine ⟨_, hU, ?_⟩
  filter_upwards [ev, ancestor _ hp W hW] with k hk ha
  obtain ⟨z, hz, hd, c⟩ := ha
  refine ⟨_, c, fun x hx => ?_⟩
  rw [← hw.same.chron]
  apply hw.across ib (hw.i_subset.trans (hw.PD.trans hw.DW)) (hk x hx z ⟨hz, hd⟩)
  exact fun _ h => (eb.chron_symm hw.ebox (h.mono full)).mono e_sub

/-! ## Passage A: arrival -/

namespace Workspace.ShapeA

variable {r : ℕ} {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
    (h : w.ShapeA r gi ge rp G F s)
include h

omit [Lor.PathTheory] in
lemma basic_two' : G.Basic 2 (Iic 0) :=
  h.basic.of_le (by exact_mod_cast Nat.le_succ_of_le h.hr)

variable [BarrierAPI] (chat : Chatter gi ge T red G.toRadGraph)
include chat

/-- Geometric point of the closed pre-arrival condition. Even though the
flash test uses the through-metric before repair, these strictly arriving
paths are unchanged. -/
lemma arrive {p q : V 4} (c : (Lor.ofSlice ge).Chron eCoords p q) (hq : G.gap q ≤ 0) :
    w.g.Chron w.P (w.ec.symm p) (w.ec.symm q) := by
  have past : (Lor.ofSlice ge).PastSet eCoords {p ∈ eCoords | G.gap p ≤ 0} := by
    intro x y c hy
    exact ⟨c.left_mem, h.null_ge.outflow.causal_nonpos h.basic_two'.reg
      (fun _ ht _ => h.reg_ge _ ht) (fun _ hx => hx.1) c hy.2⟩
  have c' := past.chron (chat.etube.mono (subset_univ (Iic 0))).good c ⟨c.right_mem, hq⟩
  refine c'.map (fun _ hx => (h.e_full hx.1 hx.2).2) (fun _ hx =>
    h.ebox.chart_one.symm_cdAt (h.ebox.target (h.e_full hx.1 hx.2).1)) ?_
  intro x hx v hv
  rw [h.e_match.time_symm_iff h.ebox (h.e_full hx.1 hx.2).1]
  change (Cone.ofSlice (rp x)).time v
  rw [h.agrees hx.1 hx.2]
  exact hv

lemma strip_result :
    ∃ ε > 0, ∃ U ∈ 𝓝 red, ∀ᶠ k : ℕ in atTop, ∀ x ∈ U ∩ disk, ∀ p ∈ eCoords,
      p 0 = -(k * T) → -G.gap p ∈ Icc 0 ε →
      w.h.Chron w.P (w.ic.symm (tx ((k + 1 : ℝ) * T) x)) (w.ec.symm p) := by
  obtain ⟨ε, he, U, hU, ev⟩ := chat.pings
  refine ⟨_, he, _, hU, ?_⟩
  filter_upwards [ev] with k hk x hx p hp ht hg
  rw [← h.same.chron]
  apply h.across h.i_match.boxMatch h.i_subset (hk x hx p hp ht hg)
  exact fun _ c => h.arrive chat c (neg_nonneg.mp hg.1)

/-- Send from a late rim event to an earlier-chosen point on the face.
Produce the long causal leg needed in the flash test by following the
generator back. -/
lemma flash_rim {p q : V 4}
    (hp : p ∈ iCoords) (hr : rad (sp p) = rim)
    (hq : q 0 ≤ 0) (hg : G.gap q = 0) (ht : T - q 0 ≤ p 0) :
    w.g.Chron w.P (w.ic.symm p) (w.ec.symm q) := by
  let a := -(p 0) - T
  have hi : -(p 0) + T ≤ q 0 := by linarith only [ht]
  have ha : a ≤ q 0 := by unfold a; linarith only [hi, chat.pos]
  let path t := G.cyl (t, G.mark q)
  have c : (Lor.ofSlice ge).Causal eCoords (path a) q := by
    have s := h.basic_two'
    have hx := s.rad_mark hq
    suffices (Lor.ofSlice ge).Causal eCoords (path a) (path (q 0)) from
      (show path (q 0) = q from s.cyl_mark hq hg) ▸ this
    exact Lor.Causal.of_deriv ha
      (fun _ ht => s.diff_cyl (by decide) (ht.2.trans hq) hx)
      (fun _ ht => s.cyl_mem (ht.2.trans hq) hx)
      (fun _ ht => h.null_ge.causal (ht.2.trans hq) hx)
  obtain ⟨hm, he⟩ := h.rim_eq hp.1 hr
  rw [tx_sp] at he
  rw [he]
  refine h.arrive chat ?_ hg.le
  have f := chat.flash.restrict chat.etube ordConnected_Iic (subset_univ (Iic 0))
  apply f.send (h.ann_sub hm) _ c _ hi
  · rw [sp_tx, hr]; norm_num [rim]
  · exact (sub_add_cancel (-(p 0)) T).le

lemma flash_disk {p q : V 4}
    (hp : p ∈ iCoords) (hq : q 0 ≤ 0) (hg : G.gap q = 0) (ht : T - q 0 ≤ p 0) :
    w.g.Chron w.P (w.ic.symm p) (w.ec.symm q) := by
  rcases (mem_disk.mp hp.2).eq_or_lt with he | hl
  · exact h.flash_rim chat hp he hq hg ht
  obtain ⟨z, hz, -, c⟩ := chat.release hp hl (add_nonneg hp.1 chat.pos.le)
  apply ((h.i_match.boxMatch.chron_symm h.ibox c).mono h.i_subset).trans
  have m : p 0 < z 0 := by
    rw [← tube_i] at c
    exact c.temporal_lt chat.itube.good chat.itube.temporal
  exact h.flash_rim chat c.right_mem hz hq hg (ht.trans m.le)

variable [CylinderAPI] [Lor.PushAPI]

lemma lateChron_result :
    ∀ y ∈ w.P ∩ w.hzA G s, ∃ t, ∀ x ∈ w.I, t ≤ w.τ x → w.g.Chron w.P x y := by
  intro y hy
  obtain ⟨t, ht, z, -, hg, c⟩ := ((eventually_le_atBot 0).and
    (h.cyl_shape.ancestor y hy)).exists
  refine ⟨T - t, fun x hx hi => h.push.left ?_ c⟩
  rw [← w.ic.left_inv (h.ibox.source hx)]
  exact h.flash_disk chat (h.ibox.mapsTo hx) ht hg hi

lemma broadcast_result :
    w.Broadcast T red (w.P ∩ w.hzA G s) := by
  intro y hy
  obtain ⟨t, ht⟩ := h.lateChron_result chat y hy
  refine ⟨_, univ_mem, ?_⟩
  have tends : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * T) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const chat.pos
  filter_upwards [tends.eventually (eventually_ge_atTop t),
    tends.eventually (eventually_ge_atTop 0)] with k hk hk'
  refine ⟨y, Lor.Causal.refl (h.DW (h.PD hy.1)), fun x hx => ?_⟩
  rw [← h.same.chron]
  have hm := tx_mem_iCoords.mpr ⟨hk', hx.2⟩
  refine (ht _ (h.ibox.mapsTo_symm hm) ?_).mono (h.PD.trans h.DW)
  rw [τ, w.ic.right_inv (h.ibox.target hm)]
  exact hk

end Workspace.ShapeA

public theorem makeSignals [Lor.PushAPI] [Lor.LimitAPI] [BarrierAPI] [CylinderAPI] : Signals where
  strip_signal h chat := h.strip_result chat
  lateChron h chat := h.lateChron_result chat
  broadcast h chat := h.broadcast_result chat
  broadcast_pin := broadcast_pin
  signal := signal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.makeSignals

end World

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

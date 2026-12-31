module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryPinDevicePlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube

/-!
# Meter regularity

Implementations of meter contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open _root_.Filter _root_.Set Ultra
open scoped Topology

/-! ## Isotropic bounds -/

section

open Ground

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n k : ℕ} {T : Set ℝ} {r : ℝ}
  {ui : Hy (Ground E)} {x : V 4}

lemma iso_reg (hk : n + 1 ≤ k) {u : Ground E} (h : Iso k T u r)
    (hx : x 0 ∈ interior T) :
    ContDiffAt ℝ n u.uncurry x ∧ jnorm n u.uncurry x ≤ r := by
  have h' := Iso_mono (Iso_of_le h hk) interior_subset
  exact ⟨(Iso_class h' isOpen_interior).at hx, Iso_jnorm h' isOpen_interior hx⟩

lemma iso_family (hk : n + 1 ≤ k) (h : Ev (Iso k T ui r)) (hx : T ∈ 𝓝 (x 0)) :
    ∀ᶠ z in uf ×ˢ 𝓝 x,
      ContDiffAt ℝ n (@ui z.1).uncurry z.2 ∧ jnorm n (@ui z.1).uncurry z.2 ≤ r := by
  have hne : ∀ᶠ y in 𝓝 x, y 0 ∈ interior T :=
    (continuous_apply 0).continuousAt.eventually
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hx))
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually hne]
    with z hz htz using iso_reg hk hz htz

lemma iso_limit (hk : n + 2 ≤ k) (h : ui ≲g[Iso k T] 1) (hx : T ∈ 𝓝 (x 0)) :
    TendsCAt n uf (fun i => (@ui i).uncurry)
      (fun y => limUnder uf (fun i => (@ui i).uncurry y)) x := by
  obtain ⟨C, _, hC⟩ := Iso_valid.evValid.bound_one.mp h
  apply TendsCAt.ascoli (B := C) (p := ultra)
  simpa only [Nat.cast_add, Nat.cast_one] using iso_family hk hC hx

lemma iso_zero (hk : n + 1 ≤ k) (h : ui ≺₀g[Iso k T] 1) (hx : T ∈ 𝓝 (x 0)) :
    TendsCAt n uf (fun i => (@ui i).uncurry) 0 x := by
  have hε := Iso_valid.evValid.little_one.mp h
  apply TendsCAt.of_tendsto_jnorm ((iso_family hk (hε 1 one_pos) hx).mono fun _ hz => hz.1)
  apply Metric.tendsto_nhds.mpr
  intro ε hpos
  filter_upwards [iso_family hk (hε _ (half_pos hpos)) hx] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (jnorm_nonneg ..)]
  exact hz.2.trans_lt (half_lt_self hpos)

public theorem makeIso : IsoAPI where
  clean_on hk h _ hx :=
    let ⟨_, hr⟩ := h
    (iso_reg (by omega) hr (mem_interior_iff_mem_nhds.mpr hx)).1
  exists_local hk h := by
    rename_i E _ _ _ ui U k n
    refine ⟨fun t y => limUnder uf (fun i => @ui i t y), fun x hx => ?_⟩
    obtain ⟨T, hxT, hiso⟩ := h x hx
    exact iso_limit hk hiso hxT
  small_local hk hu h x hx := by
    obtain ⟨T, hxT, hiso⟩ := h x hx
    have hc := (iso_zero (by omega) hiso hxT).add (hu x hx).tendsCAt
    simpa [Ground.uncurry] using! hc

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.MR.makeIso

open Ha Bichar EAlg
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Pin stability -/

public theorem makeOptics : Optics where
  pin_stable ha hs hg hx := {
    two := by norm_num
    base := hg
    sliced := hx
    plot := by
      intro X _ _ _ G z Gi zi x he _ h _ _ _
      subst_vars
      exact ha.tends_scale (n := 1) h tendsCAt_fixed hs.ne'
  }
  pin_persists {ι D g p W} ha hs {l gi} hg hx := by
    have h (y) (hy : y ∈ interior W) :
        PlotAt 2 l (fun i _ => gi i) (fun _ => g) ((0 : ℝ), y) := by
      have ht : Tendsto Prod.snd (𝓝 ((0 : ℝ), y)) (𝓝 y) := continuousAt_snd
      refine plotAt_of_symm (tendsCAt_snd.andThen ((hg.tends y hy).of_le (by norm_num)))
        le_rfl (hx y hy) ?_ ?_
      · exact ht.eventually (hg.base.symm y hy)
      · exact (tendsto_fst.prodMk (ht.comp tendsto_snd)).eventually
          (hg.symm y hy)
    exact (tendsto_id.prodMk tendsto_const_nhds).eventually
      (Pin.Device.Armed.persists_plot (P := fun _ => p) ha h tendsCAt_fixed hs)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.MR.makeOptics

/-! ## Allocators -/

local notation "G" => Ground (Ten ℝ)

section

section Integral

open MeasureTheory

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasureSpace F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)]
  {K : Set F}
attribute [local instance] Measure.Subtype.measureSpace

def measureMap [CompactSpace K] : C(K, ℝ) →L[ℝ] ℝ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  haveI : IsFiniteMeasure (volume : Measure K) := by
    constructor
    change volume.comap Subtype.val (univ : Set K) < _
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply, image_univ, Subtype.range_val]
    exact hK.measure_lt_top
  have hi (f : C(K, ℝ)) : Integrable f := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let L : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t, f t
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun a f => integral_smul a f }
  refine L.mkContinuous (volume.real (univ : Set K)) (fun f => ?_)
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma measureMap_mkD [CompactSpace K] {r : E × F → ℝ} {x : E}
    (h : ∀ t ∈ K, ContinuousAt r (x, t)) :
    measureMap (ContinuousMap.mkD (fun t : K => r (x, t)) 0) =
      ∫ t in K, r (x, t) := by
  have hc : Continuous (fun t : K => r (x, t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun t : K => (x, (t : F))) (h t t.property)
        (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  rw [ContinuousMap.mkD_of_continuous hc]
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  exact integral_subtype hK.measurableSet (fun t => r (x, t))

-- As in `TendsCAt.integral_unit`.

lemma tendsIntegral {ι : Type} {l : Filter ι} {x : E}
    {r : ι → E × F → ℝ} {r₀ : E × F → ℝ}
    (hK : IsCompact K) (h : ∀ t ∈ K, TendsCAt 6 l r r₀ (x, t)) :
    TendsCAt 6 l (fun i y => ∫ t in K, r i (y, t)) (fun y => ∫ t in K, r₀ (y, t)) x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let γ : C(K, F) := ⟨_, continuous_subtype_val⟩
  refine ((TendsCAt.mkD (γ := γ) (fun t => h t t.property) (by simp)).clm measureMap).congr ?_ ?_
  · have he : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ t ∈ K, ContinuousAt (r z.1) (z.2, t) := by
      refine hK.eventually_all fun t ht => ?_
      have := (h t ht).eventually_continuousAt
      rw [nhds_prod_eq] at this
      exact tendsto_prodAssoc.eventually this
    exact he.mono fun _ hz => measureMap_mkD hz
  · have he : ∀ᶠ y in 𝓝 x, ∀ t ∈ K, ContinuousAt r₀ (y, t) :=
      hK.eventually_forall_of_forall_eventually fun t ht => (h t ht).eventually_continuousAt₀
    exact he.mono fun _ hy => measureMap_mkD hy

end Integral

section

def product (v u : G) : Ground ℝ := fun t x => v t x ⬝ᵥ u t x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

open MeasureTheory in
lemma tendsSample {f : E → Ground ℝ} {fi : Hy (E → Ground ℝ)}
    (h : ∀ y, TendsCAt 6 uf (fun _ z => (fi z.1).uncurry z.2)
      (fun z => (f z.1).uncurry z.2) (x, y)) (span n) :
    TendsCAt 6 uf (fun _ z => sample span n (fi z)) (fun z => sample span n (f z)) x := by
  unfold sample
  refine tendsIntegral (l := uf) (r := fun _ z => ∫ y in cube, fi z.1 z.2 y)
    (r₀ := fun z => ∫ y in cube, f z.1 z.2 y)
    (K := Ha.first span n) isCompact_Icc (fun t _ => ?_)
  refine tendsIntegral (l := uf) (E := E × ℝ) (r := fun _ z => fi z.1.1 z.1.2 z.2)
    (r₀ := fun z => f z.1.1 z.1.2 z.2) isCompact_cube (fun y _ => ?_)
  have hc : ContDiffAt ℝ 6 (fun z => (z.1.1, tx z.1.2 z.2)) ((x, t), y) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.tx contDiffAt_snd)
  simpa using hc.tendsCAt.andThen (h _)

public lemma tendsReadA {s : Setup} {t : Hy Setup}
    (hs : Ev (t.span = s.span))
    (ht : ∀ i, Approach 6 univ uf (fun _ => t.recvA i) (s.recvA i))
    {v : E → G} {vi : Hy (E → G)}
    (hv : ∀ y, TendsCAt 6 uf (fun _ z => (vi z.1).uncurry z.2)
      (fun z => (v z.1).uncurry z.2) (x, y)) (n i) :
    TendsCAt 6 uf (fun _ z => t.readA (vi z) n i) (fun z => s.readA (v z) n i) x := by
  refine (tendsSample (fi := fun z => product (t.recvA i) (vi z))
    (f := fun z => product (s.recvA i) (v z)) ?_ s.span n).congr ?_ .rfl
  · intro y
    change TendsCAt 6 uf (fun _ z =>
      (t.recvA i).uncurry z.2 ⬝ᵥ (vi z.1).uncurry z.2)
      (fun z => (s.recvA i).uncurry z.2 ⬝ᵥ (v z.1).uncurry z.2) (x, y)
    unfold dotProduct
    refine TendsCAt.sum (fun j _ => ?_)
    exact ((tendsCAt_snd.andThen (ht i y trivial)).apply j).mul ((hv y).apply j)
  · filter_upwards [tendsto_fst.eventually hs] with z hz
    unfold Setup.readA senses
    rw [hz]
    rfl

variable {s : Setup} {v w : G} {n : ℤ} {i : ℕ}

def Ready (s : Setup) (v : G) (n : ℤ) (i : ℕ) : Prop :=
  sampleCont s.span n (product (s.recvA i) v)

lemma ready (hs : ∀ z ∈ window s.span n, ContinuousAt (s.recvA i).uncurry z)
    (hv : ∀ z ∈ window s.span n, ContinuousAt v.uncurry z) :
    Ready s v n i := by
  intro z hz
  exact ((hs z hz).dotProduct (hv z hz)).continuousWithinAt

lemma alloc_lin (hv : Ready s v n i) (hw : Ready s w n i)
    (x y : Slots ℝ) (a b : ℝ) :
    (s.expand (a • x + b • y)).output (a • v + b • w) n i =
      a * (s.expand x).output v n i + b * (s.expand y).output w n i := by
  let f := product (s.recvA i)
  have e : f (a • v + b • w) = a • f v + b • f w := by
    funext t z
    simp only [f, product, Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul]
  change sample s.span n (f (a • v + b • w)) + (a * x n i + b * y n i) =
    a * (sample s.span n (f v) + x n i) + b * (sample s.span n (f w) + y n i)
  rw [e, sample_add (sampleCont.smul hv a) (sampleCont.smul hw b), sample_smul, sample_smul]
  simp only [smul_eq_mul]
  ring

end

variable {θ : Turf} {s : Run θ} {c : Cmd}
  {t : Hy (Run θ)} {d : Hy Cmd}
  {U W : Set (V 4)}

lemma Approach.cont {ui : Hy G} {u : G} {n : ℕ}
    (h : Approach n univ uf @ui u) {K} (hc : IsCompact K) :
    Ev (∀ z ∈ K, ContinuousAt ui.uncurry z) :=
  hc.eventually_all fun z _ => (h z trivial).eventually_continuousAt

lemma Following.ready (ht : Following s c t d) (n i) :
    Ev (Ready t.east t.v n i) := by
  have hc : IsCompact (window s.east.span n) := isCompact_window
  filter_upwards [ht.span, (ht.recvA i).cont hc, ht.v.cont hc] with z h a b
  apply MR.ready
  · rwa [h]
  · rwa [h]

lemma Following.alloc (ht : Following s c t d)
    {vi : Hy G} {v : G} {xi : Hy (Slots ℝ)} {x : Slots ℝ}
    (hv : Approach (depth c) univ uf @vi v) (hx : Near (𝓝 x) xi) (n i) :
    Near (𝓝 ((s.east.expand x).output v n i)) ((t.east.expand xi).output vi n i) := by
  have hr := tendsReadA (x := (0 : ℝ)) ht.span ht.recvA
    (v := fun _ => v) (vi := fun _ => vi)
    (fun y => tendsCAt_snd.andThen (hv.of_le (le_trans (by decide) (depth_ge c)) y trivial))
    n i
  exact (hr.tendsto_apply tendsto_const_nhds).add
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx n) i)

lemma recvA_convergence {s : Setup} (hs : ∀ i, Clean 6 univ (s.recvA i))
    {k : ℕ} (hk : 8 ≤ k) {t : Hy Setup}
    (ht : t.wires - s.wires ≺₀g[Setup.iso k] 1) (i : ℕ) :
    Approach 6 univ uf (fun _ => t.recvA i) (s.recvA i) := by
  intro z _
  have hb : t.wires i - s.wires i ≺₀g[Ground.Iso k univ] 1 := by
    obtain ⟨r, he, hr⟩ := ht
    exact ⟨r, he.mono (fun h => h.2 i), hr⟩
  have hw := iso_zero (n := 6) (by omega) hb (x := z) univ_mem
  have hd : TendsCAt 6 uf (fun _ => (t.recvA i).uncurry - (s.recvA i).uncurry) 0 z :=
    hw.snd.snd.snd.snd.snd.fst
  simpa using hd.add (hs i z trivial).tendsCAt

/-! ## Rows and pin -/

lemma row_active {r} (hi : Meter.row r ∈ s.board c) : r ∈ c.job.rows :=
  (row_mem_board _ _ _).mp hi

lemma pin_active (hi : Meter.pin ∈ s.board c) : c.job.pinned = true :=
  (pin_mem_board _ _).mp hi

-- Weaken regularity to the depths for individual meters.

section

variable {vi : Hy G} {v : G}

lemma rowDepth (c : Cmd) : 1 + c.job.loss ≤ depth c := by unfold depth; omega

lemma pinDepth (c : Cmd) : 3 ≤ depth c := le_trans (by decide) (depth_ge c)

lemma Clean.row (h : Clean (depth c) univ v) :
    Clean (1 + c.job.loss) (interior U) v :=
  (h.of_le (rowDepth _)).mono (subset_univ _)

lemma Clean.pin (h : Clean (depth c) univ v) :
    Clean 3 (interior W) v :=
  (h.of_le (pinDepth _)).mono (subset_univ _)

lemma Approach.row (h : Approach (depth c) univ uf @vi v) :
    Approach (1 + c.job.loss) (interior U) uf @vi v :=
  (h.of_le (rowDepth _)).mono (subset_univ _)

lemma Approach.pin (h : Approach (depth c) univ uf @vi v) :
    Approach 3 (interior W) uf @vi v :=
  (h.of_le (pinDepth _)).mono (subset_univ _)

end

lemma Arms.row [Hb.MarkAPI] (h : Arms U W s c) (ht : Following s c t d)
    {r} (hr : Meter.row r ∈ s.board c) :
    Stable (1 + c.job.loss) (interior U) c.job.P ↑c.job.keys
      (fun g z => c.kit.eval c.job g z c.slip c.tilt r) s.I c.knobs uf
      (fun _ g z => c.kit.eval c.job g z d.slip d.tilt r) :=
  eval_stable h.works (by decide) h.accepts (h.u.row.met_form h.period)
    h.slicedI ht.slip ht.tilt (row_active hr)

attribute [local instance] makeOptics

lemma Arms.pin (h : Arms U W s c) (pin : c.job.pinned = true) :
    Stable 3 (interior W) 0 (∅ : Set Unit)
      (fun g _ => c.device.scale g s.P) s.E 0 uf (fun _ g _ => c.device.scale g s.P) :=
  pin_stable (h.armed pin) (h.shape pin) (h.v.pin.met_form (zero_period _)) h.slicedE

lemma pin_local (h : Arms U W s c) {v : G}
    (hv : EqOn s.v.uncurry v.uncurry (interior W)) (pin : c.job.pinned = true) :
    (c.device.Armed (met v) s.P 1 W ∧ 0 < c.device.shape (met v) s.P) ∧
    c.device.scale s.E s.P = c.device.scale (met v) s.P := by
  have ha : Approach 3 (interior W) uf (fun _ => v) s.v := by
    intro x hx
    refine (h.v.pin x hx).tendsCAt.congr ?_ .rfl
    filter_upwards [tendsto_snd.eventually (isOpen_interior.mem_nhds hx)]
      with y hy using hv hy
  have hm := ha.moving (zero_period _) ev_zero_period
  exact ⟨(pin_persists (h.armed pin) (h.shape pin) hm h.slicedE).exists.choose_spec,
    tendsto_nhds_unique ((h.pin pin).tendsto hm atKeys_const) tendsto_const_nhds⟩

public theorem makeMeterOfBox [Hb.MarkAPI]
    (box : ∀ {θ U W} {s : Run θ} {c}, Arms U W s c →
      ∀ {b : Hy Box} {k} {t : HC (Run θ)} {a : HC Cmd}, CubeTest s c b k t a →
      ∀ {i}, i ∈ s.board c → b.N (t.outputs a i) ≲ 1) : MeterAPI where
  box := @box
  recvA := @recvA_convergence
  persists {θ U W s c} h {t a} ht := by
    have hm := (ht.u.row.moving h.period ht.period).tendsMetric
      (by unfold Hb.Job.loss; omega) h.slicedI (show c.job.loss ≤ _ by omega)
    have he := Hb.MarkAPI.eventually_accepts h.works h.accepts hm ht.knobs ht.slip
    have hp := eventually_imp_distrib_left.mpr fun pin =>
      pin_persists (h.armed pin) (h.shape pin)
        (ht.v.pin.moving (zero_period _) ev_zero_period) h.slicedE
    filter_upwards [he, hp, ht.kit, ht.job, ht.device, ht.P] with i e p k j d pp
    constructor
    · rw [k, j]; exact e
    · rw [d, pp, j]; exact fun pin => (p pin).1
    · rw [d, pp, j]; exact fun pin => (p pin).2
  tends {θ U W s c} h {t a} ht {i} hi := by
    cases i with
    | row =>
      refine ((h.row ht hi).tendsto (ht.u.row.moving h.period ht.period) ht.knobs).congr' ?_
      filter_upwards [ht.kit, ht.job] with i k j
      rw [Run.outputs, Cmd.row, k, j]
      rfl
    | alloc i => exact ht.alloc ht.v ht.xi i.1 i.2
    | pin =>
      refine ((h.pin (pin_active hi)).tendsto (ht.v.pin.moving (zero_period _) ev_zero_period)
        atKeys_const).congr' ?_
      filter_upwards [ht.device, ht.P] with i d p
      rw [Run.outputs, d, p]
      rfl
  tends_d {θ U W s c} h {t a} ht {u v x k ui vi xi ki} hu hv hx hk hp {i} hi := by
    cases i with
    | row =>
      refine ((h.row ht hi).decoded_tangent ht.u.row ht.knobs hu.row hk
        h.period (hu.periodic hp) ht.period hp).congr' ?_
      filter_upwards [ht.kit, ht.job] with i k j
      rw [Run.doutputs, Cmd.drow, k, j]
      rfl
    | alloc i => exact ht.alloc hv hx i.1 i.2
    | pin =>
      refine ((h.pin (pin_active hi)).decoded_tangent ht.v.pin atKeys_const hv.pin (atKeys_const (k := 0))
        (zero_period _) (zero_period _) ev_zero_period ev_zero_period).congr' ?_
      filter_upwards [ht.device, ht.P] with i d p
      rw [Run.doutputs, d, p]
      rfl
  linear {θ U W s c} h {u v u' v'} hu hv hu' hv' hp hp' x k x' k' a b {i} hi := by
    cases i with
    | row =>
      exact (h.row h.following hi).decoded_linear h.u.row hu.row hu'.row
        h.period hp hp' k k' a b
    | alloc i =>
      have r {w} (hw : Clean (depth c) univ w) : Ready s.east w i.1 i.2 :=
        ready (fun z _ => (h.recvA i.2 z trivial).continuousAt)
          (fun z _ => (hw z trivial).continuousAt)
      exact alloc_lin (r hv) (r hv') x x' a b
    | pin =>
      exact (h.pin (pin_active hi)).decoded_linear h.v.pin hv.pin hv'.pin
        (zero_period _) (zero_period _) (zero_period _) 0 0 a b
  secant {θ U W s c} h {t a} ht {t' a'} ht' heast hslip htilt {u v x k r} hu hv hx hk {i} hi := by
    cases i with
    | row =>
      have hp : Function.Periodic u c.job.P := by
        apply hu.periodic
        filter_upwards [ht.period, ht'.period] with i p q using (q.sub p).smul r
      refine ((h.row ht hi).decoded_secant ht.u.row ht.knobs ht'.u.row ht'.knobs
        hu.row hk h.period hp ht.period ht'.period).congr' ?_
      filter_upwards [ht.kit, ht.job, ht'.kit, ht'.job, hslip, htilt]
        with i k j k' j' u v
      rw [Run.outputs, Run.outputs, Cmd.row, Cmd.row, k, j, k', j', u, v]
      rfl
    | alloc i =>
      refine Tendsto.congr' ?_ (ht.alloc hv hx i.1 i.2)
      filter_upwards [ht.ready i.1 i.2, ht'.ready i.1 i.2, heast] with z p q e
      rw [Run.outputs, Run.outputs, e]
      rw [e] at q
      simp only [sub_eq_add_neg, smul_add, smul_neg, ← neg_smul]
      exact alloc_lin q p t'.xi t.xi r (-r)
    | pin =>
      refine ((h.pin (pin_active hi)).decoded_secant (d := 0) ht.v.pin atKeys_const ht'.v.pin atKeys_const
        hv.pin (fun _ h => h.elim) (zero_period _) (zero_period _)
        ev_zero_period ev_zero_period).congr' ?_
      filter_upwards [ht.device, ht.P, ht'.device, ht'.P] with i d p d' p'
      rw [Run.outputs, Run.outputs, d, p, d', p']
      rfl
  locality {θ U W s c} h {t} hP heast hx hp hu hv hr := by
    have hg : EqOn s.I t.I (interior U) :=
      fun _ hz => congrArg Reduced.decode (hu hz)
    obtain ⟨ha, hm⟩ := Hb.MarkAPI.localized h.works h.accepts
      (fun _ _ _ => ((h.u.of_le (by unfold depth; omega)).met_form h.period).cd _ trivial)
      (periodic_met hp) hg
    have he := pin_local h hv
    refine ⟨⟨ha, by rw [hP]; exact fun pin => (he pin).1.1, by rw [hP]; exact fun pin => (he pin).1.2⟩,
      ?_, fun i hi => congrArg (· + c.opening i ^ 2) (hm.detune i hi)⟩
    intro i hi
    cases i with
    | row => exact hm.eval (v := c.tilt) (v' := c.tilt) (fun _ _ => rfl) (row_active hi)
    | alloc i =>
      rw [Run.outputs, Run.outputs, heast, hx]
      have hs : s.east.readA s.v i.1 i.2 = s.east.readA t.v i.1 i.2 :=
        sample_dot_congr (fun _ _ hz =>
          hr (s.east.sensors_subset (s.east.recvA_subset i.2 hz)))
      exact congrArg (· + s.xi i.1 i.2) hs
    | pin => rw [Run.outputs, Run.outputs, hP]; exact (he (pin_active hi)).2

end

open Gear
open Ground (Iso Iso_valid)

/-! # Cube estimates for detuning and meters -/

/-! ## Reduction to tiny mesh -/

variable {b : Hy Box} {B : Budget} {d : ℕ} {f : Hy Ultra.Face}

lemma of_tiny {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : HC E} (hd : Ev (b.dim ≤ d))
    (h : ∀ f : Hy Ultra.Face, Ev (f.In b.axes) → (f.box b).mesh ≺[B] 1 →
      (f.box b).N (f.pull x) ≲[B] 1) :
    b.N x ≲[B] 1 := by
  have hl : Local 0 B.ok := local_zero_iff.mpr fun _ _ h => B.down (h.mono fun h => by rw [h])
  refine (gbound_box_ofNorm_iff (R := B.Bound) ((Budget.PowClosed.const d).of_le hd)).mp ?_
  exact Gauge.ofNorm_valid.evValid.box_of_tiny hl ((Std.const d).of_le hd)
    fun f hf hm => gbound_box_of_N (h f hf hm)

lemma dim_face (hd : Ev (b.dim ≤ d)) (hf : Ev (f.In b.axes)) : Ev ((f.box b).dim ≤ d) := by
  filter_upwards [hd,hf] with _ hd hf using (Finset.card_le_card hf.axes).trans hd

lemma map_face (hf : Ev (f.In b.axes)) (v : Hy (Finset ℕ)) :
    Ev (f.map v ⊆ b.axes) := hf.mono fun hf => hf.map _

lemma face_N (hf : Ev (f.In b.axes)) {x : HC ℝ} (hx : b.N x ≲ 1) :
    (f.box b).N (f.pull x) ≲ 1 := by
  refine Bound.trans ?_ hx
  exact Bound.of_le (.of_forall (Box.N_nonneg ..)) (hf.mono fun h => h.N_le _)

variable {θ : Turf} {s : Run θ} {c : Cmd} {t : HC (Run θ)} {a : HC Cmd}
  {k : ℕ} {U W : Set (V 4)}

lemma CubeTest.face (h : CubeTest s c b k t a) (hf : Ev (f.In b.axes)) :
    CubeTest s c (f.box b) k (f.pull t) (f.pull a) where
  dim := dim_face h.dim hf
  vertices v _ := h.vertices _ (map_face hf v)
  slip v _ := filter_all _i =>
    (¡(h.slip _ (map_face hf v))).trans (¡(h.slip _ (map_face hf ∅))).symm
  east v _ := filter_all _i =>
    (¡(h.east _ (map_face hf v))).trans (¡(h.east _ (map_face hf ∅))).symm
  depth_le := h.depth_le
  u := h.u.box_restrict Iso_valid.evValid hf
  v := h.v.box_restrict Iso_valid.evValid hf
  xi n i := face_N (x := t.xi n i) hf (h.xi n i)
  knobs i hi := face_N (x := a.knobs i) hf (h.knobs i hi)
  tilt i hi := face_N (x := a.tilt i) hf (h.tilt i hi)

lemma CubeTest.reduce (hc : CubeTest s c b k t a) (i : Meter)
    (h : ∀ (z : Hy Box) (tz : HC (Run θ)) (az : HC Cmd),
      CubeTest s c z k tz az → z.mesh ≺ 1 → z.N (tz.outputs az i) ≲ 1) :
    b.N (t.outputs a i) ≲ 1 :=
  Budget.bound_base.mp (of_tiny hc.dim fun _ hf hm =>
    Budget.bound_base.mpr (h _ _ _ (hc.face hf) hm.strict))

/-! ## Dilation for detuning

To handle a budget, enlarge the tiny axes by a budget-admissible factor.
This absorbs the loss in all positive-order coefficients; for the
empty coefficient we already have approach on the footprint. -/

section

lemma coeff_dilate {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    (hp : p.Valid) {z : Box} {L : ℝ} {x : Cu E}
    (h : p.box z x L) (hL : 1 ≤ L) (hm : (z.dilate L).mesh < 1)
    {s} (hs : s ⊆ z.axes) (hn : s.Nonempty) :
    p ((z.dilate L).coeff s x) 1 := by
  rcases z.step_dilate hL s with he | he
  · obtain ⟨i, hi⟩ := hn
    have hr := (z.dilate L).step_anti (Finset.singleton_subset_iff.mpr hi)
    rw [he, Box.step_singleton] at hr
    exact (hm.not_ge (hr.trans ((z.dilate L).len_le_mesh (hs hi)))).elim
  · have h' := hp.smul ((z.dilate L).step s)⁻¹ (hp.mono (hp.box_cdif h hs) he)
    have ht := (z.dilate L).step_pos s
    rw [abs_inv, abs_of_pos ht, inv_mul_cancel₀ ht.ne'] at h'
    exact h'

lemma tiny_dilate {L : Hy ℝ} (hL : L ≲[B] 1) (hp : Ev (1 ≤ L)) (hm : b.mesh ≺[B] 1) :
    (b.dilate L).mesh ≺[B] 1 := by
  intro h
  apply hm
  apply h.trans
  refine Budget.Bound.trans ?_ (hL.mul_left .rfl)
  apply Budget.Bound.of_le (.of_forall (Box.mesh_nonneg _))
  filter_upwards [hp] with _ hp
  have h0 := one_pos.trans_le hp
  exact (Box.mesh_le_iff _).mpr ⟨mul_nonneg h0.le b.mesh_nonneg, fun i hi =>
    (b.len_dilate_le h0 i).trans (mul_le_mul_of_nonneg_left (b.len_le_mesh hi) h0.le)⟩

lemma of_dilate {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : p.Valid) {x : HC E} {y : HC F}
    (hd : Ev (b.dim ≤ d)) (hm : b.mesh ≺[B] 1)
    (hx : x ≲g[B, p.box b] 1)
    (h : ∀ z : Hy Box, Ev (z.dim ≤ d) → z.mesh ≺ 1 →
      (∀ s : Hy (Finset ℕ), Ev (s ⊆ z.axes) → Ev s.Nonempty → z.coeff s x ≲g[p] 1) →
      z.N y ≲ 1) :
    b.N y ≲[B] 1 := by
  obtain ⟨r, hr, hr'⟩ := hx
  let L : Hy ℝ := r + 1
  have hL : L ≲[B] 1 := hr'.add .rfl
  have hpL : Ev (1 ≤ L) := hr.mono fun hr =>
    le_add_of_nonneg_left ((hp.box _).nonneg hr)
  have ht := (tiny_dilate hL hpL hm).strict
  have hy : (b.dilate L).N y ≲ 1 := by
    refine h _ hd ht fun s hs hn => ⟨1, ?_, .rfl⟩
    filter_upwards [hr, hpL, ht.lt, hs, hn] with _ hr hpL ht hs hn
    rw [abs_one, abs_of_nonneg (Box.mesh_nonneg _)] at ht
    exact coeff_dilate hp ((hp.box _).mono hr (le_add_of_nonneg_right zero_le_one)) hpL ht hs hn
  have hd' : B.PowClosed b.dim := (Budget.PowClosed.const d).of_le hd
  refine ((gbound_box_of_N (B.of_bound hy)).box_shrink Gauge.ofNorm_valid.evValid hd'
    .subset_fin_rfl ?_).box_N hd'
  intro i _
  refine Budget.Bound.trans (.of_le (.of_forall ((Box.pos ..).le)) ?_) (hL.mul_left .rfl)
  exact hpL.mono fun h => b.len_dilate_le (one_pos.trans_le h) _

end

/-! ## Interpolate and read on cubes -/

lemma recoup {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd : Ev (b.dim ≤ d)) (hm : b.mesh ≺ 1)
    {fi : Hy (V d → F)} {g : V d → F}
    (ht : TendsCAt d uf @fi g 0)
    {y : HC F}
    (he : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) →
      Ev (fi (vertex s (b.node d)) = vertex s y)) :
    b.N y ≲ 1 := by
  have h : Ev (b.At (fi (b.node d) = y)) := by
    simp only [Box.At, onCube_iff]
    exact ev_forall.mpr fun s => ev_imp.mpr (he s)
  exact (ht.cube hd (nodeNear hd hm) (nodeBound hd)).congr
    (h.mono fun h => b.N_congr h) (.of_forall rfl)

lemma recover {F : Type} [AddCommGroup F] [Module ℝ F]
    (hd : Ev (b.dim ≤ d)) {s : Hy (Finset ℕ)} (hs : Ev (s ⊆ b.axes)) (x : HC F) :
    Ev (b.plot d x (vertex s (b.node d)) = vertex s x) :=
  filter_all _i => (Box.plot_node ¡hd x).vertex ¡hs

section

variable {n : ℕ}

attribute [local instance] makeIso

def uncurryLinear : G →ₗ[ℝ] V 4 → Ten ℝ := ⟨⟨Ground.uncurry, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma uncurry_coeff {z : Box} (s) (x : Cu G) :
    z.coeff s x.uncurry = (z.coeff s x).uncurry := by
  change _ = uncurryLinear (z.coeff s x)
  rw [Box.coeff, Box.coeff, map_smul, map_cdif]
  rfl

lemma uncurry_plot {z : Box} (x : Cu G) (p : V d) :
    (z.plot d x p).uncurry = z.plot d x.uncurry p :=
  z.map_plot uncurryLinear d x p

def PlotsField (b : Hy Box) (n : ℕ) (U : Set (V 4)) (x : HC G) (g : V d → G) :=
  ∀ p y, y ∈ U → TendsCAt n uf
    (fun _ z => (b.plot d x z.1).uncurry z.2) (fun z => (g z.1).uncurry z.2) (p, y)

lemma plotsField (hd : Ev (b.dim ≤ d)) (hk : n + 2 ≤ k)
    {x : HC G} {u : G}
    (he : Approach n U uf (fun _ => vertex ∅ x) u)
    (hx : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → Ev s.Nonempty →
      b.coeff s x ≲g[Iso k univ] 1) :
    ∃ g : V d → G, g 0 = u ∧ PlotsField b n U x g := by
  obtain ⟨g, hg, ht⟩ := plot_tends_family (u := x.uncurry) hd he (fun s hs hn => by
    obtain ⟨v, hv⟩ := IsoAPI.exists_approach hk (hx s hs hn)
    simp only [uncurry_coeff]
    exact ⟨v.uncurry, hv.mono (subset_univ _)⟩)
  refine ⟨fun p => Ground.curry (g p), by simp [hg], fun p y hy => ?_⟩
  simp only [Ground.uncurry_curry, uncurry_plot]
  exact ht p y hy

variable {x : HC G} {g : V d → G}

lemma PlotsField.decode (h : PlotsField b n U x g)
    (hn : 2 ≤ n) {y} (hy : y ∈ U) (hs : Sliced (met (g 0) y)) :
    PlotAt n uf (fun _ p => met (b.plot d x p)) (fun p => met (g p)) (0, y) :=
  plotAt_of_symm ((h 0 y hy).post decode_smooth.contDiffAt)
    (by exact_mod_cast hn) hs (.of_forall fun _ => symm_met ..) (.of_forall fun _ => symm_met ..)

lemma PlotsField.periodic (h : PlotsField b n univ x g) {P : ℝ}
    (hp : Ev (∀ p, Function.Periodic (b.plot d x p) P)) (p : V d) :
    Function.Periodic (g p) P := by
  have ha : Approach n univ uf (fun _ => b.plot d x p) (g p) :=
    fun y hy => ((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen (h p y hy)
  exact ha.periodic (hp.mono fun hp => hp p)

end

/-! ## Detuning on cubes -/

section

variable {r : Rack} {u : G} {ui : HC G}

lemma rack_plot (h : Licensed r u)
    (hd : Ev (b.dim ≤ 20)) (hm : b.mesh ≺ 1)
    {g : V 20 → G} (he : g 0 = u) (hp : PlotsField b 100 r.keep ui g) :
    b.N (readD r ui) ≲ 1 := by
  subst u
  have ht : TendsCAt (20 : ℕ) uf
      (fun _ p => readD r (b.plot 20 ui p)) (fun p => readD r (g p)) 0 :=
    .pi fun a => (h.plot a (g := fun p => met (g p)) rfl
      (fun y hy => hp.decode (by decide) hy (h.sliced y hy))).2
  exact recoup hd hm ht fun _ hs => (recover hd hs ui).mono (congrArg (readD r))

lemma rack_tiny (h : Licensed r u)
    (hd : Ev (b.dim ≤ 20)) (hm : b.mesh ≺[B] 1)
    (hv : Approach 100 r.keep uf (fun _ => vertex ∅ ui) u)
    (hk : 102 ≤ k)
    (hu : ui ≲g[B, (Iso k univ).box b] 1) :
    b.N (readD r ui) ≲[B] 1 := by
  refine of_dilate Iso_valid hd hm hu fun _ hd hm hx => ?_
  obtain ⟨g, he, hp⟩ := plotsField hd hk hv hx
  exact rack_plot h hd hm he hp

public theorem makeRackBox : RackBox where
  box {_ _} h {_ _} hd {ui} hv {_} hk hu :=
    of_tiny hd fun f hf hm => rack_tiny (ui := f.pull ui) h (dim_face hd hf) hm
      (hv _ (map_face hf ∅)) hk (hu.box_restrict Iso_valid.evValid hf)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.MR.makeRackBox

/-! ## Meters on cubes -/

lemma plot_coords {K : Type} {A : Finset K} {x : HC (K → ℝ)} {x₀ : K → ℝ}
    (hd : Ev (b.dim ≤ 6))
    (hv : ∀ i ∈ A, Near (𝓝 (x₀ i)) (vertex ∅ x i))
    (hx : ∀ i ∈ A, b.N (x i) ≲ 1) :
    ∃ g : V 6 → K → ℝ, g 0 = x₀ ∧ ∀ i ∈ A,
      TendsCAt 6 uf (fun _ p => b.plot 6 x p i) (fun p => g p i) 0 := by
  have h (i) : ∃ f : V 6 → ℝ, f 0 = x₀ i ∧ (i ∈ A →
      TendsCAt 6 uf (fun _ p => b.plot 6 x p i) f 0) := by
    by_cases hi : i ∈ A
    · obtain ⟨g, h0, hg⟩ := plot_tends hd (hx i hi)
      refine ⟨g, tendsto_nhds_unique h0 (hv i hi), fun _ => ?_⟩
      simp only [Box.plot_apply]
      exact (hg 0).of_le le_top
    · exact ⟨fun _ => x₀ i, rfl, (hi · |>.elim)⟩
  choose f he ht using h
  exact ⟨fun p i => f i p, funext he, ht⟩

namespace CubeTest

lemma base (hc : CubeTest s c b k t a) :
    Following s c (vertex ∅ t) (vertex ∅ a) :=
  hc.vertices ∅ (.of_forall (fun [UIdx] => Finset.empty_subset _))

lemma row [Hb.MarkAPI] (hc : CubeTest s c b k t a)
    (h : Arms U W s c) (hm : b.mesh ≺ 1) {r} (hr : r ∈ c.job.rows) :
    b.N (t.outputs a (.row r)) ≲ 1 := by
  obtain ⟨g, he, hg⟩ := plotsField (x := t.u) hc.dim hc.depth_le hc.base.u
    fun _ hs _ => hc.u.coeff hs
  have hp : Ev (∀ p, Function.Periodic (b.plot 6 t.u p) c.job.P) := by
    have hp : Ev (b.At (Function.Periodic t.u c.job.P)) := by
      simp only [Box.At, onCube_iff]
      exact ev_forall.mpr fun v => ev_imp.mpr fun hv => (hc.vertices v hv).period
    exact hp.mono fun hp => Box.plot_periodic 6 hp
  have gm : Hb.MetricPlot c.job (depth c) (interior U) uf
      (fun _ p => met (b.plot 6 t.u p)) (fun p => met (g p)) 0 := by
    refine ⟨fun y hy => hg.decode (le_trans (by decide) (depth_ge _)) trivial ?_,
      ?_, ?_⟩
    · rw [he]; exact h.slicedI y hy
    · exact .of_forall fun _ => periodic_met (hg.periodic hp _)
    · exact (tendsto_fst.eventually hp).mono fun _ hp => periodic_met (hp _)
  obtain ⟨z, hz, hz'⟩ := plot_coords (x := a.knobs) hc.dim hc.base.knobs hc.knobs
  obtain ⟨v, _, hv⟩ := plot_coords (x := a.tilt) hc.dim hc.base.tilt hc.tilt
  have ha : c.kit.Accepts c.job U (met (g 0)) (z 0) c.slip := by
    rw [he, hz]
    exact h.accepts
  have ht := (Hb.MarkAPI.execute (z₀ := z) (z := fun (_ : UIdx) => b.plot 6 a.knobs)
    h.works ha gm hz' hc.base.slip).eval
      (v := fun (_ : UIdx) => b.plot 6 a.tilt) (v₀ := v) hv hr
  refine recoup hc.dim hm ht fun w hw => ?_
  have hw' := hc.vertices w hw
  filter_upwards [recover hc.dim hw t.u, recover hc.dim hw a.knobs, recover hc.dim hw a.tilt,
    hw'.kit, hw'.job, hc.slip w hw] with _ eu ez ev ek ej es
  rw [eu, ez, ev]
  change _ = (vertex w a).row _ r
  rw [Cmd.row, ek, ej, es]
  rfl

lemma plots_v (hc : CubeTest s c b k t a) :
    ∃ g : V 6 → G, g 0 = s.v ∧ PlotsField b 8 univ t.v g :=
  have hd : 8 ≤ depth c := le_trans (by decide) (depth_ge _)
  plotsField hc.dim ((Nat.add_le_add_right hd 2).trans hc.depth_le)
    (hc.base.v.of_le hd) fun _ hs _ => hc.v.coeff hs

lemma pin (hc : CubeTest s c b k t a) (hp : c.job.pinned = true)
    (h : Arms U W s c) (hm : b.mesh ≺ 1) :
    b.N (t.outputs a .pin) ≲ 1 := by
  obtain ⟨g, he, hg⟩ := hc.plots_v
  have gp (y) (hy : y ∈ interior W) :
      PlotAt 8 uf (fun _ p => met (b.plot 6 t.v p)) (fun p => met (g p)) (0,y) :=
    hg.decode (by decide) trivial (by rw [he]; exact h.slicedE y hy)
  have ha : c.device.Armed (met (g 0)) s.P 1 W := by rw [he]; exact h.armed hp
  have ht := ha.tends_scale (g := fun p => met (g p)) (P := fun _ => s.P)
    (n := 6) gp tendsCAt_fixed (by rw [he]; exact (h.shape hp).ne')
  refine recoup hc.dim hm ht fun w hw => ?_
  have hw' := hc.vertices w hw
  filter_upwards [recover hc.dim hw t.v, hw'.device, hw'.P] with _ ev ed ep
  change _ = (vertex w a).device.scale _ (vertex w t).P
  rw [ev, ed, ep]
  rfl

lemma alloc (hc : CubeTest s c b k t a) (hm : b.mesh ≺ 1) (i) :
    b.N (t.outputs a (.alloc i)) ≲ 1 := by
  obtain ⟨g, _, hg⟩ := hc.plots_v
  have ht := tendsReadA hc.base.span hc.base.recvA
    (fun y => (hg 0 y trivial).of_le (by decide)) i.1 i.2
  obtain ⟨_, _, hx⟩ := plot_tends hc.dim (hc.xi i.1 i.2)
  refine recoup hc.dim hm (ht.add ((hx 0).of_le le_top)) fun w hw => ?_
  filter_upwards [recover hc.dim hw t.v, recover hc.dim hw (t.xi i.1 i.2), hc.east w hw]
    with _ ev ex ee
  rw [ev, ex, ← ee]
  rfl

end CubeTest

public theorem makeMeter [Hb.MarkAPI] : MeterAPI := by
  refine makeMeterOfBox (fun {_ _ _ _ _} h {_ _ _ _} hc {i} hi => hc.reduce i fun _ _ _ hc hm => ?_)
  cases i with
  | row r => exact hc.row h hm ((row_mem_board _ _ _).mp hi)
  | pin => exact hc.pin (pin_active hi) h hm
  | alloc i => exact hc.alloc hm i

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.MR.makeMeter

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR

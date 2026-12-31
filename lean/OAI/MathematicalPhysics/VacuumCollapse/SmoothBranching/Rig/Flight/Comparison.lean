module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Corr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Comparison tests on placed geometries

Part of the proof of `PayloadAPI` (post-placement geometry transfer):
from optical tests we get

* `PowerTrial.limit`, `LensTrial.limit`: HeaderLimit using the required
  weak comparison on the fake;
* `PowerTrial.pin`, `LensTrial.pin`: also the quantitative PinPrecision;
* `LensTrial.lite_i`, `LensTrial.tends_i`: actual comparison (the former
  on `lane`, the latter off the dirt tube).

The pin precision argument uses compactness at the tangency, controlling
readout by the residual of an approximate fixed point, and physical full
ray comparisons; in particular it doesn't need the phase corrections.

Cf. Xl, Xk, Xm of Smooth branching. Statements in Payload.

Also: finite-window tests for repetition (`makeRecutAPI`). We include
these here alongside the closely related tests for fixed placements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cal Geometry Cyl Bichar Ultra _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Halo criteria -/

public lemma near_via {A : Type*} [PseudoMetricSpace A] {a : A} {x y : Hy A} {δ : Hy ℝ}
    (hx : Near (𝓝 a) x) (hδ : Near (𝓝 0) δ) (hd : Ev (dist y x ≤ δ)) :
    Near (𝓝 a) y := by
  apply hx.trans_dist
  have h : Ev (dist x y ≤ δ) := hd.mono fun h => (dist_comm ..).trans_le h
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h hδ.tendsto

lemma small_dist {A : Type*} [PseudoMetricSpace A] {a : A} {x y : Hy A} {δ : ℝ}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) (hδ : 0 < δ) :
    Ev (dist x y ≤ δ) :=
  (hx.dist hy).mem (ge_mem_nhds (by simpa only [dist_self]))

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {g : E → F} {x : E}

lemma halo_zero (hc : ContDiffAt ℝ 0 g x)
    (h : ∀ y : Hy E, Near (𝓝 x) y →
      Ev (ContDiffAt ℝ 0 f y) ∧ Near (𝓝 (g x)) (f y)) :
    TendsCAt 0 uf @f g x :=
  .zero ((tendsto_prod_near @f _).mpr fun y hy => (h y hy).2)
    ((eventually_prod_near (ContinuousAt f)).mpr fun y hy =>
      (h y hy).1.mono fun h => h.continuousAt)
    ((hc.eventually (by decide)).mono fun _ h => h.continuousAt)

lemma halo_one (hc : ContDiffAt ℝ 1 g x)
    (h : ∀ y : Hy E, Near (𝓝 x) y →
      Ev (ContDiffAt ℝ 1 f y) ∧ Near (𝓝 (g x)) (f y) ∧
        Near (𝓝 (fderiv ℝ g x)) (fderiv ℝ f y)) :
    TendsCAt 1 uf @f g x :=
  .succ (N := 0)
    ((tendsto_prod_near @f _).mpr fun y hy => (h y hy).2.1)
    ((eventually_prod_near (DifferentiableAt ℝ f)).mpr fun y hy =>
      (h y hy).1.mono fun h => h.differentiableAt (by decide))
    ((hc.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))
    (halo_zero (hc.fderiv_right (by decide)) fun y hy =>
      ⟨(h y hy).1.mono (fun h => h.fderiv_right (by decide)), (h y hy).2.2⟩)

end

section

variable {f : Hy Met} {g : Met} {c : Hy Corr} {U : Set (V 4)}

lemma halo_base (ho : IsOpen U) (hr : ∀ z ∈ U, Regular g z)
    (h : ∀ z ∈ U, ∀ y : Hy (V 4), Near (𝓝 z) y →
      Ev (Regular f y) ∧ Near (𝓝 (g z)) (f y)) :
    BaseLimit uf @f g U where
  op := ho
  regular := hr
  eventually_regular z hz :=
    (eventually_prod_near (Regular f)).mpr fun y hy => (h z hz y hy).1
  metric z hz := halo_zero ((hr z hz).cd.of_le (by decide)) fun y hy =>
    ⟨(h z hz y hy).1.mono (fun h => h.cd.of_le (by decide)), (h z hz y hy).2⟩

public abbrev RayData := ℝ × Phase × ℝ

lemma halo_lite (hb : BaseLimit uf @f g U)
    (h : ∀ a ∈ throughSet g U, ∀ y : Hy RayData, Near (𝓝 a) y →
      Ev (y ∈ (rays f).flowSet) ∧ Near (𝓝 (inputs (ray g) a)) (inputs (ray f) y)) :
    Lite uf @f g U where
  toBaseLimit := hb
  lives a ha :=
    (eventually_prod_near (· ∈ (rays f).flowSet)).mpr fun y hy => (h a ha y hy).1
  flow a ha := halo_zero ((Through.lives ha).cd1.of_le (by decide)) fun y hy =>
    ⟨(h a ha y hy).1.mono (fun h => (Lives.cd1 h).of_le (by decide)), (h a ha y hy).2⟩

lemma via_first {F G : Hy (ℝ → Phase → ℝ → Phase)} {g : ℝ → Phase → ℝ → Phase}
    {δ : Hy ℝ} {a : RayData}
    (hg : TendsCAt 1 uf (fun _ => inputs G) (inputs g) a) (hδ : Near (𝓝 0) δ)
    (h : ∀ y : Hy RayData, Near (𝓝 a) y →
      Ev (ContDiffAt ℝ 1 (inputs F) y ∧ Optic.First δ F G y.1 y.2.1 y.2.2)) :
    TendsCAt 1 uf (fun _ => inputs F) (inputs g) a :=
  halo_one hg.contDiffAt fun y hy =>
    ⟨(h y hy).mono fun h => h.1,
      near_via (hg.near hy) hδ ((h y hy).mono fun h => h.2.value),
      near_via ((hg.fderiv_right (m := 0) (by decide)).near hy) hδ
        ((h y hy).mono fun h => h.2.differential)⟩

lemma unit_vert (z : V 4) (p : V 3) : fderiv ℝ (Corr.unit.fwd z) p = .id ℝ _ :=
  fderiv_id

lemma halo_corr (hr : ∀ z ∈ U, ∀ y : Hy (V 4), Near (𝓝 z) y → Ev (c.Regular 1 y))
    (h : ∀ z ∈ U, ∀ p, p ≠ (0 : V 3) → ∀ v : Hy (V 4 × V 3), Near (𝓝 (z, p)) v →
      Near (𝓝 p) (c.fwd v.1 v.2) ∧
      Near (𝓝 (.id ℝ _)) (fderiv ℝ (c.fwd v.1) v.2)) :
    TendsCorr uf @c Corr.unit U where
  regular _ _ := Corr.regular_unit ..
  eventually_regular z hz := (eventually_prod_near (c.Regular 1)).mpr (hr z hz)
  value z hz p hp :=
    (tendsto_prod_near (fun v => c.fwd v.1 v.2) _).mpr fun v hv => (h z hz p hp v hv).1
  vert z hz p hp := by
    rw [unit_vert]
    exact (tendsto_prod_near (fun v => fderiv ℝ (c.fwd v.1) v.2) _).mpr
      fun v hv => (h z hz p hp v hv).2

end

/-! ## Exhaustion tests -/

namespace Telescope

section
variable {E : Type*} [NormedAddCommGroup E] {V : Set E}

/-- Bounded test domains: it suffices to check near each ordinary point.
No closure needed: a margin puts the shadow itself in `V`. -/
lemma check_box [ProperSpace E] {T : ℝ} (hT : 0 < T)
    {P : Hy (E → Prop)} (h : ∀ a ∈ V, ∀ y : Hy E, Near (𝓝 a) y → Ev (P y)) :
    Ev (∀ a ∈ box T V, P a) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hb => ?_
  obtain ⟨a, ha⟩ := exists_near_of_norm_le (hb.mono fun h => h.1)
  refine h a (ev_const.mp ?_) y ha
  filter_upwards [hb, ha.mem (Metric.ball_mem_nhds a (inv_pos.mpr hT))]
    with i hi hd using hi.2 (Metric.mem_ball'.mpr hd)

/-- Unbounded test domains: tests apply on every halo. -/
lemma in_box {T : Hy ℝ} (hT : Near atTop T) {a : E} (ha : V ∈ 𝓝 a)
    {y : Hy E} (hy : Near (𝓝 a) y) : Ev (y ∈ box T V) := by
  obtain ⟨C, -, hC⟩ := hy.bounded
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp ha
  have he : Ev (T⁻¹ < ε / 2) := (hT.map tendsto_inv_atTop_zero).mem
    (gt_mem_nhds (half_pos hε))
  filter_upwards [hC, hT.ev (eventually_ge_atTop C), he,
    hy.mem (Metric.ball_mem_nhds a (half_pos hε))] with i hyC hCT hi hyi
  refine ⟨hyC.le.trans hCT, fun z hz => h ?_⟩
  exact (dist_triangle z y a).trans_lt
    ((add_lt_add ((Metric.mem_ball.mp hz).trans hi) (Metric.mem_ball.mp hyi)).trans_eq
      (add_halves ε))

end

variable {f : Hy Met} {g : Met} {c : Hy Corr} {U : Set (V 4)}

section
variable {T : ℝ}

lemma pack_base (hb : BaseLimit uf @f g U) (hT : 0 < T) :
    Ev (BaseTest T g f U) := by
  refine ev_imp.mp (ev_imp.mp (.of_forall BaseTest.mk) ?_) ?_
  · exact check_box hT fun a ha _ hy =>
      hy.index_pair.ev (hb.eventually_regular a ha)
  · refine check_box hT fun a ha _ hy => ?_
    have hm := hb.metric a ha
    exact small_dist (hm.near hy) (hy.map_nhds hm.contDiffAt.continuousAt) (inv_pos.mpr hT)

lemma pack_weak (hw : Weak uf @f @c g U) (hT : 0 < T) :
    Ev (WeakTest T g f c U) := by
  have hi := inv_pos.mpr hT
  refine ev_imp.mp (ev_imp.mp (ev_imp.mp (ev_imp.mp (ev_imp.mp
    (.of_forall WeakTest.mk) (pack_base hw.toBaseLimit hT)) ?_) ?_) ?_) ?_
  · exact check_box hT fun a ha _ hy =>
      hy.index_pair.ev (hw.corr.eventually_regular a ha)
  · refine check_box hT fun (z, p) hm v hv => ev_and.mpr
      ⟨small_dist (hv.index_pair.map (hw.corr.value z hm.1 p hm.2)) hv.snd hi, ?_⟩
    have hd := hw.corr.vert z hm.1 p hm.2
    rw [unit_vert] at hd
    exact small_dist (hv.index_pair.map hd) (.const _) hi
  · refine check_box hT fun a ha y hy => ev_and.mpr ⟨hy.index_pair.ev (hw.lives a ha), ?_⟩
    have hf := hw.flow a ha
    exact small_dist (hf.near hy) (hy.map_nhds hf.contDiffAt.continuousAt) hi
  · refine check_box hT fun a ha y hy => ?_
    have hp := hw.proj a ha
    have hd := hp.fderiv_right (m := 0) (by decide)
    filter_upwards [hp.ev_contDiffAt hy (by decide),
      small_dist (hp.near hy) (hy.map_nhds hp.contDiffAt.continuousAt) hi,
      small_dist (hd.near hy) (hy.map_nhds hd.contDiffAt.continuousAt) hi]
      with i hc hv hd using ⟨hc, hv, hd⟩

end

variable {T : Hy ℝ}

lemma unpack_base (hT : Near atTop T) (ho : IsOpen U)
    (hr : ∀ z ∈ U, Regular g z)
    (h : Ev (BaseTest T g f U)) : BaseLimit uf @f g U := by
  refine halo_base ho hr fun z hz y hy => ?_
  have hb := in_box hT (ho.mem_nhds hz) hy
  refine ⟨?_, near_via (hy.map_nhds (hr z hz).cd.continuousAt)
    (hT.map tendsto_inv_atTop_zero) ?_⟩
  · filter_upwards [h, hb] with i hi hm using hi.regular _ hm
  · filter_upwards [h, hb] with i hi hm using hi.metric _ hm

lemma unpack_weak (hT : Near atTop T) (ho : IsOpen U)
    (hr : ∀ z ∈ U, Regular g z) (h : Ev (WeakTest T g f c U)) :
    Weak uf @f @c g U := by
  have hth := isOpen_throughSet g ho
  have hi := hT.map tendsto_inv_atTop_zero
  refine ⟨halo_lite (unpack_base hT ho hr (h.mono fun h => h.toBaseTest)) ?_,
    halo_corr ?_ ?_, ?_⟩
  · intro a ha y hy
    have hb := in_box hT (hth.mem_nhds ha) hy
    refine ⟨?_, near_via (hy.map_nhds (Through.lives ha).cd1.continuousAt) hi ?_⟩
    · filter_upwards [h, hb] with i hi hm using (hi.flow _ hm).1
    · filter_upwards [h, hb] with i hi hm using (hi.flow _ hm).2
  · intro z hz y hy
    filter_upwards [h, in_box hT (ho.mem_nhds hz) hy]
      with i hi hm using hi.correction _ hm
  · intro z hz p hp v hv
    have hm : (z, p) ∈ U ×ˢ {p : V 3 | p ≠ 0} := ⟨hz, hp⟩
    have hb := in_box hT
      ((ho.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds hm) hv
    refine ⟨near_via hv.snd hi ?_, near_via (.const _) hi ?_⟩
    · filter_upwards [h, hb] with i hi hm using (hi.fibers _ hm).1
    · filter_upwards [h, hb] with i hi hm using (hi.fibers _ hm).2
  · intro a ha
    refine via_first (G := pRay g) (Through.lives ha).p_cd1.tendsCAt hi fun y hy => ?_
    filter_upwards [h, in_box hT (hth.mem_nhds ha) hy] with i hi hm using hi.proj _ hm

end Telescope

/-! ## Chamber regularity and shifts -/

/-- Open region in chamber I used for tests. -/
@[expose] public def lane : Set (V 4) := {z | rad (sp z) < 0.14}

public lemma open_lane : IsOpen lane :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

section
open scoped Ultra.UPar
variable [SiteCore] {φ : Farm} {R : ℝ} {s : Shell}

public lemma two_le_j (h : φ.Valid) : 2 ≤ (φ.j : ℕ∞ω) := by
  exact_mod_cast show 2 ≤ φ.j from by upar at h.turf.tower

public lemma regular_i (h : Header φ R s) : ∀ z ∈ lane, Regular s.i z :=
  fun _ hz => ⟨(h.cd_i.of_le (two_le_j h.farm)).contDiffAt,
    (eventually_mem_set.mpr (open_lane.mem_nhds hz)).mono fun _ hy =>
      h.base.sliced_i (le_of_lt hy)⟩

public lemma regular_fi (h : Header φ R s) : ∀ z ∈ lane, Regular s.fi z :=
  fun _ hz => ⟨(h.cd_fi.of_le (two_le_j h.farm)).contDiffAt,
    (eventually_mem_set.mpr (open_lane.mem_nhds hz)).mono fun _ hy =>
      h.base_f.sliced_i (le_of_lt hy)⟩

end

public lemma shift_lane (a : ℝ) : shiftRegion a lane = lane := by
  ext z
  simp [lane, shiftRegion, sp_add]

public lemma periodic_chamber {g : Fabric} {p : ℕ} (h : Echo p g) (c : Ch) :
    Function.Periodic (fun x => Bichar.shift x (back c g)) (Cyl.shift p) := by
  intro x
  change Bichar.shift _ _ = _
  rw [← Bichar.shift_shift, show Bichar.shift (Cyl.shift p) (back c g) = _ from
    funext (h.back c)]

public lemma shift_chamber {g : Fabric} {p : ℕ} (h : Echo p g) (c : Ch) (n : ℤ) :
    Bichar.shift (n * Cyl.shift p) (back c g) = back c g := by
  simpa only [zero_add, Bichar.shift_zero] using ((periodic_chamber h c).int_mul n 0)

/-! ## Recut at every seam -/

open Telescope

section

lemma all_int_of_rep {P : ℝ → Prop} {a : ℝ} {n : ℕ} (hn : 0 < n)
    (hp : Function.Periodic P (n * a))
    (h : ∀ i ∈ Ico (0 : ℤ) n, P (i * a)) : ∀ i : ℤ, P (i * a) := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  intro i
  let q := i / n
  let r := i % n
  have eq : (r : ℝ) + n * q = i := by
    exact_mod_cast Int.emod_add_mul_ediv i n
  rw [← eq, add_mul, mul_comm (n : ℝ) _, mul_assoc, hp.int_mul q]
  exact h r ⟨Int.emod_nonneg i hn'.ne', Int.emod_lt_of_pos i hn'⟩

variable [SiteCore] {φ : Farm} {R : ℝ} {s : Shell} {t : Hy Shell}

lemma pack_recut {c ci ce : Hy Corr} (hs : Header φ R s) {n : ℕ} (hn : 0 < n)
    (h : HeaderLimit φ R t c ci ce (s.rep n)) {T : ℝ} (hT : 0 < T) :
    Ev (Recut s t T) := by
  have hb : BaseLimit uf (fun _ => t.i) s.i lane := by
    refine halo_base open_lane (regular_i hs) fun z hz y hy =>
      ⟨?_, (h.chamber_i z (mem_univ z)).near hy⟩
    filter_upwards [h.header, hy.open open_lane hz] with i hi hm using regular_i hi _ hm
  have hw : Weak uf (fun _ => t.fi) @ci s.fi lane := h.weak_fi
  let P : Hy (ℝ → Prop) := fun x =>
    BaseTest T s.i (Bichar.shift x t.i) lane ∧
    WeakTest T s.fi (Bichar.shift x t.fi) (ci.shift x) lane
  have hrep : Ev (∀ i ∈ Ico (0 : ℤ) n, P (i * s.P)) := by
    apply (eventually_all_finite (finite_Ico ..)).mpr
    intro i _
    have hi := (Near.const (i * s.P)).tendsto
    have hb' := hb.shift hi
    have hw' := hw.shift hi
    have eg : Bichar.shift (i * s.P) s.i = s.i := shift_chamber hs.echo .i i
    have ef : Bichar.shift (i * s.P) s.fi = s.fi := shift_chamber hs.echo_f .i i
    rw [eg, shift_lane] at hb'
    rw [ef, shift_lane] at hw'
    exact (pack_base hb' hT).and (pack_weak hw' hT)
  filter_upwards [h.header, h.same_P, h.tracking.cycle.periodic,
    h.tracking.cycle.regular, hrep] with i ht he hp hr hi
  rw [s.rep_P] at he
  refine ⟨⟨n, he.symm⟩, ci, hp, hr, all_int_of_rep hn ?_ hi⟩
  rw [← he]
  intro x
  have eg : Bichar.shift (x + t.P) t.i = Bichar.shift x t.i :=
    periodic_chamber ht.echo .i x
  have ef : Bichar.shift (x + t.P) t.fi = Bichar.shift x t.fi :=
    periodic_chamber ht.echo_f .i x
  dsimp only [P]
  rw [eg, ef, ← Corr.shift_shift, hp]

end

public theorem makeRecutAPI [SiteCore] : RecutAPI where
  pack hn _ _ _ _ hs h _ hT := pack_recut hs hn h (zero_lt_one.trans_le hT)
  unpack hs hT h := by
    unfold Recut at h
    obtain ⟨hm, hc⟩ := ev_and.mp h
    obtain ⟨c, hc⟩ := ev_exists.mp hc
    obtain ⟨hp, hc⟩ := ev_and.mp hc
    obtain ⟨hr, hc⟩ := ev_and.mp hc
    refine ⟨⟨c, by norm_num [Sector.R], le_rfl, hm, hp, hr, fun n => ?_⟩, fun n => ?_⟩
    · have hsub : shell 0 Sector.R ⊆ lane :=
        fun _ hz => lt_of_le_of_lt hz.2 (by norm_num [Sector.R])
      exact ⟨lane, hsub, unpack_weak hT open_lane (regular_fi hs)
        (hc.mono fun h => (h n).2)⟩
    · exact unpack_base hT open_lane (regular_i hs) (hc.mono fun h => (h n).1)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Flight.makeRecutAPI

/-! ## Window margin

All near-standard rays of the background through a slightly enlarged open stage
may be tested. Outside the inner tube, they also pass the optical clearance test.
-/

/-- Physical region outside a radius in the I chart. -/
@[expose] public def off (r : ℝ) : Set (V 4) :=
  {z ∈ domI | r < rad (sp (toI z))}

public lemma open_off (r : ℝ) : IsOpen (off r) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hc : ContinuousAt (fun x => rad (sp (toI x))) z :=
    (continuous_rad.comp continuous_sp).continuousAt.comp
      (contDiffAt_toI hz.1).continuousAt
  exact inter_mem (isOpen_domI.mem_nhds hz.1) (hc (lt_mem_nhds hz.2))

public lemma ofI_off {r : ℝ} {z : V 4} (h : r < rad (sp z)) :
    ofI z ∈ off r :=
  ⟨ofI_mem z, by rwa [toI_ofI]⟩

public lemma ofE_off {r : ℝ} {z : V 4} (h : r < rad (sp z)) :
    ofE z ∈ off r := by
  unfold ofE
  apply ofI_off
  simpa using h

/-- Open region throughout which all standard flights fit the window on a halo. -/
public structure TestArea (R : ℝ) (d : Hy Kit) (L : Hy ℝ) (U : Set (V 4)) :
    Prop where
  op : IsOpen U
  sub : U ⊆ X
  stage : Sector.stage R ⊆ U
  hi : 0.193 ≤ R
  cap : Ev (U ⊆ work (d.cap - L⁻¹))
  wide : Near atTop L
  plain : Ev (∀ i, d.big i → (d.vertex i).x ∉ off 0.01)

/-- Physical flight available for placement tests. -/
public structure Test (d : Kit) (L : ℝ) (g : Met) (a : RayData) : Prop where
  freq : rad a.2.1.2 ∈ Icc L⁻¹ L
  through : a ∈ throughSet g (Optic.window d L)

/-- A test for uncorrected comparison away from the vertices. -/
public structure ClearTest (d : Kit) (L : ℝ) (g : Met) (a : RayData) :
    Prop extends Test d L g a where
  clear : Along g a.1 a.2.1 a.2.2 (Optic.clear d L⁻¹)

section

variable {R : ℝ} {d : Hy Kit} {L : Hy ℝ} {U : Set (V 4)}

namespace TestArea

variable (h : TestArea R d L U)
include h

public lemma stage_i {z : V 4} (hz : rad (sp z) ≤ 0.193) : ofI z ∈ U :=
  h.stage ⟨ofI_ne z,
    (lat_ofI_le ((radiusAt_half.le.trans (by norm_num)).trans h.hi)).mpr
      (hz.trans h.hi)⟩

public lemma stage_e {z : V 4} (hz : rad (sp z) ≤ 0.193) : ofE z ∈ U := by
  unfold ofE
  apply h.stage_i
  simpa using hz

lemma band {n : ℕ} {x : V n} (hx : x ≠ 0) {y : Hy (V n)} (hy : Near (𝓝 x) y) :
    Ev (rad y ∈ Icc L⁻¹ L) := by
  have hr := hy.map_nhds continuous_rad.continuousAt
  filter_upwards [(h.wide.map tendsto_inv_atTop_zero).ev_lt hr (rad_pos_iff.mpr hx),
    hr.ev_lt (.const _) (lt_add_one _), h.wide.ev (eventually_ge_atTop (rad x + 1))]
    with i hlo h₁ h₂ using ⟨hlo.le, h₁.le.trans h₂⟩

lemma window {z : V 4} (hz : z ∈ U) :
    ∀ᶠ y in uf ×ˢ 𝓝 z, y.2 ∈ Optic.window (@d y.1) (@L y.1) := by
  refine (eventually_prod_near (· ∈ Optic.window d L)).mpr fun _ hy => ?_
  filter_upwards [hy.open h.op hz, h.cap, h.band (h.sub hz) hy]
    with i hm hc hb using ⟨hc hm, hb⟩

lemma clear {z : V 4} (hz : z ∈ off 0.01) :
    ∀ᶠ y in uf ×ˢ 𝓝 z, Optic.clear (@d y.1) (@L y.1)⁻¹ y.2 := by
  refine (eventually_prod_near (Optic.clear d L⁻¹)).mpr fun y hy => ?_
  have hb := Telescope.in_box h.wide ((open_off _).mem_nhds hz) hy
  filter_upwards [hb, h.plain] with i hi hp
  intro k hk
  rw [← dist_eq_norm_sub]
  exact le_of_not_gt fun hd => hp k hk (hi.2 (Metric.mem_ball'.mpr hd))

variable {f : Hy Met} {g : Met} {a : RayData} {y : Hy RayData}

public lemma test (bg : Lite uf @f g X) (ha : a ∈ throughSet g U) (hy : Near (𝓝 a) y) :
    Ev (Test d L f y) := by
  have hw := hy.index_pair.ev (bg.eventually_through_sets (Through.mono ha h.sub)
    (W := fun _ => Optic.window d L)
    (fun t ht => h.window (Through.mem ha t ht)))
  filter_upwards [h.band (Through.lives ha).start.2 hy.snd.fst.snd, hw]
    with i hi hw using ⟨hi, hw⟩

public lemma test_off (bg : Lite uf @f g X) (ha : a ∈ throughSet g (U ∩ off 0.01))
    (hy : Near (𝓝 a) y) : Ev (ClearTest d L f y) := by
  have ht := throughSet_mono inter_subset_left ha
  have hc := hy.index_pair.ev (bg.eventually_through_sets (Through.mono ht h.sub)
    (W := fun _ => {z | Optic.clear d L⁻¹ z})
    (fun t ht => h.clear (Through.mem ha t ht).2))
  filter_upwards [h.test bg ht hy, hc] with i hi hc using ⟨hi, Through.mem hc⟩

/-- Lite comparison given optics at every background test. -/
lemma lite {f' : Hy Met} (bg : Lite uf @f g X) (hb : BaseLimit uf @f' g X)
    {δ : Hy ℝ} (hδ : Near (𝓝 0) δ)
    (hopt : Ev (∀ z, Test d L f z →
      z ∈ throughSet f' X ∧ dist (inputs (ray f') z) (inputs (ray f) z) ≤ δ)) :
    Lite uf @f' g U := by
  refine halo_lite (hb.mono h.op h.sub) fun a ha y hy => ?_
  have hf := (bg.flow a (throughSet_mono h.sub ha)).near hy
  obtain ⟨ht, hd⟩ := ev_and.mp (ev_imp.mp (ev_forall.mp hopt y) (h.test bg ha hy))
  exact ⟨ht.mono fun h => Through.lives h, near_via hf hδ hd⟩

end TestArea

/-! ## Physical metric limits -/

section

lemma base_step {f : Hy Met} {g : Met} (hb : BaseLimit uf @f g X)
    {G : Hy Fabric} {j : ℕ} (hj : 2 ≤ (j : ℕ∞ω)) (hc : Ev (IsCd j G))
    {δ : Hy ℝ} (hδ : Near (𝓝 0) δ)
    (hv : Ev (∀ z ∈ X, dist (met G z) (f z) ≤ δ)) :
    BaseLimit uf (fun _ => met G) g X := by
  refine halo_base isOpen_X hb.regular fun z hz y hy => ?_
  have hm := hy.open isOpen_X hz
  have hi := near_via ((hb.metric z hz).near hy) hδ
    (ev_imp.mp (ev_forall.mp hv y) hm)
  refine ⟨?_, hi⟩
  have hs := hi.tendsto.eventually_sliced (hb.regular z hz).sliced
    (.of_forall fun _ => met_symm _ _)
  filter_upwards [hc, hm, hs] with i hi hm hs
  have hd := (contDiffAt_met (hi.contDiffAt hm)).of_le hj
  exact ⟨hd, hd.continuousAt.tendsto.eventually_sliced hs (.of_forall (met_symm _))⟩

lemma tends_fabric {G : Hy Fabric} {g : Fabric} {j : ℕ∞ω}
    (h : TendsCOn j uf (fun _ => met G) (met g) U) : TendsCOn j uf @G g U := by
  intro x hx
  simpa only [met, EAlg.ten_mat] using
    (h x hx).andThen EAlg.ten.contDiff.contDiffAt.tendsCAt

end

variable [SiteCore]
variable {φ : Farm} {s₀ : Shell} {e₀ : Phase} {s t : Hy Shell} {b r : Hy ℝ}

public lemma pin_band [HeaderWorld] [HeaderFace] (hs : Header φ R s₀)
    (ht : Pin.Tangency s₀.e s₀.P φ.K e₀) (u : ℝ) :
    rad (sp (event s₀.e 0 e₀ u)) ∈ Icc 0.169 0.171 :=
  hs.farm.sector.band _
    (interior_subset (((hs.egood.localized _ ht.toUp).stays u).mem u right_mem_uIcc))

/-! ## Background data -/

namespace Trial

variable (h : Trial φ R s₀ e₀ s t b r L d)
include h

public lemma area : ∃ V, TestArea R d L V := by
  obtain ⟨a, ha, hcap⟩ := h.margin
  obtain ⟨e, he, hea⟩ := exists_between ha
  refine ⟨{z ∈ X | lat z < e}, ?_, fun _ hz => hz.1,
    fun _ hz => ⟨hz.1, hz.2.trans_lt he⟩, h.seed.r_lo, ?_, h.wide, ?_⟩
  · exact isOpen_iff_mem_nhds.mpr fun z hz =>
      inter_mem (isOpen_X.mem_nhds hz.1)
        ((contDiffAt_lat (k := 0) hz.1).continuousAt (gt_mem_nhds hz.2))
  · filter_upwards [hcap,
      (h.wide.map tendsto_inv_atTop_zero).mem (ge_mem_nhds (sub_pos.mpr hea))]
      with i hi hinv
    intro z hz
    have he : e ≤ d.cap - L⁻¹ := le_sub_comm.mp
      (hinv.trans (sub_le_sub_right hi e))
    exact ⟨hz.1, hz.2.le.trans he⟩
  · exact h.tube.mono fun h i hb hm => (h i hb).2.not_gt hm.2

public lemma bg_actual :
    Plus uf (fun _ => met s.g) (fun _ => Corr.unit) (met s₀.g) X :=
  let ht := h.bg.tends.of_le (two_le_j h.seed.farm)
  plus_of_tends (baseLimit_met h.seed.base.good ht) (tendsCOn_met ht)

lemma bg_fake :
    Plus uf (fun _ => met s.f) (fun _ => Corr.unit) (met s₀.f) X :=
  let ht := h.bg.tends_f.of_le (two_le_j h.seed.farm)
  plus_of_tends (baseLimit_met h.seed.base_f.good ht) (tendsCOn_met ht)

public lemma pin_off [HeaderWorld] [HeaderFace] (hp : TestArea R d L U)
    (hpinned : φ.pinned = true) (u : ℝ) :
    ofE (event s₀.e 0 e₀ u) ∈ U ∩ off 0.01 :=
  let hb := pin_band h.seed (h.tangent hpinned) u
  ⟨hp.stage_e (hb.2.trans (by norm_num)), ofE_off (lt_of_lt_of_le (by norm_num) hb.1)⟩

end Trial

/-! ## Weak placement: first-order comparison on the fake -/

namespace LensTrial

variable (h : LensTrial φ R s₀ e₀ s t b r L d)
include h

lemma base_actual :
    BaseLimit uf (fun _ => met t.g) (met s₀.g) X := by
  refine base_step h.bg_actual.toBaseLimit (two_le_j h.seed.farm)
    (h.coated.mono fun h => h.isCd) h.b_small.of_within ?_
  filter_upwards [h.kit, h.lens] with i hi hl
  obtain ⟨_, _, hl⟩ := hl
  rw [← hi.2.1]
  exact hl.metric

lemma metric :
    Ev (∀ z ∈ X, dist (met t.f z) (met s.f z) ≤ b ∧
      rad z * dist (fderiv ℝ (met t.f) z) (fderiv ℝ (met s.f) z) ≤ b) := by
  filter_upwards [h.kit, h.lens] with i hi hl
  obtain ⟨_, _, hl⟩ := hl
  rw [← hi.2.2]
  exact hl.fake_metric

lemma base_fake :
    BaseLimit uf (fun _ => met t.f) (met s₀.f) X :=
  base_step h.bg_fake.toBaseLimit (two_le_j h.seed.farm)
    (h.coated.mono fun h => h.isCd_f) h.b_small.of_within
    (h.metric.mono fun h z hz => (h z hz).1)

lemma tends_fake :
    TendsCOn 1 uf (fun _ => t.f) s₀.f X := by
  apply tends_fabric
  intro z hz
  have hb := tendsCAt_met ((h.bg.tends_f z hz).of_le (two_le_j h.seed.farm))
  refine halo_one (hb.contDiffAt.of_le (by decide)) fun y hy =>
    ⟨?_, (h.base_fake.metric z hz).near hy, ?_⟩
  · exact (hy.index_pair.ev (h.base_fake.eventually_regular z hz)).mono
      fun h => h.cd.of_le (by decide)
  · have hr := hy.map_nhds continuous_rad.continuousAt
    have hd : Near (𝓝 0) (b / rad y) := by
      simpa only [zero_div] using h.b_small.of_within.div hr (rad_pos_iff.mpr hz).ne'
    refine near_via ((hb.fderiv_right (m := 0) (by decide)).near hy) hd ?_
    filter_upwards [h.metric, hy.open isOpen_X hz] with i hi hy
    exact (le_div_iff₀' (rad_pos_iff.mpr hy)).mpr (hi y hy).2

lemma tends_off :
    TendsCOn 1 uf (fun _ => t.g) s₀.g (off φ.rho) := by
  have eq {s : Shell} (hs : Coated φ s) {x : V 4} (hx : x ∈ off φ.rho) :
      s.f x = s.g x :=
    (((Shell.notMem_dirty_physical hx.1).mp
      (Shell.notMem_of_clean hs.clean hx.2.le)).eq_of_nhds).symm
  intro z hz
  have ho := eventually_mem_set.mpr ((open_off _).mem_nhds hz)
  apply (h.tends_fake z (domI_subset_X hz.1)).congr
  · filter_upwards [tendsto_fst.eventually h.coated, tendsto_snd.eventually ho]
      with y hy hm using eq hy hm
  · exact ho.mono fun _ hm => eq h.seed.coated hm

public lemma tends_i :
    TendsCOn 1 uf (fun _ => t.i) s₀.i {z | φ.rho < rad (sp z)} :=
  fun z hz => tendsCAt_back (by decide) (h.tends_off _ (ofI_off hz))

lemma w14 : W14 t.g s₀.g := by
  apply W14.of_tends
  rintro _ ⟨z, hz, rfl⟩
  exact h.tends_off _ (ofI_off (lt_trans (h.seed.farm.rho_lt.trans (by norm_num)) hz))

lemma motion :
    Ev (∀ a, Test d L (met s.g) a →
      a ∈ throughSet (met t.g) X ∧
      dist (inputs (ray (met t.g)) a) (inputs (ray (met s.g)) a) ≤ b) := by
  filter_upwards [h.kit, h.lens] with i hi hl
  obtain ⟨_, _, hl⟩ := hl
  rw [← hi.2.1]
  exact fun _ ha => hl.motion _ _ _ ha.freq ha.through

public lemma clear :
    Ev (∀ a, ClearTest d L (met s.g) a →
      dist (inputs (ray (met t.g)) a) (inputs (ray (met s.g)) a) ≤ r * b) := by
  filter_upwards [h.kit, h.lens] with i hi hl
  obtain ⟨_, _, hl⟩ := hl
  rw [← hi.2.1]
  intro a ha
  have hj := (norm_le_jnorm ..).trans (hl.away_ray _ _ _ ha.freq ha.through ha.clear)
  simpa only [dist_eq_norm_sub, inputs, smul_zero, add_zero] using hj

public lemma lite_actual (hp : TestArea R d L U) :
    Lite uf (fun _ => met t.g) (met s₀.g) U :=
  hp.lite h.bg_actual.toLite h.base_actual h.b_small.of_within h.motion

lemma flow :
    Ev (∀ a, Test d L (met s.f) a →
      a ∈ throughSet (met t.f) X ∧
      Optic.First b (ray (met t.f)) (ray (met s.f)) a.1 a.2.1 a.2.2) := by
  filter_upwards [h.kit, h.lens] with i hi hl
  obtain ⟨_, _, hl⟩ := hl
  rw [← hi.2.2]
  exact fun _ ha => hl.fake_ray _ _ _ ha.freq ha.through

lemma plus (hp : TestArea R d L U) :
    Plus uf (fun _ => met t.f) (fun _ => Corr.unit) (met s₀.f) U := by
  have hl : Lite uf (fun _ => met t.f) (met s₀.f) U :=
    hp.lite h.bg_fake.toLite h.base_fake h.b_small.of_within
      (h.flow.mono fun h a ha => ⟨(h a ha).1, (h a ha).2.value⟩)
  refine plus_of_full hl tendsCorr_unit fun a ha => ?_
  refine via_first (F := ray (met t.f)) (G := ray (met s.f))
    (h.bg_fake.full a (throughSet_mono hp.sub ha)) h.b_small.of_within
    fun y hy => ?_
  filter_upwards [h.flow, hp.test h.bg_fake.toLite ha hy] with i hi ht
  exact ⟨(Through.lives (hi y ht).1).cd1, (hi y ht).2⟩

public lemma lite_i [ChangeAPI] :
    Lite uf (fun _ => t.i) s₀.i lane := by
  obtain ⟨V, hp⟩ := h.area
  have hl : Live s₀.g := h.base_actual.regular
  have hr : ∀ z ∈ lane, (atlas .i).Ready (met s₀.g) z :=
    fun z hz => hl.ready z (h.seed.base.face_i (le_of_lt hz))
  exact (h.lite_actual hp).changeLite (Ci := fun _ => atlas .i) (C := atlas .i) open_lane
    (fun _ hz => hp.stage_i ((le_of_lt hz).trans (by norm_num))) hr
    (fun z hz => (hr z hz).fixed)

public lemma limit [HeaderWeak] [HeaderWorld] [HeaderFace] :
    HeaderLimit φ R t Corr.unit (iCorr t Corr.unit s₀) (eCorr t Corr.unit s₀) s₀ := by
  obtain ⟨V, hp⟩ := h.area
  have hw : WeakShell φ R t Corr.unit s₀ :=
    ⟨h.same, h.coated,
      tends_fabric h.base_actual.metric, tends_fabric h.base_fake.metric,
      .of_forall ⟨fun _ => rfl, fun _ => rfl⟩,
      .of_forall (fun _ _ => Corr.regular_unit ..),
      V, hp.stage, (h.plus hp).toWeak⟩
  exact (h.seed.weakLimit h.tangent hw
    (fun hc => ⟨V, fun u => (h.pin_off hp hc u).1, h.plus hp⟩) h.ma h.w14).1

end LensTrial

/-! ## Strong placement: correction on the fake -/

namespace PowerTrial

variable (h : PowerTrial φ R s₀ e₀ s t b r L d)
include h

lemma small : Near (𝓝 0) (b ^ 1000000) := by
  simpa only [zero_pow (by decide : (1000000 : ℕ) ≠ 0)]
    using h.b_small.of_within.pow 1000000

public lemma metric :
    Ev (∀ z ∈ X, dist (met t.f z) (met s.g z) ≤ b ^ 1000000) := by
  filter_upwards [h.kit, h.power] with i hi hp
  obtain ⟨_, _, _, _, hp⟩ := hp
  rw [← hi.2.1]
  exact hp.fake_metric

lemma base :
    BaseLimit uf (fun _ => met t.f) (met s₀.g) X :=
  base_step h.bg_actual.toBaseLimit (two_le_j h.seed.farm)
    (h.coated.mono fun h => h.isCd_f) h.small h.metric

public lemma flow :
    Ev (∀ a, Test d L (met s.g) a →
      a ∈ throughSet (met t.f) X ∧
      dist (inputs (ray (met t.f)) a) (inputs (ray (met s.g)) a) ≤ b ^ 1000000) := by
  filter_upwards [h.kit, h.power] with i hi hp
  obtain ⟨_, _, _, _, hp⟩ := hp
  rw [← hi.2.1]
  exact fun _ ha => hp.fake_ray _ _ _ ha.freq ha.through

public lemma lite (hp : TestArea R d L U) :
    Lite uf (fun _ => met t.f) (met s₀.g) U :=
  hp.lite h.bg_actual.toLite h.base h.small h.flow

lemma corrected :
    ∃ (c : Hy Corr) (J : Hy ℕ),
      Ev (φ.θ.G + 5 ≤ J ∧ Optic.Corrected J L b d t.f c) := by
  have : Ev (∃ c J, φ.θ.G + 5 ≤ J ∧ Optic.Corrected J L b d t.f c) := by
    refine h.power.mono ?_
    rintro i ⟨J, hJ, _, _, hp⟩
    obtain ⟨c, hc⟩ := hp.corrected
    exact ⟨c, J, hJ, hc⟩
  obtain ⟨c, hc⟩ := ev_exists.mp this
  exact ⟨c, ev_exists.mp hc⟩

section

variable (hp : TestArea R d L U) {c : Hy Corr} {J : Hy ℕ}
  (hc : Ev (φ.θ.G + 5 ≤ J ∧ Optic.Corrected J L b d t.f c))
include hp hc

lemma corr : TendsCorr uf @c Corr.unit U := by
  refine halo_corr ?_ ?_
  · intro z hz y hy
    filter_upwards [hc, hp.cap, hy.open hp.op hz] with i hi hcap hm
    have hJ : 1 ≤ (J : ℕ∞ω) := by
      exact_mod_cast le_trans (by omega) hi.1
    exact (hi.2.regular _ (hcap hm)).of_le hJ
  · intro z hz p hne v hv
    have he : Ev (dist (c.fwd v.1 v.2) v.2 ≤ b ^ 1000000 * ‖v.2‖ ∧
        dist (fderiv ℝ (c.fwd v.1) v.2) (.id ℝ _) ≤ b ^ 1000000) := by
      filter_upwards [hc, hp.cap, hv.fst.open hp.op hz, hv.snd.ev_ne (.const _) hne]
        with i hi hcap hm hne using hi.2.near _ (hcap hm) _ hne
    obtain ⟨he, hd⟩ := ev_and.mp he
    have hs := h.small.mul hv.snd.norm
    rw [zero_mul] at hs
    exact ⟨near_via hv.snd hs he, near_via (.const _) h.small hd⟩

lemma weak :
    Weak uf (fun _ => met t.f) @c (met s₀.g) U := by
  refine ⟨h.lite hp, h.corr hp hc, fun a ha => ?_⟩
  refine via_first (G := pRay (met s.g))
    (h.bg_actual.proj a (throughSet_mono hp.sub ha)) h.small fun y hy => ?_
  filter_upwards [hc, h.kit, hp.test h.bg_actual.toLite ha hy] with i hi hk ht
  rw [← hk.2.1] at ht ⊢
  have hth := hi.2.through _ _ _ ht.freq ht.through
  exact ⟨hth.1.pc_cd1, hth.2.2.1⟩

lemma plus :
    Plus uf (fun _ => met t.f) @c (met s₀.g) (U ∩ off 0.01) := by
  refine ⟨(h.weak hp hc).mono (hp.op.inter (open_off _)) inter_subset_left,
    fun a ha => ?_⟩
  have hs : Near (𝓝 0) (b ^ (0.1 : ℝ)) := by
    simpa only [Near, Real.zero_rpow (by norm_num : (0.1 : ℝ) ≠ 0)] using
      h.b_small.of_within.tendsto.rpow_const
        (.inr (by norm_num : (0 : ℝ) ≤ 0.1))
  refine via_first (G := ray (met s.g))
    (h.bg_actual.full a (throughSet_mono (inter_subset_left.trans hp.sub) ha))
    hs fun y hy => ?_
  filter_upwards [hc, h.kit, hp.test_off h.bg_actual.toLite ha hy] with i hi hk ht
  rw [← hk.2.1] at ht ⊢
  have hth := hi.2.through _ _ _ ht.freq ht.through
  exact ⟨hth.1.cd1, hth.2.2.2 ht.clear⟩

lemma weakShell : WeakShell φ R t c s₀ := by
  refine ⟨h.same, h.coated, h.tends, ?_, ?_, ?_, U, hp.stage, ?_⟩
  · rw [← h.clean₀]
    exact tends_fabric h.base.metric
  · filter_upwards [hc, h.kit] with i hi hk
    rw [← hk.1]
    exact hi.2.echo
  · filter_upwards [hc, hp.cap] with i hi hcap
    exact fun _ hz => (hi.2.regular _ (hcap (hp.stage hz))).of_le (by exact_mod_cast hi.1)
  · rw [← h.clean₀]
    exact h.weak hp hc

end

public lemma limit [HeaderWeak] [HeaderWorld] [HeaderFace] :
    ∃ c : Hy Corr, HeaderLimit φ R t c (iCorr t c s₀) (eCorr t c s₀) s₀ := by
  obtain ⟨V, hp⟩ := h.area
  obtain ⟨c, J, hc⟩ := h.corrected
  have hpin (hb : φ.pinned = true) : PinPlusX t c s₀ e₀ := by
    refine ⟨V ∩ off 0.01, h.pin_off hp hb, ?_⟩
    rw [← h.clean₀]
    exact h.plus hp hc
  exact ⟨c, (h.seed.weakLimit h.tangent (h.weakShell hp hc) hpin h.ma h.w14).1⟩

end PowerTrial

end

/-! ## Accuracy for the pin

If after placement there is still a tangency, its ray returns exactly in the
*full* phase space; there is no need to compare chamber corrections at the
two ends. We use this to read the residual in the varying background geometry.

### Conversion across the E chart

The pin stays well inside the band where the reslicing time is independent
of space. In particular the spatial-covector transitions are independent
of the metric there.
-/

namespace PinFlight

open scoped _root_.Matrix

def band : Set (V 4) := {z | rad (sp z) ∈ Ioo 0.16 0.18}

lemma open_band : IsOpen band := isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)

lemma time_band {z : V 4} (hz : z ∈ band) : ofE z 0 = Real.exp (z 0) :=
  ofE_time (radiusAt_half.le.trans (le_trans (by norm_num) hz.1.le))

lemma jac_band {z : V 4} (hz : z ∈ band) (i : Fin 3) :
    (atlas .e).jac z 0 i.succ = 0 := by
  have h : (fun y => ofE y 0) =ᶠ[𝓝 z] Real.exp ∘ (fun y => y 0) :=
    (eventually_mem_set.mpr (open_band.mem_nhds hz)).mono fun _ hy => time_band hy
  change pd i.succ ofE z 0 = 0
  rw [← pd_apply (contDiff_ofE.differentiable (by simp) z), h.pd_eq]
  have hd := hasFDerivAt_apply (𝕜 := ℝ) 0 z
  rw [pd_comp Real.differentiableAt_exp hd.differentiableAt, hd.pd]
  simp

lemma back_eq {z : V 4} (hz : z ∈ band) (g h : Met) (p : V 3) :
    (atlas .e).back g z p = (atlas .e).back h z p := by
  have he (G : Mat 4 4) (i : Fin 3) : wav G p i.succ = p i :=
    congrFun (sp_wav G p) i
  funext i
  simp only [Change.back, sp_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := 3)]
  simp only [jac_band hz, zero_mul, he]

/-- Phase leaving E, for a fixed reference station. -/
def launch (s : Shell) : ℝ → Phase → Phase := (atlas .e).phase s.e

/-- Land back in E at a fixed clock. -/
def land (s : Shell) (p : ℝ) (e : Phase) : Phase :=
  let z := toE (tx (Real.exp p) e.1)
  (sp z, (atlas .e).back (met s.g) z e.2)

lemma launch_event {p : ℝ} {e : Phase} (he : tx p e.1 ∈ band) (s : Shell) :
    tx (Real.exp p) (launch s p e).1 = ofE (tx p e.1) := by
  have h := time_band he
  rw [tx_zero] at h
  rw [← h]
  exact tx_sp _

lemma clock {p : ℝ} {x : V 3} (hx : tx p x ∈ band) :
    (atlas .e).time (tx p x) = Real.exp p :=
  (time_band hx).trans (congrArg Real.exp (tx_zero ..))

variable [SiteCore] {φ : Farm} {R : ℝ} {s₀ : Shell} {e₀ : Phase}

section

variable [ChangeAPI] [HeaderWorld] (hs : Header φ R s₀)
include hs

lemma atlas_band : ∀ z ∈ band, (atlas .e).At s₀.e (met s₀.g) z :=
  fun z hz => hs.live.atlas_at z (hs.base.face_e (le_trans (by norm_num) hz.1.le))

lemma inverse {p : ℝ} {e : Phase} (he : tx p e.1 ∈ band) :
    land s₀ p (launch s₀ p e) = e := by
  unfold land
  rw [launch_event he, toE_ofE]
  exact Prod.ext rfl ((atlas_band hs _ he).back_push _)

lemma cd_launch {p : ℝ} {e : Phase} (he : tx p e.1 ∈ band) (hn : e.2 ≠ 0) :
    ContDiffAt ℝ 1 (launch s₀ p) e := by
  have ha := atlas_band hs _ he
  have hz : ContDiffAt ℝ 1 (fun v => tx p v.1) e :=
    contDiffAt_const.tx contDiffAt_fst
  have hd := ha.cd_push (k := 1) ha.cd (ha.source.cd.of_le (by decide)) hn
  have := (cdComp (cdComp hz (ha.cd.of_le (by decide))) contDiff_sp.contDiffAt).prodMk
    (cdComp (hz.prodMk contDiffAt_snd) hd)
  exact this

lemma cd_land {p : ℝ} {e : Phase} (he : tx p e.1 ∈ band) (hn : e.2 ≠ 0) :
    ContDiffAt ℝ 1 (land s₀ p) (launch s₀ p e) := by
  let w := launch s₀ p e
  let z (v : Phase) := toE (tx (Real.exp p) v.1)
  have hx : tx (Real.exp p) w.1 ∈ domI := by rw [launch_event he]; exact ofE_mem _
  have ht : ContDiffAt ℝ 1 (fun v => tx (Real.exp p) v.1) w :=
    contDiffAt_const.tx contDiffAt_fst
  have hz := cdComp ht ((contDiffAt_toE hx).of_le (by decide))
  change ContDiffAt ℝ 1 z w at hz
  have ha := atlas_band hs _ he
  have hd : ContDiffAt ℝ 1 (fun v => (atlas .e).back (met s₀.g) v.1 v.2) (z w, w.2) := by
    unfold z
    rw [launch_event he, toE_ofE]
    exact ha.cd_back ha.cd (ha.target.cd.of_le (by decide)) (ha.push_ne hn)
  have := (cdComp hz contDiff_sp.contDiffAt).prodMk (cdComp (hz.prodMk contDiffAt_snd) hd)
  exact this

lemma common {s : Shell} (h : Header φ R s) {p : ℝ} {e : Phase} (he : tx p e.1 ∈ band) :
    (atlas .e).phase s.e p e = launch s₀ p e := by
  let q := (atlas .e).push s₀.e (tx p e.1) e.2
  have hb : (atlas .e).back (met s.g) (tx p e.1) q = e.2 :=
    (back_eq he _ _ _).trans ((atlas_band hs _ he).back_push _)
  have eq := (congrArg ((atlas .e).push s.e (tx p e.1)) hb.symm).trans
    ((atlas_band h _ he).push_back q)
  unfold launch Change.phase
  rw [eq]

/-- Ship a chamber flight in the band out to physical coordinates,
using the *fixed* phase transition on both sides. -/
lemma ship {s : Shell} (h : Header φ R s) {p : ℝ} {e : Phase}
    (ht : Through s.e band 0 e p) :
    Through (met s.g) (ofE '' band) (Real.exp 0) (launch s₀ 0 e) (Real.exp p) ∧
    ray (met s.g) (Real.exp 0) (launch s₀ 0 e) (Real.exp p) =
      launch s₀ p (ray s.e 0 e p) := by
  rw [← clock ht.start, ← clock ht.finish,
      ← common hs h ht.start, ← common hs h ht.finish]
  exact ⟨ht.map (atlas_band h), ht.ray_map (atlas_band h)⟩

end

/-! ### Return and reading -/

lemma through_band [HeaderWorld] [HeaderFace] (hs : Header φ R s₀)
    (ht : Pin.Tangency s₀.e s₀.P φ.K e₀) :
    Through s₀.e band 0 e₀ s₀.P := by
  refine ⟨(ht.stays s₀.P).lives, fun u _ => ?_⟩
  obtain ⟨hl, hr⟩ := pin_band hs ht u
  exact ⟨lt_of_lt_of_le (by norm_num) hl, hr.trans_lt (by norm_num)⟩

omit [SiteCore] in
lemma turns (ht : Pin.Tangency s₀.e s₀.P φ.K e₀) :
    ray s₀.e 0 e₀ s₀.P = e₀ := by
  have hm := ht.neutral
  rw [mult, ht.unit, one_div, inv_eq_one] at hm
  exact (normed_eq hm).symm.trans ht.fixed

def zone (R : ℝ) : Set (V 4) := {z | rad (sp z) ∈ Ioo 0.112 R}

lemma cage_zone [HeaderWorld] (hs : Header φ R s₀) : Pin.cage φ.K ⊆ zone R := by
  intro z hz
  obtain ⟨hl, hr⟩ := hs.farm.pinZone.sub hz
  exact ⟨lt_of_lt_of_le (by norm_num [World.rim]) hl,
    hr.trans_lt (lt_of_lt_of_le (by norm_num [World.stop]) hs.r_lo)⟩

omit [SiteCore] in
/-- A small full-phase return residual bounds readout. -/
lemma tiny_read [Pin.DeviceAPI] {D : Pin.Device} {g : Hy Met} {g₀ : Met}
    {P : ℝ} {V : Set (SmoothBranching.V 4)} (hD : D.Centered g₀ P V e₀)
    (hg : Plus uf @g (fun _ => Corr.unit) g₀ (interior V))
    {e : Hy Phase} (he : Near (𝓝 e₀) e) (hu : Ev (rad e.2 = 1))
    {δ ε : Hy ℝ} (hd : Ev (0 < δ)) (hdε : Near (𝓝 0) (ε / δ))
    (hr : Ev (dist (ray g 0 e P) e ≤ ε)) :
    Near (𝓝 0) (D.read g P / δ) := by
  obtain ⟨C, hC, h⟩ := hD.persists_le hg tendsto_const_nhds tendsto_const_nhds
  have hb : Ev ((e, 0) ∈ D.ball) := by
    have hs : D.shot g₀ P 1 = (e₀, 0) := Prod.ext hD.state_eq hD.read_zero
    have hi := hD.inside
    rw [hs] at hi
    exact (he.prodMk (.const 0)).mem (mem_interior_iff_mem_nhds.mp hi)
  refine near_via (.const 0)
    (δ := C * (ε / δ)) (by simpa only [mul_zero] using (Near.const C).mul hdε) ?_
  filter_upwards [h, hb, hu, hd, hr] with i hi hb hu hd hr
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hd, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  specialize hi (e, 0) hb
  rw [Prod.dist_eq, dist_zero_left, Real.norm_eq_abs] at hi
  refine ((le_max_right ..).trans hi).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [Pin.Device.residual, Prod.norm_def]
  simpa only [zero_smul, add_zero, one_smul, Prod.mk.eta, hu, sub_self,
    norm_zero, max_eq_left (norm_nonneg _), dist_eq_norm_sub] using hr

/-- The precision hypothesis used for both placements. -/
def Accuracy (d : Kit) (L : ℝ) (s t : Shell) (ε : ℝ) : Prop :=
  ∀ a, ClearTest d L (met s.g) a →
    a ∈ throughSet (met t.g) (ofE '' band) →
    dist (inputs (ray (met t.g)) a) (inputs (ray (met s.g)) a) ≤ ε

variable [ChangeAPI] [HeaderWorld] [HeaderFace] [HeaderWeak] [Pin.RootsAPI] [Pin.DeviceAPI]
variable {s t : Hy Shell} {b r L δ ε : Hy ℝ} {d : Hy Kit}

lemma precision (h : Trial φ R s₀ e₀ s t b r L d)
    {c ci ce : Hy Corr} (ht : HeaderLimit φ R t c ci ce s₀)
    (hd : Ev (0 < δ)) (hdε : Near (𝓝 0) (ε / δ))
    (ha : Ev (Accuracy d L s t ε)) :
    PinPrecision φ s₀ e₀ s t δ := by
  intro hpinned hy D hD
  have hs := h.seed.strongLimit h.bg
  have hplus : Plus uf (fun _ => s.e) (fun _ => Corr.unit) s₀.e (zone R) :=
    plus_of_tends hs.weak_e.toBaseLimit
      (fun z _ => (h.bg.chamber_e z (mem_univ z)).of_le (two_le_j h.seed.farm))
  obtain ⟨e, he⟩ := ev_exists.mp hy
  have hn : Near (𝓝 e₀) e := by
    obtain ⟨e', he', hn⟩ := Pin.trapped_limit h.seed.farm.pinZone.compact
      (cage_zone h.seed) ht.weak_e.toLite (he.mono fun h => h.toTrapped)
    rwa [← (h.tangent hpinned).uniq e' he']
  have hsub : band ⊆ zone R := fun _ hz =>
    ⟨lt_of_lt_of_le (by norm_num) hz.1.le,
      hz.2.trans (lt_of_lt_of_le (by norm_num) h.seed.r_lo)⟩
  have hb := hplus.toLite.mono open_band hsub
  have hb₀ := through_band h.seed (h.tangent hpinned)
  let p := s₀.P
  have hturn := turns (h.tangent hpinned)
  have hin := (Near.const (0 : ℝ)).prodMk (hn.prodMk (.const p))
  have hsE := hin.index_pair.ev (hb.eventually_through hb₀)
  have hout : Near (𝓝 e₀) (ray s.e 0 e p) := by
    rw [← hturn]
    have := (hb.flow (0, e₀, p) hb₀).near hin
    exact this

  -- Physical launch test.
  let query (x : Phase) := (Real.exp 0, launch s₀ 0 x, Real.exp p)
  obtain ⟨U, hp⟩ := h.area
  have hphys : query e₀ ∈ throughSet (met s₀.g) (U ∩ off 0.01) := by
    refine (ship h.seed h.seed hb₀).1.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hp.stage_e (hz.2.le.trans (by norm_num)),
      ofE_off (lt_of_lt_of_le (by norm_num) hz.1.le)⟩
  have hne := hb₀.lives.start.2
  have hq : Near (𝓝 (query e₀)) (query e) :=
    (Near.const _).prodMk
      ((hn.map_nhds (cd_launch h.seed hb₀.start hne).continuousAt).prodMk (.const _))
  have test := hp.test_off h.bg_actual.toLite hphys hq
  have hb₁ : tx p e₀.1 ∈ band := hturn ▸ hb₀.finish
  have hc := (cd_launch h.seed hb₁ hne).continuousAt
  obtain ⟨K, _, hw, hK⟩ := (cd_land h.seed hb₁ hne).exists_lipschitzOnWith

  -- Bound the chamber residual by mapping both endpoints.
  have hres : Ev (dist (ray s.e 0 e p) e ≤ K * ε) := by
    filter_upwards [ha, he, hs.header, ht.header, ht.same_P, hsE, test,
      (hn.map_nhds hc).mem hw, (hout.map_nhds hc).mem hw]
      with i ha he hs ht heq hbs htst htW hsW
    change Through s.e band 0 e p at hbs
    have hbt := through_band ht he
    have hturn := turns he
    change t.P = p at heq
    rw [heq] at hbt hturn
    have st := ship h.seed ht hbt
    have hend := hbt.finish
    rw [hturn] at st hend
    have hcmp : dist (launch s₀ p e) (launch s₀ p (ray s.e 0 e p)) ≤ ε := by
      rw [← st.2, ← (ship h.seed hs hbs).2]
      exact ha (query e) htst st.1
    have hl := hK.dist_le_mul _ htW _ hsW
    rw [inverse h.seed hend, inverse h.seed (Through.finish hbs)] at hl
    rw [dist_comm]
    exact hl.trans (mul_le_mul_of_nonneg_left hcmp K.coe_nonneg)

  have hKε : Near (𝓝 0) (K * ε / δ) := by
    simpa only [mul_zero, mul_div_assoc] using (Near.const (K : ℝ)).mul hdε
  apply (tiny_read hD
    (hplus.mono isOpen_interior (interior_subset.trans (cage_zone h.seed)))
    hn (he.mono fun h => h.unit) hd hKε hres).congr
  filter_upwards [hs.same_P] with i hi using by rw [hi]

end PinFlight

variable [SiteCore] [ChangeAPI] [HeaderWorld] [HeaderFace] [HeaderWeak]
  [Pin.RootsAPI] [Pin.DeviceAPI] {φ : Farm} {R : ℝ} {s₀ : Shell} {e₀ : Phase}
  {s t : Hy Shell} {b r L : Hy ℝ} {d : Hy Kit}

public lemma LensTrial.pin (h : LensTrial φ R s₀ e₀ s t b r L d) :
    PinPrecision φ s₀ e₀ s t r := by
  have hr : Ev (0 < r) := h.r_small.mem_of_within
  have he : Near (𝓝 0) (r * b / r) :=
    h.b_small.of_within.congr (hr.mono fun hr => (mul_div_cancel_left₀ b hr.ne').symm)
  exact PinFlight.precision h.toTrial h.limit hr he
    (h.clear.mono fun h a ha _ => h a ha)

public lemma PowerTrial.pin (h : PowerTrial φ R s₀ e₀ s t b r L d) :
    PinPrecision φ s₀ e₀ s t (b ^ 950000) := by
  obtain ⟨c, hc⟩ := h.limit
  have hb : Ev (0 < b) := h.b_small.mem_of_within
  have h₁ : Near (𝓝 0) (b ^ 50000) := by
    simpa only [zero_pow (by decide : (50000 : ℕ) ≠ 0)]
      using h.b_small.of_within.pow 50000
  have he : Near (𝓝 0) (b ^ 1000000 / b ^ 950000) :=
    h₁.congr (hb.mono fun hb => ((div_eq_iff (pow_pos hb _).ne').mpr
      (pow_add b 50000 950000)).symm)
  refine PinFlight.precision h.toTrial hc (hb.mono fun h => pow_pos h _) he ?_
  filter_upwards [hc.header, h.flow] with i ht hf
  intro a ha hr
  have eq : ∀ z ∈ ofE '' PinFlight.band, met t.f =ᶠ[𝓝 z] met t.g := by
    rintro _ ⟨z, hz, rfl⟩
    have hρ : φ.rho ≤ rad (sp z) :=
      ht.farm.rho_lt.le.trans (le_trans (by norm_num) hz.1.le)
    exact (ht.eq_ofE hρ).symm.fun_comp EAlg.mat
  have hfg : inputs (ray (met t.f)) a = inputs (ray (met t.g)) a :=
    (Through.congr hr eq).2
  rw [← hfg]
  exact (hf a ha.toTest).2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight

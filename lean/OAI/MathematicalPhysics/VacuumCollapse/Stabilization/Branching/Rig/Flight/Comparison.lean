module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Corr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRigGeometryChange
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight

/-!
# Comparison tests on placed geometries

Part of the proof of `PayloadAPI` (post-placement geometry transfer):
from optical tests we get

* `PowerTrial.limit`, `LensTrial.limit`: HeaderLimit using the required
  weak comparison on the fake;
* `LensTrial.lite_i`, `LensTrial.tends_i`: actual comparison (the former
  on `lane`, the latter off the dirt tube there).

Cf. Xl, Xk, Xm of Smooth branching. Statements in Payload.

Also: finite-window tests for repetition (`makeRecutAPI`). We include
these here alongside the closely related tests for fixed placements.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Flight

open Cal SmoothBranching.Geometry Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar SmoothBranching.Ultra _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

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
open scoped SmoothBranching.Ultra.UPar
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

lemma pack_recut {c ci : Hy Corr} (hs : Header φ R s) {n : ℕ} (hn : 0 < n)
    (h : HeaderLimit φ R t c ci (s.rep n)) {T : ℝ} (hT : 0 < T) :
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
  pack hn _ _ _ hs h _ hT := pack_recut hs hn h (zero_lt_one.trans_le hT)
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

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Flight.makeRecutAPI

/-! ## Window margin

Near-standard background flights are eligible for testing.
-/

/-- The cap includes the whole stage. -/
public structure TestArea (d : Hy Kit) (L : Hy ℝ) : Prop where
  cap : Ev (X ⊆ work (d.cap - L⁻¹))
  wide : Near atTop L

/-- Physical flight available for placement tests. -/
public structure Test (d : Kit) (L : ℝ) (g : Met) (a : RayData) : Prop where
  freq : rad a.2.1.2 ∈ Icc L⁻¹ L
  through : a ∈ throughSet g (Optic.window d L)

section

variable {R : ℝ} {d : Hy Kit} {L : Hy ℝ} {U : Set (V 4)}

namespace TestArea

variable (h : TestArea d L)
include h

lemma band {n : ℕ} {x : V n} (hx : x ≠ 0) {y : Hy (V n)} (hy : Near (𝓝 x) y) :
    Ev (rad y ∈ Icc L⁻¹ L) := by
  have hr := hy.map_nhds continuous_rad.continuousAt
  filter_upwards [(h.wide.map tendsto_inv_atTop_zero).ev_lt hr (rad_pos_iff.mpr hx),
    hr.ev_lt (.const _) (lt_add_one _), h.wide.ev (eventually_ge_atTop (rad x + 1))]
    with i hlo h₁ h₂ using ⟨hlo.le, h₁.le.trans h₂⟩

lemma window {z : V 4} (hz : z ∈ X) :
    ∀ᶠ y in uf ×ˢ 𝓝 z, y.2 ∈ Optic.window (@d y.1) (@L y.1) := by
  refine (eventually_prod_near (· ∈ Optic.window d L)).mpr fun _ hy => ?_
  filter_upwards [hy.open isOpen_X hz, h.cap, h.band hz hy]
    with i hm hc hb using ⟨hc hm, hb⟩

variable {f : Hy Met} {g : Met} {a : RayData} {y : Hy RayData}

public lemma test (bg : Lite uf @f g X) (ha : a ∈ throughSet g X) (hy : Near (𝓝 a) y) :
    Ev (Test d L f y) := by
  have hw := hy.index_pair.ev (bg.eventually_through_sets ha
    (W := fun _ => Optic.window d L)
    (fun t ht => h.window (Through.mem ha t ht)))
  filter_upwards [h.band (Through.lives ha).start.2 hy.snd.fst.snd, hw]
    with i hi hw using ⟨hi, hw⟩

/-- Lite comparison given optics at every background test. -/
lemma lite {f' : Hy Met} (bg : Lite uf @f g X) (hb : BaseLimit uf @f' g X)
    {δ : Hy ℝ} (hδ : Near (𝓝 0) δ)
    (hopt : Ev (∀ z, Test d L f z →
      z ∈ throughSet f' X ∧ dist (inputs (ray f') z) (inputs (ray f) z) ≤ δ)) :
    Lite uf @f' g X := by
  refine halo_lite hb fun a ha y hy => ?_
  have hf := (bg.flow a ha).near hy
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
variable {φ : Farm} {s₀ : Shell} {s t : Hy Shell} {b r : Hy ℝ}

/-! ## Background data -/

namespace Trial

variable (h : Trial φ R s₀ s t b r L d)
include h

public lemma area : TestArea d L := by
  obtain ⟨a, ha, hcap⟩ := h.margin
  refine ⟨?_, h.wide⟩
  filter_upwards [hcap, (h.wide.map tendsto_inv_atTop_zero).mem (ge_mem_nhds (sub_pos.mpr ha))]
    with i hi hl
  intro z hz
  have hc : 1 ≤ d.cap - L⁻¹ := le_sub_comm.mp (hl.trans (sub_le_sub_right hi 1))
  exact work_full hc ▸ hz

public lemma bg_actual :
    Plus uf (fun _ => met s.g) (fun _ => Corr.unit) (met s₀.g) X :=
  let ht := h.bg.tends.of_le (two_le_j h.seed.farm)
  plus_of_tends (baseLimit_met h.seed.base.good ht) (tendsCOn_met ht)

lemma bg_fake :
    Plus uf (fun _ => met s.f) (fun _ => Corr.unit) (met s₀.f) X :=
  let ht := h.bg.tends_f.of_le (two_le_j h.seed.farm)
  plus_of_tends (baseLimit_met h.seed.base_f.good ht) (tendsCOn_met ht)

end Trial

/-! ## Weak placement: first-order comparison on the fake -/

namespace LensTrial

variable (h : LensTrial φ R s₀ s t b r L d)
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

open SmoothBranching.PRS in
lemma tends_outer (side : Bool) {z : V 4} (hz : rad (sp z) ∈ Ioo φ.rho 0.211) :
    TendsCAt 1 uf (fun _ => t.g) s₀.g (into side z) := by
  have hp := into_mem side z
  have hc := continuous_rad.continuousAt.comp
    (continuous_sp.continuousAt.comp (contDiffAt_outof hp).continuousAt)
  have eq : ∀ᶠ x in 𝓝 (into side z), ∀ s', Coated φ s' → s'.f x = s'.g x := by
    have hz' : rad (sp (outof side (into side z))) ∈ Ioo φ.rho 0.211 := by
      rwa [outof_into]
    filter_upwards [(isOpen_port _).mem_nhds hp, hc (isOpen_Ioo.mem_nhds hz')] with x hx hx'
    intro s' h'
    apply face_inj_apply (b := side) (port_subset _ hx)
    have he : turn side x = ofI (outof side x) := (ofI_toI hx).symm
    rw [he]
    symm
    have aux (s'' : Shell) (hc' : s''.dirty ⊆ {z | rad (sp z) < φ.rho}) :=
      (Shell.eq_off hx'.2.le (Shell.notMem_of_clean hc' hx'.1.le)).eq_of_nhds
    cases side
    · exact aux _ h'.clean
    exact aux _ h'.clean_rev
  apply (h.tends_fake _ (into_ne side z)).congr
  · filter_upwards [tendsto_fst.eventually h.coated, tendsto_snd.eventually eq]
      with _ hc he using he _ hc
  exact eq.mono fun _ he => he _ h.seed.coated

public lemma tends_i :
    TendsCOn 1 uf (fun _ => t.i) s₀.i {z | rad (sp z) ∈ Ioo φ.rho 0.14} :=
  fun _ hz => tendsCAt_back (by decide)
    (h.tends_outer false ⟨hz.1, hz.2.trans (by norm_num)⟩)

lemma w14 : W14 t.g s₀.g := by
  apply W14.of_tends
  intro x hx
  obtain ⟨side, -, hr⟩ := PRS.own_exists (wardRegion_subset hx)
  obtain ⟨z, hz, rfl⟩ := hx side
  rw [PRS.outof_into] at hr
  exact h.tends_outer side ⟨lt_trans (h.seed.farm.rho_lt.trans (by norm_num)) hz,
    hr.trans_lt (by norm_num)⟩

lemma motion :
    Ev (∀ a, Test d L (met s.g) a →
      a ∈ throughSet (met t.g) X ∧
      dist (inputs (ray (met t.g)) a) (inputs (ray (met s.g)) a) ≤ b) := by
  filter_upwards [h.kit, h.lens] with i hi hl
  obtain ⟨_, _, hl⟩ := hl
  rw [← hi.2.1]
  exact fun _ ha => hl.motion _ _ _ ha.freq ha.through

lemma lite_actual :
    Lite uf (fun _ => met t.g) (met s₀.g) X :=
  h.area.lite h.bg_actual.toLite h.base_actual h.b_small.of_within h.motion

lemma flow :
    Ev (∀ a, Test d L (met s.f) a →
      a ∈ throughSet (met t.f) X ∧
      Optic.First b (ray (met t.f)) (ray (met s.f)) a.1 a.2.1 a.2.2) := by
  filter_upwards [h.kit, h.lens] with i hi hl
  obtain ⟨_, _, hl⟩ := hl
  rw [← hi.2.2]
  exact fun _ ha => hl.fake_ray _ _ _ ha.freq ha.through

lemma plus :
    Plus uf (fun _ => met t.f) (fun _ => Corr.unit) (met s₀.f) X := by
  have hl : Lite uf (fun _ => met t.f) (met s₀.f) X :=
    h.area.lite h.bg_fake.toLite h.base_fake h.b_small.of_within
      (h.flow.mono fun h a ha => ⟨(h a ha).1, (h a ha).2.value⟩)
  refine plus_of_full hl tendsCorr_unit fun a ha => ?_
  refine via_first (F := ray (met t.f)) (G := ray (met s.f))
    (h.bg_fake.full a ha) h.b_small.of_within
    fun y hy => ?_
  filter_upwards [h.flow, h.area.test h.bg_fake.toLite ha hy] with i hi ht
  exact ⟨(Through.lives (hi y ht).1).cd1, (hi y ht).2⟩

public lemma lite_i [ChangeAPI] :
    Lite uf (fun _ => t.i) s₀.i lane := by
  have hl : Live s₀.g := h.base_actual.regular
  have hr : ∀ z ∈ lane, (atlas .i).Ready (met s₀.g) z :=
    fun z hz => hl.ready z (h.seed.base.face_i (le_of_lt hz))
  exact h.lite_actual.changeLite (Ci := fun _ => atlas .i) (C := atlas .i) open_lane
    (fun z _ => ofI_ne z) hr
    (fun z hz => (hr z hz).fixed)

public lemma limit [HeaderWeak] :
    HeaderLimit φ R t Corr.unit (iCorr t Corr.unit s₀) s₀ := by
  have hw : WeakShell φ t Corr.unit s₀ :=
    ⟨h.same, h.coated,
      tends_fabric h.base_actual.metric, tends_fabric h.base_fake.metric,
      .of_forall ⟨fun _ => rfl, fun _ => rfl⟩,
      .of_forall (fun _ _ => Corr.regular_unit ..),
      h.plus.toWeak⟩
  exact h.seed.weakLimit hw h.ma h.w14

end LensTrial

/-! ## Strong placement: correction on the fake -/

namespace PowerTrial

variable (h : PowerTrial φ R s₀ s t b r L d)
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

public lemma lite :
    Lite uf (fun _ => met t.f) (met s₀.g) X :=
  h.area.lite h.bg_actual.toLite h.base h.small h.flow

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

variable {c : Hy Corr} {J : Hy ℕ}
  (hc : Ev (φ.θ.G + 5 ≤ J ∧ Optic.Corrected J L b d t.f c))
include hc

lemma corr : TendsCorr uf @c Corr.unit X := by
  refine halo_corr ?_ ?_
  · intro z hz y hy
    filter_upwards [hc, h.area.cap, hy.open isOpen_X hz] with i hi hcap hm
    have hJ : 1 ≤ (J : ℕ∞ω) := by
      exact_mod_cast le_trans (by omega) hi.1
    exact (hi.2.regular _ (hcap hm)).of_le hJ
  · intro z hz p hne v hv
    have he : Ev (dist (c.fwd v.1 v.2) v.2 ≤ b ^ 1000000 * ‖v.2‖ ∧
        dist (fderiv ℝ (c.fwd v.1) v.2) (.id ℝ _) ≤ b ^ 1000000) := by
      filter_upwards [hc, h.area.cap, hv.fst.open isOpen_X hz, hv.snd.ev_ne (.const _) hne]
        with i hi hcap hm hne using hi.2.near _ (hcap hm) _ hne
    obtain ⟨he, hd⟩ := ev_and.mp he
    have hs := h.small.mul hv.snd.norm
    rw [zero_mul] at hs
    exact ⟨near_via hv.snd hs he, near_via (.const _) h.small hd⟩

lemma weak :
    Weak uf (fun _ => met t.f) @c (met s₀.g) X := by
  refine ⟨h.lite, h.corr hc, fun a ha => ?_⟩
  refine via_first (G := pRay (met s.g))
    (h.bg_actual.proj a ha) h.small fun y hy => ?_
  filter_upwards [hc, h.kit, h.area.test h.bg_actual.toLite ha hy] with i hi hk ht
  rw [← hk.2.1] at ht ⊢
  have hth := hi.2.through _ _ _ ht.freq ht.through
  exact ⟨hth.1.pc_cd1, hth.2.2.1⟩

lemma weakShell : WeakShell φ t c s₀ := by
  refine ⟨h.same, h.coated, h.tends, ?_, ?_, ?_, ?_⟩
  · rw [← h.clean₀]
    exact tends_fabric h.base.metric
  · filter_upwards [hc, h.kit] with i hi hk
    rw [← hk.1]
    exact hi.2.echo
  · filter_upwards [hc, h.area.cap] with i hi hcap
    exact fun _ hz => (hi.2.regular _ (hcap hz)).of_le (by exact_mod_cast hi.1)
  · rw [← h.clean₀]
    exact h.weak hc

end

public lemma limit [HeaderWeak] :
    ∃ c : Hy Corr, HeaderLimit φ R t c (iCorr t c s₀) s₀ := by
  obtain ⟨c, J, hc⟩ := h.corrected
  exact ⟨c, h.seed.weakLimit (h.weakShell hc) h.ma h.w14⟩

end PowerTrial

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight

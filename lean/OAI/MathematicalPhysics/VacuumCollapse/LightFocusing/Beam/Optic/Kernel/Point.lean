module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.FrameRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pointwise moment responses

We choose the radii in the shear formula. We verify regularity.
We get linear responses (shear; spray) on signed packets.
Then we go on to colors of curvature and its data.

Here "pointwise" means at any transverse offset (within the radius).
In particular we prove the bounds needed on raising the curvature
identity to work with a potential with two upper slots. Later
we will need sharper estimates after screening.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

set_option genSizeOf false
set_option genInjectivity false
noncomputable section
set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open _root_.Set _root_.Filter SmoothBranching.Ultra SmoothBranching.Stat MeasureTheory SmoothBranching.Coord Radial
open SmoothBranching.Geometry.Kernel SmoothBranching.Geometry.Kernel.Hue

variable [Freq]
open SmoothBranching.Stat.Freq (N)
local notation "R" => N ^ (-0.4 : ℝ)

variable {U : Set (V 3)} {g : G} {a : Hy G}
  {x : Hy X} {s : Hy State} {w : Hy Plane}
  {o : State} {z : Hy (Ω → State)} {P : Box} {α : Hy (Ω → ℝ)}

/-! ## Radius -/

@[expose] def cost [UIdx] : ℝ := 3 * Real.log N

@[expose] def radius [UIdx] (t : ℝ) : ℝ :=
  R * Real.exp (-cost * t)

@[expose] def S [UIdx] (g a : G) : State → Screen :=
  shear cost radius g a

private lemma radius_cd [UIdx] : ContDiff ℝ 1 radius := by unfold radius; fun_prop

lemma radius_deriv [UIdx] (t : ℝ) :
    HasDerivAt radius (-cost * radius t) t := by
  rw [radius, mul_left_comm, mul_comm (-cost)]
  unfold radius
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (-cost)).exp.const_mul R)

lemma radius_zero [UIdx] : radius 0 = R := by rw [radius, mul_zero, Real.exp_zero, mul_one]

lemma radius_ne (t : Hy ℝ) : Ev (radius t ≠ 0) := by
  filter_upwards [Freq.huge.pos] with _ h
  unfold radius
  positivity

lemma radius_one : radius 1 ≲ₛ N⁻¹ ^ 3 := by
  have e : Ev (radius 1 = R * N⁻¹ ^ 3) := by
    filter_upwards [Freq.huge.pos] with _ hn
    rw [radius, mul_one, Real.exp_neg, cost, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn, inv_pow]
  ugrow [e, R_small]

lemma radius_size {t : Hy ℝ} (ht : Ev (t ∈ scales.set)) : radius t ≲ₛ R := by
  have h : Ev (Real.exp (-cost * t) ≤ 1) := by
    filter_upwards [Freq.huge.log.pos, ht] with _ hn ht
    refine Real.exp_le_one_iff.mpr ?_
    rw [neg_mul, neg_nonpos, cost]
    exact mul_nonneg (mul_nonneg (by norm_num) hn.le) ht.1
  have hb : Real.exp (-cost * t) ≲ 1 := .of_le (.of_forall (Real.exp_pos _).le) h
  unfold radius
  ugrow [hb]

lemma cost_color : Tone P steady (fun _ => cost) := by
  have h : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
  unfold cost
  exact .real (by ugrow [h])

omit [Freq] in
lemma disk_bound {η : Hy Plane} (hη : Ev (η ∈ disk.set)) : ‖η‖ ≲ 1 := by
  obtain ⟨_, -, h⟩ := disk.cpt.exists_near hη
  exact near_finite h

lemma Stamp.tone {η : Hy Plane} {K : Plane → ℝ} (h : Stamp K) (hη : Ev (η ∈ disk.set)) :
    Tone P steady (fun _ => K η) := by
  obtain ⟨_, -, hn⟩ := disk.cpt.exists_near hη
  exact .const (subpow.of_bound (near_finite (hn.map h.cd.continuous.continuousAt)))

lemma allowed {r : Hy ℝ} (hr : r ≲ₛ R) {η : Hy Plane} (hη : Ev (η ∈ disk.set)) :
    Allowed (r • η) := by
  unfold Allowed
  vgrow [hr, disk_bound hη]

private lemma Setup.ready (H : Setup U g a) (hs : Site U a s) (hw : Allowed w) :
    Ev (Ready g a s (embed w)) := by
  have hx := H.halo hs hw
  filter_upwards [hs.nz, site_det hs, H.metric hx, H.vac hx, H.base hx] with _ hn hd ha hv hg
  exact ⟨hn, hd, ha, hv, hg⟩

lemma Setup.shear (H : Setup U g a) (hs : Site U a s) :
    Ev (ContDiffAt ℝ 1 (S g a) s ∧
      fderiv ℝ (S g a) s (spray a s) = tf (raw' cost radius g a s)) := by
  have h : Ev (∀ t ∈ scales.set, ∀ η ∈ disk.set, Ready g a s (embed (radius t • η))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_forall.mpr fun _ => ev_imp.mpr fun hη =>
      H.ready hs (allowed (radius_size ht) hη)
  filter_upwards [H.ready hs .zero, h] with _ h0 h
  rw [map_zero] at h0
  exact shear_jet radius_cd h0 h

/-! ## Carrying a sign -/

section

private def Tag (P : Box) (α f : Hy (Ω → ℝ)) : Prop :=
  Tone P linear (fun i => α i * f i)

namespace Tag

variable {f g : Hy (Ω → ℝ)}

private lemma tone (hf : Tag P α f) : Tone P linear (fun i => α i * f i) := hf

private lemma add (hf : Tag P α f) (hg : Tag P α g) :
    Tag P α (fun i => f i + g i) := by
  simpa only [Tag, mul_add] using hf.tone.add hg.tone

private lemma neg (hf : Tag P α f) : Tag P α (fun i => -f i) := by
  simpa only [Tag, mul_neg] using hf.tone.neg

private lemma sub (hf : Tag P α f) (hg : Tag P α g) : Tag P α (fun i => f i - g i) := by
  simpa only [Tag, mul_sub] using hf.tone.sub hg.tone

private lemma left (hf : Tone P steady f) (hg : Tag P α g) :
    Tag P α (fun i => f i * g i) :=
  (hf.mulL hg.tone).congr fun _ => .of_forall (mul_left_comm ..)

private lemma right (hf : Tag P α f) (hg : Tone P steady g) :
    Tag P α (fun i => f i * g i) := by
  simpa only [Tag, ← mul_assoc] using! hf.tone.mulR hg

private lemma sum {ι : Type} [Fintype ι] {f : Hy (Ω → ι → ℝ)}
    (h : ∀ j, Tag P α (fun i => f i j)) :
    Tag P α (fun i => ∑ j, f i j) := by
  simp only [Tag, Finset.mul_sum]
  exact .sum h

private lemma congr (hf : Tag P α f) (e : ∀ i : Hy Ω, Ev (f i = g i)) : Tag P α g :=
  hf.tone.congr fun i => (e i).mono fun h => by rw [h]

end Tag

variable {E : Type} [TopologicalSpace E] [MeasureSpace E] [Nonempty E]
    [T2Space E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume (α := E))]

lemma Rule.paint (D : Rule E) {c : Hue} {a : Hy ℝ} {f : Hy (Ω → E → ℝ)}
    (h : ∀ x : Hy E, Ev (x ∈ D.set) → Paint P c a (fun i => f i x)) :
    Paint P c a (fun i => D.Q (f i)) :=
  D.color h

private lemma Tag.integrate (D : Rule E) {f : Hy (Ω → E → ℝ)}
    (h : ∀ x : Hy E, Ev (x ∈ D.set) → Tag P α (fun i => f i x)) :
    Tag P α (fun i => D.Q (f i)) := by
  simp only [Tag, ← D.mul]
  exact D.paint h

end

private lemma Tag.unsign {f : Hy (Ω → ℝ)} (hf : Tag P (fun _ => 1) f) : Tone P linear f := by
  simpa only [one_mul] using hf.tone

private lemma Tag.product_sub {a b c d : Hy (Ω → ℝ)}
    (ha : Tone P steady a) (hd : Tone P steady d)
    (h₁ : Tag P α (fun n => a n - b n)) (h₂ : Tag P α (fun n => c n - d n)) :
    Tag P α (fun n => a n * c n - b n * d n) :=
  ((h₁.right hd).add (.left ha h₂)).congr fun _ => .of_forall (by intro; ring)

private lemma two_color : Tone P steady (fun _ => (2 : ℝ)⁻¹) := .real (by ugrow [])

namespace Signed

variable (h : Signed U g a o z P α)
include h

lemma valid_ready (hw : Allowed w) (n : Hy Ω) :
    Ev (Ready g a (z n) (embed w)) := h.ready (h.site n) hw

/-! ## Shear -/

private lemma form_ok (i j p q : Ix) : ContDiffAt ℝ ∞ (form i j p q) (o, g o.1) :=
  form_cd h.nonzero (basis_frame h.valid ▸ gram_det) i j p q

private lemma factor_tone (hw : Allowed w) (i j p q : Ix) :
    Tone P steady (fun n => factor a i j p q (z n) (embed w)) :=
  ((h.flat.prod (h.a_flat hw)).map (h.form_ok i j p q)).tone

private lemma sensor_tone (i j k : Ix) (m : Mark) :
    Tone P steady (fun n => sensor i j k m (z n)) :=
  (h.flat.map (sensor_cd h.nonzero i j k m)).tone

private lemma pot_tag (hw : Allowed w) (i j k : Ix) :
    Tag P α (fun n => pot (a - g) i j k (z n) (embed w)) :=
  .sum fun m =>
    .left (h.sensor_tone i j k m) (h.one hw m.1 m.2.1 m.2.2)

private lemma center_tag (b c : IxS) : Tag P α (fun n => chi g a b c (z n) 0) := by
  simpa only [map_zero, chi] using h.pot_tag .zero 0 (idx c) (idx b)

private lemma Y_tag (hw : Allowed w) : Tag P α (fun n => Y g a (z n) (embed w)) :=
  .sum fun b => .sum fun p => .sum fun q =>
    .left (h.factor_tone hw _ _ p q) (h.pot_tag hw p (idx b) q)

lemma shear_tone :
    Tone P linear (fun n => α n • S g a (z n)) := by
  have hr : Tone P linear (fun n => α n • raw cost radius g a (z n)) := by
    refine .mat fun b c => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, raw, Matrix.of_apply]
    exact Tag.add (h.center_tag b c) (.left cost_color
      (.integrate scales fun _ ht => .integrate disk fun _ hη =>
        .left ((wave_stamp c b).tone hη) (h.Y_tag (allowed (radius_size ht) hη))))
  exact (hr.map tf).congr fun _ => .of_forall (map_smul ..)

/-! ## The spray

In the difference of connections, we may neglect the error generated by
the two inverse metrics; the rest is linear in increment jets of order one.
-/

private lemma base_point : Flat o.1 (fun n => (z n).1) :=
  h.flat.map contDiffAt_fst

private lemma pd_base (p i j : Ix) :
    Tone P steady (fun n => pd p g (z n).1 i j) :=
  (h.base_point.map ((h.bg.contDiffAt.pd p infSucc).matrix_elem i j)).tone

private lemma column (i j : Ix) : Tone P steady (fun n => (z n).2 i j) :=
  (h.flat.map contDiffAt_snd).tone.entry i j

private lemma a_inv : Tone P steady (fun n => (a (z n).1)⁻¹) := by
  have ha := h.a_flat .zero
  simp only [look0] at ha
  exact (ha.map (contDiffAt_id.matrix_inv h.bg.det_ne)).tone

private lemma inv_error : Tone P tiny (fun n => (a (z n).1)⁻¹ - (g (z n).1)⁻¹) := by
  have ha := h.a_flat .zero
  have hg := h.bg_flat .zero
  simp only [look0] at ha hg
  apply Paint.of_little
  intro i
  exact (subpow.of_bound (Flat.lip (contDiffAt_id.matrix_inv h.bg.det_ne)
    (ha.near i) (hg.near i))).trans_strict (h.close (h.site i).point)

private lemma lapse_tone : Tone P steady (fun n => lapse (z n).2) :=
  (h.flat.map ((contDiffAt_snd.matrix_elem 0 0).inv h.nonzero)).tone

private lemma pd_tag (p i j : Ix) :
    Tag P α (fun n => pd p a (z n).1 i j - pd p g (z n).1 i j) := by
  refine Tag.congr (h.one .zero p i j) fun n => ?_
  filter_upwards [h.metric (h.site n).point, h.base (h.site n).point] with _ ha hg
  rw [look0, pd_sub (ha.contDiffAt.differentiableAt dnz)
    (hg.contDiffAt.differentiableAt dnz), Matrix.sub_apply]

private lemma inv_tag (i j : Ix) :
    Tag P α (fun n => (a (z n).1)⁻¹ i j - (g (z n).1)⁻¹ i j) := by
  have hw : Tone P rough α := .of_bound fun n => by vgrow [h.weight n]
  exact (hw.mulL (h.inv_error.entry i j)).relax

private lemma christ_tag (i j k : Ix) :
    Tag P α (fun n => christ a (z n).1 i j k - christ g (z n).1 i j k) := by
  simp only [christ, ← mul_sub, ← Finset.sum_sub_distrib]
  refine .left two_color (.sum fun l => .product_sub (h.a_inv.entry i l)
    (((h.pd_base j k l).add (h.pd_base k j l)).sub (h.pd_base l j k)) (h.inv_tag i l) ?_)
  exact (((h.pd_tag j k l).add (h.pd_tag k j l)).sub (h.pd_tag l j k)).congr
    fun _ => .of_forall (by intro; abel)

private lemma frame_tag (i j : Ix) :
    Tag P α (fun n => (spray a (z n)).2 i j - (spray g (z n)).2 i j) := by
  simp only [spray, Matrix.of_apply, christApply, ← neg_sub', ← Finset.sum_sub_distrib, ← sub_mul]
  exact .neg (.sum fun p => .sum fun q =>
    ((h.christ_tag i p q).right (h.column p 0)).right (h.column q j))

private lemma spray_defect :
    Tone P linear (fun n => α n • (spray a (z n) - spray g (z n))) := by
  refine .prod (f := fun n => α n • (tangent (z n) - tangent (z n)))
    (g := fun n => α n • ((spray a (z n)).2 - (spray g (z n)).2)) ?_ ?_
  · simp only [sub_self, smul_zero]
    exact .zero
  · exact .mat fun i j => h.frame_tag i j

lemma field_defect :
    Tone P linear (fun n => α n • (field a (z n) - field g (z n))) :=
  (h.lapse_tone.smul h.spray_defect).congr
    fun _ => .of_forall (by intro; rw [field, field, ← smul_sub, smul_comm])

end Signed

lemma Full.shear_linear (h : Full U g a o z P) : Tone P linear (fun n => S g a (z n)) := by
  simpa only [one_smul] using h.shear_tone

/-- All-down curvature in frozen frame. -/
@[expose] def W (a : G) (i j k l : Ix) : Field :=
  fun z u => riemann (view a z) u i j k l

@[expose] def raised (a : G) (i j k l : Ix) : Field :=
  fun z u => ∑ p, ∑ q, factor a i j p q z u * W a p q k l z u

/-! ## Metric -/

omit [Freq] in
private lemma pull_cd (A B : M4) :
    ContDiffAt ℝ ∞ (Function.uncurry pull) (A, B) :=
  (contDiffAt_snd.matrix_transpose.matrix_mul contDiffAt_fst).matrix_mul contDiffAt_snd

namespace Full
variable (h : Full U g a o z P)
include h

private lemma view_flat (hw : Allowed w) :
    Flat gram (fun n => view a (z n) (embed w)) := by
  rw [← basis_frame h.valid]
  exact ((h.a_flat hw).prod h.basis_flat).map (pull_cd _ _)

private lemma Q_tone (hw : Allowed w) :
    Tone P steady (fun n => (view a (z n) (embed w))⁻¹) :=
  ((h.view_flat hw).map (contDiffAt_id.matrix_inv gram_det)).tone

private lemma basis_entry (q k : Ix) : Tone P steady (fun n => basis (z n) q k) :=
  h.basis_flat.tone.entry q k

private lemma D_pot_bg (hw : Allowed w) (k i l j : Ix) :
    Tone P steady (fun n => D k (pot g i l j) (z n) (embed w)) := by
  refine (Paint.sum fun m => (h.sensor_tone i l j m).mulL
    (.sum fun q => (h.basis_entry q k).mulL
      ((h.look_flat hw).map
        (((h.bg.contDiffAt.pd m.1 infSucc).pd q infSucc).matrix_elem m.2.1 m.2.2)).tone)).congr
    fun n => (h.base (h.spots hw n)).mono fun hg => (D_pot_formula hg.contDiffAt k i l j).symm

lemma D_gap (hw : ‖w‖ ≲ₛ N⁻¹ ^ 3) (k i l j : Ix) :
    Tone P linear (fun n => D k (pot (a - g) i l j) (z n) (embed w) - D k (pot (a - g) i l j) (z n) 0) := by
  refine (Paint.sum fun m => (h.sensor_tone i l j m).mulL
    (.sum fun q => (h.basis_entry q k).mulL (h.gap_two hw q m.1 m.2.1 m.2.2))).congr fun n => ?_
  filter_upwards [h.valid_ready (allowed_small hw) n, h.valid_ready .zero n] with _ r s
  rw [← map_zero embed, D_pot_formula r.cd, D_pot_formula s.cd]
  simp only [look, mul_sub, Finset.sum_sub_distrib]

private lemma pot_tone (hw : Allowed w) (i j k : Ix) :
    Tone P linear (fun n => pot (a - g) i j k (z n) (embed w)) :=
  (h.pot_tag hw i j k).unsign

/-! ## Curvature -/

private lemma read_tone (hw : Allowed w) (m : Mark) :
    Tone P linear (fun n => readPD a m (look (z n) w)) := by
  have bg : Tone P steady (fun n => readPD g m (look (z n) w)) :=
    ((h.look_flat hw).map (readPD_cd h.bg.contDiffAt m)).tone
  refine ((h.first hw m.1 m.2.1 m.2.2).add bg.relax).congr fun n => ?_
  filter_upwards [h.metric (h.spots hw n), h.base (h.spots hw n)] with _ ha hg
  rw [pd_sub (ha.contDiffAt.differentiableAt dnz) (hg.contDiffAt.differentiableAt dnz),
    Matrix.sub_apply, readPD, readPD, sub_add_cancel]

private lemma pd_view (hw : Allowed w) (i j k : Ix) :
    Tone P linear (fun n => pd i (view a (z n)) (embed w) j k) := by
  suffices p : Tone P linear (fun n =>
    ∑ m, weight i j k m (z n) * readPD a m (look (z n) w)) from
      p.congr fun n => (h.metric (h.spots hw n)).mono fun ha =>
        (view_pd (ha.contDiffAt.differentiableAt dnz) i j k).symm
  exact .sum fun m =>
    (h.flat.map (weight_cd h.nonzero i j k m)).tone.mulL (h.read_tone hw m)

private lemma christ_view (hw : Allowed w) (i j k : Ix) :
    Tone P linear (fun n => christ (view a (z n)) (embed w) i j k) :=
  two_color.mulL (.sum fun l => ((h.Q_tone hw).entry i l).mulL (
    ((h.pd_view hw j k l).add (h.pd_view hw k j l)).sub (h.pd_view hw l j k)))

private lemma lower_view (hw : Allowed w) (k i l j : Ix) :
    Tone P weak (fun n => lowerTerm (view a (z n)) (embed w) k i l j) :=
  .sum fun b =>
    .sub (((h.view_flat hw).tone.entry i b).mulL
        (.sum fun c => (h.christ_view hw b k c).mulL (h.christ_view hw c l j)))
      ((h.pd_view hw k i b).mulL (h.christ_view hw b l j))

variable [CurvatureAPI]

lemma W_error (hw : Allowed w) (i j k l : Ix) :
    Tone P weak (fun n =>
      W a i j k l (z n) (embed w) -
      (D k (pot (a - g) i l j) (z n) (embed w) - D l (pot (a - g) i k j) (z n) (embed w))) := by
  refine (Paint.add ((h.D_pot_bg hw k i l j).sub (h.D_pot_bg hw l i k j)).relax
    ((h.lower_view hw k i l j).sub (h.lower_view hw l i k j))).congr fun n => ?_
  exact (h.valid_ready hw n).mono fun r =>
    (view_curvature r.det r.metric r.base.contDiffAt i j k l).symm

end Full

/-! ## Transport and curl errors -/

open Function

namespace Full

variable (h : Full U g a o z P)
include h

private lemma spray_tone : Tone P linear (fun n => spray a (z n)) := by
  simpa using h.spray_defect.add (h.flat.map (spray_cd h.bg)).tone.relax

lemma field_tone : Tone P linear (fun n => field a (z n)) :=
  h.lapse_tone.smul h.spray_tone

private lemma prime_tone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State → E} (hc : ContDiffAt ℝ ∞ f o) :
    Tone P linear (fun n => fderiv ℝ f (z n) (spray a (z n))) :=
  (h.flat.map (hc.fderiv_right infSucc)).tone.steady_apply h.spray_tone

lemma spin_tone (i j : Ix) : Tone P linear (fun n => spin a (z n) i j) :=
  .sum fun k =>
    ((h.basis_flat.map (contDiffAt_id.matrix_inv h.det)).tone.entry i k).mulL
      ((h.prime_tone (basis_cd h.nonzero)).entry k j)

lemma turn_tone (hw : Allowed w) (i j k : Ix) :
    Tone P weak (fun n => turn a (pot (a - g) i j k) (z n) (embed w)) := by
  have t : Tone P weak (fun n => ∑ m, readPD (a - g) m (look (z n) w) *
      fderiv ℝ (sensor i j k m) (z n) (spray a (z n))) :=
    .sum fun m => (h.first hw m.1 m.2.1 m.2.2).mulL (h.prime_tone (sensor_cd h.nonzero i j k m))
  exact t.congr fun n => (h.valid_ready hw n).mono fun r =>
    (turn_pot r.nonzero r.det r.cd i j k).symm

private lemma form_slope (hw : Allowed w) (i j p q : Ix) {v : Hy (Ω → State × M4)}
    (hv : Tone P linear v) :
    Tone P linear (fun n =>
      fderiv ℝ (Kernel.form i j p q) (z n, a (look (z n) w)) (v n)) :=
  ((h.flat.prod (h.a_flat hw)).map
    ((h.form_ok i j p q).fderiv_right infSucc)).tone.steady_apply hv

private lemma factor_turn (hw : Allowed w) (i j p q : Ix) :
    Tone P linear (fun n => turn a (factor a i j p q) (z n) (embed w)) := by
  refine (h.form_slope hw i j p q (h.spray_tone.prod .zero)).congr fun n => ?_
  filter_upwards [h.valid_ready hw n] with _ r
  rw [turn, r.factor_deriv, turnVector_place r.nonzero r.det, map_zero]
  rfl

private lemma factor_D (hw : Allowed w) (i j p q k : Ix) :
    Tone P linear (fun n => D k (factor a i j p q) (z n) (embed w)) := by
  have t : Tone P linear (fun n => fderiv ℝ a (look (z n) w) ((basis (z n)).col k)) := by
    simp only [fderiv_apply_eq_sum_pd]
    refine .sum fun l => .mat fun b c => ?_
    exact (h.basis_entry l k).mulL (h.read_tone hw (l, b, c))
  refine (h.form_slope hw i j p q (.prod .zero t)).congr fun n => ?_
  filter_upwards [h.valid_ready hw n] with _ r
  rw [D_eq ((r.factor_cd i j p q).differentiableAt dnz), r.factor_deriv,
    slope_vertical ((place_joint r.nonzero).differentiableAt dnz), ← pd, place_pd]
  rfl

lemma flux_tone (hw : Allowed w) (i j l : Ix) :
    Tone P linear (fun n => flux g a i j l (z n) (embed w)) :=
  .sum fun p => .sum fun q => (h.factor_tone hw i j p q).mulL (h.pot_tone hw p l q)

private lemma flux_turn (hw : Allowed w) (i j l : Ix) :
    Tone P weak (fun n => turn a (flux g a i j l) (z n) (embed w)) := by
  suffices t : Tone P weak (fun n => ∑ p, ∑ q,
      (factor a i j p q (z n) (embed w) * turn a (pot (a - g) p l q) (z n) (embed w) +
       pot (a - g) p l q (z n) (embed w) * turn a (factor a i j p q) (z n) (embed w))) from
    t.congr fun n => (h.valid_ready hw n).mono fun r => (r.slope_flux i j l _).symm
  exact .sum fun p => .sum fun q => .add
    ((h.factor_tone hw i j p q).mulL (h.turn_tone hw p l q))
    ((h.pot_tone hw p l q).mulL (h.factor_turn hw i j p q))

lemma Y_turn (hw : Allowed w) :
    Tone P weak (fun n => turn a (Y g a) (z n) (embed w)) := by
  have t : Tone P weak (fun n => ∑ b : IxS, turn a (flux g a 1 (idx b) (idx b))
      (z n) (embed w)) := .sum fun b => h.flux_turn hw 1 _ _
  exact t.congr fun n => (h.valid_ready hw n).mono fun r => (r.slope_Y _).symm

end Full

omit [Freq] in
private lemma Ready.D_flux {a : G} {z : State} {u : X} (h : Ready g a z u) (i j k l : Ix) :
    D k (flux g a i j l) z u = ∑ p, ∑ q,
      (factor a i j p q z u * D k (pot (a - g) p l q) z u +
        pot (a - g) p l q z u * D k (factor a i j p q) z u) := by
  simp only [D_eq ((h.flux_cd i j l).differentiableAt dnz),
    D_eq ((h.factor_cd i j _ _).differentiableAt dnz),
    D_eq ((h.pot_cd _ _ _).differentiableAt dnz)]
  exact h.slope_flux i j l _

lemma Full.curl [CurvatureAPI] (h : Full U g a o z P) (hw : Allowed w) (i j k l : Ix) :
    Tone P weak (fun n => raised a i j k l (z n) (embed w) -
      (D k (flux g a i j l) (z n) (embed w) - D l (flux g a i j k) (z n) (embed w))) := by
  refine (Paint.sum fun p => Paint.sum fun q =>
    ((h.factor_tone hw i j p q).mulL (h.W_error hw p q k l)).sub
      (((h.pot_tone hw p l q).mulL (h.factor_D hw i j p q k)).sub
       ((h.pot_tone hw p k q).mulL (h.factor_D hw i j p q l)))).congr fun n => ?_
  filter_upwards [h.valid_ready hw n] with _ r
  simp only [r.D_flux, raised, ← Finset.sum_sub_distrib, mul_sub]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  abel

/-! ## Radial variations -/

omit [Freq] in
private lemma increment {f : Field} {z : State} {w : X} {r : ℝ}
    (hc : ∀ t ∈ band, ContDiffAt ℝ ∞ (uncurry f) (z, t • (r • w))) :
    f z (r • w) - f z 0 =
      r * scales.Q (fun t => ∑ i, w i * D i f z (t • (r • w))) := by
  let u := r • w
  have hd t ht : ContDiffAt ℝ ∞ (f z) (t • u) :=
    (hc t ht).comp (t • u) (f := fun x => (z, x)) (contDiffAt_const.prodMk contDiffAt_id)
  have hu (t : ℝ) : HasDerivAt (fun t => t • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  simp only [← scales.mul]
  refine Eq.symm ((ftc ?_ (f := fun t => f z (t • u)) ?_).trans (by simp [u]))
  · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul fun t ht =>
        (((hd t ht).pd i infSucc).continuousAt.comp (x := t) (hu t).continuousAt).continuousWithinAt)
  · intro t ht
    have h := ((hd t ht).differentiableAt dnz).hasFDerivAt.comp_hasDerivAt t (hu t)
    rw [show fderiv ℝ (f z) (t • u) u = r • fderiv ℝ (f z) (t • u) w from map_smul ..,
      fderiv_apply_eq_sum_pd] at h
    exact h

namespace Full
variable (h : Full U g a o z P) {r : Hy ℝ} {η : Hy Plane}
include h

private lemma factor_gap (hr : r ≲ₛ R) (hη : Ev (η ∈ disk.set)) (i j p q : Ix) :
    Paint P linear r (fun n => factor a i j p q (z n) (embed (r • η)) -
      factor a i j p q (z n) 0) := by
  have ha {t : Hy ℝ} (ht : Ev (t ∈ band)) : Allowed (t • (r • η)) := by
    unfold Allowed
    vgrow [disk_bound hη, band_bound ht, hr]
  have tη : Tone P steady (fun _ => embed η) := .const (by vgrow [disk_bound hη])
  have tr : Paint P steady r (fun _ => r) := .real (by ugrow [])
  refine (tr.mulR (scales.paint (f := fun n t => ∑ k,
    embed η k * D k (factor a i j p q) (z n) (embed (t • (r • η)))) fun _ ht =>
    Paint.sum fun k => (tη.proj k).mulL (h.factor_D (ha ht) i j p q k))).congr fun n => ?_
  have e : Ev (∀ t ∈ band, Ready g a (z n) (embed (t • (r • η)))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => h.valid_ready (ha ht) n
  filter_upwards [e] with _ he
  simp only [map_smul] at he ⊢
  exact (increment fun t ht => (he t ht).factor_cd i j p q).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma flux_gap (hr : r ≲ₛ R) (hη : Ev (η ∈ disk.set)) (b : IxS) :
    Paint P weak r (fun n =>
      flux g a 1 (idx b) 0 (z n) (embed (r • η)) -
      pot (a - g) 0 0 (idx b) (z n) (embed (r • η))) := by
  refine (Paint.sum fun p => Paint.sum fun q =>
    (h.factor_gap hr hη 1 (idx b) p q).mulR (h.pot_tone (allowed hr hη) p 0 q)).congr fun n => ?_
  filter_upwards [(h.site n).valid] with _ hv
  simp only [sub_mul, Finset.sum_sub_distrib, flux]
  congr 1
  rw [Finset.sum_comm]
  simp only [factor_eq, view0 hv, gram_inv, gram_apply, dual_one, dual_idx, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma phi_paint (hw : Allowed w) :
    Paint P rough N⁻¹ (fun n => phi (a - g) (z n) w) := by
  unfold phi view pull
  refine two_color.mulL ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine .sum fun i => Paint.mulR (c := rough) ?_ (h.basis_entry i 0)
  exact .sum fun j => (h.basis_entry j 0).mulL
    (.of_bound fun n => by
      change ‖(a - g) (look (z n) w) j i‖ ≲ₛ N⁻¹
      vgrow [h.small0 (h.spots hw n) j i])

end Full

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

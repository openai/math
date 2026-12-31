module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.EulerStability
public import OAI.Analysis.AsymptoticField.VecDescent
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open LayerGeneration VortexLayer Analysis.AsymptoticField Filter Set Function
open scoped Topology ContDiff FastNormed FastVector FastCol Matrix Matrix.Norms.Elementwise

namespace Run

variable [e : Params] [Scale] (r : Run)

/-! ## Placement: seats on the period cube -/

abbrev During (u t) := Through r.P u t

lemma at_start : r.During r.start r.S.s := ⟨r.seats.s, r.start_mem⟩
lemma at_finish : r.During r.finish r.S.f := ⟨r.seats.f, r.finish_mem⟩

lemma during_mem {u t} (h : r.During u t) : t ∈ r.S.I :=
  ⟨r.seats.s.le h.rep (h.mem.mono fun _ => And.left),
    h.rep.le r.seats.f (h.mem.mono fun _ => And.right)⟩

lemma during {t} (ht : t ∈ r.S.I) : ∃ u, r.During u t := by
  have hab := r.interval.mono fun _ => And.left
  obtain ⟨u, hu, h⟩ := r.seats.s.hit_Icc r.seats.f hab ht
  exact ⟨u, h, hu⟩

lemma time {u} (hu : r.DeepTime u) : ∃ t, r.During u t := by
  obtain ⟨t, _, h⟩ := r.seats.s.capture_Icc r.seats.f hu
  exact ⟨t, h, hu⟩

def chart (u : RepresentativeSequence ℝ) :
    RepresentativeSequence (R3 → R3) := fun i => (r.P i).T.F (u i)

abbrev Box (Y : RepresentativeSequence R3) := Ev i, Y i ∈ cube 0 (r.L i)
abbrev Inner (Y : RepresentativeSequence R3) := Ev i, ‖Y i‖ ≤ r.L i / 5

/-- The entire aperture (even closed up) sits well inside the period cube.
Thus we can cut off the lift still strictly inside. -/
lemma sitting {t Y y} (ht : t ∈ r.S.I) (hy : VRep Y y)
    (hs : y ∈ closure (r.S.T t '' r.S.D)) :
    Ev i, ‖Y i‖ ≤ r.L i / 100 := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hs 1 zero_lt_one
  obtain ⟨X, hX⟩ := VRep.exists_rep x
  obtain ⟨u, hu⟩ := r.during ht
  let Z i := r.chart u i (X i)
  have hr : VRep Z (r.S.T t x) := r.seats.chart hu hX hx
  have close : (Y - Z) ≺ scalePower 0 :=
    (hy.sub hr).norm_lt_exp_iff.mp (by rwa [Real.exp_zero, ← dist_eq_norm_sub])
  have near : Ev i, ‖Y i - Z i‖ ≤ r.L i / 250 := by growth [close, r.one_le_L]
  filter_upwards [near, r.seats.clear, hu.mem, r.seats.dom hX hx] with i d c m x₀
  refine (norm_le_norm_sub_add (Y i) (Z i)).trans
    ((add_le_add d (c.ok.size _ m _ x₀)).trans ?_)
  linarith only [show 1000 * _ ≤ r.L i from c.period]

lemma sitInner {t Y y} (ht : t ∈ r.S.I) (hy : VRep Y y)
    (hs : y ∈ closure (r.S.T t '' r.S.D)) : r.Inner Y := by
  filter_upwards [r.sitting ht hy hs, r.L_pos] with i b l
  exact b.trans (div_le_div_of_nonneg_left l.le (by norm_num) (by norm_num))

/-! ## Compact smooth model -/

abbrev Form := 𝓡 → AsymptoticVector3 → AsymptoticVector3
abbrev joint (f : Form) : 𝓡 × CEu 3 → CEu 3 := uncurry f
abbrev rawJoint (w : Flow) := fun i => uncurry (w i)

lemma close_support {f : Form} (h : r.S.Traces f)
    {t} (ht : t ∈ r.S.I) :
    tsupport (f t) ⊆ closure (r.S.T t '' r.S.D) :=
  closure_mono ((h.supp t ht).trans (image_mono r.seats.stove.sub))

/-- Smooth lift of a nominal field, supported well inside the period cube. -/
structure Model (f : Form) (w : Flow) : Prop
    extends r.S.Traces f where
  smooth : Ev i, ContDiff ℝ ∞ (uncurry (w i))
  small : Ev i, ∀ t, tsupport (w i t) ⊆ Metric.closedBall 0 (r.L i / 50)
  joint_rep : SMRepOn (rawJoint w) (joint f) (r.S.I ×ˢ univ)

private def cap : RepresentativeSequence (R3 → ℝ) :=
  fun i => cutBall 0 (r.L i / 100) (r.L i / 50)

omit e in
/-- Tameness from Gevrey bounds at polynomial scales. -/
lemma tame {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : RepresentativeSequence (X → Y)}
      {x : RepresentativeSequence X} {D A : RepresentativeSequence ℝ}
    (hD : Ev i, 1 ≤ D i) (hpoly : PolyGrowth D) (ha : PolyGrowth A)
    (hj : ∀ k, Ev i, JetBoundAt k 2 (D i)⁻¹ (f i) (x i) (A i)) :
    TameAt f x := by
  obtain ⟨d, hd⟩ := hpoly
  obtain ⟨a, ha⟩ := ha
  refine (FundedJet.of_budget (R := D⁻¹) (r := -d) (σ := 2)
    (by rwa [inv_inv, neg_neg]) ha ?_).tame
  exact fun k => (hD.and (hj k)).mono fun _ h =>
    ⟨inv_pos.mpr (zero_lt_one.trans_le h.1), h.2⟩

omit e [Scale] in
private lemma cap_bounds {L : ℝ} (h : 0 < L) : L / 100 < L / 50 :=
  div_lt_div_of_pos_left h (by norm_num) (by norm_num)

private lemma tame_cap (x) : TameAt r.cap x := by
  refine tame (D := fun _ => 819200) (A := fun _ => 36)
    (holds_of_all fun _ => by norm_num) (.const _) (.const _) (fun k => ?_)
  filter_upwards [r.one_le_L] with i h
  have l := zero_lt_one.trans_le h
  exact (jetAt_cutBall (by positivity) (cap_bounds l)).shrink (by linarith)

/-- Smooth lift on a time collar; then cut off in space (the cap does
not affect what is represented for the times of interest: use `sitting`
at nonzero values). -/
lemma model {f : Form} (h : r.S.Traces f) : ∃ w, r.Model f w := by
  obtain ⟨a, b, sub, reg⟩ := h.reg
  have euclid : RegularOn (joint f) (Ioo a b ×ˢ univ) :=
    CEu.ofVc_smooth.regOn.after (reg.compRight CEu.toVc_smooth.regOn (fun _ _ => trivial))
  obtain ⟨g, m, sm⟩ := RegOn.exists_sMRepOn euclid ((OpenRep.Ioo ..).prod .univ)
  refine ⟨fun i t x => r.cap i x • g i (t, x), h, ?_, ?_, ⟨?_, ?_⟩⟩
  · exact holds_of_all fun i => (contDiff_cutBall.comp contDiff_snd).smul (sm i)
  · filter_upwards [r.L_pos] with i hl
    exact fun _ => (tsupport_smul_subset_left _ _).trans
      (tsupport_cutBall (by positivity) (cap_bounds hl))
  · intro X x hx hr
    exact ((r.tame_cap _).comp (TameAt.id hr.poly).snd).smul
      (m.tameOn ⟨sub hx.1, trivial⟩ hr)
  · intro X z hz hr
    have hg := m.repOn ⟨sub hz.1, trivial⟩ hr
    by_cases he : joint f z = 0
    · have ht := hg.zero_iff.mp he
      exact hg.congr_rapid (((r.tame_cap _).value.smul_rapid ht).sub ht)
    refine hg.congr ?_
    have seat := r.sitting hz.1 (y := z.2.toVc) hr.snd (r.close_support h hz.1 (subset_closure he))
    filter_upwards [r.L_pos, seat] with i hl hy
    have e : r.cap i (X i).2 = 1 := cutBall_one (cap_bounds hl) (by rwa [dist_zero_right])
    change _ = r.cap i (X i).2 • g i (X i)
    rw [e, one_smul]

abbrev slice {X} (w : Fields X) (u : RepresentativeSequence ℝ) := fun i => w i (u i)

abbrev Dt (w : Flow) : Flow := fun i t x => deriv (w i · x) t

namespace Model
variable {r} {f w} {u : RepresentativeSequence ℝ} {t : 𝓡}
  {Y : RepresentativeSequence R3} {y : AsymptoticVector3}

lemma slice_rep (m : r.Model f w) (h : r.During u t) :
    SMVOn (slice w u) (f t) univ :=
  (m.joint_rep.slice_snd h.rep).mono (fun _ _ => ⟨r.during_mem h, trivial⟩)

/-- The lift applied on a time collar; the cutoff may only be harmless
on the closed interval. For time differentiation on that interval, that's
enough by unique differentiability (we apply this in Col). -/
lemma dt (m : r.Model f w) (h : r.During u t) (hy : VRep Y y) :
    VRep (eval (Dt w) u Y) (dirDerivWithin univ 1 (f · y) t) := by
  have he : Represents Y (CEu.ofVc y) := hy
  have sm := m.joint_rep.comp ((SMRepOn.id (S := r.S.I)).prodMk (SMRepOn.const he))
    (fun _ ht => ⟨ht, trivial⟩)
  have ht := r.during_mem h
  have hu := col_uniqueDiffOn_Icc r.seats.stove.lt t ht
  have hd : DifferentiableAt 𝓡 (f · y) t := by
    obtain ⟨a, b, sub, hg⟩ := m.reg
    have unary : RegularOn (f · y) (Ioo a b) :=
      hg.holdRight trivial
    exact unary.diff.differentiableAt (isOpen_Ioo.mem_nhds (sub ht))
  rw [dirDerivWithin_univ, ← fderivWithin_eq_fderiv hu hd]
  exact sm.fderiv_apply ht h.rep hu Represents.one

end Model

/-! ## The period cube -/

abbrev Shift (Y Z : RepresentativeSequence R3) :=
  Ev i, ∃ k, Z i = Y i + perShift (r.L i) k

omit e [Scale] in
lemma in_cube {y : R3} {l : ℝ} : y ∈ cube 0 l ↔ ∀ j, |y j| ≤ l / 2 := by
  simp [mem_cube_iff]

lemma shift_box (Y) : ∃ Z, r.Shift Y Z ∧ r.Box Z := by
  suffices Ev i, ∃ z, (∃ k, z = Y i + perShift (r.L i) k) ∧ z ∈ cube 0 (r.L i) by
    obtain ⟨Z, hZ⟩ := holds_exists.mp this
    exact ⟨Z, holds_and.mp hZ⟩
  filter_upwards [r.L_pos] with i h
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h (Y i)
  exact ⟨_, ⟨k, rfl⟩, in_cube.mpr (abs_coord_le_of_mem_perBox hk)⟩

lemma inner_box {Y} (hy : r.Inner Y) : r.Box Y := by
  filter_upwards [hy, r.L_pos] with i h hl
  exact in_cube.mpr fun j => (PiLp.norm_apply_le _ j).trans (h.trans
    (div_le_div_of_nonneg_left hl.le (by norm_num) (by norm_num)))

lemma box_rep {Y} (hy : r.Box Y) : ∃ y, VRep Y y := by
  have h : Ev i, ‖Y i‖ ≤ 2 * r.L i := hy.mono fun _ g => by
    simpa using norm_sub_of_mem_cube g
  exact VRep.of_poly (by growth [h, r.poly_L])

section

variable {r} {E : Type} {Y Z : RepresentativeSequence R3}

abbrev Per (r : Run) (u : RepresentativeSequence ℝ) (f : Fields E) :=
  Ev i, IsPer (r.L i) (slice f u i)

lemma Shift.eval_eq {u} {f : Fields E} (hs : r.Shift Y Z) (hf : r.Per u f) :
    Ev i, eval f u Z i = eval f u Y i := by
  filter_upwards [hs, hf] with i h g
  obtain ⟨k, hk⟩ := h
  exact (congrArg _ hk).trans (g.perShift _ k)

/-- To check tiny for a periodic field, it suffices to check in the cube
at points and times that descend (in fact they all do). -/
lemma tiny_of_per [SeminormedAddCommGroup E] {f : Fields E}
    (per : ∀ u, r.DeepTime u → r.Per u f)
    (h : ∀ u t Y y, r.During u t → VRep Y y → r.Box Y → Rapid (eval f u Y)) :
    r.Tiny f := by
  intro u hu Y
  obtain ⟨t, ht⟩ := r.time hu
  obtain ⟨Z, s, b⟩ := r.shift_box Y
  obtain ⟨z, hz⟩ := r.box_rep b
  exact (h u t Z z ht hz b).congr (s.eval_eq (per _ hu))

lemma Cx.per {k u f} (hf : r.Cx k f) (hu : r.DeepTime u) : r.Per u f := by
  filter_upwards [hf, hu] with i h ht using h.per _ ht

lemma CxR.per {k u f} (hf : r.CxR k f) (hu : r.DeepTime u) : r.Per u f := by
  filter_upwards [hf, hu] with i h ht using h.per _ ht

end

/-! ## Compact support and costs -/

variable {r}

/-- Polynomial expenses on spatial jets correspond to tameness everywhere. -/
lemma coarse_iff {w} :
    (∀ k, r.Coarse k w) ↔
      ∀ u, r.DeepTime u → ∀ Y, TameAt (slice w u) Y := by
  constructor
  · intro h u hu Y
    refine tameAt_iff_jetAt.mpr fun k => ?_
    obtain ⟨A, hA, ha⟩ := h k
    refine ⟨A, hA, ?_⟩
    filter_upwards [ha, hu] with i j ht using j _ ht _ trivial
  · intro h k
    have hj : r.Tempered (fun i t => jetNorm k 1 1 (w i t)) :=
      fun u hu Y => (h u hu Y).jetNorm k
    obtain ⟨B, hB, hb⟩ := hj.bound
    have sm : Ev i, ∀ t ∈ (r.P i).deep, ∀ y, ContDiffAt ℝ k (w i t) y := by
      nonstandard
      exact fun u hu Y => (h u hu Y).contDiffAt k
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, sm] with i b g
    exact fun t ht y _ => ⟨g t ht y, (le_abs_self _).trans (b t ht y)⟩

/-- Automatic from descent plus cutoff: no need to quantify the lift. -/
lemma Model.coarse {f w} (m : r.Model f w) : ∀ k, r.Coarse k w := by
  refine coarse_iff.mpr fun u hu Y => ?_
  by_cases hy : r.Inner Y
  · obtain ⟨t, ht⟩ := r.time hu
    obtain ⟨y, h⟩ := r.box_rep (r.inner_box hy)
    exact (m.slice_rep ht).tameOn (mem_univ (CEu.ofVc y)) h
  refine (TameAt.const (PolyGrowth.const (0 : R3))).congr ?_
  filter_upwards [m.small, r.L_pos, holds_not.mpr hy] with i s l y
  refine notMem_tsupport_iff_eventuallyEq.mp (fun h => y ?_)
  have b := Metric.mem_closedBall.mp (s _ h)
  rw [dist_zero_right] at b
  exact b.trans (div_le_div_of_nonneg_left l.le (by norm_num) (by norm_num))

lemma Model.inner {f w} (m : r.Model f w) {t Y y}
    (ht : t ∈ r.S.I) (hy : VRep Y y) (ha : y ∈ tsupport (f t)) :
    r.Inner Y :=
  r.sitInner ht hy (r.close_support m.toTraces ht ha)

/-! ## Periodization -/

omit e [Scale] in
private lemma thin_ball {L : ℝ} (l : 0 < L) : L / 50 < L / 2 :=
  div_lt_div_of_pos_left l (by norm_num) (by norm_num)

def tile (r : Run) (w : Flow) : Flow := fun i t => periodize (r.L i) (w i t)

variable {f : Form} {w : Flow}

private lemma Model.tile_smooth (m : r.Model f w) :
    Ev i, ContDiff ℝ ∞ (uncurry (r.tile w i)) := by
  filter_upwards [m.smooth, m.small, r.L_pos] with i sm s l
  exact periodize_contDiff_joint l (thin_ball l) (fun t => subset_closure.trans (s t)) sm

lemma Model.cx (m : r.Model f w) : r.Cx ∞ (r.tile w) :=
  m.tile_smooth.mono fun _ h => ⟨cxOn_of_contDiff h, fun _ _ => isPer_periodize _ _⟩

lemma Model.tile_coarse (m : r.Model f w) (k) : r.Coarse k (r.tile w) := by
  obtain ⟨B, hB, hb⟩ := m.coarse k
  refine ⟨B, hB, ?_⟩
  filter_upwards [hb, m.small, r.L_pos] with i b s l
  exact fun t ht => JetBoundOn.periodize (hj := (b t ht)) l (thin_ball l) (subset_closure.trans (s t))

lemma tile_per (r : Run) (w : Flow) (u) : r.Per u (r.tile w) :=
  holds_of_all fun _ => isPer_periodize _ _

lemma tile_dt_per (r : Run) (w : Flow) (u) : r.Per u (Dt (r.tile w)) := by
  refine holds_of_all fun i => isPer_iff.mpr (fun x k => ?_)
  have h : ∀ t, r.tile w i t (x + perShift (r.L i) k) = r.tile w i t x :=
    fun _ => periodize_perShift ..
  exact congrArg (fun g => deriv g (u i)) (funext h)

lemma Model.tile_near (m : r.Model f w) {Y} (hb : r.Box Y) :
    Ev i, ∀ t, r.tile w i t =ᶠ[𝓝 (Y i)] w i t := by
  filter_upwards [m.small, hb, r.L_pos] with i s h l
  exact fun t => periodize_eventuallyEq_of_le l (thin_ball l)
    (subset_closure.trans (s t)) (in_cube.mp h)

omit e in
lemma vzero {X x} (h : VRep X (x : AsymptoticVector3)) : x = 0 ↔ Rapid X :=
  (Represents.zero_iff (X := CEu 3) (show Represents X (CEu.ofVc x) from h))

namespace Model
variable {u : RepresentativeSequence ℝ} {t : 𝓡}
  {Y : RepresentativeSequence R3} {y : AsymptoticVector3}

-- Descent of raw compact fields to tiled in the closed cube by local equality.

lemma mimic (m : r.Model f w) : Mimics r.P f (r.tile w) := by
  intro u t Y y h hy hb
  exact ((m.slice_rep h).rep trivial hy).congr
    ((m.tile_near hb).mono fun _ k => (k _).eq_of_nhds.symm)

lemma mimic_rot (m : r.Model f w) :
    Mimics r.P (fun t => ccurl univ (f t)) (rot (r.tile w)) := by
  intro u t Y y h hy hb
  exact (((m.slice_rep h).curl isOpen_univ).rep trivial hy).congr
    ((m.tile_near hb).mono fun _ k => curl_op.congr (k _).symm)

lemma mimic_dt (m : r.Model f w) :
    Mimics r.P (fun t y => dirDerivWithin univ 1 (f · y) t) (Dt (r.tile w)) := by
  intro u t Y y h hy hb
  refine (m.dt h hy).congr ((m.tile_near hb).mono fun i k => ?_)
  exact congrArg (deriv · (u i)) (funext fun s => (k s).eq_of_nhds.symm)

lemma jacobian (m : r.Model f w) (h : r.During u t) (hy : VRep Y y) (hb : r.Box Y) :
    MRep (fun i => fderiv ℝ (r.tile w i (u i)) (Y i)) (jacobianWithin univ (f t) y) :=
  ((m.slice_rep h).fderiv isOpen_univ trivial hy).congr
    ((m.tile_near hb).mono fun _ k => (k _).symm.fderiv_eq)

lemma div (m : r.Model f w) (h : r.During u t) (hy : VRep Y y) (hb : r.Box Y) :
    Represents (eval (divergence (r.tile w)) u Y) (cdiv univ (f t) y) := by
  have hv : Represents (eval (divergence w) u Y) (cdiv univ (f t) y) :=
    ((m.slice_rep h).coordDivergence isOpen_univ).repOn (mem_univ (CEu.ofVc y)) hy
  exact hv.congr ((m.tile_near hb).mono fun _ k => coordDivergence_op.congr (k _).symm)

end Model

/-!
## Comparing induced velocities

Apply BS descent to raw lifts. This suffices for tiled fields in `Inner`,
where the kernel cutoff is inactive.
-/

namespace Model

private lemma raw_curl_bound (m : r.Model f w) {u} (hu : r.DeepTime u) :
    ∃ a, Ev i, ∀ x, ‖curl (slice w u i) x‖ ≤ scalePower a i := by
  obtain ⟨B, hB, hb⟩ := (Coarse.curl (k := 0) (m.coarse 1)).tempered.bound
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp hB
  refine ⟨a, ?_⟩
  filter_upwards [hb, ha, hu] with i b a' t
  exact fun x => (b _ t x).trans ((le_abs_self _).trans a')

private lemma raw_data (m : r.Model f w) {u t} (h : r.During u t) :
    NearlyInternal.Conv.SpatialRepVec (slice w u)
      (f t) ∧ NearlyInternal.Conv.PolySupport (slice w u) ∧
    (Ev i, ContDiff ℝ 1 (slice w u i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y y hy hr
    exact (m.slice_rep h).rep (x₀ := fun i => WithLp.toLp 2 (Y i)) hy hr
  · obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp r.poly_L
    refine ⟨a, ?_⟩
    filter_upwards [m.small, ha, r.L_pos] with i s b l
    rw [Real.norm_eq_abs, abs_of_pos l] at b
    exact subset_closure.trans ((s _).trans (Metric.closedBall_subset_closedBall (by linarith)))
  · filter_upwards [m.smooth] with i g
    exact (g.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)

omit e [Scale] in
private lemma tile_local [KernelTheory] {L : ℝ} {g : R3 → R3}
    (hl : 0 < L) (hs : tsupport g ⊆ Metric.closedBall 0 (L / 50))
    {x : R3} (hx : ‖x‖ ≤ L / 5) :
    biotSavart 0 g x = biotSavart L (periodize L g) x :=
  (biotSavart_periodize hl (subset_closure.trans hs) (by linarith)).symm

omit e in
private lemma vresp {g : RepresentativeSequence (R3 → R3)}
    {k : AsymptoticVector3 → AsymptoticVector3} (h : NearlyInternal.Conv.SpatialRepVec g k)
    {Y y} (hy : VRep Y y) : VRep (fun i => g i (Y i)) (k y) :=
  h trivial hy

variable [KernelTheory] [NearlyInternal.ColKernelTheory]

lemma sound (m : r.Model f w) : Sounds r.P (fun t => NearlyInternal.cBs (f t)) (r.tile w) := by
  intro u t Y y h hy hb
  obtain ⟨g, s, c⟩ := m.raw_data h
  refine (vresp (NearlyInternal.cBs_rep g s (c.mono fun _ k => k.continuous)) hy).congr ?_
  filter_upwards [hb, r.L_pos, m.small] with i b l a
  exact tile_local l (a _) b

lemma sound_rot (m : r.Model f w) :
    Sounds r.P (fun t => NearlyInternal.cLeray (f t)) (rot (r.tile w)) := by
  intro u t Y y h hy hb
  obtain ⟨g, s, c⟩ := m.raw_data h
  refine (vresp (NearlyInternal.cLeray_rep (m.slice_rep h).regMax g s c
    (m.raw_curl_bound h.mem)) hy).congr ?_
  filter_upwards [hb, r.L_pos, m.small] with i b l a
  have q := a (u i)
  change _ = biotSavart (r.L i) (curl (periodize (r.L i) _)) _
  rw [curl_periodize l (thin_ball l) (subset_closure.trans q)]
  exact tile_local l (curl_op.tsupport_subset.trans q) b

end Model

/-! ## Descending velocities, including their gradients -/

lemma tame_H (r : Run) {u} (hu : r.DeepTime u) (Y) : TameAt (slice r.H u) Y := by
  refine tame r.loose_bound.2 r.loose_bound.1 r.loose_bound.1 (fun k => ?_)
  filter_upwards [r.seats.clear, hu] with i c ht using c.jet _ ht k _ trivial

/-- Descend synthetic velocity at each time on the *whole space*.
Used to read its gradient without restricting points. -/
lemma Model.descend [KernelTheory] (m : r.Model f w) {u} (hu : r.DeepTime u) :
    ∃ v : AsymptoticVector3 → AsymptoticVector3, SMVOn (slice (r.wind (r.tile w)) u) v univ := by
  let g := slice (r.wind (r.tile w)) u
  have ht : TameOn g (univ : Set (CEu 3)) :=
    fun Y _ _ _ => (r.tame_H hu Y).add (coarse_iff.mp
      (fun k => (m.tile_coarse k).bs) u hu Y)
  exact ht.exists_sMRepOn (Y := CEu 3)

lemma div_wind [KernelTheory] (hw : r.Cx 1 w) :
    Ev i, ∀ t ∈ (r.P i).deep, coordDivergence (r.wind w i t) = 0 := by
  filter_upwards [r.seats.clear, hw, hw.bs, r.L_pos] with i c f g l
  intro t ht
  funext y
  have h₁ := ((c.reg.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).slice t ht).smooth
  have h₂ := (g.slice t ht).smooth
  refine (coordDivergence_op.add_pi (h₁.differentiable one_ne_zero y)
    (h₂.differentiable one_ne_zero y)).trans ?_
  change coordDivergence ((r.P i).H t) y + coordDivergence (biotSavart (r.L i) (w i t)) y = 0
  rw [c.div t ht, coordDivergence_biotSavart (f.slice t ht).smooth (.inl l), Pi.zero_apply, add_zero]

variable {b : Flow}

/-- Identification on supports. Ambient matches on-zone; BS matches inside. -/
lemma align [KernelTheory] [NearlyInternal.ColKernelTheory] (m : r.Model r.F.w w)
    (p : r.Model f b) {u t} (h : r.During u t) {v}
    (hv : SMVOn (slice (r.wind (r.tile w)) u) v univ) :
    EqOn v (r.S.v r.F t) (tsupport (f t)) := by
  intro y hy
  obtain ⟨Y, hY⟩ := VRep.exists_rep y
  have ht := r.during_mem h
  exact (hv.rep trivial hY).eq
    ((r.seats.ambient h hY (interior_subset (p.near t ht hy))).add
      (m.sound h hY (p.inner ht hY hy)))

section
omit e
variable {g v v' : AsymptoticVector3 → AsymptoticVector3}

-- Only need alignment on closed support to read off the equations.
-- * Advection vanishes anyway off closed support.
-- * For stretching we only need the velocity derivative where
--   the advected field is nonzero, hence on an open set of coincidence.
lemma aligned_adv (h : EqOn v v' (tsupport g)) (y) :
    dirDerivWithin univ (v y) g y = dirDerivWithin univ (v' y) g y := by
  by_cases hy : y ∈ tsupport g
  · rw [h hy]
  have hz v := cds_zero_near (notMem_tsupport_iff_eventuallyEq.mp hy) [v]
  exact (hz _).trans (hz _).symm

lemma aligned_stretch (h : EqOn v v' (tsupport g)) (hg : Continuous g) (y) :
    dirDerivWithin univ (g y) v y = dirDerivWithin univ (g y) v' y ∧
      (jacobianWithin univ v y)ᵀ *ᵥ g y = (jacobianWithin univ v' y)ᵀ *ᵥ g y := by
  rw [← jacobianWithin_mulVec, ← jacobianWithin_mulVec]
  by_cases he : g y = 0
  · simp only [he, Matrix.mulVec_zero, and_self]
  have hm : jacobianWithin univ v y = jacobianWithin univ v' y :=
    jacobianWithin_congr ((hg.continuousAt.eventually_ne he).mono fun _ hz => h (subset_closure hz))
  exact hm.symm ▸ ⟨rfl, rfl⟩

end

/-! ## Material derivatives -/

def material (B : (R3 → R3) → (R3 → R3) → R3 → R3) (v w : Flow) : Flow :=
  fun i t x => Dt w i t x + B (v i t) (w i t) x

namespace Model

lemma equation (m : r.Model f w) (v : Flow) (B) :
    Ev i, TransportEquation B 0 (v i) (material B v (r.tile w) i) (r.tile w i) (r.P i).deep := by
  filter_upwards [m.tile_smooth] with i sm
  intro x
  have h : Differentiable ℝ (r.tile w i · x) :=
    (sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide)
  refine ⟨h.continuous.continuousOn, fun t _ => ?_⟩
  beta_reduce
  rw [material, Pi.zero_apply, zero_smul, sub_add_eq_add_sub, zero_add, add_sub_cancel_right]
  exact (h t).hasDerivAt.hasDerivWithinAt

variable [KernelTheory] [NearlyInternal.ColKernelTheory]

/-- Both Lie transports descend, in nominal variables (vorticity
formula uses solenoidality on the real side only). -/
lemma transfer (m : r.Model r.F.w w) (p : r.Model f b)
    {u t Y y} (h : r.During u t) (hy : VRep Y y) (hb : r.Box Y) :
    let V := r.wind (r.tile w)
    let v := r.S.v r.F t
    let dt := dirDerivWithin univ 1 (f · y) t + dirDerivWithin univ (v y) (f t) y
    VRep (eval (material lieTwo V (r.tile b)) u Y) (dt - dirDerivWithin univ (f t y) v y) ∧
    VRep (eval (material lieOne V (r.tile b)) u Y) (dt + (jacobianWithin univ v y)ᵀ *ᵥ f t y) := by
  obtain ⟨v', hv⟩ := m.descend h.mem
  have ha := align m p h hv
  have cont := continuousOn_univ.mp (p.slice_rep h).regMax.continuousOn
  obtain ⟨eq, eq'⟩ := aligned_stretch ha cont y
  have B := hv.fderiv isOpen_univ trivial hy
  have R := p.mimic h hy hb
  dsimp only
  rw [← aligned_adv ha, ← eq, ← eq', ← jacobianWithin_mulVec, ← jacobianWithin_mulVec]
  have dt := (p.mimic_dt h hy hb).add ((p.jacobian h hy hb).apply (hv.rep trivial hy))
  constructor
  · refine (dt.sub (B.apply R)).congr ?_
    filter_upwards [div_wind m.cx.order, h.mem] with i div t
    unfold eval
    rw [material, lieTwo_of_coordDivergence_zero (congrFun (div _ t) _),
      lieBracket, advect_eq_fderiv, advect_eq_fderiv, ← add_sub_assoc]
  · refine (dt.add (B.transp.apply R)).congr (holds_of_all fun i => ?_)
    unfold eval
    rw [material, lieOne, advect_eq_fderiv, jacobian_eq_fderiv, ← add_assoc]

/-- The tiled vorticity solves the equation up to rapid error. -/
lemma base_eq (m : r.Model r.F.w w) :
    ∃ g, r.Tiny g ∧ Ev i, VorticityEquation 0 (r.wind (r.tile w) i) (g i)
      (r.tile w i) (r.P i).deep := by
  refine ⟨_, ?_, m.equation _ lieTwo⟩
  apply tiny_of_per
  · intro u hu
    filter_upwards [r.tile_dt_per w u, (r.cx_wind m.cx.order).per hu, r.tile_per w u]
      with i d v p
    exact d.add (IsPer.bil v p .lieTwo)
  · intro u t Y y h hy hb
    exact (vzero (m.transfer m h hy hb).1).mp
      (sub_eq_zero.mpr (r.burns.eqn t (r.during_mem h) y))

/-- The feedback force (projected spark crossed with vorticity)
descends correctly even out past locality, thanks to the vorticity factor. -/
lemma drive (m : r.Model r.F.w w) (p : r.Model f b) :
    Mimics r.P (fun t y => crossProduct (NearlyInternal.cLeray (f t) y) (r.F.w t y))
      (crossF (r.proj (r.tile b)) (r.tile w)) := by
  intro u t Y y h hy hb
  have bw := m.mimic h hy hb
  by_cases hn : r.F.w t y = 0
  · have g : r.Coarse 0 (r.proj (r.tile b)) := (p.tile_coarse 1).curl.bs
    obtain ⟨v, hv⟩ := VRep.of_poly (g.tempered h.mem Y)
    have v' := hv.cross bw
    beta_reduce
    rw [hn, LinearMap.map_zero] at v' ⊢
    exact v'
  exact (p.sound_rot h hy (m.inner (r.during_mem h) hy (subset_closure hn))).cross bw

/-- The tiled impulse solves the equation up to rapid error. -/
lemma spark_eq (m : r.Model r.F.w w) {K : Spark} (p : r.Model K.π b)
    (hk : Lights r.S r.F K) :
    ∃ g, r.Tiny (g - crossF (r.proj (r.tile b)) (r.tile w)) ∧
      Ev i, Impulses 0 (r.wind (r.tile w) i) (g i)
        (r.tile b i) (r.P i).deep := by
  refine ⟨_, ?_, p.equation _ lieOne⟩
  apply tiny_of_per
  · intro u hu
    have pr : r.Cx 1 (r.proj (r.tile b)) := (Cx.curl (k := 1) p.cx.order).bs
    filter_upwards [r.tile_dt_per b u, (r.cx_wind m.cx.order).per hu,
      r.tile_per b u, pr.per hu, r.tile_per w u] with i d v q proj w
    exact (d.add (IsPer.bil v q .lieOne)).sub (proj.comp₂ w cross)
  · intro u t Y y h hy hb
    exact (vzero ((m.transfer p h hy hb).2.sub (m.drive p h hy hb))).mp
      (sub_eq_zero.mpr (hk.eqn t (r.during_mem h) y))

end Model

/-- The tiled vorticity has at most a rapid divergence defect. -/
lemma Model.div_tiny (m : r.Model r.F.w w) :
    r.Tiny (divergence (r.tile w)) := by
  apply tiny_of_per (fun s _ => (r.tile_per w s).mono fun _ h => h.coordDivergence)
  intro s t Y y h hy hb
  exact (m.div h hy hb).zero_iff.mp (congrFun (r.burns.div t (r.during_mem h)) y)

end Run
end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes

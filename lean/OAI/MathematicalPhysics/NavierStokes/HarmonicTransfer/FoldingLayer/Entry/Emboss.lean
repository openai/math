module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.GearingUpForEntryConstruction
public import OAI.Analysis.AsymptoticField.Step

/-!
# Broadening the film

Moving outward through the vacuum edge collars:

* Increase the density by adding a "ladder" to the area offset:
  its derivative ramps smoothly up over a step.
* Thus we reach a broad regime. Here we can afford to turn off
  the original offset, leaving only the ladder part.

Keeping the cheap density estimates through the broadening requires
jet bounds on the rung *relative* to its value; we use a smooth step,
which has this property (`cramp.jetNorm_rel`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

namespace Press

variable [Scale] [Params]

def step := toll / 3

theorem step_pos : 0 < step := div_pos toll_pos (by norm_num)

theorem norm_step : ‖step‖ = ‖toll‖ := by rw [step, norm_div, norm_ofNat_col, div_one]

/-- Outward-facing cutoffs for an interval with a one-step border. -/
def rim (a b q : 𝓡) := cramp (-a) step (-q) + cramp b step q

private theorem ramp_flat {a q} (h : q ≤ a) :
    cramp a step =ᶠ[𝓝 q] fun _ => 0 :=
  ((continuousAt_id.sub continuousAt_const).div_const step).eventually
    (flat_cstep_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) step_pos.le))

private theorem rim_flat {a b q} (h : q ∈ Icc a b) :
    rim a b =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [continuousAt_id.neg.eventually (ramp_flat (neg_le_neg h.1)),
    ramp_flat h.2] with x l r
  change cramp _ _ (-x) = 0 at l
  rw [rim, l, r, add_zero]

private theorem rim_nonneg (a b q) : 0 ≤ rim a b q :=
  add_nonneg (cstep_nonneg _) (cstep_nonneg _)

private theorem rim_far {a b q} (h : a ≤ b) (hq : q ∉ Icc (a - step) (b + step)) :
    rim a b q = 1 := by
  unfold rim
  rcases not_and_or.mp hq with l | r
  · have l := (lt_of_not_ge l).le
    rw [cramp.right step_pos (by linear_combination l),
      cramp.left step_pos (l.trans ((sub_le_self _ step_pos.le).trans h)), add_zero]
  · have r := (lt_of_not_ge r).le
    rw [cramp.right step_pos r,
      cramp.left step_pos (neg_le_neg (h.trans ((le_add_of_nonneg_right step_pos.le).trans r))),
      zero_add]

private theorem rim_bound (a b q) : ‖rim a b q‖ ≤ 1 := by
  have f (a q) : ‖cramp a step q‖ ≤ 1 := (cjet_cstep _).norm
  rw [rim]
  trop [f (-a) (-q), f b q]

private theorem rim_regular (a b) : Regular (rim a b) :=
  ((cramp.reg _ _).after RegularOn.id.neg).add (cramp.reg _ _)

private theorem rim_jet (a b q) : JetBound (costs ‖toll‖) (rim a b) q ‖rim a b q‖ := by
  have i : PositiveOrderJetBound (costs ‖toll‖) (fun x => -x) q (costs ‖toll‖) :=
    (PositiveOrderJetBound.id (show ‖(0 : 𝓡)‖ ≤ ‖toll‖ by trop []) Subset.rfl).neg (by simp [costs])
  exact ((cramp.jetNorm_rel norm_step.ge).comp i).rel_add
    (cramp.jetNorm_rel norm_step.ge) (cstep_nonneg _) (cstep_nonneg _)

variable [Setting]

abbrev core := Icc 0 film.L

/-- Beyond this second interval we have room to taper things. -/
def narrow := Icc (0 - step) (film.L + step)

/-- A closed q-interval sufficient to cover the nontrivial fields. -/
def spine := Icc ((0 - step) - step) ((film.L + step) + step)

omit [Setting] in
private theorem grow (a b : 𝓡) : Icc a b ⊆ Icc (a - step) (b + step) :=
  Icc_subset_Icc (sub_le_self _ step_pos.le) (le_add_of_nonneg_right step_pos.le)

theorem core_narrow : core ⊆ narrow := grow _ _

theorem core_sub : core ⊆ spine := core_narrow.trans (grow ..)

theorem spine_sub : spine ⊆ film.openQ := by
  apply Icc_subset_Ioo
  all_goals rw [step]; linear_combination toll_pos / 3

/-- Ladder speed. -/
def stroke (q : 𝓡) := toll⁻¹ * rim 0 film.L q
/-- Accumulated broadening, anchored to zero on the core. -/
def ladder (q : 𝓡) := intervalIntegral 0 q stroke

/-- Taper after narrow zone; used also to blend slope back into background. -/
def mask (q : 𝓡) := 1 - rim (0 - step) (film.L + step) q

/-- Turn on at upper end only. -/
def topcoat := cramp (film.L + step) step

theorem stroke_regular : Regular stroke :=
  (RegularOn.const _).mul (rim_regular _ _)

theorem stroke_jet (q) : JetBound (costs ‖toll‖) stroke q ‖stroke q‖ :=
  (JetBound.const _).rel_mul (rim_jet ..)

theorem stroke_nonneg (q) : 0 ≤ stroke q :=
  mul_nonneg (inv_nonneg.mpr toll_pos.le) (rim_nonneg ..)

theorem stroke_bound (q) : ‖stroke q‖ ≤ ‖toll‖⁻¹ := by
  rw [stroke, norm_mul, norm_inv]
  exact mul_le_of_le_one_right (by positivity) (rim_bound ..)

theorem stroke_flat {q} (h : q ∈ core) : stroke =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [rim_flat h] with y hy
  rw [stroke, hy, mul_zero]

theorem ladder_regular : Regular ladder := regular_intervalIntegral_right stroke_regular _

theorem ladder_deriv (q) : deriv ladder q = stroke q :=
  (hasDerivAt_intervalIntegral stroke_regular.ni ..).deriv

theorem ladder_core {q} (h : q ∈ core) : ladder q = 0 :=
  intervalIntegral_eq_zero_of_uIcc fun _ hy => (stroke_flat ((ordConnected_Icc.uIcc_subset
    ⟨le_rfl, h.1.trans h.2⟩ h) hy)).self_of_nhds

theorem mask_regular : Regular mask :=
  (RegularOn.const _).sub (rim_regular _ _)

theorem mask_jet (q) : JetBound (costs ‖toll‖) mask q 1 :=
  ((JetBound.const _).sub (rim_jet ..)).mono (max_le (norm_one.le) (rim_bound ..))

theorem mask_flat {q} (h : q ∈ narrow) : mask =ᶠ[𝓝 q] fun _ => 1 := by
  filter_upwards [rim_flat h] with y hy
  rw [mask, hy, sub_zero]

theorem topcoat_regular : Regular topcoat := cramp.reg _ _

theorem topcoat_jet (q) : JetBound (costs ‖toll‖) topcoat q 1 := cramp.jetNorm norm_step.ge

theorem topcoat_flat {q} (h : q ≤ film.L + step) : topcoat =ᶠ[𝓝 q] fun _ => 0 :=
  ramp_flat h

theorem topcoat_far {q} (h : film.L + step + step < q) : topcoat =ᶠ[𝓝 q] fun _ => 1 := by
  filter_upwards [lt_mem_nhds h] with y hy
  exact cramp.right step_pos hy.le

section
variable [MovingLoop] [MovingLoop.Wind] [Rich]

theorem ladder_bound {q} (h : q ∈ film.openQ) : ‖ladder q‖ ≤ 1 := by
  obtain ⟨x, hx, hxq⟩ := Band.collar length_nonneg h
  have r a b : NearlyInternalOn stroke (uIcc a b) := stroke_regular.ni.onSet
  have z : intervalIntegral 0 x stroke = 0 := ladder_core hx
  rw [ladder, ← intervalIntegral_add_adjacent (r 0 x) (r x q), z, zero_add]
  exact (norm_intervalIntegral_le (r ..) (fun _ _ => stroke_bound _)).trans (by trop [hxq])

theorem mask_far {q} (h : q ∉ spine) : mask q = 0 := by
  have l := core_narrow (show 0 ∈ core from ⟨le_rfl, length_nonneg⟩)
  rw [mask, rim_far (l.1.trans l.2) h, sub_self]

theorem stroke_far {q} (h : q ∉ narrow) : stroke q = toll⁻¹ := by
  rw [stroke, rim_far length_nonneg h, mul_one]

end

theorem core_mem {x : Plane} (h : x.2 ∈ core) : x ∈ film.dom := ⟨trivial, interval_sub h⟩

variable [MovingLoop]

omit [Params] [Setting] in
theorem gi_regular : Regular (fun x => (gg x)⁻¹) := regular_g.inv (fun _ _ => g_ne _)

omit [Setting] in
theorem film_id (p : Plane) :
    PositiveOrderJetBound (filmCap p.1) (fun x => x) p (filmCap p.1) :=
  .id ⟨zero_cap1 _, norm_zero.trans_le (norm_nonneg _)⟩ Subset.rfl

omit [Setting] in
theorem gi_fine (p) : Fine p (fun x => (gg x.1)⁻¹) ‖(gg p.1)⁻¹‖ := by
  rw [norm_inv]
  exact ((jet_g _).inv (g_ne _) le_rfl).comp (film_id p).fst

theorem ladder_fine [MovingLoop.Wind] [Rich] {p} (h : p ∈ film.dom) :
    Fine p (fun y => ladder y.2) 1 :=
  (JetBound.of_deriv ladder_regular.atPoint (stroke_jet p.2)
    (.of_forall (fun _ => hasDerivAt_intervalIntegral stroke_regular.ni ..)) (ladder_bound h.2)
    (fun v (hv : ‖v‖ ≤ ‖toll‖) => by trop [hv, stroke_bound p.2])).comp (film_id p).snd

theorem mask_fine (p) : Fine p (fun y => mask y.2) 1 :=
  (mask_jet _).comp (film_id p).snd

theorem topcoat_fine (p) : Fine p (fun y => topcoat y.2) 1 :=
  (topcoat_jet _).comp (film_id p).snd

omit [Setting] [MovingLoop] [Params] in
theorem deriv_flat {f : 𝓡 → 𝓡} {q c} (e : f =ᶠ[𝓝 q] fun _ => c) :
    deriv f =ᶠ[𝓝 q] fun _ => 0 := by simpa using e.deriv

end Press

/-! ## Broadening the film

Push both ends outwards; after it has lots of room, turn off the
original offset. The relative stroke estimates above will give cheap fees even
where densities transition through many scales.
-/

open Press
section
variable [Scale] [Setting] [Params]

abbrev strip := film.dom

theorem strip_open : OpenRep strip := open_dom _

theorem strip_nhds {p} (hp : p ∈ strip) : strip ∈ 𝓝 p := dom_nhds hp

theorem strip_add {p} (hp : p ∈ strip) (k) : p + (k, 0) ∈ strip :=
  ⟨trivial, by simpa using hp.2⟩

variable [MovingLoop]

/-- Amount of broadening. -/
def spare (p : Plane) := ns (-0.02) * (gg p.1)⁻¹

omit [Setting] [Params] in
theorem spare_pos (p) : 0 < spare p := mul_pos (cpowN_pos _) (inv_pos.mpr (g_pos _))

omit [Setting] [Params] in
theorem spare_norm (p) : ‖spare p‖ = readout p.1 (-0.02) :=
  by rw [spare, readout, norm_mul, norm_inv, norm_cpowN, div_eq_mul_inv]

omit [Setting] in
theorem spare_fine (p) : Fine p spare ‖spare p‖ :=
  (JetBound.const _).rel_mul (gi_fine p)

attribute [local trop_rule] spare_norm

/-- Common broadening term added to the tapered offset. -/
def broad (p : Plane) := spare p * ladder p.2

/-- Through derivative of broadening. -/
def rung (p : Plane) := spare p * stroke p.2

theorem broad_regular : Regular broad :=
  ((RegularOn.const _).mul (gi_regular.after RegularOn.id.fst)).mul
    (ladder_regular.after RegularOn.id.snd)

theorem rung_deriv (p) : HasRegularDerivAlongAt p dy broad (rung p) := by
  have x : HasRegularDerivAlongAt p dy spare 0 :=
    ((HasRegularDerivAlongAt.const _).mul
      ((HasRegularDerivAlongAt.id.fst (v := dy) (x := p)).after _ gi_regular.atPoint)).of_eq
      (by simp [dirDerivWithin_univ])
  have y : HasRegularDerivAlongAt p dy (fun p => ladder p.2) (deriv ladder p.2) := by
    rw [deriv_as_dirDerivWithin]
    exact HasRegularDerivAlongAt.id.snd.after _ ladder_regular.atPoint
  exact (x.mul y).of_eq (by simp [rung, ladder_deriv])

theorem rung_nonneg (p) : 0 ≤ rung p := mul_nonneg (spare_pos p).le (stroke_nonneg _)

omit [Setting] in
theorem toll_dy (x) : toll • dy ∈ filmCap x := by simp [filmCap]

omit [Setting] in
theorem fine_dq {f : Plane → 𝓡} {p A} (h : Fine p f A) :
    Fine p (dq f) (A / ‖toll‖) :=
  h.dirDerivWithin_of_smul_mem toll_ne (toll_dy _)

omit [MovingLoop] in
theorem topcoat_cdat (p : Plane) :
    HasRegularDerivAlongAt p dy (fun x => topcoat x.2) (deriv topcoat p.2) := by
  rw [deriv_as_dirDerivWithin]
  exact HasRegularDerivAlongAt.id.snd.after _ topcoat_regular.atPoint

theorem topcoat_deriv (p) :
    Fine p (fun y => deriv topcoat y.2) ‖toll‖⁻¹ := by
  refine ((fine_dq (topcoat_fine p)).mono (one_div _).le).congr ?_
  exact .of_forall fun y => (topcoat_cdat y).eqn.symm

namespace Swatch
variable (s : Swatch)

/-- Original offset relative to center. -/
def inside (p : Plane) := s.y p - film.center p.1
/-- After tapering. -/
def masked (p : Plane) := mask p.2 * s.inside p

/-- Area offset relative to center, with broadening. -/
def out (p : Plane) := broad p + s.masked p

/-- Density with broadening. -/
def rise := dq s.out

def label (p : Plane) := (p.1, s.out p)

theorem out_far {p} [MovingLoop.Wind] [Rich] (h : p.2 ∉ spine) : s.out p = broad p := by
  rw [out, masked, mask_far h, zero_mul, add_zero]

omit [MovingLoop] in
theorem masked_narrow {p : Plane} (h : p.2 ∈ narrow) :
    s.masked =ᶠ[𝓝 p] s.inside := by
  filter_upwards [continuous_snd.continuousAt.eventually (mask_flat h)] with y hy
  change mask y.2 = 1 at hy
  rw [masked, hy, one_mul]

theorem out_core {p : Plane} (h : p.2 ∈ core) : s.out p = s.inside p := by
  rw [out, broad, ladder_core h, (s.masked_narrow (core_narrow h)).self_of_nhds]
  simp

end Swatch
namespace Band.OK

variable [MovingLoop.Wind] [Rich]
variable {s : Swatch}

theorem inside_reg (hs : film.OK s) : RegularOn s.inside strip :=
  hs.reg_y.sub (regular_center.after RegularOn.id.fst)

theorem masked_reg (hs : film.OK s) : RegularOn s.masked strip :=
  (mask_regular.after RegularOn.id.snd).mul hs.inside_reg

theorem out_reg (hs : film.OK s) : RegularOn s.out strip :=
  broad_regular.onSet.add hs.masked_reg

theorem rise_reg (hs : film.OK s) : RegularOn s.rise strip :=
  hs.out_reg.cds_univ strip_open.isOpen [dy]

theorem rise_eq (hs : film.OK s) {p} (hp : p ∈ strip) :
    s.rise p = rung p + dq s.masked p :=
  ((rung_deriv p).add ((hs.masked_reg.regAt (strip_nhds hp)).cdat dy)).eqn

theorem inside_deriv (hs : film.OK s) {p} (hp : p ∈ strip) :
    dq s.inside p = s.D p :=
  (((hs.reg_y.regAt (strip_nhds hp)).cdat dy).sub
    (HasRegularDerivAlongAt.id.fst.after _ regular_center.atPoint)).eqn.trans
    (by simp [dirDerivWithin_univ, Swatch.D, dq])

theorem narrow_mask (hs : film.OK s) {p} (hp : p ∈ strip) (l : p.2 ∈ narrow) :
    dq s.masked =ᶠ[𝓝 p] s.D := by
  filter_upwards [strip_nhds hp, eventually_eventually_nhds.mpr (s.masked_narrow l)] with y hy ey
  exact (dirDerivWithin_congr_near ey dy).trans (hs.inside_deriv hy)

theorem rise_narrow (hs : film.OK s) {p} (hp : p ∈ strip) (l : p.2 ∈ narrow) :
    s.rise p = rung p + s.D p := by
  rw [hs.rise_eq hp, (hs.narrow_mask hp l).self_of_nhds]

theorem rise_core (hs : film.OK s) {p : Plane} (h : p.2 ∈ core) :
    s.rise p = s.D p := by
  rw [hs.rise_narrow (core_mem h) (core_narrow h), rung,
    (stroke_flat h).self_of_nhds, mul_zero, zero_add]

theorem narrow_norm (hs : film.OK s) {p} (hp : p ∈ strip) (l : p.2 ∈ narrow) :
    ‖s.rise p‖ = max ‖rung p‖ ‖s.D p‖ := by
  rw [hs.rise_narrow hp l, norm_add_of_nonneg (rung_nonneg p) (hs.D_pos _ hp).le]

omit [MovingLoop.Wind] [Rich] in
theorem masked_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p s.masked (readout p.1 (-2.9)) :=
  ((mask_fine p).mul (hs.jet_y _ hp)).mono (one_mul _).le

omit [MovingLoop.Wind] [Rich] in
theorem mask_bound (hs : film.OK s) {p} (hp : p ∈ strip) :
    ‖dq s.masked p‖ ≤ readout p.1 (-2.9) / ‖toll‖ :=
  (fine_dq (hs.masked_fine hp)).norm

theorem out_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p s.out ‖spare p‖ :=
  (((spare_fine p).mul (ladder_fine hp)).add (hs.masked_fine hp)).mono (by trop [])

theorem out_thin (hs : film.OK s) {p} (hp : p ∈ strip) :
    s.label p ∈ thin :=
  (hs.out_fine hp).norm.trans_lt (by change _ < reach p.1; trop [g_low p.1])

private theorem wide_rung {p : Plane} (w : p.2 ∉ narrow) : ‖rung p‖ = ‖spare p‖ / ‖toll‖ := by
  rw [rung, stroke_far w, norm_mul, norm_inv, div_eq_mul_inv]

private theorem wide_near (hs : film.OK s) {p} (hp : p ∈ strip) (w : p.2 ∉ narrow) :
    ‖s.rise p - rung p‖ < ‖rung p‖ := by
  rw [hs.rise_eq hp, add_sub_cancel_left, wide_rung w]
  trop [hs.mask_bound hp, g_low p.1]

theorem rise_wide (hs : film.OK s) {p} (hp : p ∈ strip) (w : p.2 ∉ narrow) :
    ‖s.rise p‖ = ‖spare p‖ / ‖toll‖ :=
  (um_eq_of_near (hs.wide_near hp w)).trans (wide_rung w)

theorem rise_pos (hs : film.OK s) {p} (hp : p ∈ strip) : 0 < s.rise p := by
  by_cases k : p.2 ∈ narrow
  · rw [hs.rise_narrow hp k]
    exact add_pos_of_nonneg_of_pos (rung_nonneg p) (hs.D_pos _ hp)
  · exact col_pos (rung_nonneg p) (hs.wide_near hp k)

theorem rise_ne (hs : film.OK s) {p} (hp : p ∈ strip) : s.rise p ≠ 0 :=
  (hs.rise_pos hp).ne'

theorem rise_low [FarApart] [MovingLoop.Room] (hs : film.OK s) {p} (hp : p ∈ strip) :
    ‖toll‖ ≤ ‖s.rise p‖ := by
  by_cases k : p.2 ∈ narrow
  · rw [hs.narrow_norm hp k]
    exact le_max_of_le_right (hs.D_low _ hp)
  · rw [hs.rise_wide hp k]
    trop [g_low p.1, g_high p.1]

theorem rise_diff [Tour] (hs : film.OK s) {p} (hp : p ∈ strip) :
    ‖s.rise p - film.ref.rise p‖ ≤ σ * ‖film.ref.rise p‖ := by
  by_cases k : p.2 ∈ narrow
  · rw [ref_ok.narrow_norm hp k, hs.rise_narrow hp k, ref_ok.rise_narrow hp k,
      add_sub_add_left_eq_sub]
    trop [hs.D_diff _ hp, Rich.σ_high, Tour.σ_low]
  · rw [ref_ok.rise_wide hp k, hs.rise_eq hp, ref_ok.rise_eq hp, add_sub_add_left_eq_sub]
    trop [hs.mask_bound hp, ref_ok.mask_bound hp, Tour.σ_low]

theorem rise_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p s.rise ‖s.rise p‖ := by
  by_cases k : p.2 ∈ narrow
  · have a := (spare_fine p).mul ((stroke_jet _).comp (film_id p).snd)
    rw [hs.narrow_norm hp k, rung, norm_mul]
    refine (a.add (hs.jet_D p hp)).congr ?_
    filter_upwards [strip_nhds hp, hs.narrow_mask hp k] with y hy e
    exact (hs.rise_eq hy).trans (congrArg _ e)
  · rw [hs.rise_wide hp k]
    exact fine_dq (hs.out_fine hp)

/-! ### Reading through label-to-canal coordinates -/

theorem label_reg (hs : film.OK s) : RegularOn s.label strip :=
  RegularOn.id.fst.prod hs.out_reg

theorem label_inj (hs : film.OK s) : InjOn s.label strip := by
  rintro ⟨x, a⟩ ha ⟨y, b⟩ hb h
  obtain ⟨rfl, e⟩ := Prod.mk.inj h
  have m : MapsTo (fun q => (x, q)) (uIcc b a) strip :=
    fun _ h => ⟨trivial, ordConnected_Ioo.uIcc_subset hb.2 ha.2 h⟩
  have r := hs.out_reg.comp ((RegularOn.const x).prod RegularOn.id) m
  obtain ⟨q, h, z⟩ := r.ni.mvt (f' := fun q => s.rise (x, q)) fun _ h =>
    hasDerivAt_dirDerivWithin_right (hs.out_reg.regAt (strip_nhds (m h))).diff
  exact Prod.ext rfl (sub_eq_zero.mp
    ((mul_eq_zero.mp (z.symm.trans (sub_eq_zero.mpr e))).resolve_left (hs.rise_ne (m h))))

theorem dlabel (hs : film.OK s) {p} (hp : p ∈ strip) (v) :
    HasRegularDerivAlongAt p v s.label (v.1, dirDerivWithin univ v s.out p) :=
  HasRegularDerivAlongAt.id.fst.prod ((hs.out_reg.regAt (strip_nhds hp)).cdat v)

theorem jac_label (hs : film.OK s) {p} (hp : p ∈ strip) :
    jac s.label p = s.rise p := by
  rw [jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ, (hs.dlabel hp _).eqn, (hs.dlabel hp _).eqn]
  simp [wedge, Swatch.rise, dq]

theorem label_map (hs : film.OK s) {p} (hp : p ∈ strip) :
    PositiveOrderJetBound (filmCap p.1) s.label p (cap2 p.1) :=
  (film_id p).fst.prod ((hs.out_fine hp).mono (by trop [g_low p.1])).map

end Band.OK

end

/-! ### Periodicity along the strip -/

variable [Scale]

theorem dirDerivWithin_slide {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {f : X → Y} {p b c}
    (h : ∀ᶠ x in 𝓝 p, f (x + b) = f x + c) (v) :
    dirDerivWithin univ v f (p + b) = dirDerivWithin univ v f p := by
  have e : fderiv 𝓡 (fun x => f (x + b)) p = fderiv 𝓡 (fun x => f x + c) p :=
    EventuallyEq.fderiv_eq h
  rw [fderiv_comp_add_right, fderiv_add_const] at e
  rw [dirDerivWithin_univ, e, dirDerivWithin_univ]

variable [Params] [Setting]

def Loops {Y : Type} (f : Plane → Y) :=
  ∀ ⦃k⦄, k ∈ cInt → ∀ ⦃p⦄, p ∈ strip → f (p + (k, 0)) = f p

theorem loops_of {f} (hf : film.periodic f) (r : RegularOn f strip) : Loops f := by
  rintro k hk ⟨x, y⟩ h
  rw [Prod.mk_add_mk, add_zero]
  have m : MapsTo (fun t => (t, y)) univ strip := fun _ _ => h
  have e : Function.Periodic (fun t => f (t, y)) 1 := fun t => by
    simpa only [Prod.mk_add_mk, add_zero] using hf (t, y) h
  exact periodic_cInt_one (r.comp (RegularOn.id.prod (RegularOn.const _)) m).ni e hk x

theorem Loops.cd {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : Plane → Y} (h : Loops f) (v) : Loops (dirDerivWithin univ v f) :=
  fun _ hk _ hp => dirDerivWithin_slide (c := 0) (Eventually.mono (strip_nhds hp)
    (fun _ hy => by rw [h hk hy, add_zero])) v

variable [MovingLoop] [MovingLoop.Wind] [Rich]

namespace Band.OK
variable {s : Swatch}

theorem masked_loops (hs : film.OK s) : Loops s.masked := by
  intro k hk p hp
  rw [Swatch.masked, Swatch.inside, loops_of hs.per_y hs.reg_y hk hp]
  simp [Swatch.masked, Swatch.inside, period_center hk p.1]

theorem out_loops (hs : film.OK s) : Loops s.out := by
  intro k hk p hp
  rw [Swatch.out, broad, spare, hs.masked_loops hk hp]
  simp [Swatch.out, broad, spare, period_g hk p.1]

theorem rise_loops (hs : film.OK s) : Loops s.rise := hs.out_loops.cd dy

theorem label_slide (hs : film.OK s) {k} (hk : k ∈ cInt) {p} (hp : p ∈ strip) :
    s.label (p + (k, 0)) = s.label p + (k, 0) := by
  simp [Swatch.label, hs.out_loops hk hp]

end Band.OK
end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes

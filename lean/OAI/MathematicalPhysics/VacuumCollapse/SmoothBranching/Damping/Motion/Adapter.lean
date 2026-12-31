module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Motion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From chamber rates to physical rates

A negative half-ray has a tail in one of two chambers. In either,
the motion there can be expressed by chamber rays, with the clock
maintaining equality with chamber time increments. Thus we compare
the frequency changes, as well as projective derivatives in appropriate
frames. Changes of frames at the endpoints have bounded cost under window compactness:
the costs are invariant under simultaneous dyadic shifts of state
and metric; thus one can recenter at the data in question.

Via the block/ray criterion this proves uniform strict long-time
estimates in physical variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

open Driver Cyl Timer Ultra Real _root_.Set _root_.Filter Function
open Bichar hiding shift
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff _root_.Matrix
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Passage to physical coordinates -/

abbrev ChPt := ℝ × Bichar.Phase

def loc (y : ChPt) := tx y.1 y.2.1

def decode (g : Fabric) (b : Bool) (y : ChPt) : Pt :=
  (place (chamber b) (loc y),
    (atlas (chamber b)).push (back (chamber b) g) (loc y) y.2.2)

def coreCond (b : Bool) (y : ChPt) : Prop := y.2.1 ∈ core b ∧ y.2.2 ≠ 0

variable {g : Fabric} {b : Bool} {p : ℕ} {x : V 4} {z : Pt} {y : ChPt}

theorem Basic.live (h : Basic g) : Live g := fun _ => h.regular

namespace Basic

variable [ChangeAPI] (h : Basic g)
include h

theorem atlas_at (hx : sp x ∈ core b) :
    (atlas (chamber b)).At (back (chamber b) g) (met g) x :=
  h.live.atlas_at x (core_face h.base hx)

theorem at_loc (hy : coreCond b y) :
    (atlas (chamber b)).At (back (chamber b) g) (met g) (loc y) :=
  h.atlas_at (by simpa only [loc, sp_tx] using hy.1)

theorem dom_ch (hy : coreCond b y) :
    y ∈ Bichar.domain (back (chamber b) g) :=
  ⟨(h.at_loc hy).source, hy.2⟩

theorem decode_dom (hy : coreCond b y) : Dom (decode g b y) :=
  ⟨place_ne _ _, (h.at_loc hy).push_ne hy.2⟩

omit [ChangeAPI] h in
private theorem tends_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {G : E → Mat 4 4} {Gi : UIdx → E → Mat 4 4} {J : E → Mat 4 4} {q : E → V 3}
    (s : ℝ) (hj : ContDiffAt ℝ 1 J x) (hg : TendsCAt 1 uf Gi G x)
    (hq : ContDiffAt ℝ 1 q x) (hs : Sliced (G x)) (hn : q x ≠ 0) :
    TendsCAt 1 uf (fun i y => sp (s • ((J y)ᵀ *ᵥ wav (Gi i y) (q y))))
      (fun y => sp (s • ((J y)ᵀ *ᵥ wav (G y) (q y)))) x :=
  have hw := (hg.prodMk hq.tendsCAt).post (cd_wav hs hn)
  (contDiffAt_const.tendsCAt.smul ((hj.tendsCAt.prodMk hw).post
    (contDiffAt_fst.matrix_transpose.matrix_mulVec contDiffAt_snd))).post contDiffAt_id.sp

private theorem tends_decode {gi : Hy Fabric} (ht : TendsCOn 2 uf (@gi) g X) (hy : coreCond b y) :
    TendsCAt 1 uf (fun _ => decode gi b) (decode g b) y := by
  have hl : ContDiffAt ℝ 1 loc y := contDiffAt_fst.tx contDiffAt_snd.fst
  have a := h.at_loc hy
  have j : ContDiffAt ℝ 1 (atlas (chamber b)).jac (loc y) := a.cd.jacmat (by decide)
  have k := tendsCOn_back (by decide) ht (chamber b) (loc y) (mem_univ _)
  exact ((a.cd.of_le (by decide)).comp _ hl).tendsCAt.prodMk (tends_entry _
    ((j.matrix_inv (jac_place_det _ _)).comp _ hl)
    (hl.tendsCAt.andThen (k.of_le (by decide))) contDiffAt_snd.snd a.source.sliced hy.2)

theorem cd_decode (hy : coreCond b y) : ContDiffAt ℝ 1 (decode g b) y :=
  (h.tends_decode (gi := g) (fun _ hx => (h.cd _ hx).tendsCAt) hy).contDiffAt

theorem decode_rescale (hy : coreCond b y) {r : ℝ} (hr : 0 < r) :
    decode g b (y.1, rescale r y.2) = scaleP r (decode g b y) :=
  Prod.ext rfl ((h.at_loc hy).push_smul hr.le _)

end Basic

def dil (b : Bool) (p : ℕ) := exp ((chamber b).sgn * shift p)
theorem dil_pos (b : Bool) (p : ℕ) : 0 < dil b p := exp_pos _

theorem echo_dil {α : Type*} {f : V 4 → α} (he : Echo p f) (b : Bool) (x : V 4) :
    f (dil b p • x) = f x := by
  cases b <;> simp only [dil, chamber, Ch.sgn, neg_mul, one_mul, ← shift_neg, exp_shift]
  · exact he.neg x
  · exact he x

def unitCore (b : Bool) : Set Phase := core b ×ˢ {p | rad p = 1}

theorem compact_unitCore (b : Bool) : IsCompact (unitCore b) :=
  (compact_core b).prod (isCompact_rad_eq 1)

theorem core_unit (hy : y.2 ∈ unitCore b) : coreCond b y :=
  ⟨hy.1, rad_pos_iff.mp ((show rad y.2.2 = 1 from hy.2).symm ▸ one_pos)⟩

theorem periodic_image {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {K : Set W} {f : ℝ × W → Z} (hp : 0 < p) (hc : IsCompact K)
    (hf : ∀ y : ℝ × W, y.2 ∈ K → ContinuousAt f y)
    (per : ∀ w ∈ K, ∀ s, f (s + shift p, w) = f (s, w)) :
    IsCompact (f '' (univ ×ˢ K)) := by
  have ht : 0 < shift p := shift_pos (by exact_mod_cast hp)
  suffices f '' (univ ×ˢ K) = f '' (Icc 0 (0 + shift p) ×ˢ K) by
    rw [this]
    exact (isCompact_Icc.prod hc).image_of_continuousOn
      (fun y hy => (hf y hy.2).continuousWithinAt)
  refine Subset.antisymm ?_ (image_mono <| prod_mono (subset_univ _) .rfl)
  rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
  have h : Periodic (fun t => f (t, w)) (shift p) := per w hw
  obtain ⟨t, hm, e⟩ := h.exists_mem_Ico ht s 0
  exact ⟨(t, w), ⟨Ico_subset_Icc_self hm, hw⟩, e.symm⟩

end
end

noncomputable section
set_option autoImplicit false

open Driver Cyl Timer Ultra Real _root_.Set _root_.Filter Function
open Bichar hiding shift
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff _root_.Matrix
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {g : Fabric} {b : Bool} {p : ℕ} {x : V 4} {z : Pt} {y : ChPt}

/-! ## Inverse coordinates -/

def Zone (b : Bool) (x : V 4) : Prop :=
  x ∈ Cyl.dom (chamber b) ∧ sp (coords (chamber b) x) ∈ core b

theorem zone_place (hx : sp x ∈ core b) : Zone b (place (chamber b) x) :=
  ⟨place_mem _ _, by rw [coords_place]; exact hx⟩

def encode (g : Fabric) (b : Bool) (z : Pt) : ChPt :=
  let x := coords (chamber b) z.1
  (x 0, sp x, (atlas (chamber b)).back (met g) x z.2)

theorem loc_encode (g : Fabric) (b : Bool) (z : Pt) :
    loc (encode g b z) = coords (chamber b) z.1 := tx_sp _

def chart (b : Bool) :=
  (atlas (chamber b)).inverse (coords (chamber b))

namespace Basic
variable [ChangeAPI] (h : Basic g)
include h

theorem encode_core (hz : Dom z) (hx : Zone b z.1) : coreCond b (encode g b z) :=
  ⟨hx.2, (h.atlas_at hx.2).back_ne hz.p⟩

theorem decode_encode (hx : Zone b z.1) : decode g b (encode g b z) = z := by
  rw [decode, loc_encode]
  exact Prod.ext (place_coords hx.1) ((h.atlas_at hx.2).push_back _)

theorem chart_at (hx : Zone b x) :
    (chart b).At (met g) (back (chamber b) g) x := by
  rw [← place_coords hx.1]
  exact (h.atlas_at hx.2).inverse
    ((contDiffAt_coords (place_mem _ _)).of_le (by decide)) (.of_forall (coords_place _))

theorem chart_push (hx : Zone b z.1) :
    (chart b).push (met g) z.1 z.2 = (encode g b z).2.2 := by
  rw [← place_coords hx.1]
  exact congrFun ((h.atlas_at hx.2).push_inverse
    ((contDiffAt_coords (place_mem _ _)).of_le (by decide)) (.of_forall (coords_place _))) _

theorem tends_encode {gi : Hy Fabric} (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (hx : Zone b z.1) :
    TendsCAt 1 uf (fun _ => encode gi b) (encode g b) z := by
  have hc := ((contDiffAt_coords hx.1).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp z contDiffAt_fst
  have a := h.atlas_at hx.2
  have j : ContDiffAt ℝ 1 (atlas (chamber b)).jac (coords (chamber b) z.1) :=
    a.cd.jacmat (by decide)
  have hm := tendsCAt_met (ht _ (place_ne (chamber b) (coords (chamber b) z.1)))
  exact ((contDiff_apply ℝ ℝ 0).contDiffAt.comp z hc).tendsCAt.prodMk
    ((contDiff_sp.contDiffAt.comp z hc).tendsCAt.prodMk
      (tends_entry _ (j.comp z hc)
        (((a.cd.of_le (by decide)).comp z hc).tendsCAt.andThen (hm.of_le (by decide)))
        contDiffAt_snd a.target.sliced hz.p))

end Basic

def hop (b : Bool) (j : ℤ) := sign b * shift j

theorem hop_exp (b : Bool) (j : ℤ) :
    exp ((chamber b).sgn * hop b j) = dya j := by
  rw [hop, ← sign, ← mul_assoc, sign_sign, one_mul, exp_shift]
  rfl

theorem encode_move (j : ℤ) (hx : z.1 ∈ Cyl.dom (chamber b)) :
    let y := encode (recenter j g) b z
    encode g b (scale (dya j) z) = (y.1 + hop b j, rescale (dya j) y.2) := by
  have ec : coords (chamber b) (dya j • z.1) =
      coords (chamber b) z.1 + tx (hop b j) 0 := by
    have q := place_shift (chamber b) (coords (chamber b) z.1) (hop b j)
    rw [place_coords hx] at q
    rw [← hop_exp b, ← q, coords_place]
  simp only [encode, scale_apply, ec]
  refine Prod.ext (by simp) (Prod.ext (by simp [sp_add]) ?_)
  simp only [atlas, Change.back, Change.jac, rescale_snd, one_smul]
  rw [place_shift, jac_place_shift, hop_exp, Matrix.transpose_smul, Matrix.smul_mulVec, sp_smul]
  rfl

theorem decode_move (g : Fabric) (j : ℤ) (b : Bool) (s : ℝ) (e : Phase) :
    decode g b (s + hop b j, e) =
      scaleP (dya j)⁻¹ (scale (dya j) (decode (recenter j g) b (s, e))) := by
  have eLoc : loc (s + hop b j, e) = loc (s, e) + tx (hop b j) 0 := by
    rw [loc, loc, ← tx_add, add_zero]
  rw [decode, decode, scale_apply, scaleP, eLoc, place_shift, hop_exp]
  let := invertibleOfNonzero (dpos j).ne'
  refine Prod.ext rfl ?_
  simp only [atlas, Change.push, Change.jac, one_smul, back_rc]
  rw [jac_place_shift, hop_exp, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (jac_place_det _ _)),
    invOf_eq_inv, Matrix.transpose_smul, Matrix.smul_mulVec, sp_smul]
  rfl

theorem hop_hit (b : Bool) (k : ℤ) : ∃ j, hop b j = shift k := by
  cases b
  · exact ⟨-k, by simp [hop]⟩
  · exact ⟨k, by simp [hop]⟩

public theorem decode_shift (he : Echo p g) (b : Bool) (s : ℝ) (e : Phase) :
    decode g b (s + shift p, e) =
      scaleP (dil b p)⁻¹ (scale (dil b p) (decode g b (s, e))) := by
  obtain ⟨j, hj⟩ := hop_hit b p
  have hd : dya j = dil b p := by rw [← hop_exp b, hj]; rfl
  have hg : recenter j g = g := by
    funext x
    change g (dya j • x) = _
    rw [hd, echo_dil he]
  rw [← hj, decode_move, hg, hd]

/-! ## Projective coordinates

The radius of physical spatial momentum is kept as a separate variable.
-/

abbrev State := ℝ × Phase × ℝ

def wrap (g : Fabric) (b : Bool) (z : Pt) : State :=
  let y := encode g b z
  (y.1, normed y.2, rad z.2)

def unwrap (g : Fabric) (b : Bool) (w : State) : Pt :=
  project w.2.2 (decode g b (w.1, w.2.1))

def fee (g : Fabric) (b : Bool) (y : ChPt) : ℝ :=
  q (decode g b y) - ell y.2.2

def bounds : Set ℝ := Icc (1 / 4) 2
def packed (b : Bool) (w : State) : Prop :=
  w.2 ∈ unitCore b ×ˢ bounds

variable {r s : ℝ} {w : State}

theorem packed.core (hw : packed b w) : coreCond b (w.1, w.2.1) :=
  core_unit hw.1

theorem packed.pos (hw : packed b w) : 0 < w.2.2 :=
  lt_of_lt_of_le (by norm_num) hw.2.1

namespace Basic

variable [ChangeAPI] (h : Basic g)
include h

theorem pack_wrap (hz : z ∈ shell) (hx : Zone b z.1) :
    packed b (wrap g b z) :=
  have e := h.encode_core (shell_dom hz) hx
  ⟨⟨e.1, rad_normed e.2⟩, hz.2⟩

theorem unwrap_dom (hw : packed b w) : Dom (unwrap g b w) :=
  (h.decode_dom hw.core).project hw.pos

theorem tends_wrap {gi : Hy Fabric} (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (hx : Zone b z.1) :
    TendsCAt 1 uf (fun _ => wrap gi b) (wrap g b) z :=
  have c := h.tends_encode ht hz hx
  c.fst.prodMk ((c.snd.post (cd_normed (h.encode_core hz hx).2)).prodMk
    ((contDiffAt_rad hz.p).comp z contDiffAt_snd).tendsCAt)

theorem tends_unwrap {gi : Hy Fabric} (ht : TendsCOn 2 uf (@gi) g X)
    (hw : packed b w) :
    TendsCAt 1 uf (fun _ => unwrap gi b) (unwrap g b) w := by
  have c := h.tends_decode ht hw.core
  have d : ContDiffAt ℝ 1 (fun w : State => (w.1, w.2.1)) w :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  exact (contDiffAt_snd.snd.tendsCAt.prodMk (d.tendsCAt.andThen c)).post
    (cd_project _ (h.decode_dom hw.core))

theorem cd_wrap (hz : Dom z) (hx : Zone b z.1) : ContDiffAt ℝ 1 (wrap g b) z :=
  (h.tends_wrap (gi := g) (fun _ hx => (h.cd _ hx).tendsCAt) hz hx).contDiffAt

theorem cd_unwrap (hw : packed b w) : ContDiffAt ℝ 1 (unwrap g b) w :=
  (h.tends_unwrap (gi := g) (fun _ hx => (h.cd _ hx).tendsCAt) hw).contDiffAt

theorem fee_normed (hy : coreCond b y) :
    fee g b (y.1, normed y.2) = fee g b y := by
  obtain ⟨a, ha, e⟩ := exists_rescale y.2
  rw [e, fee, h.decode_rescale hy ha, q_scaleP (h.decode_dom hy) ha,
    rescale_snd, Timer.ell_scale hy.2 ha, add_sub_add_left_eq_sub]
  rfl

theorem unwrap_normed (hy : coreCond b y) (r : ℝ) :
    unwrap g b (y.1, normed y.2, r) = project r (decode g b y) := by
  obtain ⟨a, ha, e⟩ := exists_rescale y.2
  rw [e, unwrap, h.decode_rescale hy ha, project_scaleP _ _ ha]

theorem unwrap_wrap (hz : Dom z) (hx : Zone b z.1) :
    unwrap g b (wrap g b z) = z := by
  rw [wrap, h.unwrap_normed (h.encode_core hz hx), h.decode_encode hx, project_self hz]

theorem fee_shift (hy : coreCond b y) (j : ℤ) :
    fee g b (y.1 + hop b j, y.2) = fee (recenter j g) b y := by
  have d := dpos j
  have m := (h.shift j).decode_dom hy
  rw [fee, decode_move, q_scaleP (m.scale d) (inv_pos.mpr d), q_scale m d,
    log_inv, neg_add_cancel_left]
  rfl

end Basic

theorem packed.zone (g : Fabric) (hw : packed b w) : Zone b (unwrap g b w).1 :=
  zone_place (x := loc (w.1, w.2.1)) (by rw [loc, sp_tx]; exact hw.core.1)

theorem unwrap_shift (j : ℤ) (b : Bool) (w : State) :
    unwrap g b (w.1 + hop b j, w.2) = scale (dya j) (unwrap (recenter j g) b w) := by
  rw [unwrap, decode_move, project_scaleP _ _ (inv_pos.mpr (dpos j))]
  rfl

theorem wrap_shift (j : ℤ) (hx : z.1 ∈ Cyl.dom (chamber b)) :
    wrap g b (scale (dya j) z) = wrap (recenter j g) b z + (hop b j, 0) := by
  simp [wrap, encode_move j hx, normed_rescale (dpos j)]
  rfl

/-! ## Uniform cost of changing frame and taking endpoint fields -/

def entrance (g : Fabric) (b : Bool) (z : Pt) : Pt →L[ℝ] State :=
  fderiv ℝ (wrap g b) z ∘L scale (rad z.1)

def exit (g : Fabric) (b : Bool) (w : State) : State →L[ℝ] Pt :=
  scale (rad (unwrap g b w).1)⁻¹ ∘L fderiv ℝ (unwrap g b) w

theorem rad_first (z : Pt) (hr : 0 < r) :
    rad (scale r z).1 = r * rad z.1 := rad_scale hr z.1

namespace Basic

variable [ChangeAPI] (h : Basic g)
include h

theorem ent_shift (hw : packed b w) (j : ℤ) :
    entrance g b (unwrap g b (w.1 + hop b j, w.2)) =
      entrance (recenter j g) b (unwrap (recenter j g) b w) := by
  let z := unwrap (recenter j g) b w
  let S := scale (dya j)
  have hw' : packed b (w.1 + hop b j, w.2) := hw
  have hx := hw.zone (recenter j g)
  have cd := h.cd_wrap (h.unwrap_dom hw') (hw'.zone g)
  rw [unwrap_shift j] at cd ⊢
  have eq : wrap g b ∘ S =ᶠ[𝓝 z] fun y => wrap (recenter j g) b y + (hop b j, 0) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      ((dom_open _).eventually_mem hx.1)] with y hy
    exact wrap_shift j hy
  have e := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (cd.differentiableAt one_ne_zero) S.differentiableAt, S.fderiv,
      fderiv_add_const] at e
  apply ContinuousLinearMap.ext; intro v
  simp only [entrance, rad_first _ (dpos j), ContinuousLinearMap.comp_apply]
  rw [scale_mul]
  exact DFunLike.congr_fun e (scale (rad z.1) v)

theorem exit_shift (hw : packed b w) (j : ℤ) :
    exit g b (w.1 + hop b j, w.2) = exit (recenter j g) b w := by
  let a : State := (hop b j, 0)
  let S := scale (dya j)
  have tr (w : State) : w + a = (w.1 + hop b j, w.2) := Prod.ext rfl (add_zero _)
  have eq : (fun w => unwrap g b (w + a)) = S ∘ unwrap (recenter j g) b := by
    ext1 w; rw [tr, unwrap_shift j]; rfl
  have cd := ((h.shift j).cd_unwrap hw).differentiableAt one_ne_zero
  apply ContinuousLinearMap.ext; intro v
  simp only [exit, unwrap_shift j, rad_first _ (dpos j)]
  rw [← tr, ← fderiv_comp_add_right, eq, fderiv_comp w S.differentiableAt cd, S.fderiv]
  simp only [S, ContinuousLinearMap.comp_apply]
  rw [← scale_mul, mul_inv_rev, inv_mul_cancel_right₀ (dpos j).ne']

end Basic

structure Guard (g : Fabric) (b : Bool) (C : ℝ) (w : State) : Prop where
  fee : |fee g b (w.1, w.2.1)| ≤ C
  ent : ‖entrance g b (unwrap g b w)‖ ≤ C
  exit : ‖exit g b w‖ ≤ C
  field : ‖Bichar.field (back (chamber b) g) (w.1, w.2.1)‖ ≤ C
  pField : ‖pField (back (chamber b) g) (w.1, w.2.1)‖ ≤ C

def sentinel (g : Fabric) (b : Bool) (w : State) :=
  let m := back (chamber b) g
  let y : ChPt := (w.1, w.2.1)
  max (max (max |fee g b y| ‖entrance g b (unwrap g b w)‖) ‖exit g b w‖)
    (max ‖Bichar.field m y‖ ‖pField m y‖)

section
variable [ChangeAPI] {gi : Hy Fabric}

theorem Basic.sentinel_shift (h : Basic g) (hw : packed b w) (j : ℤ) :
    sentinel g b (w.1 + hop b j, w.2) = sentinel (recenter j g) b w := by
  simp only [sentinel, pField]
  rw [h.ent_shift hw, h.exit_shift hw, h.fee_shift hw.core, back_rc, field_shift]
  rfl

theorem Basic.near_sentinel (h : Basic g) (ht : TendsCOn 2 uf (@gi) g X) (hw : packed b w)
    {wi : Hy State} (hn : Tendsto (@wi) uf (𝓝 w)) :
    Near (𝓝 (sentinel g b w)) (sentinel gi b wi) := by
  have d := h.unwrap_dom hw
  have un := h.tends_unwrap ht hw
  have wr := h.tends_wrap ht d (hw.zone g)
  have z := un.tendsto_apply hn
  have r := continuous_rad.continuousAt.tendsto.comp z.fst_nhds
  have ent := (continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp
    (((wr.tendsto_fderiv le_rfl).comp (tendsto_id.prodMk z)).prodMk_nhds
      (cont_scale.continuousAt.tendsto.comp r))
  have ex := (continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp
    ((cont_scale.continuousAt.tendsto.comp (r.inv₀ d.rx.ne')).prodMk_nhds
      ((un.tendsto_fderiv le_rfl).comp (tendsto_id.prodMk hn)))
  have y := hn.fst_nhds.prodMk_nhds hn.snd_nhds.fst_nhds
  have f := ((cd_q (n := 1) (h.decode_dom hw.core)).continuousAt.tendsto.comp
      ((h.tends_decode ht hw.core).tendsto_apply y)).sub
    ((contDiffAt_ell (m := 1) hw.core.2).continuousAt.tendsto.comp y.snd_nhds.snd_nhds)
  have v := (tends_field (n := 1)
    (tendsCOn_back (by decide) ht _ _ (mem_univ _)) (h.dom_ch hw.core).1.sliced hw.core.2).tendsto_apply y
  have N : ContDiffAt ℝ 1 normed w.2.1 := cd_normed hw.core.2
  have p := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (((N.continuousAt_fderiv (by simp)).tendsto.comp y.snd_nhds).prodMk_nhds v)
  exact ((f.abs.max ent.norm).max ex.norm).max (v.norm.max p.norm)

theorem ev_sentinel [TransferAPI] (m : Modeled Base gi) (b : Bool) :
    ∃ n : ℕ, Ev (∀ j w, packed b w → sentinel (recenter j gi) b w ≤ n) := by
  let K := Icc 0 (0 + shift 1) ×ˢ unitCore b ×ˢ bounds
  suffices q : ∃ n : ℕ, Ev (∀ x : ℤ × State, x.2 ∈ K → sentinel (recenter x.1 gi) b x.2 ≤ n) by
    obtain ⟨n, hn⟩ := q
    refine ⟨n, ?_⟩
    filter_upwards [ev_basic m, hn] with i hi bound j w hw
    obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico (shift_pos zero_lt_one) w.1 0).exists
    obtain ⟨l, hl⟩ := hop_hit b k
    rw [show k • shift 1 = hop b l by simp [hl, shift]] at hk
    have hx : packed b (w.1 - hop b l, w.2) := hw
    have e := (hi.shift j).sentinel_shift hx l
    rw [sub_add_cancel, ← recenter_add] at e
    exact e.le.trans (bound (l + j, _) ⟨Ico_subset_Icc_self hk, hw⟩)
  apply uniformize
  · exact Ev.of_forall fun _ _ _ h h' hz => (h' hz).trans (Nat.cast_le.mpr h)
  intro x
  by_cases hx : Ev (x.2 ∈ K)
  swap; · exact ⟨0, ev_imp.mpr fun h => (hx h).elim⟩
  have ck : IsCompact K := isCompact_Icc.prod ((compact_unitCore b).prod isCompact_Icc)
  obtain ⟨w, hw, nw⟩ := ck.ultrafilter_le_nhds' (ultra.map (fun _ : UIdx => x.2)) hx
  obtain ⟨g, hg, ht⟩ := m x.1
  have h : Basic g := ⟨hg, fun _ hx => (ht _ hx).contDiffAt⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (sentinel g b w)
  exact ⟨n, ev_imp.mpr fun _ => (h.near_sentinel ht hw.2 nw).ev (ge_mem_nhds hn)⟩

def Guarded (g : Fabric) :=
  ∀ b, ∃ C : ℝ, 1 ≤ C ∧ ∀ w, packed b w → Guard g b C w

theorem guarded_of_model [TransferAPI] (m : Modeled Base gi) (j : Hy ℤ)
    (h : Basic g) (ht : TendsCOn 2 uf (fun _ => recenter j gi) g X) : Guarded g := by
  intro b
  obtain ⟨n, hn⟩ := ev_sentinel m b
  refine ⟨max 1 (n : ℝ), le_max_left .., fun w hw => ?_⟩
  have q : sentinel g b w ≤ max 1 (n : ℝ) :=
    le_trans (le_of_tendsto (h.near_sentinel ht hw tendsto_const_nhds).tendsto
      (hn.mono fun f => f j w hw)) (le_max_right ..)
  simp only [sentinel, max_le_iff] at q
  obtain ⟨⟨⟨f, e⟩, x⟩, l, p⟩ := q
  exact ⟨f, e, x, l, p⟩

end

/-! ## A ray segment in one chamber -/

def Outer (b : Bool) (x : V 4) := 1 / 16 < sign b * Timer.w x

theorem Outer.side (h : Outer b x) : Side b x :=
  lt_trans (by norm_num : -(1 / 2 : ℝ) < 1 / 16) h

theorem Outer.eventually (h : Outer b x) (hx : x ∈ X) :
    ∀ᶠ y in 𝓝 x, Outer b y :=
  (continuousAt_const.mul (cd_w hx).continuousAt).eventually
    (lt_mem_nhds (show _ < sign b * Timer.w x from h))

structure Arc (g : Fabric) (b : Bool) (z : Pt) (t : ℝ) : Prop where
  start : Outer b z.1
  end_ : Outer b (φ g t z).1

variable {t : ℝ}

namespace Strong

variable (h : Strong g)
include h

theorem rev (hz : Dom z) (ha : Arc g b z t) : Arc g b (φ g t z) (-t) :=
  ⟨ha.end_, by rw [h.φ_back hz]; exact ha.start⟩

theorem nearby (hz : Dom z) (ha : Arc g b z t) : ∀ᶠ y in 𝓝 z, Arc g b y t := by
  filter_upwards [continuousAt_fst.eventually (ha.start.eventually hz.x),
    (h.diff hz t).continuousAt.fst.eventually (ha.end_.eventually (h.φ_dom hz t).x)]
    with y hy he using ⟨hy, he⟩

theorem outer (hz : Dom z) (ha : Arc g b z t) {s} (hs : s ∈ uIcc 0 t) :
    Outer b (ψ g s z).1 := by
  have m := (h.paced hz).mono.mapsTo_uIcc hs
  simp only [Function.comp_apply, ψ_zero] at m
  have a : _ < _ := ha.start
  have e : 1 / 16 < sign b * Timer.w (ψ g t z).1 := ha.end_
  unfold Outer
  cases b <;> simp at a e ⊢
  all_goals rcases mem_uIcc.mp m with h | h <;> linarith only [h, a, e]

theorem clock (hz : Dom z) (ha : Arc g b z t) :
    (encode g b (ψ g t z)).1 = (encode g b z).1 + t := by
  have d (s) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun u => time b (ψ g u z).1) 1 s := by
    have k := h.outer hz ha hs
    have m := h.ψ_dom hz s
    have q := ((k.side.cd m.x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (deriv_fst (h.ψ_deriv hz s))
    rwa [← form_outer (le_of_lt k), h.unit m] at q
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, ψ_zero] at k
  exact sub_eq_iff_eq_add'.mp k.symm

variable [ChangeAPI]

theorem as_ray (hz : Dom z) (ha : Arc g b z t) :
    let y := encode g b z
    let y' := encode g b (ψ g t z)
    let m := back (chamber b) g
    Through m {x | sp x ∈ core b} y.1 y.2 y'.1 ∧ ray m y.1 y.2 y'.1 = y'.2 := by
  obtain ⟨ht, e⟩ := h.through hz (U := {x | Zone b x}) (t := t)
    (fun s hs => (h.outer hz ha hs).side.info (h.ψ_dom hz s).x)
  have a := ht.map (fun _ => h.chart_at)
  have r := ht.ray_map (fun _ => h.chart_at)
  have ep (z : Pt) : tx (z.1 0) (phase z).1 = z.1 := tx_sp _
  have ec (z : Pt) (hx : Zone b z.1) :
      (chart b).phase (met g) (z.1 0) (phase z) = (encode g b z).2 := by
    rw [Change.phase, ep]
    exact Prod.ext rfl (h.chart_push hx)
  rw [e, ep, ep, ec _ (ha.start.side.info hz.x)] at a r
  rw [ec _ ((h.outer hz ha right_mem_uIcc).side.info (h.ψ_dom hz t).x)] at r
  refine ⟨a.mono ?_, r⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

end Strong

/-- Chamber advance. -/
def cruise (m : Met) (t : ℝ) (w : State) : State :=
  (w.1 + t, pRay m w.1 w.2.1 (w.1 + t), w.2.2)

def fare (g : Fabric) (b : Bool) (w : State) := fee g b (w.1, w.2.1)

structure Passage (g : Fabric) (b : Bool) (t : ℝ) (z : Pt) (w : State) : Prop where
  through : Through (back (chamber b) g) {x | sp x ∈ core b} w.1 w.2.1 (w.1 + t)
  atStart : z = unwrap g b w
  atEnd : φ g t z = unwrap g b (cruise (back (chamber b) g) t w)
  change : Δ g t z + log (mult (back (chamber b) g) w.1 w.2.1 (w.1 + t)) =
    fare g b (cruise (back (chamber b) g) t w) - fare g b w

theorem Passage.pack (a : Passage g b t z w) (hw : packed b w) :
    packed b (cruise (back (chamber b) g) t w) := by
  refine ⟨⟨?_, a.through.lives.rad_pRay⟩, hw.2⟩
  have k := a.through.mem _ right_mem_uIcc
  rw [mem_ofPred, sp_tx] at k
  exact k

theorem Strong.passage [ChangeAPI] (h : Strong g) (hz : Dom z) (ha : Arc g b z t) :
    Passage g b t z (wrap g b z) := by
  obtain ⟨ht, e⟩ := h.as_ray hz ha
  let y := encode g b z
  let y' := encode g b (ψ g t z)
  let W (x : ChPt) : State := (x.1, normed x.2, rad z.2)
  have u : Zone b z.1 := ha.start.side.info hz.x
  have hz' := h.ψ_dom hz t
  have u' := (h.outer hz ha right_mem_uIcc).side.info hz'.x
  have k := h.encode_core hz u
  have k' := h.encode_core hz' u'
  have tr : y'.1 = y.1 + t := h.clock hz ha
  have cr : cruise (back (chamber b) g) t (W y) = W y' := by
    dsimp only [cruise, W]
    rw [pRay_normed, ← tr, pRay, e]
  change Passage _ _ _ _ (W y)
  refine ⟨?_, (h.unwrap_wrap hz u).symm, ?_, ?_⟩
  · dsimp only [W]
    rw [← tr, through_normed]; exact ht
  · rw [cr]
    dsimp only [W]
    rw [h.unwrap_normed k', h.decode_encode u']; rfl
  · rw [cr, fare, fare]
    dsimp only [W]
    rw [mult_normed, ← tr, h.fee_normed k, h.fee_normed k',
      Δ, mult, e, log_div (rad_pos_iff.mpr k.2).ne' (rad_pos_iff.mpr k'.2).ne',
      fee, fee, h.decode_encode u, h.decode_encode u']
    unfold ell
    abel

/-! ## Differentiating the passage -/

variable {m : Met}
open ContinuousLinearMap

theorem fderiv_cruise (ht : Lives m w.1 w.2.1 (w.1 + t)) :
    DifferentiableAt ℝ (cruise m t) w ∧ ∀ v : State,
      fderiv ℝ (cruise m t) w v =
      (v.1, phaseD (pRay m) w.1 w.2.1 (w.1 + t)
          (v.2.1 - v.1 • Bichar.field m (w.1, w.2.1)) +
        v.1 • pField m (w.1 + t, (cruise m t w).2.1), v.2.2) := by
  have dp := (ht.p_cd1.differentiableAt one_ne_zero).hasFDerivAt
  have dt := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).add_const t
  have dd := hasFDerivAt_snd (𝕜 := ℝ) (p := w)
  have dc := dt.prodMk ((dp.comp w (f := fun w : State => (w.1, w.2.1, w.1 + t))
    (hasFDerivAt_fst.prodMk (dd.fst.prodMk dt))).prodMk dd.snd)
  refine ⟨dc.differentiableAt, fun v => ?_⟩
  rw [show fderiv ℝ (cruise m t) w = _ from dc.fderiv]
  exact Prod.ext rfl (Prod.ext (ht.fderiv_pRay v.1 v.2.1 v.1) rfl)

variable {C E : ℝ}

theorem norm_dcruise (ht : Lives m w.1 w.2.1 (w.1 + t)) (hC : 0 ≤ C) (he : 1 ≤ E)
    (hd : ‖phaseD (pRay m) w.1 w.2.1 (w.1 + t)‖ ≤ E)
    (hf : ‖Bichar.field m (w.1, w.2.1)‖ ≤ C)
    (hp : ‖pField m (w.1 + t, (cruise m t w).2.1)‖ ≤ C) :
    ‖fderiv ℝ (cruise m t) w‖ ≤ (1 + 2 * C) * E := by
  have he' : 0 < E := by positivity
  refine opNorm_le_bound _ (by positivity) (fun v => ?_)
  obtain ⟨v1, v2⟩ := max_le_iff.mp (Prod.norm_def v).symm.le
  rw [Prod.norm_def] at v2
  obtain ⟨v21, v22⟩ := max_le_iff.mp v2
  have l : ‖v‖ ≤ (1 + 2 * C) * E * ‖v‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (by linarith) he)
  rw [(fderiv_cruise ht).2, Prod.norm_def, Prod.norm_def]
  refine max_le (v1.trans l) (max_le ?_ (v22.trans l))
  refine (norm_add_le ..).trans ?_
  refine le_trans (add_le_add (le_opNorm ..) le_rfl) ?_
  refine le_trans (add_le_add (mul_le_mul hd (norm_sub_le ..) (norm_nonneg _) he'.le) le_rfl) ?_
  rw [norm_smul, norm_smul]
  calc
    _ ≤ E * (‖v‖+‖v‖*C) + ‖v‖*C := by gcongr
    _ ≤ _ := by nlinarith only [le_mul_of_one_le_left (mul_nonneg (norm_nonneg v) hC) he]

theorem Strong.D_chart [ChangeAPI] (h : Strong g) (hz : z ∈ shell) (ha : Arc g b z t) :
    let w := wrap g b z
    let F := cruise (back (chamber b) g) t
    D g t z = exit g b (F w) ∘L fderiv ℝ F w ∘L entrance g b z := by
  intro w F
  have m := shell_dom hz
  have hx : Zone b z.1 := ha.start.side.info m.x
  have a := h.passage m ha
  have hw := h.pack_wrap hz hx
  have e : φ g t =ᶠ[𝓝 z] unwrap g b ∘ F ∘ wrap g b := by
    filter_upwards [m.eventually, h.nearby m ha] with y hy ha using (h.passage hy ha).atEnd
  have d := ((h.cd_unwrap (a.pack hw)).differentiableAt one_ne_zero).hasFDerivAt
  have d' := d.comp z (f := F ∘ wrap g b) ((fderiv_cruise a.through.lives).1.hasFDerivAt.comp z
    ((h.cd_wrap m hx).differentiableAt one_ne_zero).hasFDerivAt)
  rw [D, a.atEnd, e.fderiv_eq, d'.fderiv]; rfl

/-! ## Rate transfer -/

namespace Strong

variable [ChangeAPI] (h : Strong g) {full : Bool} {ν : ℝ}
include h

theorem arc_bound (guarded : Guarded g)
    (hr : Chamber.Rate full ν (back (chamber b) g) (core b)) :
    ∃ β ∈ Ioo 0 ν, ∃ K : ℝ, ∀ z ∈ shell, ∀ t,
      Arc g b z t → cost full g t z ≤ K + β * |t| := by
  obtain ⟨β, hβ, H, hh⟩ := hr
  obtain ⟨C, cp, guard⟩ := guarded b
  have cp' : 0 ≤ C := by positivity
  let L (t : ℝ) := 4 * C + (H + β * |t|)
  have main {z t} (hz : z ∈ shell) (ha : Arc g b z t) :
      |Δ g t z| ≤ L t ∧ (full = true → ‖D g t z‖ ≤ exp (L t)) := by
    have m := shell_dom hz
    let w := wrap g b z
    have a : Passage g b t z w := h.passage m ha
    have hw := h.pack_wrap hz (ha.start.side.info m.x)
    have gw := guard w hw
    have gw' := guard _ (a.pack hw)
    have hs := hh _ _ _ ⟨a.through, hw.1.2⟩
    rw [add_sub_cancel_left] at hs
    obtain ⟨hf, hd⟩ := charge_le.mp hs
    refine ⟨?_, fun e => ?_⟩
    · have eq := a.change
      unfold fare at eq
      rw [abs_le]
      unfold L
      constructor <;> linarith only [cp, eq, abs_le.mp gw.fee, abs_le.mp gw'.fee, abs_le.mp hf]

    · have he1 : 1 ≤ exp (H + β * |t|) := one_le_exp ((abs_nonneg _).trans hf)
      have dent : ‖entrance g b z‖ ≤ C := by rw [a.atStart]; exact gw.ent
      have dc := norm_dcruise a.through.lives cp' he1 (hd e).1 gw.field gw'.pField
      rw [h.D_chart hz ha]
      refine (opNorm_comp_le ..).trans ?_
      refine (mul_le_mul gw'.exit ((opNorm_comp_le ..).trans
        (mul_le_mul dc dent (norm_nonneg _) (by positivity)))
          (norm_nonneg _) cp').trans ?_
      unfold L
      rw [show 4 * C + (H + β * |t|) = C + ((2 * C + (H + β * |t|)) + C) by ring,
        exp_add C, exp_add _ C, exp_add (2 * C)]
      have ec := le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp C)
      have ec' : 1 + 2 * C ≤ exp (2 * C) := by rw [add_comm]; exact add_one_le_exp _
      gcongr
  refine ⟨β, hβ, 4 * C + H, fun z hz t ha => ?_⟩
  rw [add_assoc]
  refine charge_le.mpr ⟨(main hz ha).1, fun f => ⟨(main hz ha).2 f, ?_⟩⟩
  simpa only [L, abs_neg] using
    (main (h.φ_shell hz t) (h.rev (shell_dom hz) ha)).2 f

theorem test (guarded : Guarded g)
    (hr : ∀ b, Chamber.Rate full ν (back (chamber b) g) (core b)) :
    Test full ν g := by
  intro z hz
  have m := shell_dom hz
  obtain ⟨b, u, tail⟩ := (h.paced m).tail
  obtain ⟨β, hβ, K, k⟩ := h.arc_bound guarded (hr b)
  obtain ⟨T, ht⟩ := exists_gt
    (max 0 (max (1 + u) ((cost full g u z + K + ν * u + 1) / (ν - β))))
  simp only [max_lt_iff] at ht
  obtain ⟨hp', h1, h2⟩ := ht
  rw [div_lt_iff₀ (sub_pos.mpr hβ.2)] at h2
  have ha : Arc g b (φ g u z) (-T) :=
    ⟨tail u le_rfl, by rw [← h.φ_add m]; exact tail _ (by linarith only [hp'])⟩
  have c := (h.cost_add m (-T) u).trans
    (add_le_add le_rfl (k _ (h.φ_shell hz u) _ ha))
  rw [abs_neg, abs_of_pos hp'] at c
  refine ⟨T - u, by linarith only [h1], ?_⟩
  rw [neg_sub', sub_neg_eq_add]
  linarith only [c, h2]

end Strong

variable [ChangeAPI] [TransferAPI] {gi : Hy Fabric}

public theorem long_of_ma {ν : ℝ} (pos : 0 < ν)
    (m : Modeled (Ma ν) gi) :
    ∃ b ∈ Ioo 0 ν, ∃ C > 0, Ev (Long false b C gi) :=
  ev_long m (fun _ h => h.base) pos fun j _ h ma ht =>
    h.test (guarded_of_model (m.mono (fun _ h => h.base)) j h.toBasic ht)
      (fun b => Chamber.freq_iff_rate.mp (core_ma ma b))

public theorem long_of_gentle {k : ℕ} (m : Modeled (Gentle k) gi) :
    ∃ b ∈ Ioo 0 (1 / (k + 5 : ℝ)), ∃ C > 0, Ev (Long true b C gi) :=
  ev_long m (fun _ h => h.base) (by positivity) fun j _ h gentle ht =>
    h.test (guarded_of_model (m.mono (fun _ h => h.base)) j h.toBasic ht)
      (fun b => Chamber.calm_iff_rate.mp (core_gentle gentle b))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion

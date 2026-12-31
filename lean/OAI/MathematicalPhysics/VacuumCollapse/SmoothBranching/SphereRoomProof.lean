module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact.Blocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Screen
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Room after neck stretch

Use the cone test on an interval of fixed length found for the
limiting double. Before stretch the metric tends to it; spaciousness
persists. The recharting sends the band into itself, so preserves
spaciousness. Time translation then leaves just the slow-exit test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Damping implies the cone test

For stationary chamber metrics, a calmness rate less than 1 ensures
the cone test on every ray through the band for a sufficiently long
fixed duration. Use a past cone on the ray. Shortly before its vertex
the screen determinant is positive (for suitable momentum variations),
and would be uniformly tiny far enough back if the ray lasts that long:
the physical scaling dominates the endpoint Jacobi fields as one goes
back. Compactness gives the fixed duration.

Later we'll apply this to a spherical limit **before** the radial
stretch. The fixed duration is useful for portability (persists under
small perturbations) and for survival (separate estimate).
-/

section
namespace World.Signal
open Ultra.Extensions

open Bichar Damping Geometry Ultra _root_.Set _root_.Filter Real
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {g : Met} {e : Phase} {u : ℝ}

lemma det_pos [LensAPI] (h : Lives g 0 e u) (hl : Lens g 0 e u) :
    ∃ w, 0 < coneDet g 0 e w u := by
  obtain ⟨f, hf⟩ := Spin.exists_pos h.finish.1.sliced h.finish.2
  choose w hw using fun i => h.lens_surj_iff.mp hl _ (hf.trans i).ker
  have hf' i : tx 0 (sp (f i)) = f i := by rw [← (hf.trans i).time, tx_sp]
  refine ⟨w, ?_⟩
  simp [coneDet, Matrix.det_fin_two, hw, hf', smul_bil, hf.gram]

lemma short [LensAPI] (h : (0, e) ∈ domain g) :
    ∃ u < 0, Lives g 0 e u ∧ ∃ w, 0 < coneDet g 0 e w u := by
  have h0 := lives_refl h
  have h1 : ∀ᶠ u in 𝓝[<] 0, Lives g 0 e u ∧ Lens g 0 e u :=
    (h0.eventually_end.filter_mono nhdsWithin_le_nhds).and
      (h0.lens_punctured.filter_mono (nhdsLT_le_nhdsNE _))
  obtain ⟨u, ⟨hl, hc⟩, hu⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨u, hu, hl, det_pos hl hc⟩

lemma cont_det (h : Lives g 0 e u) (w) :
    ContinuousAt (fun z => coneDet g 0 z w u) e := by
  have ht : ContinuousAt (fun z => ((0:ℝ), z, u)) e := by fun_prop
  have hm : ContinuousAt (fun z => g (tx u (ray g 0 z u).1)) e :=
    h.finish.1.cd.continuousAt.comp (f := fun z => tx u (ray g 0 z u).1)
      (continuousAt_const.tx (h.cd1.continuousAt.comp (f := fun z => ((0:ℝ), z, u)) ht).fst)
  have hj (v) : ContinuousAt (fun z =>
      tx 0 (phaseD (ray g) 0 z u v).1) e :=
    continuousAt_const.tx
      (((continuous_phaseD h.cd1).comp (f := fun z => ((0:ℝ), z, u)) ht).clm_apply
        continuousAt_const).fst
  unfold coneDet
  apply ContinuousAt.matrix_det
  refine continuousAt_matrix.mpr fun i j => ?_
  simp only [Matrix.of_apply]
  exact ((continuousAt_const (y := exp (2*u))).smul hm).bil
    (hj (0, w i)) (hj (0, w j))

/-! Far-backward decay at every vertical variation. -/

public abbrev narrowBand := {x : V 3 | rad x ∈ Icc 0.135 0.184}

lemma compact_band : IsCompact narrowBand :=
  (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ hx => hx.2)

section

variable {z : Hy Phase} {v : Hy ℝ}

lemma decay (hc : Calm 1 g narrowBand)
    (ht : Near atBot v) (h : Ev (Through g narrow 0 z v ∧ rad z.2 = 1)) (d : Phase) :
    Near (𝓝 0) (exp v • tx 0 (phaseD (ray g) 0 z v d).1) := by
  obtain ⟨b, hb, C, hbnd⟩ := hc
  have hop : Near (𝓝 0) (exp v • phaseD (pRay g) 0 z v) := by
    have hex := (tendsto_exp_atBot.comp
      (ht.tendsto.const_mul_atBot (sub_pos.mpr hb.2))).const_mul (exp C)
    rw [mul_zero] at hex
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hex)
    filter_upwards [h, ht.mem (eventually_le_atBot 0)] with _ h hv
    simp only [Function.comp_apply, norm_smul, norm_eq_abs, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hbnd.phase h.1 h.2) (exp_pos _).le).trans ?_
    rw [sub_zero, abs_of_nonpos hv, ← exp_add, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have ht : ContinuousAt (fun L : Phase →L[ℝ] Phase => tx 0 (L d).1) 0 :=
    continuousAt_const.tx (continuousAt_id.clm_apply continuousAt_const).fst
  have hu := hop.map ht
  simp only [zero_apply, smul_apply, Prod.smul_fst, Prod.fst_zero, tx_zero_zero] at hu
  refine hu.congr (h.mono fun h => ?_)
  rw [h.1.lives.p_phaseD_fst, ← tx_smul, mul_zero]

lemma det_decay (reg : ∀ x ∈ narrowBand, Regular g (tx 0 x))
    (st : ∀ a, shift a g = g)
    (hc : Calm 1 g narrowBand)
    (ht : Near atBot v) (h : Ev (Through g narrow 0 z v ∧ rad z.2 = 1)) (w) :
    Near (𝓝 0) (coneDet g 0 z w v) := by
  have he : Ev ((ray g 0 z v).1 ∈ narrowBand) :=
    h.mono fun h => by simpa [narrow, shell] using h.1.finish
  obtain ⟨x, hx, hn⟩ := compact_band.exists_near he
  have hG : Near (𝓝 (g (tx 0 x))) (g (tx v (ray g 0 z v).1)) := by
    refine ((hn.map (continuousAt_const.tx continuousAt_id)).map
      (reg x hx).cd.continuousAt).congr (.of_forall ?_)
    intro
    simpa [shift, ← tx_add] using (congrFun (st v) (tx 0 (ray g 0 z v).1)).symm
  nth_rw 1 [show (0 : ℝ) = (0 : Mat 2 2).det from Matrix.det_zero.symm]
  unfold coneDet
  apply Filter.Tendsto.matrix_det
  refine tendsto_matrix.mpr fun i j => ?_
  have hd := hG.tendsto.bil (decay hc ht h (0, w i)) (decay hc ht h (0, w j))
  simpa only [Matrix.of_apply, Matrix.zero_apply, smul_bil, bil_smul_left, bil_smul_right,
    bil_zero_right, two_mul, exp_add, mul_assoc] using hd

end

variable [LensAPI] (reg : ∀ x ∈ narrowBand, Regular g (tx 0 x))
  (st : ∀ a, shift a g = g) (hc : Calm 1 g narrowBand)
include reg st hc

lemma contrast :
    ∀ᶠ v in atBot, ∀ z : Phase, Through g narrow 0 z v ∧ rad z.2 = 1 →
      ∃ u ∈ Ioo v 0, ∃ w, coneDet g 0 z w v < coneDet g 0 z w u := by
  refine eventually_iff_near.mpr fun v ht => ev_forall.mpr fun z => ev_imp.mpr fun h => ?_
  -- Limit of unit vertex phases.
  have hz : Ev (z ∈ narrowBand ×ˢ {p | rad p = 1}) :=
    h.mono fun h => ⟨by simpa [narrow, shell] using h.1.start, h.2⟩
  obtain ⟨e, ⟨hx, he⟩, hn⟩ := (compact_band.prod (isCompact_rad_eq _)).exists_near hz
  have hs : (0, e) ∈ domain g :=
    ⟨reg _ hx, rad_pos_iff.mp ((show rad e.2 = 1 from he).symm ▸ zero_lt_one)⟩
  -- Pick a short observation and fixed pair of variations in that limit.
  obtain ⟨u, hu, hl, w, hp⟩ := short hs
  have hi := (det_decay reg st hc ht h w).ev_lt (hn.map (cont_det hl w)) hp
  filter_upwards [ht.mem (eventually_lt_atBot u), hi] with _ hv hi
  exact ⟨u, ⟨hv, hu⟩, w, hi⟩

/-- Stationary damped chambers have a spacious interval. -/
public lemma spacious_of_calm :
    ∃ b > 0, Spacious g 0 b := by
  obtain ⟨v, hv, contrast⟩ := ((eventually_lt_atBot 0).and (contrast reg st hc)).exists
  suffices h : Spacious g (v-1) 1 by
    refine ⟨1 - (v-1), by linarith, ?_⟩
    rw [← st (v-1), shift_spacious_iff, zero_add, sub_add_cancel]
    exact h

  intro e ht
  have to_zero := ht.sub (mem_uIcc_of_le (show v-1 ≤ 0 by linarith) zero_le_one)
  -- Rescale so momentum is unit at the vertex.
  obtain ⟨r, hr, eq⟩ := exists_rescale (ray g (v-1) e 0)
  apply (rescale_coneRise_iff hr).mp
  have h := (through_rescale hr).mpr to_zero
  have hu : rad (ray g (v-1) (rescale r e) 0).2 = 1 := by
    rw [ray_rescale hr, ← eq]
    exact rad_normed to_zero.lives.finish.2
  obtain ⟨u, ⟨lt, lt'⟩, w, hi⟩ :=
    contrast _ ⟨h.rev.sub (mem_uIcc_of_ge (by linarith) hv.le), hu⟩
  exact ⟨v, u, 0, w, by linarith, lt, lt', zero_lt_one, hi⟩

end World.Signal
end

/-!
## Spaciousness and coordinate change

Under a time-preserving coordinate change mapping the band into
itself, rays and the cone test transform naturally. Pull each
vertical variation back via the momentum map at the vertex; the
resulting Gram matrices are identical.
-/

section
namespace World.Signal

open Bichar Geometry _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [ChangeAPI] {C : Change} {g h : Met}
  {s t : ℝ} {e : Phase}
  (ct : ∀ z, C.f z 0 = z 0)
  (cw : ∀ z, C.w z = 1)

variable {U : Set (V 4)} (atU : ∀ z ∈ U, C.At g h z)

omit [ChangeAPI] in
lemma foot_deriv {r : ℝ → Phase} {d} (h0 : r 0 = e)
    (dr : HasDerivAt r d 0) (hl : Lives g s e t) :
    HasDerivAt (fun a => tx t (ray g s (r a) t).1)
      (tx 0 (phaseD (ray g) s e t d).1) 0 := by
  subst e
  exact (hasDerivAt_const ..).tx ((phaseD_deriv hl.cd1).fst.comp_hasDerivAt 0 dr)

include ct atU

lemma ray_target (ht : Through g U s e t) :
    Through h (C.f '' U) s (C.phase g s e) t := by
  simpa only [Change.time, ct, tx_zero] using ht.map atU

lemma endpoint (ht : Through g U s e t) :
    C.f (tx t (ray g s e t).1) = tx t (ray h s (C.phase g s e) t).1 := by
  have he := ht.ray_map atU
  simp only [Change.time, ct, tx_zero] at he
  rw [he]
  simpa only [Change.phase, ct, tx_zero] using (tx_sp (C.f (tx t (ray g s e t).1))).symm

lemma variation (ht : Through g U s e t)
    {r R : ℝ → Phase} {d D}
    (eq : ∀ a, C.phase g s (r a) = R a)
    (h0 : r 0 = e) (dr : HasDerivAt r d 0) (dR : HasDerivAt R D 0) :
    C.jac (tx t (ray g s e t).1) *ᵥ tx 0 (phaseD (ray g) s e t d).1 =
      tx 0 (phaseD (ray h) s (C.phase g s e) t D).1 := by
  subst e
  let W := {z | C.At g h z}
  have hm : ∀ᶠ a in 𝓝 0, Through g W s (r a) t := by
    have cont : ContinuousAt (fun a => (s, r a, t)) 0 :=
      continuousAt_const.prodMk (dr.continuousAt.prodMk continuousAt_const)
    exact cont.eventually (ht.eventually_of_mem
      fun u hu => (atU _ (ht.mem u hu)).eventually)
  have hleft := foot_deriv rfl dr ht.lives
  have hright := foot_deriv (eq 0).symm dR (ray_target ct atU ht).lives
  rw [Change.jac, jacmat_mulVec]
  refine (((atU _ ht.finish).cd.differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 hleft).unique
      (hright.congr_of_eventuallyEq ?_)
  filter_upwards [hm] with a ha
  rw [Function.comp_apply, endpoint ct (fun _ h => h) ha, eq]

lemma lift_vertical (hst : tx s e.1 ∈ U) (hne : e.2 ≠ 0)
    (v : V 3) :
    ∃ v' : V 3, ∀ t, Through g U s e t →
      C.jac (tx t (ray g s e t).1) *ᵥ tx 0 (phaseD (ray g) s e t (0, v')).1 =
        tx 0 (phaseD (ray h) s (C.phase g s e) t (0, v)).1 := by
  let z := tx s e.1
  let p (a : ℝ) := C.push g z e.2 + a • v
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul, p] using
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (C.push g z e.2))
  have h0 : p 0 = C.push g z e.2 := by simp [p]
  let q (a : ℝ) := C.back h z (p a)
  have ha := atU z hst
  have hn : p 0 ≠ 0 := h0.symm ▸ ha.push_ne hne
  have hq : DifferentiableAt ℝ q 0 := by
    have hc := ha.cd_back (k := 1) ha.cd (ha.target.cd.of_le (by decide)) hn
    exact (hc.differentiableAt (by decide)).comp (f := fun a => (z, p a)) 0
      ((differentiableAt_const z).prodMk hp.differentiableAt)
  have hq0 : (e.1, q 0) = e := Prod.ext rfl (by simp [q, h0, ha.back_push])
  refine ⟨_, fun t ht => variation ct atU ht ?_ hq0
    ((hasDerivAt_const ..).prodMk hq.hasDerivAt)
    ((hasDerivAt_const 0 (sp (C.f z))).prodMk hp)⟩
  exact fun a => Prod.ext rfl (ha.push_back (p a))

include cw

lemma lift_pair (hst : tx s e.1 ∈ U) (hne : e.2 ≠ 0) (w : Fin 2 → V 3) :
    ∃ w', ∀ t, Through g U s e t →
      coneDet g s e w' t = coneDet h s (C.phase g s e) w t := by
  choose w' hw using fun i => lift_vertical ct atU hst hne (w i)
  refine ⟨w', fun t ht => ?_⟩
  have he := (atU _ ht.finish).pull_jac
  rw [cw, one_pow, one_smul, endpoint ct atU ht] at he
  unfold coneDet
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply, smul_bil]
  rw [he, bil_pull, hw i t ht, hw j t ht]

omit atU in
public lemma Spacious.pull
    (ha : ∀ z ∈ narrow, C.At g h z) (hm : MapsTo C.f narrow narrow)
    (spacious : Spacious h s t) :
    Spacious g s t := by
  intro e ht
  have ht' := (ray_target ct ha ht).mono hm.image_subset
  obtain ⟨u, u', v, w, hu, hu', hv, hv', hi⟩ := spacious _ ht'
  have to_v := ht.sub (mem_uIcc_of_le (hu.trans (hu'.trans hv)).le hv'.le)
  have he := to_v.ray_map ha
  simp only [Change.time, ct, tx_zero] at he
  obtain ⟨w', hw⟩ := lift_pair ct cw ha to_v.finish to_v.lives.finish.2 w
  have to_u := to_v.rev.sub (mem_uIcc_of_ge hu.le (hu'.trans hv).le)
  have to_u' := to_v.rev.sub (mem_uIcc_of_ge (hu.trans hu').le hv.le)
  refine ⟨u, u', v, w', hu, hu', hv, hv', ?_⟩
  rwa [hw _ to_u, hw _ to_u', ← he]

end World.Signal
end

/-!
## Application near the double
-/

namespace Sphere

open Cyl Bichar Geometry World World.Signal _root_.Set _root_.Filter Ultra Damping
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

lemma stationary {g : Fabric} (h : Render.IsCSS g) (a) :
    Bichar.shift a (ge g) = ge g := by
  have he : (fun x => g (Real.exp (Ch.e.sgn*a) • x)) = g := h _ (Real.exp_pos _)
  funext z
  rw [Bichar.shift, ge, back_shift, he]

variable [ChangeAPI]

lemma reg {g : Fabric} (base : Base g) (cd : ContDiffOn ℝ 3 g X)
    {z : V 4} (hz : z ∈ narrow) : Regular (ge g) z :=
  ((base.good.live (cd.of_le (by decide))).atlas_at z
    (base.face_e (le_trans (by norm_num) hz.1))).source

lemma spacious_double [Sheet.CSSAPI] [CycleAPI] [Sheet.RayAPI] [Sheet.BasinAPI]
    [FrostAPI] [LensAPI]
    {S : Stage} {n : ℕ} (v : S.Valid n) (hm : S.m = 0) :
    ∃ b > 0, Spacious (ge S.g) 0 b := by
  have cd := Exact.cd3 v
  refine spacious_of_calm (fun x hx => reg v.base cd (by simpa [narrow, shell]))
    (stationary (fun _ ha => funext (v.css ha))) ?_
  have hd : Calm 1 (gd S.g) coreD :=
    Exact.calm_d v hm (by linarith [v.double.κ_small, v.ε_range.2])
  have he := rate_e (Chamber.calm_iff_rate.mp hd) v.base
    (fun x hx => (cd.of_le (by decide)).contDiffAt (isOpen_X.mem_nhds hx)) 0.184
  exact (Chamber.calm_iff_rate.mpr he).subset
    (fun _ hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩)

lemma stretched {g : Fabric} {s b : ℝ} (hb : 0 < b) (hs : s ∈ Ioo 0 1)
    (spacious : Spacious (ge g) 0 b)
    (reg₀ : Base g ∧ Render.IsCSS g ∧ ContDiffOn ℝ 3 g X) :
    let R := Rechart.neck s
    let f := R.fabric g
    Base f ∧ ContDiffOn ℝ 3 f X →
    (∀ t t', SlowExit (ge f) t t' b) → HasRoom (ge f) := by
  intro R f reg₁ slow

  -- Interval translates.
  have hall (t) : Spacious (ge g) t (t+b) := by
    have ht : Spacious (Bichar.shift t (ge g)) 0 b := by rwa [stationary reg₀.2.1]
    simpa only [zero_add, add_comm b t] using shift_spacious_iff.mp ht

  -- Pull back.
  let C : Change := ⟨R.onE, fun _ => 1, 1⟩
  have hm : MapsTo R.onE narrow narrow := by
    have hl : R.r 0.135 = 0.135 := R.r_left (by norm_num)
    have hr : R.r 0.184 ≤ 0.184 := by
      rw [Rechart.neck_r hs (by constructor <;> norm_num)]
      linarith [hs.2]
    intro z hz
    change rad (sp (R.onE z)) ∈ Icc 0.135 0.184
    rw [R.sp_onE, R.rad_space]
    exact ⟨hl.symm.trans_le (R.strictMono_r.monotone hz.1),
      (R.strictMono_r.monotone hz.2).trans hr⟩
  have ha (z) (hz : z ∈ narrow) : C.At (ge f) (ge g) z := by
    have h := reg reg₁.1 reg₁.2 hz
    refine ⟨h, reg reg₀.1 reg₀.2.2 (hm hz),
      R.cd_onE.contDiffAt.of_le (by decide), contDiffAt_const, zero_lt_one, one_pow _, ?_, ?_⟩
    · refine Eventually.of_forall fun y => ?_
      simpa only [f, C, Change.metric, Change.frame, Change.jac, one_smul] using
        R.ge_fabric_apply g y
    · obtain ⟨v, hv⟩ := h.sliced.good.exists_time
      refine ⟨v, hv, ?_⟩
      simpa only [C, Change.jac, R.jac_onE_time, one_mul] using hv.2
  have hnew (t) := (hall t).pull (C := C) R.onE_time (fun _ => rfl) ha hm

  -- Combine.
  refine ⟨b, hb, fun t => ⟨_, le_rfl, hb, slow _ _, hnew _, ?_⟩⟩
  rw [two_mul, ← add_assoc]
  exact hnew _

public theorem makeRoomAPI [Sheet.CSSAPI] [CycleAPI] [Sheet.RayAPI] [Sheet.BasinAPI]
    [FrostAPI] [LensAPI] : RoomAPI where
  near_double {S} {_} v hm {s} {g} tiny ok rear lim slow := by
    obtain ⟨b, hb, spacious⟩ := spacious_double v hm

    -- Persistence before stretching.
    let U := {z : V 4 | 0.112 < rad (sp z)}
    have op : IsOpen U := isOpen_Ioi.preimage (continuous_rad.comp continuous_sp)
    have ht := ((tendsCOn_back (by decide) lim .e).mono (subset_univ U)).of_le
      (by decide : (2 : ℕ∞ω) ≤ 3)
    have weak := (plus_of_tends
      (baseLimit_of_symm op ht (fun _ hz => v.base.sliced_e (le_of_lt hz))
        (fun _ _ => .of_forall fun _ => back_symm ..)) ht).toWeak
    have hp : Ev (Spacious (ge g) 0 b) :=
      spacious.persists hb.le weak
        (fun _ hz => lt_of_lt_of_le (by norm_num) hz.2.1)
        tendsto_const_nhds tendsto_const_nhds

    filter_upwards [tiny.mem (Ioo_mem_nhdsGT zero_lt_one), hp, ok, rear, slow b hb]
      with _ hs hp h₀ h₁ slow
    exact stretched hb hs hp h₀ h₁ slow

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.makeRoomAPI

end

end Sphere

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

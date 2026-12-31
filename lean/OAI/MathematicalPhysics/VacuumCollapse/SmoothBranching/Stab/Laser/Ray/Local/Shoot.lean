module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Diamonds and signed cone charts: shooting

The two coordinate systems
(rays through the axis vs. points of spacetime) are related here on the
signed polar blow-up: their lifts extend smoothly and are inverse at and
near the face. We start with ordinary ray shooting and local inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Local

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Filter Set Bichar Port
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {z : Pnt} {k : ℕ∞ω}

/-! ## Some calculus for radius derivatives -/

def er : Pnt := (0, 1, 0)
def setR (z : Pnt) (r : ℝ) : Pnt := (z.t, r, z.u)

lemma cd_r : ContDiff ℝ k Pnt.r := contDiff_snd.fst
lemma cd_u : ContDiff ℝ k Pnt.u := contDiff_snd.snd
lemma cd_t : ContDiff ℝ k Pnt.t := contDiff_fst

lemma fd_r (z v : Pnt) : fderiv ℝ Pnt.r z v = v.r :=
  congrArg (fun A : Pnt →L[ℝ] ℝ => A v) ((hasFDerivAt_snd (p := z)).fst.fderiv)

lemma fd_r_ne (z : Pnt) : fderiv ℝ Pnt.r z ≠ 0 :=
  fun h => one_ne_zero ((fd_r z er).symm.trans (show _ = 0 from by rw [h]; rfl))

lemma setR_deriv : HasDerivAt (setR z) er z.r :=
  (hasDerivAt_const ..).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..))

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Pnt → F}

def dr (f : Pnt → F) (z : Pnt) := fderiv ℝ f z er

lemma dr_deriv (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun r => f (setR z r)) (dr f z) z.r :=
  (show DifferentiableAt ℝ f (setR z z.r) from hf).hasFDerivAt.comp_hasDerivAt _ setR_deriv

lemma cd_dr (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dr f) z :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma fd_face (hf : DifferentiableAt ℝ f z) (hz : z.r = 0)
    (he : ∀ᶠ y : Pnt in 𝓝 z, y.r = 0 → f y = 0) (v : Pnt) :
    fderiv ℝ f z v = v.r • Division.quot Pnt.r f z := by
  rw [Division.fderiv_eq_smul_quot cd_r.contDiffAt hz (fd_r_ne _) hf he, fd_r]

lemma cd_quot [CompleteSpace F] (hf : ContDiffAt ℝ ∞ f z)
    (he : ∀ᶠ y : Pnt in 𝓝 z, y.r = 0 → f y = 0) :
    ContDiffAt ℝ ∞ (Division.quot Pnt.r f) z :=
  Division.contDiffAt_quot le_rfl cd_r.contDiffAt (hf.of_le (by simp)) (fd_r_ne _) he

end

/-! ## Inversion near the radius-zero face -/

section
variable {f : Pnt → Pnt}

/-- Canonical choice of inverse branches near a set of fixed points. -/
def back (f : Pnt → Pnt) (y : Pnt) :=
  Classical.epsilon fun x => f x = y ∧ ∀ x', f x' = y → dist x y ≤ dist x' y

lemma back_eq {y x : Pnt} (hx : f x = y)
    (hu : ∀ x', f x' = y → dist x' y ≤ dist x y → x' = x) : back f y = x := by
  have hb : f (back f y) = y ∧ ∀ x', f x' = y → dist (back f y) y ≤ dist x' y := by
    unfold back
    refine @Classical.epsilon_spec _ (fun a => f a = y ∧ ∀ x', f x' = y → dist a y ≤ dist x' y)
      ⟨x, hx, ?_⟩
    intro x' hx'
    rcases le_total (dist x y) (dist x' y) with h | h
    · exact h
    · rw [hu x' hx' h]
  exact hu _ hb.1 (hb.2 x hx)

lemma back_fixed (hz : f z = z) : back f z = z :=
  back_eq hz (fun _ _ hd => dist_le_zero.mp (hd.trans_eq (dist_self z)))

lemma back_near (e : OpenPartialHomeomorph Pnt Pnt)
    (hs : z ∈ e.source) (hz : e z = z) :
    back e =ᶠ[𝓝 z] e.symm := by
  have ht : z ∈ e.target := hz ▸ e.map_source hs
  have hi : e.symm z = z := (congrArg e.symm hz).symm.trans (e.left_inv hs)
  obtain ⟨δ, hp, hb⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hs)
  have hc : ContinuousAt (fun y => dist (e.symm y) y + dist y z) z :=
    ((e.symm.continuousAt ht).dist continuousAt_id).add (continuousAt_id.dist continuousAt_const)
  filter_upwards [hc.eventually (gt_mem_nhds (a := δ) (by simpa [hi])),
    e.open_target.mem_nhds ht] with y hd hy
  apply back_eq (e.right_inv hy)
  intro x hx hxy
  have hb' : x ∈ e.source := hb <|
    (dist_triangle x y z).trans_lt ((add_le_add_left hxy _).trans_lt hd)
  rw [← hx, e.left_inv hb']

structure Inverts (f : Pnt → Pnt) (z : Pnt) : Prop where
  left : ∀ᶠ y in 𝓝 z, back f (f y) = y
  right : ∀ᶠ y in 𝓝 z, f (back f y) = y
  cd : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (back f) y
  fixed : back f z = z

lemma Inverts.tendsto (h : Inverts f z) : Tendsto (back f) (𝓝 z) (𝓝 z) := by
  simpa only [h.fixed] using h.cd.self_of_nhds.continuousAt.tendsto

lemma inverts (hz : f z = z) (hc : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hi : (fderiv ℝ f z).IsInvertible) : Inverts f z := by
  have hd := hc.self_of_nhds
  have hiv : ∀ᶠ y in 𝓝 z, (fderiv ℝ f y).IsInvertible :=
    (hd.fderiv_right (m := 1) (by decide)).continuousAt.eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  obtain ⟨L, hL⟩ := hi
  have hL' : HasFDerivAt f (L : Pnt →L[ℝ] Pnt) z := by
    rw [hL]
    exact (hd.differentiableAt (by decide)).hasFDerivAt
  let e := hd.toOpenPartialHomeomorph f hL' (by decide)
  have hs : z ∈ e.source := hd.mem_toOpenPartialHomeomorph_source hL' _
  have ht : z ∈ e.target := (show e z = z from hz) ▸ e.map_source hs
  have hb : back f =ᶠ[𝓝 z] e.symm := back_near e hs hz
  have hsym : Tendsto e.symm (𝓝 z) (𝓝 z) := by
    simpa only [← hb.eq_of_nhds, back_fixed hz] using (e.symm.continuousAt ht).tendsto
  refine ⟨?_, ?_, ?_, back_fixed hz⟩
  · have ht : Tendsto f (𝓝 z) (𝓝 z) := by simpa only [hz] using hd.continuousAt.tendsto
    filter_upwards [e.open_source.mem_nhds hs, ht.eventually hb] with y hy hb
    exact hb.trans (e.left_inv hy)
  · filter_upwards [e.open_target.mem_nhds ht, hb] with y hy hb
    rw [hb]
    exact e.right_inv hy
  · filter_upwards [e.open_target.mem_nhds ht, hb.eventually_nhds,
      hsym.eventually (hc.and hiv)] with y hy hb h
    obtain ⟨hc, L, hL⟩ := h
    have hL' : HasFDerivAt f (L : Pnt →L[ℝ] Pnt) (e.symm y) := by
      rw [hL]
      exact (hc.differentiableAt (by decide)).hasFDerivAt
    exact (e.contDiffAt_symm hy hL' hc).congr_of_eventuallyEq hb

lemma invertible_face (hf : DifferentiableAt ℝ f z) (hz : z.r = 0)
    (he : ∀ᶠ y : Pnt in 𝓝 z, y.r = 0 → f y = y)
    (h : ∀ v : Pnt, (fderiv ℝ f z v).r = v.r) :
    (fderiv ℝ f z).IsInvertible := by
  suffices Function.Injective (fderiv ℝ f z) from
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f z).toLinearMap this).toContinuousLinearEquiv, rfl⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hvr : v.r = 0 := by rw [← h v, hv]; rfl
  have h₁ := fd_face (differentiableAt_id.sub hf) hz
    (he.mono fun _ he hr => sub_eq_zero.mpr (he hr).symm) v
  rw [fderiv_sub differentiableAt_id hf, fderiv_id, sub_apply, hv, sub_zero, hvr, zero_smul] at h₁
  exact h₁

end

/-! ## Shooting -/

structure Model where
  g : Met
  a : Node
  radI : ℝ

namespace Model
open SmoothBranching.Extensions
variable (M : Model)

abbrev field := {x : V 4 | rad (sp x) < M.radI}
abbrev center := M.a.center M.g
abbrev chart := M.a.place M.g
abbrev locate := M.a.locate M.g
abbrev clock := M.a.stamp M.g

structure Valid : Prop where
  good : M.a.Good M.g
  inside : M.a.event ∈ M.field

/-- We also use `Pnt` for raw coordinates: proper time of vertex,
proper-time-coordinate difference (point minus vertex), launch direction. -/
def arrival (z : Pnt) := z.t + z.r

def aim (z : Pnt) : Sky := (M.center z.t, M.a.momentum M.g z.t (dir z.u))

def target (z : Pnt) : Sky := (M.aim z).atTime M.g (M.clock (arrival z))
def X (z : Pnt) : V 4 := (M.target z).1
def K (z : Pnt) := (M.target z).cov M.g
def N (z : Pnt) := -((M.g (M.X z))⁻¹ *ᵥ M.K z)
def A (z : Pnt) := deriv M.clock (arrival z) / M.N z 0
def off (z : Pnt) := sp (M.locate (M.X z))

structure Axis (s : ℝ) : Prop where
  axis : M.a.Axis M.g s
  slices : ∀ᶠ u in 𝓝 (M.clock s), M.a.Slice M.g u

def patch := {x ∈ M.field | ContDiffAt ℝ ∞ M.g x}

structure Shot (z : Pnt) : Prop where
  dir_ne : z.u ≠ 0
  start : M.Axis z.t
  finish : M.Axis (arrival z)
  through : Through M.g M.patch (M.clock z.t) (M.aim z).phase (M.clock (arrival z))

variable {M} {s : ℝ} {x : V 4}

lemma cd_center (h : M.a.Axis M.g s) : ContDiffAt ℝ ∞ M.center s :=
  h.cd_center.comp s (contDiffAt_const.prodMk contDiffAt_id)

lemma cd_clock (h : M.a.Axis M.g s) : ContDiffAt ℝ ∞ M.clock s :=
  (contDiff_apply ..).contDiffAt.comp _ (cd_center h)

namespace Axis

lemma slice (h : M.Axis s) : M.a.Slice M.g (M.clock s) := h.slices.self_of_nhds

lemma right (h : M.Axis s) (hx : x 0 = M.clock s) :
    M.chart ∘ M.locate =ᶠ[𝓝 x] id := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (show ∀ᶠ u in 𝓝 (x 0), M.a.Slice M.g u from hx.symm ▸ h.slices)] with z hz
  rw [← tx_sp z]
  exact hz.place_locate _

lemma pos (h : M.Axis s) : 0 < deriv M.clock s := h.axis.stamp_pos

lemma cd_chart (h : M.Axis (x 0)) : ContDiffAt ℝ ∞ M.chart x := by
  rw [← tx_sp x]
  exact (h.axis.cd_place _).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma locate (h : M.Axis s) (hx : x 0 = M.clock s) :
    ContDiffAt ℝ ∞ M.locate x ∧ M.locate x 0 = s ∧ M.chart (M.locate x) = x := by
  rw [← tx_sp x, hx]
  exact ⟨(h.slice.cd_locate _).comp _ (contDiffAt_const.prodMk contDiffAt_id),
    h.axis.proper_stamp, h.slice.place_locate _⟩

end Axis

def data (M : Model) (z : Pnt) := (M.clock z.t, (M.aim z).phase, M.clock (arrival z))

lemma cd_arrival : ContDiff ℝ ∞ arrival := cd_t.add cd_r

lemma cd_data (hs : M.Axis z.t) (ht : M.Axis (arrival z)) (hu : z.u ≠ 0) :
    ContDiffAt ℝ ∞ M.data z := by
  have hp := (hs.axis.cd_momentum (dir z.u)).comp z
    (contDiffAt_const.prodMk (cd_t.contDiffAt.prodMk ((contDiffAt_dir hu).comp z cd_u.contDiffAt)))
  exact ((cd_clock hs.axis).comp z cd_t.contDiffAt).prodMk
    (((contDiff_sp.contDiffAt.comp _ ((cd_center hs.axis).comp z cd_t.contDiffAt)).prodMk hp).prodMk
      ((cd_clock ht.axis).comp z cd_arrival.contDiffAt))

lemma aim_origin (M : Model) (z : Pnt) :
    tx (M.clock z.t) (M.aim z).phase.1 = M.center z.t := tx_sp _

lemma momentum_ne (hs : M.Axis z.t) (hu : z.u ≠ 0) : (M.aim z).2 ≠ 0 := by
  change M.a.momentum M.g z.t (dir z.u) ≠ 0
  intro he
  have h := hs.axis.frame_wav (rad_dir hu)
  rw [he, wav_zero, Matrix.mulVec_zero] at h
  exact zero_ne_one (congrFun h 0)

structure Origin (z : Pnt) : Prop where
  dir_ne : z.u ≠ 0
  r : z.r = 0
  t : z.t = 0

lemma Valid.axis [Node.Theory] (hv : M.Valid) : ∀ᶠ s in 𝓝 0, M.Axis s := by
  have ht := (cd_clock hv.good.origin).continuousAt.tendsto
  rw [show M.clock 0 = M.a.time from Node.stamp_zero ..] at ht
  exact hv.good.axis.and (ht.eventually hv.good.slice.eventually_nhds) |>.mono fun _ h => ⟨h.1, h.2⟩

lemma arrival_face (hz : z.r = 0) : arrival z = z.t := by rw [arrival, hz, add_zero]

lemma Valid.shot [Node.Theory] (hv : M.Valid) (hz : Origin z) :
    ∀ᶠ w in 𝓝 z, M.Shot w := by
  have hs : ∀ᶠ w : Pnt in 𝓝 z, M.Axis w.t :=
    (cd_t (k := ∞)).continuous.continuousAt.eventually (hz.t.symm ▸ hv.axis)
  have ht : ∀ᶠ w in 𝓝 z, M.Axis (arrival w) :=
    cd_arrival.continuous.continuousAt.eventually (by rw [arrival_face hz.r, hz.t]; exact hv.axis)
  have h₀ := hs.self_of_nhds
  have he : tx (M.clock z.t) (M.aim z).phase.1 = M.a.event := by
    rw [aim_origin, hz.t]; exact Node.center_zero ..
  have hg : Regular M.g M.a.event := by
    exact ⟨hv.good.smooth.self_of_nhds.1.of_le (by decide), hv.good.smooth.mono fun _ hx => hx.2⟩
  have hp : M.patch ∈ 𝓝 M.a.event :=
    ((continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hv.inside)).and
      (hv.good.smooth.mono fun _ hx => hx.1)
  have hr := through_refl (s := M.clock z.t) (e := (M.aim z).phase)
    ⟨he.symm ▸ hg, momentum_ne h₀ hz.dir_ne⟩
    (show _ ∈ interior M.patch by rw [he]; exact mem_interior_iff_mem_nhds.mpr hp)
  have hevent := hr.eventually isOpen_interior
  rw [show (M.clock z.t, (M.aim z).phase, M.clock z.t) = M.data z by rw [data, arrival_face hz.r]]
    at hevent
  have hc := (cd_data h₀ ht.self_of_nhds hz.dir_ne).continuousAt
  filter_upwards [(cd_u (k := ∞)).continuous.continuousAt.eventually (isOpen_ne_fun
      continuous_id continuous_const |>.mem_nhds hz.dir_ne), hs, ht, hc.eventually hevent]
    with w hu hs ht hr
  exact ⟨hu, hs, ht, hr.mono interior_subset⟩

namespace Shot
variable (h : M.Shot z)
include h

lemma cd_target : ContDiffAt ℝ ∞ M.target z := by
  have hc := cd_data h.start h.finish h.dir_ne
  have hr := (h.through.lives.cd (k := ∞) (by decide) (by decide)
      (fun u hu => (h.through.mem u hu).2.of_le (by simp))).comp z hc
  exact (hc.snd.snd.tx hr.fst).prodMk hr.snd

lemma cd_X : ContDiffAt ℝ ∞ M.X z := h.cd_target.fst
lemma cd_g : ContDiffAt ℝ ∞ M.g (M.X z) := h.through.finish.2
lemma sliced : Sliced (M.g (M.X z)) := h.through.lives.finish.1.sliced
lemma ne : (M.target z).2 ≠ 0 := h.through.lives.finish.2
lemma wav : Wav (M.g (M.X z)) (M.K z) := wav_spec h.sliced h.ne
lemma N_pos : 0 < M.N z 0 := neg_pos.mpr h.wav.neg
lemma A_pos : 0 < M.A z := div_pos h.finish.pos h.N_pos

lemma cd_K : ContDiffAt ℝ ∞ M.K z :=
  (cd_wav h.sliced h.ne).comp (f := fun x => (M.g (M.X x), (M.target x).2)) z
     ((h.cd_g.comp z h.cd_X).prodMk h.cd_target.snd)

lemma cd_A : ContDiffAt ℝ ∞ M.A z := by
  have hd : ContDiffAt ℝ ∞ (deriv M.clock) (arrival z) :=
    ((cd_clock h.finish.axis).fderiv_right (by simp)).clm_apply contDiffAt_const
  refine (hd.comp z cd_arrival.contDiffAt).div ?_ h.N_pos.ne'
  exact ((cd_aff h.sliced h.ne).comp (f := fun x => (M.g (M.X x), (M.target x).2)) z
    ((h.cd_g.comp z h.cd_X).prodMk h.cd_target.snd)).neg

lemma cd_locate : ContDiffAt ℝ ∞ M.locate (M.X z) := (h.finish.locate (x := M.X z) rfl).1
lemma cd_off : ContDiffAt ℝ ∞ M.off z :=
  contDiff_sp.contDiffAt.comp _ (h.cd_locate.comp _ h.cd_X)

lemma chart : M.chart (tx (arrival z) (M.off z)) = M.X z := by
  obtain ⟨_, he, hh⟩ := h.finish.locate (x := M.X z) rfl
  rw [← he, off, tx_sp, hh]

lemma dr_X : dr M.X z = M.A z • M.N z := by
  apply (dr_deriv (h.cd_X.differentiableAt (by decide))).unique
  have ht : HasDerivAt (fun r => M.clock (arrival (setR z r)))
      (deriv M.clock (arrival z)) z.r := by
    have hd := (cd_clock h.finish.axis).differentiableAt (by decide) |>.hasDerivAt
    simpa only [mul_one] using! hd.comp (h := fun r => z.t + r) z.r
      ((hasDerivAt_id' _).const_add _)
  have hv := h.through.lives.base_deriv
  have hn : M.N z = M.N z 0 • tang (M.g (M.X z)) (M.target z).2 :=
    (congrArg Neg.neg (raise_wav h.sliced h.ne)).trans (neg_smul _ _).symm
  rw [A, show (deriv M.clock (arrival z) / M.N z 0) • M.N z =
      deriv M.clock (arrival z) • tang (M.g (M.X z)) (M.target z).2 by
        nth_rw 2 [hn]; rw [smul_smul, div_mul_cancel₀ _ h.N_pos.ne']]
  exact hv.scomp z.r ht

omit h in
lemma target_face (M : Model) (hz : z.r = 0) : M.target z = M.aim z := by
  change Sky.ofPhase _ (ray M.g (M.clock z.t) _ (M.clock (arrival z))) = _
  rw [arrival_face hz, ray_self]
  exact Prod.ext (M.aim_origin _) rfl

omit h in
lemma X_face (M : Model) (hz : z.r = 0) : M.X z = M.chart (tx z.t 0) := by
  rw [X, target_face M hz, Model.chart, Node.place_center]
  rfl

lemma off_face (hz : z.r = 0) : M.off z = 0 := by
  rw [off, X_face M hz, locate, Model.chart, h.start.axis.locate_place, sp_tx]

lemma N_face (hz : z.r = 0) :
    M.N z = M.a.frame M.g z.t *ᵥ tx 1 (dir z.u) := by
  rw [N, K, X, target_face M hz, neg_eq_iff_eq_neg]
  exact h.start.axis.raise_wav (rad_dir h.dir_ne)

lemma A_face (hz : z.r = 0) : M.A z = 1 := by
  have hc : HasDerivAt M.clock (sliceNormal (M.g (M.center z.t)) 0) z.t :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 (M.center z.t)).comp_hasDerivAt z.t h.start.axis.center_velocity
  have hn : deriv M.clock z.t = M.N z 0 := by
    rw [hc.deriv, h.N_face hz, h.start.axis.frame_tx, one_smul, Pi.add_apply, tx_zero, add_zero]
  rw [A, arrival_face hz, hn, div_self h.N_pos.ne']

lemma locate_frame (hz : z.r = 0) (v : V 4) :
    fderiv ℝ M.locate (M.X z) (M.a.frame M.g z.t *ᵥ v) = v := by
  rw [← jacmat_mulVec, X_face M hz, locate, Model.chart, h.start.axis.locate_jacmat,
    Node.frame, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (h.start.axis.place_det _).isUnit, Matrix.one_mulVec]

lemma dr_off (hz : z.r = 0) : dr M.off z = dir z.u := by
  have hc := (h.cd_locate.differentiableAt (by decide)).hasFDerivAt.comp z
    (h.cd_X.differentiableAt (by decide)).hasFDerivAt
  have hd : HasFDerivAt M.off _ z := (spCLM 3).hasFDerivAt.comp z hc
  rw [dr, hd.fderiv]
  change sp (fderiv ℝ M.locate (M.X z) (dr M.X z)) = _
  rw [h.dr_X, h.A_face hz, one_smul, h.N_face hz, h.locate_frame hz, sp_tx]

lemma contact (v : Pnt) : M.K z ⬝ᵥ fderiv ℝ M.X z v = v.t := by
  let s (w : Pnt) := M.clock w.t
  let e (w : Pnt) := (M.aim w).phase
  let t (w : Pnt) := M.clock (arrival w)
  have hd := (cd_data h.start h.finish h.dir_ne).differentiableAt (by decide)
  have hs : DifferentiableAt ℝ s z := hd.fst
  have he : DifferentiableAt ℝ e z := hd.snd.fst
  have ht : DifferentiableAt ℝ t z := hd.snd.snd
  have hl : Lives M.g (s z) (e z) (t z) := h.through.lives
  refine (hl.contact_comp hs he ht v).trans ?_
  have hc : HasFDerivAt (fun w : Pnt => M.center w.t) _ z :=
    h.start.axis.center_velocity.hasFDerivAt.comp z hasFDerivAt_fst
  have ha : HasFDerivAt (fun w : Pnt => tx (M.clock w.t) (M.aim w).phase.1) _ z :=
    (txCLE 3).hasFDerivAt.comp z (hs.hasFDerivAt.prodMk he.hasFDerivAt.fst)
  simp only [aim_origin] at ha
  have hev : tx (fderiv ℝ s z v) (fderiv ℝ e z v).1 =
      v.t • sliceNormal (M.g (M.center z.t)) :=
    congrArg (fun F : Pnt →L[ℝ] V 4 => F v) (ha.unique hc)
  have hn : M.a.frame M.g z.t *ᵥ tx v.t 0 = v.t • sliceNormal (M.g (M.center z.t)) := by
    rw [h.start.axis.frame_tx, Matrix.mulVec_zero, tx_zero_zero, add_zero]
  have hk : (M.a.frame M.g z.t)ᵀ *ᵥ cov M.g (s z) (e z) = tx 1 (-dir z.u) := by
    rw [cov, show tx (s z) (e z).1 = _ from M.aim_origin z]
    exact h.start.axis.frame_wav (rad_dir h.dir_ne)
  rw [hev, ← hn, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hk, dot_tx]
  simp

end Shot

/-! ## The lifted coordinate changes -/

variable (M)
def Y := Division.quot Pnt.r M.off
def ρ (z : Pnt) := rad (M.Y z)
def ρ₁ := Division.quot Pnt.r (fun z => M.ρ z - 1)
def distR (z : Pnt) := z.r * M.ρ z
def speed := dr M.distR
def spoke (z : Pnt) : Pnt := (z.t, M.distR z, z.u)
def point (z : Pnt) : Pnt :=
  (arrival z, M.distR z, rad z.u • dir (M.Y z))

structure Arc (z : Pnt) : Prop extends M.Shot z where
  cd_Y : ContDiffAt ℝ ∞ M.Y z
  scale : M.ρ z ∈ Ioo 0.99 1.01
  close : rad (dir z.u - dir (M.Y z)) < 0.01
  face : z.r = 0 → M.Y z = dir z.u

variable {M}

lemma vertex_Y (h : ∀ᶠ w in 𝓝 z, M.Shot w) (hz : z.r = 0) : M.Y z = dir z.u := by
  have hs := h.self_of_nhds
  rw [← hs.dr_off hz, dr, fd_face (hs.cd_off.differentiableAt (by decide)) hz
    (h.mono fun _ h => h.off_face), show er.r = 1 from rfl, one_smul]
  rfl

lemma vanishing (h : ∀ᶠ w in 𝓝 z, M.Shot w) : ContDiffAt ℝ ∞ M.Y z :=
  cd_quot h.self_of_nhds.cd_off (h.mono fun _ h => h.off_face)

lemma Valid.arc [Node.Theory] (hv : M.Valid) (hz : Origin z) :
    ∀ᶠ w in 𝓝 z, M.Arc w := by
  have hs := hv.shot hz
  have hy := vertex_Y hs hz.r
  have hr : rad (M.Y z) = 1 := hy ▸ rad_dir hz.dir_ne
  have hc := (vanishing hs).continuousAt
  have hs : ∀ᶠ w in 𝓝 z, ∀ᶠ x in 𝓝 w, M.Shot x := hs.eventually_nhds
  have hd : ContinuousAt (fun w => rad (dir w.u - dir (M.Y w))) z :=
    continuous_rad.continuousAt.comp (((contDiffAt_dir hz.dir_ne).comp z
      (cd_u (k := ∞)).contDiffAt).continuousAt.sub
      ((contDiffAt_dir (rad_pos_iff.mp (hr.symm ▸ one_pos))).comp z (vanishing
        hs.self_of_nhds)).continuousAt)
  filter_upwards [hs, (continuous_rad.continuousAt.comp hc).eventually
      (isOpen_Ioo.mem_nhds (show rad (M.Y z) ∈ Ioo 0.99 1.01 from by rw [hr]; norm_num)),
    hd.eventually (gt_mem_nhds (a := 0.01)
      (by dsimp only; rw [hy, dir_dir, sub_self, rad_zero]; norm_num))]
      with w hs hr hd
  exact ⟨hs.self_of_nhds, vanishing hs, hr, hd, vertex_Y hs⟩

lemma point_unit (M : Model) (hu : rad z.u = 1) : (M.point z).u = dir (M.Y z) := by
  change rad z.u • dir (M.Y z) = _
  rw [hu, one_smul]
namespace Arc
variable (h : M.Arc z)
include h

lemma pos : 0 < M.ρ z := lt_trans (by norm_num) h.scale.1
lemma ne : M.Y z ≠ 0 := rad_pos_iff.mp h.pos
lemma cd_ρ : ContDiffAt ℝ ∞ M.ρ z := (contDiffAt_rad h.ne).comp z h.cd_Y
lemma cd_distR : ContDiffAt ℝ ∞ M.distR z := cd_r.contDiffAt.mul h.cd_ρ
lemma cd_speed : ContDiffAt ℝ ∞ M.speed z := cd_dr h.cd_distR

lemma cd_spoke : ContDiffAt ℝ ∞ M.spoke z :=
  cd_t.contDiffAt.prodMk (h.cd_distR.prodMk cd_u.contDiffAt)
lemma cd_pt : ContDiffAt ℝ ∞ M.point z :=
  cd_arrival.contDiffAt.prodMk (h.cd_distR.prodMk (((contDiffAt_rad h.dir_ne).comp z
    cd_u.contDiffAt).smul ((contDiffAt_dir h.ne).comp z h.cd_Y)))

lemma ρ_face (hz : z.r = 0) : M.ρ z = 1 :=
  (congrArg rad (h.face hz)).trans (rad_dir h.dir_ne)

lemma fd_distR (hz : z.r = 0) (v : Pnt) : fderiv ℝ M.distR z v = v.r := by
  unfold distR
  rw [fderiv_fun_mul ((cd_r (k := ∞)).differentiable (by decide) z)
    (h.cd_ρ.differentiableAt (by decide)), hz, h.ρ_face hz]
  simp [fd_r]

lemma speed_face (hz : z.r = 0) : M.speed z = 1 := h.fd_distR hz er

lemma dist_zero : M.distR z = 0 ↔ z.r = 0 := by simp [distR, mul_eq_zero, h.pos.ne']

lemma spoke_face (hz : z.r = 0) : M.spoke z = z := by
  rw [spoke, h.dist_zero.mpr hz, ← hz]

lemma point_face (hz : z.r = 0) : M.point z = z := by
  rw [point, arrival_face hz, h.face hz, dir_dir, rad_smul_dir,
    h.dist_zero.mpr hz, ← hz]

lemma point_rad : rad (M.point z).u = rad z.u := by
  change rad (rad z.u • dir (M.Y z)) = _
  rw [rad_smul, abs_of_nonneg (rad_nonneg _), rad_dir h.ne, mul_one]

lemma image (hu : rad z.u = 1) : M.chart (M.point z).point = M.X z := by
  rw [Pnt.point, M.point_unit hu, dir_dir]
  have hy : z.r • M.Y z = M.off z := Division.smul_quot h.off_face
  have e : (M.point z).r • dir (M.Y z) = M.off z := by
    change (z.r * rad (M.Y z)) • _ = _
    rw [mul_smul, rad_smul_dir, hy]
  rw [e]
  exact h.chart

end Arc

lemma inverts_face {f : Pnt → Pnt} (hz : z.r = 0)
    (ha : ∀ᶠ w in 𝓝 z, M.Arc w)
    (hc : ∀ {w}, M.Arc w → ContDiffAt ℝ ∞ f w)
    (he : ∀ {w}, M.Arc w → w.r = 0 → f w = w)
    (hr : Pnt.r ∘ f = M.distR) : Inverts f z := by
  have ha' := ha.self_of_nhds
  have hd := (hc ha').differentiableAt (by decide)
  refine inverts (he ha' hz) (ha.mono fun _ => hc)
    (invertible_face hd hz (ha.mono fun _ => he) (fun v => ?_))
  rw [← fd_r (f z), ← ContinuousLinearMap.comp_apply, ← fderiv_comp _
    ((cd_r (k := ∞)).differentiable (by decide) _) hd, hr, ha'.fd_distR hz]

lemma Valid.spoke [Node.Theory] (hv : M.Valid) (hz : Origin z) : Inverts M.spoke z :=
  inverts_face hz.r (hv.arc hz) Arc.cd_spoke Arc.spoke_face rfl
lemma Valid.point [Node.Theory] (hv : M.Valid) (hz : Origin z) : Inverts M.point z :=
  inverts_face hz.r (hv.arc hz) Arc.cd_pt Arc.point_face rfl

/-! ## Working neighborhoods -/

structure Raw (M : Model) (z : Pnt) : Prop extends M.Arc z where
  left : back M.spoke (M.spoke z) = z
  left' : back M.point (M.point z) = z
  speed : M.speed z ∈ Ioo 0.99 1.01
  cd_ρ₁ : ContDiffAt ℝ ∞ M.ρ₁ z

lemma Valid.raw [Node.Theory] (hv : M.Valid) (hz : Origin z) :
    ∀ᶠ w in 𝓝 z, M.Raw w := by
  have ha := hv.arc hz
  have ha' := ha.self_of_nhds
  filter_upwards [ha.eventually_nhds, (hv.spoke hz).left, (hv.point hz).left,
    ha'.cd_speed.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show M.speed z ∈ Ioo 0.99 1.01 from by rw [ha'.speed_face hz.r]; norm_num))]
    with w ha h₁ h₂ hs
  have hw := ha.self_of_nhds
  exact ⟨hw, h₁, h₂, hs, cd_quot (hw.cd_ρ.sub contDiffAt_const)
    (ha.mono fun _ ha hr => sub_eq_zero.mpr (ha.ρ_face hr))⟩

structure Lift (M : Model) (f : Pnt → Pnt) (p : Pnt) : Prop where
  dir_ne : p.u ≠ 0
  near : ∀ᶠ w in 𝓝 p.normal, f (back f w) = w ∧ M.Raw (back f w) ∧
    ContDiffAt ℝ ∞ (back f) w

variable {p q : Pnt} {f : Pnt → Pnt}

lemma Lift.eventually (h : M.Lift f p) : ∀ᶠ w in 𝓝 p, M.Lift f w := by
  filter_upwards [(Pnt.cd_normal (m := ∞) h.dir_ne).continuousAt.eventually h.near.eventually_nhds,
    (cd_u (k := ∞)).continuous.continuousAt.eventually_ne h.dir_ne] with w hn hu
  exact ⟨hu, hn⟩

lemma Lift.normal (h : M.Lift f p) : M.Lift f p.normal :=
  ⟨dir_eq_zero.not.mpr h.dir_ne, by rw [Pnt.normal_normal]; exact h.near⟩

lemma Lift.of_normal (h : M.Lift f p.normal) : M.Lift f p :=
  ⟨dir_eq_zero.not.mp h.dir_ne, by simpa using h.near⟩

lemma Lift.sec (h : M.Lift f p) : f (back f p.normal) = p.normal := h.near.self_of_nhds.1
lemma Lift.raw (h : M.Lift f p) : M.Raw (back f p.normal) := h.near.self_of_nhds.2.1
lemma Lift.cd (h : M.Lift f p) : ContDiffAt ℝ ∞ (fun w : Pnt => back f w.normal) p :=
  h.near.self_of_nhds.2.2.comp p (Pnt.cd_normal h.dir_ne)

lemma normal_unit (hu : rad z.u = 1) : z.normal = z := by rw [Pnt.normal, dir_eq hu]

lemma Valid.lift [Node.Theory] (hv : M.Valid) (hz : Origin z) (hu : rad z.u = 1)
    (hi : Inverts f z) : M.Lift f z := by
  refine ⟨hz.dir_ne, ?_⟩
  rw [normal_unit hu]
  exact hi.right.and ((hi.tendsto.eventually (hv.raw hz)).and hi.cd)

/-! ## Public diamond operations -/

variable (M)
abbrev Spoke (q : Pnt) := M.Lift M.spoke q
abbrev Here (p : Pnt) := M.Lift M.point p

abbrev src (q : Pnt) := back M.spoke q.normal
abbrev dst (p : Pnt) := back M.point p.normal

def route (q : Pnt) := M.point (M.src q)
def launch (p : Pnt) := M.spoke (M.dst p)
def wavK (p : Pnt) := M.K (M.dst p)
def factor (p : Pnt) := M.A (M.dst p) / M.speed (M.dst p)
def phaseRem (p : Pnt) := M.ρ₁ (M.dst p) / M.ρ (M.dst p) ^ 2
def image (p : Pnt) := M.chart p.point
def null (p : Pnt) := -((M.g (M.image p))⁻¹ *ᵥ M.wavK p)

lemma src_normal : M.src q.normal = M.src q := by simp only [src, Pnt.normal_normal]
lemma dst_normal : M.dst p.normal = M.dst p := by simp only [dst, Pnt.normal_normal]

variable {M}

lemma Raw.positive (h : M.Raw z) : 0 < M.speed z := lt_trans (by norm_num) h.speed.1

lemma Raw.src_spoke (h : M.Raw z) (hu : rad z.u = 1) : M.src (M.spoke z) = z := by
  rw [src, normal_unit (show rad (M.spoke z).u = 1 from hu), h.left]

lemma Raw.dst_point (h : M.Raw z) (hu : rad z.u = 1) : M.dst (M.point z) = z := by
  rw [dst, normal_unit (h.point_rad.trans hu), h.left']

namespace Here

variable (h : M.Here p)
include h

lemma eventually : ∀ᶠ w in 𝓝 p, M.Here w := Lift.eventually h
lemma normal : M.Here p.normal := Lift.normal h
lemma good : M.Raw (M.dst p) := h.raw
lemma point : M.point (M.dst p) = p.normal := h.sec
lemma time : arrival (M.dst p) = p.t := congrArg Pnt.t h.point
lemma radius : M.distR (M.dst p) = p.r := congrArg Pnt.r h.point
lemma unit : rad (M.dst p).u = 1 := by
  rw [← h.good.point_rad, h.point]
  exact rad_dir h.dir_ne

lemma cd_dst : ContDiffAt ℝ ∞ M.dst p := h.cd
lemma cd_launch : ContDiffAt ℝ ∞ M.launch p := h.good.cd_spoke.comp p h.cd_dst
lemma cd_k : ContDiffAt ℝ ∞ M.wavK p := h.good.cd_K.comp p h.cd_dst
lemma cd_factor : ContDiffAt ℝ ∞ M.factor p :=
  (h.good.cd_A.comp p h.cd_dst).div (h.good.cd_speed.comp p h.cd_dst) h.good.positive.ne'
lemma cd_rem : ContDiffAt ℝ ∞ M.phaseRem p :=
  (h.good.cd_ρ₁.comp p h.cd_dst).div ((h.good.cd_ρ.comp p h.cd_dst).pow 2)
    (pow_ne_zero _ h.good.pos.ne')

lemma factor_pos : 0 < M.factor p := div_pos h.good.A_pos h.good.positive

lemma route_launch : M.route (M.launch p) = p.normal := by
  rw [route, launch, h.good.src_spoke h.unit, h.point]

lemma close : rad ((M.launch p).u - dir p.u) < 0.01 := by
  have c := h.good.close
  rw [dir_eq h.unit, ← M.point_unit h.unit, h.point] at c
  exact c

lemma image : M.image p = M.X (M.dst p) := by
  rw [← h.good.image h.unit, h.point, Pnt.point_normal]
  rfl

lemma wav : Wav (M.g (M.image p)) (M.wavK p) := by
  rw [h.image]
  exact h.good.wav

lemma shoot :
    let a := M.aim (M.launch p)
    Through M.g M.field a.t a.phase (M.clock p.t) ∧
    (a.atTime M.g (M.clock p.t)).1 = M.image p ∧
    (a.atTime M.g (M.clock p.t)).cov M.g = M.wavK p := by
  rw [← h.time, h.image]
  exact ⟨h.good.through.mono fun _ hx => hx.1, rfl, rfl⟩

lemma r_zero (hp : p.r = 0) : (M.dst p).r = 0 := h.good.dist_zero.mp (h.radius.trans hp)
lemma dst_face (hp : p.r = 0) : M.dst p = p.normal :=
  (h.good.point_face (h.r_zero hp)).symm.trans h.point
lemma launch_face (hp : p.r = 0) : M.launch p = p.normal :=
  (h.good.spoke_face (h.r_zero hp)).trans (h.dst_face hp)
lemma factor_face (hp : p.r = 0) : M.factor p = 1 := by
  rw [factor, h.good.A_face (h.r_zero hp), h.good.speed_face (h.r_zero hp), div_one]

lemma time_bound : |p.t - (M.launch p).t| ≤ 1.05 * |p.r| := by
  rw [← h.time, arrival, show (M.launch p).t = (M.dst p).t from rfl,
    add_sub_cancel_left, ← h.radius, distR, abs_mul, abs_of_pos h.good.pos, mul_left_comm]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [h.good.scale.1])

lemma expansion : (M.launch p).t = p.t - p.r + p.r ^ 2 * M.phaseRem p := by
  rw [← h.time, arrival, ← h.radius, distR, phaseRem]
  generalize hz : M.dst p = z
  have ht : (M.launch p).t = z.t := by rw [← hz]; rfl
  have hg : M.Raw z := hz ▸ h.good
  have he : z.r * M.ρ₁ z = M.ρ z - 1 :=
    Division.smul_quot (f := Pnt.r) (g := fun z => M.ρ z - 1)
      (fun hr => sub_eq_zero.mpr (hg.ρ_face hr))
  rw [ht, mul_pow, mul_assoc (_^2), mul_div_cancel₀ _ (pow_ne_zero _ hg.pos.ne'),
    sq, mul_assoc, he]
  ring

end Here

namespace Spoke

variable (h : M.Spoke q)
include h

lemma eventually : ∀ᶠ w in 𝓝 q, M.Spoke w := Lift.eventually h
lemma good : M.Raw (M.src q) := h.raw
lemma spoke : M.spoke (M.src q) = q.normal := h.sec
lemma time : (M.src q).t = q.t := by have hh := congrArg Pnt.t h.spoke; exact hh
lemma radius : M.distR (M.src q) = q.r := congrArg Pnt.r h.spoke
lemma direction : (M.src q).u = dir q.u := congrArg Pnt.u h.spoke
lemma unit : rad (M.src q).u = 1 := by rw [h.direction, rad_dir h.dir_ne]

lemma cd_src : ContDiffAt ℝ ∞ M.src q := h.cd
lemma cd_route : ContDiffAt ℝ ∞ M.route q := h.good.cd_pt.comp q h.cd_src
lemma route_unit : rad (M.route q).u = 1 := h.good.point_rad.trans h.unit
lemma dst_route : M.dst (M.route q) = M.src q := h.good.dst_point h.unit

lemma launch_route : M.launch (M.route q) = q.normal := by rw [launch, h.dst_route, h.spoke]

lemma route_face (hr : q.r = 0) : M.route q = q.normal := by
  have hz := h.good.dist_zero.mp (h.radius.trans hr)
  exact (h.good.point_face hz).trans ((h.good.spoke_face hz).symm.trans h.spoke)

lemma image : M.image (M.route q) = M.X (M.src q) := h.good.image h.unit

lemma src_deriv_aux :
    HasDerivAt (fun r => M.src (setR q r))
      (dr (fun w => (M.src w).r) q • er) q.r := by
  have hd := dr_deriv (h.cd_src.snd.fst.differentiableAt (by decide))
  have h₁ := (hasDerivAt_const q.r q.t).prodMk (hd.prodMk (hasDerivAt_const q.r (dir q.u)))
  have h₂ : dr (fun w => (M.src w).r) q • er = (0, dr (fun w => (M.src w).r) q, 0) := by
    simp [er]
  rw [h₂]
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [setR_deriv.continuousAt.eventually h.eventually] with r hr
  exact Prod.ext hr.time (Prod.ext rfl hr.direction)

lemma rate : dr (fun w => (M.src w).r) q = (M.speed (M.src q))⁻¹ := by
  have hd := (show DifferentiableAt ℝ M.distR (M.src (setR q q.r))
      from h.good.cd_distR.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q.r
      h.src_deriv_aux
  have he : (fun x => x) =ᶠ[𝓝 q.r] M.distR ∘ (fun r => M.src (setR q r)) :=
    (setR_deriv.continuousAt.eventually h.eventually).mono fun _ hr => hr.radius.symm
  have e := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_id' q.r)
  rw [map_smul, smul_eq_mul] at e
  exact eq_inv_of_mul_eq_one_left e

lemma route_time_deriv :
    HasDerivAt (fun r => (M.route (setR q r)).t) (M.speed (M.src q))⁻¹ q.r := by
  have hd := dr_deriv (h.cd_src.snd.fst.differentiableAt (by decide))
  rw [← h.rate]
  refine (hd.const_add q.t).congr_of_eventuallyEq ?_
  filter_upwards [setR_deriv.continuousAt.eventually h.eventually] with r hr
  exact congrArg (· + (M.src (setR q r)).r) hr.time

lemma route_speed : deriv (fun r => (M.route (setR q r)).t) q.r ∈ Ioo 0.95 1.05 := by
  rw [h.route_time_deriv.deriv, mem_Ioo, lt_inv_comm₀ (by norm_num) h.good.positive,
    inv_lt_comm₀ h.good.positive (by norm_num)]
  exact ⟨h.good.speed.2.trans (by norm_num), lt_trans (by norm_num) h.good.speed.1⟩

lemma route_deriv :
    HasDerivAt (fun r => M.image (M.route (setR q r)))
      (M.factor (M.route q) • M.null (M.route q)) q.r := by
  have hd := (show DifferentiableAt ℝ M.X (M.src (setR q q.r))
      from h.good.cd_X.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q.r
      h.src_deriv_aux
  rw [map_smul, h.rate, show setR q q.r = q from rfl,
    show fderiv ℝ M.X _ er = _ from h.good.dr_X, smul_smul] at hd
  rw [factor, null, wavK, h.image, h.dst_route, div_eq_inv_mul]
  refine hd.congr_of_eventuallyEq ?_
  exact (setR_deriv.continuousAt.eventually h.eventually).mono fun _ hr => hr.image

end Spoke

/-! ## Choosing a uniform scale -/

structure Ready (M : Model) (T : ℝ) : Prop where
  axis {t : ℝ} : |t| < T → M.Axis t
  raw {z : Pnt} : |z.t| < T → |arrival z| < T → rad z.u = 1 → M.Raw z
  here {p : Pnt} : p ∈ Fleet.polar T → M.Here p
  spoke {q : Pnt} : |q.t| < T → |q.r| < T → q.u ≠ 0 → M.Spoke q

private lemma tube {P : Pnt → Prop}
    (h : ∀ z, Origin z → rad z.u = 1 → ∀ᶠ w in 𝓝 z, P w) :
    ∃ δ > 0, ∀ z : Pnt, |z.t| < δ → |z.r| < δ → rad z.u = 1 → P z := by
  let ok : Set ((ℝ × ℝ) × V 3) := {z | P (z.1.1, z.1.2, z.2)}
  have sub : {(0, 0)} ×ˢ {u | rad u = 1} ⊆ interior ok := by
    rintro ⟨⟨a, b⟩, u⟩ ⟨he, hu⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp he)
    have hn : u ≠ 0 := rad_pos_iff.mp ((show rad u = 1 from hu).symm ▸ one_pos)
    exact mem_interior_iff_mem_nhds.mpr
      ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousAt.eventually
        (h (0, 0, u) ⟨hn, rfl, rfl⟩ hu))
  obtain ⟨U, V, ho, -, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_rad_eq 1) isOpen_interior sub
  obtain ⟨δ, hd, hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hU rfl))
  refine ⟨δ, hd, fun z ht hr hu => ?_⟩
  have hz : ((z.t, z.r), z.u) ∈ U ×ˢ V :=
    ⟨hb (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using And.intro ht hr), hV hu⟩
  exact show ((z.t, z.r), z.u) ∈ ok from interior_subset (hUV hz)

lemma Valid.ready [Node.Theory] (hv : M.Valid) : ∀ᶠ T in 𝓝 0, M.Ready T := by
  obtain ⟨δ, hd, h⟩ := tube (P := fun z => M.Raw z ∧ M.Here z ∧ M.Spoke z) fun z hz hu =>
    (hv.raw hz).and (((hv.lift hz hu (hv.point hz)).eventually).and
      (hv.lift hz hu (hv.spoke hz)).eventually)
  obtain ⟨η, hp, ha⟩ := Metric.eventually_nhds_iff.mp hv.axis
  filter_upwards [gt_mem_nhds (half_pos hd), gt_mem_nhds hp] with T ht ht'
  have ht₁ : T < δ := ht.trans (half_lt_self hd)
  refine ⟨fun hb => ha (by rw [Real.dist_eq, sub_zero]; exact hb.trans ht'), ?_, ?_, ?_⟩
  · intro z h₁ h₂ hu
    refine (h z (h₁.trans ht₁) ?_ hu).1
    have he := abs_sub (arrival z) z.t
    rw [arrival, add_sub_cancel_left] at he
    exact he.trans_lt ((add_lt_add h₂ h₁).trans (by linarith only [ht]))
  · rintro p ⟨hb, hu⟩
    have h₁ : |p.t| < δ := by linarith only [hb, ht₁, abs_nonneg p.r]
    have h₂ : |p.r| < δ := by linarith only [hb, ht₁, abs_nonneg p.t, hd]
    exact Lift.of_normal (h p.normal h₁ h₂ (rad_dir hu)).2.1
  · exact fun {q} h₁ h₂ hu =>
      Lift.of_normal (h q.normal (h₁.trans ht₁) (h₂.trans ht₁) (rad_dir hu)).2.2

namespace Ready

variable {T S : ℝ} (h : M.Ready T)
include h

lemma cd_clock (ht : |s| < T) : ContDiffAt ℝ ∞ M.clock s :=
  Model.cd_clock (h.axis ht).axis

lemma strict : StrictMonoOn M.clock (Ioo (-T) T) :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ ht => (h.cd_clock (abs_lt.mpr ht)).continuousAt.continuousWithinAt)
    (fun _ ht => (h.axis (abs_lt.mpr (show _ ∈ Ioo (-T) T from interior_subset ht))).pos)

lemma chart (hx : x ∈ dia T) :
    ContDiffAt ℝ ∞ M.chart x ∧
    M.locate (M.chart x) = x ∧
    ContDiffAt ℝ ∞ M.locate (M.chart x) := by
  have ha := h.axis (dia_time hx)
  refine ⟨ha.cd_chart, ?_, (ha.locate (Node.time_place ..)).1⟩
  rw [← tx_sp x]
  exact ha.axis.locate_place _

lemma diamond_open (hs : S ≤ T) : IsOpen (M.chart '' dia S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hx' := dia_mono hs hx
  obtain ⟨_, he, hc⟩ := h.chart hx'
  have ha := h.axis (dia_time hx')
  filter_upwards [ha.right (Node.time_place _ _ x),
    hc.continuousAt.eventually ((open_dia S).mem_nhds (he.symm ▸ hx))]
      with z hz hz'
  exact ⟨_, hz', hz⟩

lemma field : M.chart '' dia T ⊆ M.field := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ∃ p ∈ Fleet.polar T, p.point = x := by
    by_cases hz : sp x = 0
    · obtain ⟨d, hd⟩ := exists_ne (0 : V 3)
      refine ⟨(x 0, 0, d), ⟨?_, hd⟩, ?_⟩
      · simpa [Pnt.t, Pnt.r] using dia_time hx
      · change tx _ ((0 : ℝ) • _) = x
        rw [zero_smul, ← hz, tx_sp]
    · exact ⟨signed .out x, signed_mem _ hx hz, point_signed ..⟩
  obtain ⟨p, hp, rfl⟩ := hx'
  change M.image p ∈ _
  rw [(h.here hp).image]
  exact (h.here hp).good.through.finish.1

end Ready

/-! ## Eulerian gradient -/

variable (M)

def pol (h : Half) (x : V 4) := signed h (M.locate x)
def φ (h : Half) (x : V 4) := (M.launch (M.pol h x)).t

lemma image_normal : M.image p.normal = M.image p :=
  congrArg M.chart (Pnt.point_normal p)

lemma k_normal : M.wavK p.normal = M.wavK p :=
  congrArg M.K M.dst_normal

lemma factor_normal : M.factor p.normal = M.factor p := by
  simp only [factor, dst_normal]

variable {M} {σ : Half}

namespace Here

variable (h : M.Here p)
include h

lemma axis : M.Axis p.t := h.time ▸ h.good.finish

lemma left : M.locate (M.image p) = p.point := h.axis.axis.locate_place _
lemma cd_locate : ContDiffAt ℝ ∞ M.locate (M.image p) :=
  h.image.symm ▸ h.good.cd_locate
lemma right : M.chart ∘ M.locate =ᶠ[𝓝 (M.image p)] id :=
  h.axis.right (Node.time_place ..)
lemma cd_image : ContDiffAt ℝ ∞ M.image p :=
  (Axis.cd_chart (x := p.point) h.axis).comp p (Pnt.cd_point h.dir_ne)

variable (hs : 0 < σ.sign * p.r)
include hs

lemma off : sp (M.locate (M.image p)) ≠ 0 := by
  rw [h.left, Pnt.point, sp_tx]
  exact smul_ne_zero (right_ne_zero_of_mul hs.ne') (dir_eq_zero.not.mpr h.dir_ne)

lemma pol_eq : M.pol σ (M.image p) = p.normal := by
  rw [pol, h.left, signed_point h.dir_ne hs]

lemma cd_pol : ContDiffAt ℝ ∞ (M.pol σ) (M.image p) :=
  (cd_signed σ (h.off hs)).comp _ h.cd_locate

lemma pol_here : M.Here (M.pol σ (M.image p)) := h.pol_eq hs ▸ h.normal

lemma cd_φ : ContDiffAt ℝ ∞ (M.φ σ) (M.image p) :=
  ((h.pol_here hs).cd_launch.comp _ (h.cd_pol hs)).fst

lemma φ_eq : M.φ σ (M.image p) = (M.launch p).t := by
  simp only [φ, h.pol_eq hs, launch, dst_normal]

lemma pol_near : ∀ᶠ x in 𝓝 (M.image p),
    M.Here (M.pol σ x) ∧ M.image (M.pol σ x) = x ∧ 0 < σ.sign * (M.pol σ x).r := by
  filter_upwards [(h.cd_pol hs).continuousAt.eventually (h.pol_here hs).eventually,
    h.right, (continuous_sp.continuousAt.comp h.cd_locate.continuousAt).eventually_ne (h.off hs)]
    with x hx hi hn
  refine ⟨hx, ?_, signed_pos σ hn⟩
  rw [Model.image, pol, point_signed]
  exact hi

lemma grad_eq : grad (M.φ σ) (M.image p) = M.wavK p := by
  let a := M.image p
  let z := M.dst ∘ M.pol σ
  have hz : z a = M.dst p := by dsimp only [z, a, Function.comp]; rw [h.pol_eq hs, dst_normal]
  have hd : DifferentiableAt ℝ z a :=
    ((h.pol_here hs).cd_dst.comp _ (h.cd_pol hs)).differentiableAt (by decide)
  have hg : M.Raw (z a) := hz.symm ▸ h.good
  have he : M.X ∘ z =ᶠ[𝓝 a] id :=
    (h.pol_near hs).mono fun _ h => h.1.image.symm.trans h.2.1
  ext i
  have df : HasFDerivAt (M.φ σ) _ a := hd.hasFDerivAt.fst
  rw [grad, pd, df.fderiv]
  change (fderiv ℝ z a _).t = _
  rw [← hg.contact, ← ContinuousLinearMap.comp_apply, ← fderiv_comp a
    (hg.cd_X.differentiableAt (by decide)) hd, he.fderiv_eq, fderiv_id,
    ContinuousLinearMap.id_apply, dotProduct_single, mul_one, hz]
  rfl

lemma grad_pol : grad (M.φ σ) =ᶠ[𝓝 (M.image p)] M.wavK ∘ M.pol σ := by
  filter_upwards [h.pol_near hs] with x hx
  exact (congrArg _ hx.2.1).symm.trans (hx.1.grad_eq hx.2.2)

end Here

/-! ## The polar Hessian -/

def project (d w : V 3) : V 3 := w - (d ⬝ᵥ w) • d

/-- Smooth lift of 'radius times a local Cartesian tangent'. -/
def U (p : Pnt) (v : V 4) : Pnt :=
  (p.r * v 0, p.r * (dir p.u ⬝ᵥ sp v), project (dir p.u) (sp v))

lemma cd_U {v : Pnt → V 4} (hu : p.u ≠ 0) (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun p => U p (v p)) p := by
  have hd := (contDiffAt_dir hu).comp p (cd_u (k := ∞)).contDiffAt
  have hs := contDiff_sp.contDiffAt.comp p hv
  exact (cd_r.contDiffAt.mul ((contDiff_apply ℝ ℝ 0).contDiffAt.comp p hv)).prodMk
    ((cd_r.contDiffAt.mul (hd.dotProduct hs)).prodMk (hs.sub ((hd.dotProduct hs).smul hd)))

lemma U_normal (p : Pnt) : U p.normal = U p := by
  funext v
  simp only [U, Pnt.normal, Pnt.u, Pnt.r, dir_dir]

lemma U_eq {y : V 4} (hy : sp y ≠ 0) (he : signed σ y = p.normal) (v : V 4) :
    p.r • fderiv ℝ (signed σ) y v = U p v := by
  have hr : σ.sign * rad (sp y) = p.r := congrArg Pnt.r he
  have hd : σ.sign • dir (sp y) = dir p.u := congrArg Pnt.u he
  have fd : HasFDerivAt (signed σ) _ y :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 y).prodMk
      ((((differentiableAt_rad hy).hasFDerivAt.comp y (spCLM 3).hasFDerivAt).const_mul σ.sign).prodMk
        (((differentiableAt_dir hy).hasFDerivAt.comp y (spCLM 3).hasFDerivAt).const_smul σ.sign))
  rw [fd.fderiv, U, ← hd]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change _ * (σ.sign * fderiv ℝ rad (sp y) (sp v)) = p.r * _
    rw [fderiv_rad hy, smul_dotProduct, smul_eq_mul]
  · change p.r • σ.sign • fderiv ℝ dir (sp y) (sp v) =
      project (σ.sign • dir (sp y)) (sp v)
    rw [← hr, fderiv_dir hy, smul_smul, smul_smul, mul_right_comm σ.sign, σ.sign_sign,
      one_mul, mul_inv_cancel₀ (rad_pos_iff.mpr hy).ne', one_smul, project, smul_dotProduct,
      smul_eq_mul, smul_smul, mul_right_comm σ.sign, σ.sign_sign, one_mul]

variable (M)

def dK (p : Pnt) (v : V 4) :=
  fderiv ℝ M.wavK p.normal (U p (fderiv ℝ M.locate (M.image p) v))

def hes (p : Pnt) : WJ.Hess ℝ := fun i => M.dK p (Pi.single i 1)

lemma hes_normal : M.hes p.normal = M.hes p := by
  funext i
  simp only [hes, dK, Pnt.normal_normal, U_normal, image_normal]

variable {M}

namespace Here

variable (h : M.Here p)
include h

lemma cd_hes : ContDiffAt ℝ ∞ M.hes p := by
  apply contDiffAt_pi.mpr
  intro i
  exact ((h.normal.cd_k.fderiv_right (by simp)).comp _ (Pnt.cd_normal h.dir_ne)).clm_apply
    (cd_U h.dir_ne (((h.cd_locate.fderiv_right (by simp)).comp _ h.cd_image).clm_apply contDiffAt_const))

lemma hess_eq (hs : 0 < σ.sign * p.r) :
    p.r • WJ.hess (M.φ σ) (M.image p) = M.hes p := by
  ext i j
  have hk : HasFDerivAt (grad (M.φ σ)) _ (M.image p) :=
    (((h.pol_here hs).cd_k.differentiableAt (by decide)).hasFDerivAt.comp _
      ((h.cd_pol hs).differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq (h.grad_pol hs)
  have hp : fderiv ℝ (M.pol σ) (M.image p) = _ :=
    fderiv_comp _ ((cd_signed (m := ∞) σ (h.off hs)).differentiableAt (by decide))
      (h.cd_locate.differentiableAt (by decide))
  rw [hp, h.pol_eq hs] at hk
  have hd : HasFDerivAt (pd j (M.φ σ)) _ (M.image p) :=
    (hasFDerivAt_apply (𝕜 := ℝ) j (grad (M.φ σ) (M.image p))).comp _ hk
  rw [Pi.smul_apply, Pi.smul_apply, WJ.hess, pd, hd.fderiv, hes, dK,
      ← U_eq (h.off hs) (h.pol_eq hs), map_smul]
  rfl

end Here

/-! ## The box at the face -/

lemma project_project {d : V 3} (hd : rad d = 1) (v : V 3) : project d (project d v) = project d v := by
  simp [project, dotProduct_sub, dotProduct_smul, ← rad_sq, hd]
def proj (d : V 3) : Mat 4 4 :=
  1 - Matrix.vecMulVec (tx 1 0) (tx 1 0) - Matrix.vecMulVec (tx 0 d) (tx 0 d)

lemma proj_mul (d : V 3) (v : V 4) :
    proj d *ᵥ v = tx 0 (project d (sp v)) := by
  rw [proj, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← tx_sp v]
  simp only [Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← tx_smul, ← tx_sub, dot_tx]
  simp [project]

lemma proj_trace {d : V 3} (hd : rad d = 1) : (proj d).trace = 2 := by
  norm_num [proj, Matrix.trace_vecMulVec, dot_tx, ← rad_sq d, hd]

lemma image_face (hr : p.r = 0) : M.image p = M.chart (tx p.t 0) := by
  rw [image, Pnt.point, hr, zero_smul]

abbrev frame (M : Model) (t : ℝ) := M.a.frame M.g t

namespace Here

variable (h : M.Here p) (hr : p.r = 0)
include h hr

lemma k_face :
    -((M.g (M.image p))⁻¹ *ᵥ M.wavK p) = M.frame p.t *ᵥ tx 1 (dir p.u) := by
  rw [h.image, wavK, ← N, h.good.N_face (h.r_zero hr), h.dst_face hr]
  simp only [Pnt.normal, Pnt.u, Pnt.t, dir_dir, frame]

lemma dk_face (v : V 3) :
    -((M.g (M.image p))⁻¹ *ᵥ fderiv ℝ M.wavK p.normal (0, 0, v)) =
    M.frame p.t *ᵥ tx 0 (project (dir p.u) v) := by
  let d := dir p.u
  let q (w : V 3) : Pnt := (p.t, p.r, w)
  have hq : HasFDerivAt q _ d :=
    (hasFDerivAt_const ..).prodMk ((hasFDerivAt_const (𝕜 := ℝ) p.r d).prodMk (hasFDerivAt_id d))
  let G := (M.g (M.image p))⁻¹
  have he : (fun w => -(G *ᵥ M.wavK (q w))) =ᶠ[𝓝 d]
      (fun w => M.frame p.t *ᵥ tx 1 (dir w)) := by
    have hn : ∀ᶠ z in 𝓝 (q d), M.Here z := h.normal.eventually
    filter_upwards [hq.continuousAt.eventually hn] with w hw
    have hi : M.image (q w) = M.image p :=
      (image_face (p := q w) hr).trans (image_face hr).symm
    dsimp only [G]
    rw [← hi]
    exact hw.k_face hr
  have h₁ := (G.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp d
    (((show M.Here (q d) from h.normal).cd_k.differentiableAt (by decide)).hasFDerivAt.comp d hq)).neg
  have hn : d ≠ 0 := h.normal.dir_ne
  have h₂ := (M.frame p.t).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp d
    ((txCLE 3).hasFDerivAt.comp d ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) d).prodMk
      (differentiableAt_dir hn).hasFDerivAt))
  have hd : fderiv ℝ dir d v = project d v := by
    have hu : rad d = 1 := rad_dir h.dir_ne
    rw [fderiv_dir hn, hu, inv_one, one_smul, dir_eq hu, project]
  rw [← hd]
  exact congrArg (fun f : V 3 →L[ℝ] V 4 => f v) (h₁.unique (h₂.congr_of_eventuallyEq he))

lemma fd_inv :
    jacmat M.locate (M.image p) = (M.frame p.t)⁻¹ := by
  rw [image_face hr]
  exact h.axis.axis.locate_jacmat _

lemma raised (v : V 4) :
    -((M.g (M.image p))⁻¹ *ᵥ M.dK p v) =
    (M.frame p.t * proj (dir p.u) * (M.frame p.t)⁻¹) *ᵥ v := by
  rw [dK, ← jacmat_mulVec, h.fd_inv hr, U, hr, zero_mul, zero_mul, h.dk_face hr,
    project_project (rad_dir h.dir_ne), ← proj_mul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, mul_assoc]

lemma box_face :
    WJ.boxJet (M.g (M.image p))⁻¹ (M.hes p) = -2 := by
  have he :
      WJ.boxJet (M.g (M.image p))⁻¹ (M.hes p) =
      -(M.frame p.t * proj (dir p.u) * (M.frame p.t)⁻¹).trace := by
    rw [Matrix.trace, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((M.g (M.image p))⁻¹ *ᵥ M.dK p (Pi.single i 1)) i = -_
    rw [← neg_eq_iff_eq_neg, ← Pi.neg_apply, h.raised hr, Matrix.mulVec_single_one]
    rfl
  have hu : IsUnit (M.frame p.t).det := (h.axis.axis.place_det 0).isUnit
  rw [he, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hu, one_mul, proj_trace (rad_dir h.dir_ne)]

end Here

def boxError (M : Model) (p : Pnt) :=
  M.factor p * WJ.boxJet (M.g (M.image p))⁻¹ (M.hes p) + 2

def boxRem (M : Model) (p : Pnt) := Division.quot Pnt.r M.boxError p.normal

lemma boxRem_normal : M.boxRem p.normal = M.boxRem p := by simp only [boxRem, Pnt.normal_normal]
lemma error_normal : M.boxError p.normal = M.boxError p := by
  simp only [boxError, image_normal, hes_normal, factor_normal]

namespace Here

variable (h : M.Here p)
include h

lemma error_zero (hr : p.r = 0) : M.boxError p = 0 := by
  rw [boxError, h.factor_face hr, one_mul, h.box_face hr, neg_add_cancel]

lemma cd_error : ContDiffAt ℝ ∞ M.boxError p := by
  have hc : ContDiffAt ℝ ∞ (fun x => (M.g x)⁻¹) (M.image p) := by
    rw [h.image]
    exact (contDiffAt_matrix_inv h.good.sliced.det_ne).comp _ h.good.cd_g
  exact (h.cd_factor.mul (((WJ.boxJetL ℝ).contDiff.contDiffAt.comp p
    (hc.comp p h.cd_image)).clm_apply h.cd_hes)).add contDiffAt_const

lemma cd_box : ContDiffAt ℝ ∞ M.boxRem p :=
  (cd_quot h.normal.cd_error (h.normal.eventually.mono fun _ h => h.error_zero)).comp _
    (Pnt.cd_normal h.dir_ne)

lemma box :
    M.factor p * WJ.boxJet (M.g (M.image p))⁻¹ (M.hes p) = -2 + p.r * M.boxRem p := by
  have he : p.r * M.boxRem p = M.boxError p.normal :=
    Division.smul_quot h.normal.error_zero
  rw [he, error_normal, boxError, add_comm _ 2, neg_add_cancel_left]

end Here
end Model

/-! ## Assembly into a fleet -/

def Model.fan (M : Model) : Fan where
  launch := M.launch
  route := M.route
  k := M.wavK
  hes := M.hes
  factor := M.factor
  phaseRem := M.phaseRem
  boxRem := M.boxRem

structure Frame (n : ℕ) where
  g : Met
  P : ℝ
  R : ℝ
  node : Fin n → Node
  L : ℝ
  width : ℝ

namespace Frame

open Model

variable {n : ℕ} (b : Frame n)

def model (i : Fin n) : Model := ⟨b.g, b.node i, b.R⟩

def fleet : Fleet n :=
  ⟨b.g, b.P, b.R, b.node, b.L, b.width, fun i => (b.model i).fan⟩

local notation "f" => b.fleet
local notation "T" => Fleet.maxT f
local notation "ℓ" => Fleet.L f

structure Good : Prop where
  L_pos : 0 < (f).L
  small : T < 1 / 8
  P_pos : 0 < (f).P
  width_pos : 0 < (f).width
  width : 4 * (f).width ≤ (f).L / 100
  valid (i) : (b.model i).Valid
  ready (i) : (b.model i).Ready T
  separate {i j t u k l} (ht : |t| < T) (hu : |u| < T)
      (eq : (f).clock i t + (f).step k 0 = (f).clock j u + (f).step l 0) : i = j ∧ k = l

namespace Good

variable {b} (h : Good b) {i : Fin n} {p q : Pnt} {l : Label} {t u : ℝ} {σ : Half}
  {x : V 4}

local notation "M" => b.model i

include h

lemma length : 2 * ℓ < T := by unfold Fleet.maxT; linarith only [h.L_pos]
lemma little : ℓ / 100 < ℓ := by linarith only [h.L_pos]
lemma less : ℓ < T := (lt_two_mul_self h.L_pos).trans h.length

lemma labels (hl : l ∈ (f).labels) : |l.1| < ℓ / 100 ∧ rad l.2 < 1 / 8 := by
  change (f).size l < _ at hl
  unfold Fleet.size at hl
  have hs := (div_lt_iff₀ (pow_pos h.width_pos 2)).mp hl
  have hw := mul_pos (show (0 : ℝ) < 4 by norm_num) h.width_pos
  refine ⟨lt_of_lt_of_le ?_ h.width, lt_trans ?_
    (h.width.trans_lt (h.little.trans (h.less.trans h.small)))⟩
  · apply lt_of_pow_lt_pow_left₀ 2 hw.le
    rw [sq_abs]
    linarith only [hs, sq_nonneg (rad l.2)]
  · apply lt_of_pow_lt_pow_left₀ 2 hw.le
    linarith only [hs, sq_nonneg l.1]

lemma short (hl : l ∈ (f).labels) : |l.1| < ℓ := (h.labels hl).1.trans h.little
lemma time (hl : l ∈ (f).labels) : |l.1| < T := (h.short hl).trans h.less
lemma unit (hl : l ∈ (f).labels) : rad (skyDir l.2) = 1 :=
  rad_skyDir ((h.labels hl).2.le.trans (by norm_num))

lemma order (ht : |t| < T) (hu : |u| < T) :
    0 < σ.sign * ((f).clock i t - (f).clock i u) ↔ 0 < σ.sign * (t - u) := by
  have gm : StrictMonoOn ((f).clock i) (Ioo (-T) T) := (h.ready i).strict
  cases σ
  · simp only [Half.sign, one_mul, sub_pos]
    exact gm.lt_iff_lt (abs_lt.mp hu) (abs_lt.mp ht)
  · simp only [Half.sign, neg_one_mul, neg_pos, sub_neg]
    exact gm.lt_iff_lt (abs_lt.mp ht) (abs_lt.mp hu)

lemma sky_aim (hl : l ∈ (f).labels) (r : ℝ) :
    (f).sky i l = (M).aim (l.pnt r) := by
  simp only [aim, Label.pnt, Pnt.u, dir_eq (h.unit hl)]
  rfl

lemma here (i : Fin n) (hp : p ∈ Fleet.polar T) : (b.model i).Here p := (h.ready i).here hp

lemma spoke (i : Fin n) (hq : q ∈ (f).spokes) : (b.model i).Spoke q :=
  (h.ready i).spoke hq.1 (hq.2.1.trans (by unfold Fleet.maxT; linarith only [h.L_pos])) hq.2.2

omit h in
lemma p_time (hp : p ∈ Fleet.polar T) : |p.t| < T := dia_time (Pnt.point_dia hp)

lemma launch_mem (hp : p ∈ Fleet.polar T) : (M).launch p ∈ (f).spokes := by
  have hb := hp.1
  have hh := h.here i hp
  refine ⟨lt_of_le_of_lt ?_ hb, ?_, hh.good.dir_ne⟩
  · have ht := abs_sub p.t (p.t - ((M).launch p).t)
    rw [sub_sub_cancel] at ht
    exact ht.trans (add_le_add le_rfl (hh.time_bound.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))))
  · change |(M).distR _| < _
    rw [hh.radius]
    unfold Fleet.maxT at hb
    linarith only [hb, abs_nonneg p.t]

lemma through (hp : p ∈ Fleet.polar T) (hl : l ∈ (f).labels)
    (he : (M).launch p = l.pnt p.r) :
    Through (f).g (f).field ((f).sky i l).t ((f).sky i l).phase ((f).clock i p.t) ∧
      (f).place i l ((f).clock i p.t) = (M).image p := by
  rw [Fleet.place, Fleet.fly, h.sky_aim hl p.r, ← he]
  obtain ⟨ht, he', _⟩ := (h.here i hp).shoot
  exact ⟨ht, he'⟩

lemma on_of_launch (hp : p ∈ Fleet.polar T) (hs : 0 < σ.sign * p.r)
    (hl : l ∈ (f).labels) (he : (M).launch p = l.pnt p.r) :
    (f).On i σ l ((M).image p) := by
  obtain ⟨ht, he'⟩ := h.through hp hl he
  have hh := h.here i hp
  have side : 0 < σ.sign * ((f).clock i p.t - ((f).sky i l).t) := by
    rw [Fleet.sky_t, h.order (p_time hp) (h.time hl)]
    have hv : ((M).dst p).t = l.1 := congrArg Pnt.t he
    rw [← hv, ← hh.time, arrival, add_sub_cancel_left]
    rw [← hh.radius, distR, ← mul_assoc] at hs
    exact pos_of_mul_pos_left hs hh.good.pos.le
  have pass : (f).Pass i σ l ((f).clock i p.t) := ⟨hl, ht, side⟩
  exact he' ▸ pass.on

/-! ### Raw shots through the time box -/

def rawPt (l : Label) (t : ℝ) : Pnt := l.pnt (t - l.1)

omit h in
lemma end_raw : arrival (rawPt l t) = t := add_sub_cancel _ _

lemma raw (i : Fin n) (hl : l ∈ (f).labels) (ht : |t| < T) :
    (b.model i).Raw (rawPt l t) :=
  (h.ready i).raw (h.time hl) (by rw [end_raw]; exact ht) (h.unit hl)

lemma packet (hl : l ∈ (f).labels) (ht : |t| < T)
    (hs : 0 < σ.sign * ((f).clock i t - ((f).sky i l).t)) :
    (f).Pass i σ l ((f).clock i t) ∧
    ∃ y, y 0 = t ∧ sp y ≠ 0 ∧ rad (sp y) ≤ 1.01 * |t - l.1| ∧
      (f).place i l ((f).clock i t) = (M).chart y ∧
      (M).launch (signed σ y) = l.pnt (signed σ y).r := by
  let z := rawPt l t
  let p := (M).point z
  have ha : arrival z = t := end_raw
  have hx := h.raw i hl ht
  have hu : rad z.u = 1 := h.unit hl
  have he : (f).sky i l = (M).aim z := h.sky_aim hl _
  have hp : rad p.u = 1 := hx.point_rad.trans hu
  have hn : p.u ≠ 0 := rad_pos_iff.mp (hp.symm ▸ one_pos)
  have hr : 0 < σ.sign * p.r := by
    change 0 < σ.sign * ((t - l.1) * (M).ρ z)
    rw [Fleet.sky_t, h.order ht (h.time hl)] at hs
    rw [← mul_assoc]
    exact mul_pos hs hx.pos
  have hb : rad (sp p.point) = |p.r| := by
    rw [Pnt.point, sp_tx, rad_smul, rad_dir hn, mul_one]
  refine ⟨⟨hl, ?_, hs⟩, p.point, ha, ?_, ?_, ?_, ?_⟩
  · rw [he, ← ha]
    exact hx.through.mono fun _ hx => hx.1
  · exact rad_pos_iff.mp (hb.symm ▸ abs_pos.mpr (right_ne_zero_of_mul hr.ne'))
  · rw [hb, show p.r = z.r * (M).ρ z from rfl, abs_mul, abs_of_pos hx.pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hx.scale.2.le (abs_nonneg _)
  · rw [Fleet.place, Fleet.fly, he, ← ha]
    exact (hx.image hu).symm
  · rw [signed_point hn hr, normal_unit hp, launch,
      show (M).dst p = z from hx.dst_point hu]
    rfl

lemma left (ht : |x 0| < T) : (M).locate ((M).chart x) = x := by
  rw [← tx_sp x]
  exact ((h.ready i).axis ht).axis.locate_place _

lemma locate (ht : |x 0| < T) (hx : (f).On i σ l ((M).chart x)) :
    sp x ≠ 0 ∧ (M).launch (signed σ x) = l.pnt (signed σ x).r := by
  have hs := hx.side
  have eq := hx.eq
  rw [show (M).chart x 0 = (f).clock i (x 0) from (f).chart_time ..] at hs eq
  obtain ⟨_, y, hyt, hn, _, he, hl⟩ := h.packet hx.small ht hs
  have : y = x := by
    calc
      _ = (M).locate ((M).chart y) := (h.left (by rw [hyt]; exact ht)).symm
      _ = x := by rw [← he, eq, h.left ht]
  exact this ▸ And.intro hn hl

lemma launch_of_on (hp : p ∈ Fleet.polar T) (hs : 0 < σ.sign * p.r)
    (hx : (f).On i σ l ((M).image p)) : (M).launch p = l.pnt p.r := by
  have he := (h.locate (x := p.point) (p_time hp) hx).2
  rw [signed_point hp.2 hs, launch, dst_normal] at he
  exact he

lemma no_axis (ht : |t| < T) : ¬ (f).On i σ l ((f).center i t) := by
  rw [← Fleet.chart_center]
  exact fun hx => (h.locate (x := tx t 0) ht hx).1 (sp_tx ..)

lemma seam (hl : l ∈ (f).labels) :
    (f).Pass i σ l ((f).seam i σ) ∧
    (f).place i l ((f).seam i σ) ∈ (f).diamond i (8 * ℓ) := by
  let t := σ.sign * (2 * ℓ)
  have ht : |t| = 2 * ℓ := by
    rw [abs_mul, σ.abs_sign, one_mul, abs_of_pos (mul_pos (by norm_num) h.L_pos)]
  have ht' := ht.trans_lt h.length
  have hs : 0 < σ.sign * ((f).clock i t - ((f).sky i l).t) := by
    rw [Fleet.sky_t, h.order ht' (h.time hl), mul_sub, σ.sign_sign_mul, sub_pos]
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul, σ.abs_sign, one_mul]
    exact (h.short hl).trans (lt_two_mul_self h.L_pos)
  obtain ⟨hp, y, hyt, _, hb, he, _⟩ := h.packet hl ht' hs
  refine ⟨hp, y, ?_, he.symm⟩
  change |y 0| + 2 * rad (sp y) < _
  rw [hyt]
  linarith only [abs_sub t l.1, hb, ht, (h.labels hl).1, h.L_pos]

lemma hole (hx : (f).On i σ l x) :
    x ∉ (f).hole i ↔ 0 < σ.sign * (x 0 - (f).cut i σ) := by
  let c := σ.sign * ℓ
  have hc : |c| = ℓ := by rw [abs_mul, σ.abs_sign, one_mul, abs_of_pos h.L_pos]
  change _ ↔ 0 < σ.sign * (x 0 - (f).clock i c)
  constructor
  · intro hn
    by_contra! hb
    have hu : x 0 ∈ uIcc ((f).clock i l.1) ((f).clock i c) := by
      have hs := hx.side
      rw [Fleet.sky_t] at hs
      cases σ
      · simp only [Half.sign, one_mul, sub_nonpos, sub_pos] at hs hb
        exact mem_uIcc_of_le hs.le hb
      · simp only [Half.sign, neg_one_mul, neg_pos, neg_nonpos, sub_neg, sub_nonneg] at hs hb
        rw [uIcc_comm]
        exact mem_uIcc_of_le hb hs.le
    have bd : ∀ {t}, t ∈ uIcc l.1 c → |t| ≤ ℓ :=
      fun {_} ht => abs_le.mpr ((convex_Icc (-ℓ) ℓ).ordConnected.uIcc_subset
        (abs_le.mp (h.short hx.small).le) (abs_le.mp hc.le) ht)
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc
      (show ContinuousOn ((f).clock i) (uIcc l.1 c) from fun _ ht =>
        ((h.ready i).cd_clock ((bd ht).trans_lt h.less)).continuousAt.continuousWithinAt) hu
    have hs := hx.side
    rw [← he] at hs
    obtain ⟨_, y, hyt, _, hr, hy, _⟩ := h.packet hx.small ((bd ht).trans_lt h.less) hs
    rw [he, hx.eq] at hy
    refine hn ⟨y, ⟨hyt.symm ▸ bd ht, ?_⟩, hy.symm⟩
    linarith only [abs_sub t l.1, hr, bd ht, (h.labels hx.small).1, h.L_pos]
  · rintro hs ⟨y, ⟨hb, _⟩, rfl⟩
    rw [Fleet.chart_time, h.order (hb.trans_lt h.less) (hc.trans_lt h.less),
      mul_sub, σ.sign_sign_mul, sub_pos] at hs
    have hh := hs.trans_le (le_abs_self _)
    rw [abs_mul, σ.abs_sign, one_mul] at hh
    exact hh.not_ge hb

/-! ### Inward segments -/

omit h in
lemma segment_abs {r a : ℝ} (hr : r ∈ uIcc 0 a) : |r| + |r - a| = |a| := by
  rcases mem_uIcc.mp hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [abs_of_nonneg h₁, abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonneg (h₁.trans h₂)]
    ring
  · rw [abs_of_nonpos h₂, abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (h₁.trans h₂)]
    ring

lemma segment (i : Fin n) (hq : q ∈ (f).spokes) {r} (hr : r ∈ uIcc 0 q.r) :
    (b.model i).Spoke (setR q r) := by
  refine h.spoke i ⟨hq.1, ?_, hq.2.2⟩
  exact lt_of_le_of_lt ((le_add_of_nonneg_right (abs_nonneg _)).trans_eq (segment_abs hr)) hq.2.1

lemma inward {S} (hq : q ∈ (f).spokes) (hp : (M).route q ∈ Fleet.polar S)
    {r} (hr : r ∈ uIcc 0 q.r) :
    (M).route (setR q r) ∈ Fleet.polar S := by
  have hs := h.segment i hq hr
  let a (u : ℝ) := ((M).route (setR q u)).t
  have hm : |a r - a q.r| ≤ 2 * |r - q.r| := by
    simp only [← Real.norm_eq_abs]
    refine (convex_uIcc 0 q.r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (h.segment i hq hu).route_time_deriv.differentiableAt)
      (fun u hu => ?_) right_mem_uIcc hr
    have hv : deriv a u ∈ Ioo 0.95 1.05 := (h.segment i hq hu).route_speed
    rw [Real.norm_eq_abs, abs_of_pos (lt_trans (by norm_num) hv.1)]
    exact hv.2.le.trans (by norm_num)
  refine ⟨lt_of_le_of_lt ?_ hp.1, rad_pos_iff.mp (hs.route_unit.symm ▸ one_pos)⟩
  rw [show ((M).route (setR q r)).r = r from hs.radius,
      show ((M).route q).r = q.r from (h.spoke i hq).radius]
  change |a r| + _ ≤ |a q.r| + _
  linarith only [hm, segment_abs hr, abs_sub_abs_le_abs_sub (a r) (a q.r)]

lemma to_vertex_ray {S} (hS : S ≤ T) (hl : l ∈ (f).labels)
    (hq : q ∈ (f).spokes) (hp : (M).route q ∈ Fleet.polar S)
    (he : q = l.pnt q.r) {τ}
    (hτ : τ ∈ uIcc ((f).clock i l.1) ((f).clock i ((M).route q).t)) :
    (f).place i l τ ∈ (f).diamond i S := by
  let a (r : ℝ) := ((M).route (setR q r)).t
  have hp' : ∀ {r}, r ∈ uIcc 0 q.r → (M).route (setR q r) ∈ Fleet.polar T :=
    fun hr => ⟨(h.inward hq hp hr).1.trans_le hS, (h.inward hq hp hr).2⟩
  have hc : ContinuousOn ((f).clock i ∘ a) (uIcc 0 q.r) := by
    intro r hr
    have ht : |a r| < T := p_time (hp' hr)
    exact (((h.ready i).cd_clock ht).continuousAt.comp
      (show ContinuousAt a r from (h.segment i hq hr).route_time_deriv.continuousAt)).continuousWithinAt
  have ha : a 0 = l.1 := by
    dsimp only [a]
    rw [(h.segment i hq left_mem_uIcc).route_face rfl]
    exact congrArg Pnt.t he
  rw [← ha] at hτ
  obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc hc hτ
  let p := (M).route (setR q r)
  have hs := h.segment i hq hr
  have hl' : (M).launch p = l.pnt p.r := by
    rw [show p.r = r from hs.radius]
    refine hs.launch_route.trans ?_
    rw [show setR q r = l.pnt r from by rw [he]; rfl]
    exact normal_unit (h.unit hl)
  rw [Function.comp_apply, show a r = p.t from rfl, (h.through (hp' hr) hl hl').2]
  exact (f).image_mem i (h.inward hq hp hr)

lemma to_vertex {S} (hS : S ≤ T) (hx : (f).On i σ l x) (hd : x ∈ (f).diamond i S) {τ}
    (hτ : τ ∈ uIcc ((f).clock i l.1) (x 0)) :
    (f).place i l τ ∈ (f).diamond i S := by
  obtain ⟨y, hy, rfl⟩ := hd
  have hy' := dia_mono hS hy
  obtain ⟨hn, he⟩ := h.locate (dia_time hy') hx
  have hp := signed_mem σ hy' hn
  have hh := h.here i hp
  apply h.to_vertex_ray hS hx.small (h.launch_mem hp)
  · rw [hh.route_launch]
    exact Pnt.normal_mem (signed_mem σ hy hn)
  · rw [he]
    rfl
  · rw [hh.route_launch]
    rw [Fleet.chart_time] at hτ
    exact hτ

/-! ### Exterior -/

lemma hole_compact (i : Fin n) : IsCompact ((f).hole i) := by
  have hc : IsCompact {y : V 4 | |y 0| ≤ ℓ ∧ rad (sp y) ≤ 2 * ℓ} := by
    have he : txCLE 3 '' ((Icc (-ℓ) ℓ) ×ˢ {v | rad v ≤ 2 * ℓ}) =
        {y : V 4 | |y 0| ≤ ℓ ∧ rad (sp y) ≤ 2 * ℓ} := by
      ext y
      constructor
      · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
        exact ⟨abs_le.mpr ht, show rad (sp (tx t v)) ≤ _ by rw [sp_tx]; exact hv⟩
      · rintro ⟨ht, hv⟩
        exact ⟨(_, _), ⟨abs_le.mp ht, hv⟩, tx_sp y⟩
    rw [← he]
    exact (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous
  exact hc.image_of_continuousOn fun _ hy =>
    ((h.ready i).axis (hy.1.trans_lt h.less)).cd_chart.continuousAt.continuousWithinAt

lemma step_closed : IsClosed (range (f).step) := by
  have he : range (f).step =
      {x : V 4 | sp x = 0} ∩ (fun x => x 0 / (f).P) ⁻¹' range Int.cast := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨sp_tx .., k, (mul_div_cancel_right₀ _ h.P_pos.ne').symm⟩
    · rintro ⟨hs : sp x = 0, k, hk⟩
      exact ⟨k, by rw [Fleet.step, hk, div_mul_cancel₀ _ h.P_pos.ne', ← hs, tx_sp]⟩
  rw [he]
  exact (isClosed_eq continuous_sp continuous_const).inter
    (Int.isClosedEmbedding_coe_real.isClosed_range.preimage ((continuous_apply _).div_const _))

lemma exterior_open : IsOpen (f).exterior := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have he : ∀ᶠ x' in 𝓝 x, ∀ i, ∀ y ∈ (f).hole i, x' - y ∉ range (f).step := by
    refine eventually_all.mpr fun i => (h.hole_compact i).eventually_forall_of_forall_eventually
      fun y hy => ((h.step_closed.preimage (continuous_fst.sub continuous_snd)).isOpen_compl.mem_nhds ?_)
    rintro ⟨k, hk⟩
    change _ = x - y at hk
    exact hx i k (by rw [hk, sub_sub_cancel]; exact hy)
  exact he.mono fun _ he i k hy => he i _ hy ⟨k, (sub_sub_cancel _ _).symm⟩

/-! ### Local package -/

lemma cd_phase (hx : x ∈ dia T) (hn : sp x ≠ 0) :
    ContDiffAt ℝ ∞ ((f).φ i σ) ((f).chart i x) := by
  have hc := (h.here i (signed_mem σ hx hn)).cd_φ (signed_pos σ hn)
  rw [Model.image, point_signed] at hc
  exact hc

lemma fan : (f).FanOK i where
  route_cd hq := (h.spoke i hq).cd_route
  route_normal _ := congrArg (M).point (M).src_normal
  route_face hq := (h.spoke i hq).route_face
  route_r hq := (h.spoke i hq).radius
  route_u hq := (h.spoke i hq).route_unit
  route_speed hq := (h.spoke i hq).route_speed
  launch_cd hp := (h.here i hp).cd_launch
  launch_normal _ := congrArg (M).spoke (M).dst_normal
  launch_face hp := (h.here i hp).launch_face
  launch_r hp := (h.here i hp).radius
  launch_u hp := (h.here i hp).unit
  dir_close hp := (h.here i hp).close
  launch_mem := h.launch_mem
  route_launch hp := (h.here i hp).route_launch
  launch_route hq _ := (h.spoke i hq).launch_route
  inward := h.inward
  k_cd hp := (h.here i hp).cd_k
  hes_cd hp := (h.here i hp).cd_hes
  factor_cd hp := (h.here i hp).cd_factor
  phaseRem_cd hp := (h.here i hp).cd_rem
  boxRem_cd hp := (h.here i hp).cd_box
  k_normal _ := (M).k_normal
  hes_normal _ := (M).hes_normal
  factor_normal _ := (M).factor_normal
  phaseRem_normal {p} _ := by
    change (M).phaseRem p.normal = (M).phaseRem p
    simp only [phaseRem, dst_normal]
  boxRem_normal _ := boxRem_normal
  factor_pos hp := (h.here i hp).factor_pos
  factor_face hp := (h.here i hp).factor_face
  launch_time hp := (h.here i hp).time_bound
  phase_expansion hp := (h.here i hp).expansion
  box hp := (h.here i hp).box
  shooting hp := (h.here i hp).shoot
  wav hp := (h.here i hp).wav
  route_deriv hq _ := (h.spoke i hq).route_deriv
  φ_cd _ := h.cd_phase
  φ_pull hp := (h.here i hp).φ_eq
  grad_φ hp := (h.here i hp).grad_eq
  hess_φ hp := (h.here i hp).hess_eq
  on_iff hp hs hl := ⟨h.launch_of_on hp hs, h.on_of_launch hp hs hl⟩

lemma ok : (f).LocalOK where
  L_pos := h.L_pos
  small := h.small
  P_pos := h.P_pos
  width_pos := h.width_pos
  short hl := (h.labels hl).1
  narrow hl := (h.labels hl).2
  zero_label := by norm_num [Fleet.labels, Fleet.size]
  axis i _ ht := ((h.ready i).axis ht).axis
  slice i _ ht := ((h.ready i).axis ht).slice
  good i := (h.valid i).good
  star _ := h.fan
  chart_cd i _ hy := ((h.ready i).chart hy).1
  chart_ortho i _ ht := ((h.ready i).axis ht).axis.frame_pull
  toChart_cd i := by rintro _ ⟨_, hy, rfl⟩; exact ((h.ready i).chart hy).2.2
  left_inv i _ hy := ((h.ready i).chart hy).2.1
  clock_cd i _ := (h.ready i).cd_clock
  clock_pos i _ ht := ((h.ready i).axis ht).pos
  clock_mono i := (h.ready i).strict
  diamond_open i := (h.ready i).diamond_open
  clocks_unique := h.separate
  exterior_open := h.exterior_open
  diamond_subset i := (h.ready i).field
  no_axis := h.no_axis
  seam_pass _ _ _ hl := (h.seam hl).1
  hole_iff := h.hole
  seam_diamond _ _ _ hl := (h.seam hl).2
  to_vertex := h.to_vertex

end Good
end Frame

/-! ### Choosing scales -/

variable {n : ℕ} {g : Met} {P R : ℝ} {node : Fin n → Node}

lemma near_unique [Node.Theory] (hp : 0 < P) (h : ∀ i, (node i).Good g)
    (hd : ∀ i j (k : ℤ), (node i).time = (node j).time + k * P → i = j) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ∀ i j (k l : ℤ),
      (node i).stamp g z.1 + k * P = (node j).stamp g z.2 + l * P →
      i = j ∧ k = l := by
  have hc (i) : ContinuousAt ((node i).stamp g) 0 :=
    (Model.cd_clock (M := ⟨g, node i, 0⟩) (h i).origin).continuousAt
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let gap (z : ℝ × ℝ) := ((node i).stamp g z.1 - (node j).stamp g z.2) / P
  have hg : ContinuousAt gap (0, 0) :=
    (((hc i).comp (x := ((0, 0) : ℝ × ℝ)) (f := Prod.fst) continuousAt_fst).sub
      ((hc j).comp (x := ((0, 0) : ℝ × ℝ)) (f := Prod.snd) continuousAt_snd)).div_const _
  let bad : Set ℤ := {k | ¬ (i = j ∧ k = 0)}
  have hb : IsClosed ((Int.cast : ℤ → ℝ) '' bad) :=
    Int.isClosedEmbedding_coe_real.isClosedMap bad (isClosed_discrete _)
  have hn : gap (0, 0) ∉ Int.cast '' bad := by
    rintro ⟨k, hk, he⟩
    simp only [gap, Node.stamp_zero, eq_div_iff hp.ne'] at he
    obtain rfl := hd i j k (by rw [he, add_sub_cancel])
    simp [hp.ne'] at he
    exact hk ⟨rfl, he⟩
  filter_upwards [hg.eventually (hb.isOpen_compl.mem_nhds hn)] with z hz k l he
  by_contra hn
  refine hz ⟨l - k, fun h => hn ⟨h.1, (sub_eq_zero.mp h.2).symm⟩, ?_⟩
  dsimp only [gap]
  rw [Int.cast_sub, eq_div_iff hp.ne', sub_mul]
  linarith only [he]

theorem exists_local [Node.Theory] (hp : 0 < P) (h : ∀ i, (node i).Good g)
    (hr : ∀ i, rad (sp (node i).event) < R)
    (hd : ∀ i j (k : ℤ), (node i).time = (node j).time + k * P → i = j) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ᶠ width in 𝓝[>] (0 : ℝ),
      ∃ cone, (Fleet.mk g P R node L width cone).LocalOK := by
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp (near_unique hp h hd)
  have hv (i) : Model.Valid ⟨g, node i, R⟩ := ⟨h i, hr i⟩
  have ht : Tendsto (fun L => 16 * L) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hj : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using hj.const_mul 16
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually (eventually_all.mpr fun i => (hv i).ready),
    ht.eventually (gt_mem_nhds hδ),
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))]
      with L hL ha hb hs
  have hw : 0 < L / 400 := div_pos hL (by norm_num)
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hw).filter_mono nhdsWithin_le_nhds]
    with w hwp hw
  let b : Frame n := ⟨g, P, R, node, L, w⟩
  suffices b.Good from ⟨_, this.ok⟩
  refine ⟨hL, hs, hp, hwp, show 4 * w ≤ L / 100 by linarith only [hw], hv, ha, ?_⟩
  intro i j t u k l ht hu
  refine @he (t, u) ?_ i j k l
  simpa [Prod.dist_eq, Real.dist_eq] using And.intro (ht.trans hb) (hu.trans hb)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Local

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCompat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# The enlarged exterior chart and coefficients ([V] N2)

A good rim on the base station enlarges its exterior chart; `Rim.Atlas`.
Here:

* rim transition calculus (pullback, periodicity etc.);
* compatibility on the enlarged overlap: enlarged metric equals pullback there;
  similarly for coefficients (ell, background connection, T, b).
  These fields use `splice`; the pieces agree on the old overlap;
* regularity (metric `mid`, settings smooth);
* temporality of exterior time, and of minus exterior radius on enlarged overlap;
* cap conditions still hold (channels unchanged);
* strict inside of the inner horizon contained in the interior of the enclosure
  (thus also inner channel supports).

Next, equations in Law.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER

/-! ## Chart calculations -/

/-- Radius of the enlarged exterior with both buffers. -/
abbrev B (r : Rim) := r.R + 2*r.d

@[expose] def ann (a b : ℝ) := {x | rad x ∈ Icc a b}

theorem ann_thick {a b : ℝ} (hb : 0 < b) (ha : a < b) :
    ann a b ⊆ closure (interior (ann a b)) := by
  let u := {x | a < rad x}
  let v := {x | rad x < b}
  have ou : IsOpen u := isOpen_lt continuous_const continuous_rad
  have ov : IsOpen v := isOpen_lt continuous_rad continuous_const
  have h : u ∩ v ⊆ interior (ann a b) :=
    interior_maximal (fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩) (ou.inter ov)
  refine subset_trans ?_ (closure_mono h)
  rintro x ⟨hx, hy⟩
  rcases hx.eq_or_lt with he | hlt
  · have cu : x ∈ closure u := by
      have : u = (tube a)ᶜ := by ext; simp [u, tube_mem]
      rw [this, closure_compl, tube_interior]
      exact not_lt.mpr hx
    rw [inter_comm]
    exact ov.inter_closure ⟨he.symm.trans_lt ha, cu⟩
  · refine ou.inter_closure ⟨hlt, ?_⟩
    unfold v
    rw [← tube_interior]
    exact tube_thick hb hy

variable {r : Rim} {x : X 4} {L : ℝ}

namespace Chart

variable (h : r.Chart L)
include h

lemma one : 1 < r.R := by linarith only [h.width, h.lo]
lemma buffer : r.R < r.B := by unfold B; linarith only [h.width]

lemma Bgt : 1 < r.B := h.one.trans h.buffer

lemma thick : r.backSet ⊆ closure (interior r.backSet) := by
  have : r.backSet = ann 0.5 r.B := Set.ext fun _ => and_comm
  rw [this]
  exact ann_thick (lt_trans zero_lt_one h.Bgt) (lt_trans (by norm_num) h.Bgt)

lemma core_rad (hx : x ∈ r.core) : rad x < 0.5 := by
  by_contra! hn
  exact (lt_of_lt_of_le (by linarith only [h.lo, h.width]) hx.2).not_ge
    ((h.over _ hx.1).mp ⟨hn, hx.1⟩)

lemma out_back' (hx : x ∈ r.backSet) : r.out (r.back x) = x :=
  (h.out_back _ hx).eq_of_nhds

lemma back_out' (hx : x ∈ r.near) : r.back (r.out x) = x :=
  (h.back_out _ hx).eq_of_nhds

lemma ρ_back (hx : x ∈ r.backSet) : r.ρ (r.back x) = rad x := by
  rw [← h.radius _ (h.maps_back hx), h.out_back' hx]

lemma collar_backSet : r.collar ⊆ r.backSet := by
  rintro x ⟨hx, hy⟩
  rw [backSet, mem_ofPred, tube_mem]
  constructor <;> linarith only [hx, hy, h.lo, h.width]

lemma collar_core : MapsTo r.back r.collar r.core := fun _ hx => by
  have hb := h.collar_backSet hx
  exact ⟨(h.maps_back hb).1, (h.ρ_back hb).symm ▸ hx.1⟩

lemma out_d (hx : x ∈ r.near) : DifferentiableAt ℝ r.out x :=
  (h.reg_out _ hx).diff le_top

lemma back_d (hx : x ∈ r.backSet) : DifferentiableAt ℝ r.back x :=
  (h.reg_back _ hx).diff le_top

lemma mm_out (hx : x ∈ r.near) :
    (jac r.back (r.out x)).mm (jac r.out x) = Mat.one 4 := by
  rw [← jac_comp (h.back_d (h.maps_out hx)) (h.out_d hx),
    jac_congr (h.back_out _ hx), jac_id]

lemma mm_back (hx : x ∈ r.backSet) :
    (jac r.out (r.back x)).mm (jac r.back x) = Mat.one 4 := by
  rw [← jac_comp (h.out_d (h.maps_back hx)) (h.back_d hx),
    jac_congr (h.out_back _ hx), jac_id]

lemma det_out (hx : x ∈ r.near) : (jac r.out x).det ≠ 0 :=
  Mat.det_ne_of_left_inv (h.mm_out hx)

lemma det_back (hx : x ∈ r.backSet) : (jac r.back x).det ≠ 0 :=
  Mat.det_ne_of_left_inv (h.mm_back hx)

lemma pull_out (f : TenF) (hx : x ∈ r.near) :
    pullTen r.out (pullTen r.back f) x = f x := by
  rw [← pullTen_comp (h.back_d (h.maps_out hx)) (h.out_d hx)]
  exact (pullTen_congr (h.back_out _ hx) (g := f) (h := f) rfl).trans (congrFun (pullTen_id f) x)

lemma pull_back (f : TenF) (hx : x ∈ r.backSet) :
    pullTen r.back (pullTen r.out f) x = f x := by
  rw [← pullTen_comp (h.out_d (h.maps_back hx)) (h.back_d hx)]
  exact (pullTen_congr (h.out_back _ hx) (g := f) (h := f) rfl).trans (congrFun (pullTen_id f) x)

omit h in
lemma tp_dt (A : Mat 4) : A.tp.mv dtCov = A 0 :=
  funext (A.tp.mv_axis_apply 0)

lemma clock_cancel (hx : x ∈ r.backSet) :
    (jac r.back x).tp.mv (jac r.out (r.back x) 0) = dtCov := by
  rw [← tp_dt (jac _ _), ← Mat.mm_mv, ← Mat.tp_mm, h.mm_back hx]
  simp

lemma grad_cancel (hx : x ∈ r.backSet) :
    (jac r.back x).tp.mv (grad4 r.ρ (r.back x)) = grad4 rad x := by
  have ha : COn 1 (r.ρ ∘ r.back) r.backSet := fun _ hy =>
    ((h.reg _ (h.maps_back hy).1).lower le_top).chain ((h.reg_back _ hy).lower le_top)
  have hb : COn 1 rad r.backSet := fun _ hy =>
    rad_cAt (lt_of_lt_of_le (by norm_num) hy.2)
  rw [← grad4_eqOn h.thick ha hb (fun _ hy => h.ρ_back hy) hx,
      pull_cov_grad (h.back_d hx) ((h.reg _ (h.maps_back hx).1).diff le_top)]
  rfl

lemma temporal {m : Mat 4} (hx : x ∈ r.backSet) (hm : Temporal m)
    (ht : IsTime m dtCov (jac r.out (r.back x) 0)) : Temporal (m.pull (jac r.back x)) := by
  have h' := (hm.oriented ht).pull (h.det_back hx)
  rwa [h.clock_cancel hx] at h'

lemma time_pull {m : Mat 4} (hx : x ∈ r.backSet) (hm : Temporal m)
    (ht : IsTime m dtCov (jac r.out (r.back x) 0)) {v : X 4} (hv : IsTime m dtCov v) :
    IsTime (m.pull (jac r.back x)) dtCov ((jac r.back x).tp.mv v) := by
  rw [← h.clock_cancel hx, isTime_pull (h.det_back hx)]
  exact (hm.time_iff ht).mp hv

lemma back_echo (x) :
    r.back (x + X.cons L 0) = r.back x + X.cons (-L) 0 := by
  change r.back (echo .inner L x) = echo .outer L (r.back x)
  have : ∀ y : X 4, echo .outer L (echo .inner L y) = y := by
    intro y
    change echo .inner (-L) _ = y
    rw [← echo_add]
    simp
  nth_rw 2 [← this x]
  rw [h.echo_back, this]

omit h in
lemma pull_periodic {f : TenF} (hp : Periodic f L) {φ : X 4 → X 4}
    (he : ∀ x, φ (x + X.cons L 0) = φ x + X.cons (-L) 0) :
    Periodic (pullTen φ f) L := by
  have h' : shift (-L) f = f := funext hp.neg
  have := shift_pullTen he f
  rw [h'] at this
  exact congrFun this

lemma per_back {f : TenF} (hp : Periodic f L) : Periodic (pullTen r.back f) L :=
  pull_periodic hp h.back_echo

lemma per_out {f : TenF} (hp : Periodic f L) : Periodic (pullTen r.out f) L :=
  pull_periodic hp h.echo_out

end Chart

/-! ## Splicing fields on the overlap -/

section

variable {E : Type} {f g : X 4 → E}

lemma splice_old (e : EqOn f g over) : EqOn (splice f g) f (tube 1) := by
  intro x hx
  unfold splice
  split_ifs with ht
  · rfl
  · exact (e ⟨by linarith only [ht], hx⟩).symm

lemma splice_new (e : EqOn f g over) (hx : 0.5 ≤ rad x) : splice f g x = g x := by
  unfold splice
  split_ifs with ht
  · exact e ⟨hx, by linarith only [ht]⟩
  · rfl

lemma splice_periodic (hf : Periodic f L) (hg : Periodic g L) :
    Periodic (splice f g) L := by
  intro x
  unfold splice
  rw [show rad (x + X.cons L 0) = rad x from rad_echo .inner L x, hf x, hg x]

lemma splice_reg [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞}
    (hf : COn k f (tube 1)) (hg : COn k g r.backSet) (e : EqOn f g over) :
    COn k (splice f g) (tube r.B) := by
  intro x hx
  rcases lt_or_ge (rad x) 1 with ht | ht
  · refine (hf _ ht.le).congr ?_
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds ht)] with y hy
    exact splice_old e hy.le
  · have ht' : 0.5 < rad x := lt_of_lt_of_le (by norm_num) ht
    refine (hg _ ⟨hx, ht'.le⟩).congr ?_
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds ht')] with y hy
    exact splice_new e hy.le

end

/-! ## Atlas: enlarged base metric -/

variable {c : Source.Config} {s : Station c}

/-- A good rim on a good station. -/
structure Atlas (r : Rim) (s : Station c) : Prop
    extends r.Good s.L (s.G .inner) (s.H .inner), toStationGood : s.Good

namespace Atlas

variable (h : r.Atlas s)
include h

local notation "g" => (r.metric s.toCoreModel)
local notation "i" => (s.par Side.inner)
local notation "o" => (s.par Side.outer)
local notation "p" => (r.par s.toBackground)

private lemma g_agree : EqOn (s.g .outer) (pullTen r.back (s.g .inner)) over := by
  intro x hx
  rw [pullTen_congr (h.back_eq _ hx) (h := s.g .inner) rfl]
  have he := h.bg.geometry.geo.good.agree_side .outer hx
  change tensor _ x = _ at he
  have he' : tensor (s.g .outer) x = tensor (pullTen (cross .outer) (s.g .inner)) x := by
    rwa [tensor_pullTen]
  exact unpack_injective he'

lemma g_old : EqOn g (s.g .outer) (tube 1) := splice_old h.g_agree

lemma g_new : EqOn g (pullTen r.back (s.g .inner)) r.backSet :=
  fun _ hx => splice_new h.g_agree hx.2

lemma g_reg [c.Ready] : COn (Aug.mid c) g (tube r.B) := by
  have hg := h.toStationGood.mid
  exact splice_reg (hg _) (fun _ hx =>
    cAt_pullTen ((h.reg_back _ hx).lower le_top) (hg _ _ (h.maps_back hx).1)) h.g_agree

lemma g_per : Periodic g s.L :=
  splice_periodic (h.bg.geometry.periodic _) (h.per_back (h.bg.geometry.periodic _))

lemma g_tensor (hx : x ∈ r.backSet) :
    tensor g x = (s.G .inner (r.back x)).pull (jac r.back x) := by
  unfold tensor
  rw [h.g_new hx]
  exact tensor_pullTen _ _ _

lemma g_inner (hx : x ∈ r.near) :
    s.g .inner x = pullTen r.out g x :=
  Eq.symm <| (pullTen_congr .rfl (h.g_new (h.maps_out hx))).trans (h.pull_out _ hx)

lemma g_temporal (hx : x ∈ tube r.B) : Temporal (tensor g x) := by
  rcases le_or_gt 0.5 (rad x) with hx' | hx'
  · have hb : x ∈ r.backSet := ⟨hx, hx'⟩
    rw [h.g_tensor hb]
    exact h.temporal hb (h.bg.geometry.geo.good.good _ _ (h.maps_back hb).1).temporal
      (h.time _ (h.maps_back hb))
  · have hb : x ∈ tube 1 := hx'.le.trans (by norm_num)
    unfold tensor
    rw [h.g_old hb]
    exact (h.bg.geometry.geo.good.good .outer _ hb).temporal

lemma g_radial (hx : x ∈ r.backSet) : IsTime (tensor g x) dtCov (-grad4 rad x) := by
  rw [h.g_tensor hx, ← h.grad_cancel hx, ← Mat.mv_neg]
  have hb := h.maps_back hx
  exact h.time_pull hx (h.bg.geometry.geo.good.good _ _ hb.1).temporal (h.time _ hb)
    (h.radial _ hb)

/-! ## Enlarged settings -/

private lemma ell_agree : EqOn (o).ell ((i).ell ∘ r.back) over := by
  intro x hx
  rw [h.bg.setup.ell, h.bg.setup.ell, Function.comp_apply, (h.back_eq _ hx).eq_of_nhds]
  exact (ell_good 0 s.L).agree_side .outer hx

lemma ell_old : EqOn (p).ell (o).ell (tube 1) := splice_old h.ell_agree

lemma ell_new : EqOn (p).ell ((i).ell ∘ r.back) r.backSet :=
  fun _ hx => splice_new h.ell_agree hx.2

private lemma conn_agree : EqOn (o).conn (pullConn r.back (i).conn) over := by
  intro x hx
  exact (h.bg.setup.compatible.conn _ hx).trans
    (pullConn_congr (h.back_eq _ hx) rfl).symm

lemma conn_old : EqOn (p).conn (o).conn (tube 1) := splice_old h.conn_agree

lemma conn_new : EqOn (p).conn (pullConn r.back (i).conn) r.backSet :=
  fun _ hx => splice_new h.conn_agree hx.2

private lemma T_agree : EqOn (o).T (pullVec r.back (i).T) over := by
  intro x hx
  exact (h.bg.setup.compatible.T _ hx).trans
    (pullVec_congr (h.back_eq _ hx) rfl).symm

lemma T_old : EqOn (p).T (o).T (tube 1) := splice_old h.T_agree

lemma T_new : EqOn (p).T (pullVec r.back (i).T) r.backSet :=
  fun _ hx => splice_new h.T_agree hx.2

private lemma b_agree : EqOn (o).b (pullCov r.back (i).b) over := by
  intro x hx
  exact (h.bg.setup.compatible.b _ hx).trans
    (pullCov_congr (h.back_eq _ hx) rfl).symm

lemma b_old : EqOn (p).b (o).b (tube 1) := splice_old h.b_agree

lemma b_new : EqOn (p).b (pullCov r.back (i).b) r.backSet :=
  fun _ hx => splice_new h.b_agree hx.2

lemma small_gap {s' : Side} (hx : gap (s.H s') x < 0) : rad x < 0.26 :=
  (sub_neg.mp hx).trans (((h.bg.geometry.geo.horizon s').range _ trivial).2)

lemma f_near (hx : 0.26 ≤ rad x) : (p).f =ᶠ[𝓝 x] 0 := by
  change (o).f =ᶠ[𝓝 x] 0
  exact notMem_tsupport_iff_eventuallyEq.mp
    (fun hm => (h.small_gap (h.bg.setup.cap.supported hm)).not_ge hx)

lemma settingsReg : (p).RegBase ⊤ (tube r.B) := by
  have hi := h.smooth .inner
  have ho := h.smooth .outer
  constructor
  · refine splice_reg ho.ell ?_ h.ell_agree
    exact fun _ hx => (hi.ell _ (h.maps_back hx).1).chain ((h.reg_back _ hx).lower le_top)
  · refine splice_reg ho.conn ?_ h.conn_agree
    exact fun _ hx => cAt_pullConn ((h.reg_back _ hx).lower le_top) (h.det_back hx)
      (hi.conn _ (h.maps_back hx).1)
  · refine splice_reg ho.T ?_ h.T_agree
    exact fun _ hx => cAt_pullVec ((h.reg_back _ hx).lower le_top) (h.det_back hx)
      (hi.T _ (h.maps_back hx).1)
  · refine splice_reg ho.b ?_ h.b_agree
    exact fun _ hx => cAt_pullCov ((h.reg_back _ hx).lower le_top)
      (hi.b _ (h.maps_back hx).1)
  · intro x _
    rcases le_or_gt (rad x) 1 with hx | hx
    · exact ho.f _ hx
    · exact (CAt.const _).congr (h.f_near (by linarith only [hx]))

omit h in
private lemma splice_shift {E : Type} {f g' : X 4 → E} {L : ℝ}
    (hf : shift L f = f) (hg : shift L g' = g') : shift L (splice f g') = splice f g' :=
  funext (splice_periodic (congrFun hf) (congrFun hg))

omit h in
private lemma neg_shift {E : Type} {f : X 4 → E} {L : ℝ}
    (hf : shift L f = f) : shift (-L) f = f :=
  funext (Periodic.neg (congrFun hf))

lemma settingsPer : (p).Periodic s.L := by
  have hi := h.bg.setup.inner.periodic
  have ho := h.bg.setup.cap.periodic
  constructor
  · exact ho.Lambda
  · refine ⟨s.L, fun x => ?_⟩
    change splice (o).ell ((i).ell ∘ r.back) (x + X.cons s.L 0) = splice _ _ _ + _
    unfold splice Function.comp
    rw [show rad (x + X.cons s.L 0) = _ from rad_echo .inner s.L x, h.back_echo,
        h.bg.setup.ell, h.bg.setup.ell]
    split
    · simpa [echo] using (ell_good 0 (-s.L)).shift .outer x
    · simpa [echo] using (ell_good 0 (-s.L)).shift .inner (r.back x)
  · refine splice_shift ho.conn ?_
    rw [shift_pullConn h.back_echo, neg_shift hi.conn]
  · refine splice_shift ho.T ?_
    rw [shift_pullVec h.back_echo, neg_shift hi.T]
  · refine splice_shift ho.b ?_
    rw [shift_pullCov h.back_echo, neg_shift hi.b]
  · exact ho.f

lemma cap : (p).Cap 0 s.L (s.H .outer) := by
  have ho := h.bg.setup.cap
  refine ⟨h.settingsPer, ho.scale, ho.gauge, ho.constraint, ho.supported, ?_⟩
  obtain ⟨d, hd, hc⟩ := ho.channels
  exact ⟨d, hd, hc.gauge, hc.constraint, hc.cap, hc.scale⟩

lemma room_enclosed : {x | gap (s.H .inner) x < 0} ⊆ interior r.enclosed := by
  intro x hx
  have hx' : rad x < 1 := lt_trans (h.small_gap hx) (by norm_num)
  have hy : r.R < r.ρ x := by
    by_contra! hn
    exact lt_asymm hx (h.room x ⟨hx'.le, hn.trans h.buffer.le⟩)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx'),
    (h.reg _ hx'.le).continuousAt.eventually (lt_mem_nhds hy)]
  exact fun _ hu hv => ⟨hu.le, hv.le⟩

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim

module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar.Flow

/-!
# The Cartesian chart

This module verifies the map properties
of the collar adjustment (in particular temporal Cartesian clock).
It also prepares transfer of estimates to LR charts.

* A `Shot` (from Flow) zooms into a neighborhood where we
  verified stability. We will use `Params.cart` to express
  Cartesian variables in this scaled chart. The positivity test
  in Flow applies.
* In the exterior: cover the core by shots; elsewhere the
  adjustment agrees with the stationary map. Deduce `pm_tends`
  and `pm_ok`.
* Late in the collar: shots of a particular type (`Chart.Lens`,
  scaling down to Scri). The scaled coordinates themselves have
  order-one bounds in LR charts there; thus `Lens.weak` reduces
  our task to estimates in the scaled charts.
* We also work out the relation of the scaled coordinate frame
  to a Cartesian null frame. The latter uses unnormalized angular
  vectors in this implementation (so the angular Gram block is
  simply the round metric in stereographic coordinates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Ultra Far
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

sb_fix_matrix

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## More identities for the stationary charts -/

def distance (l : ℝ) (z : V 4) := 1 / recip l z - z 1 / 2

def point (b : Bool) (z : V 4) := sph.param b (ang z)

namespace Params

variable (P : Params)

abbrev inv := Wedge.inv P.m P.T

def cart (l : ℝ) (b : Bool) (z : V 4) := Wedge.cart P.m P.T (P.stat l b z)

def back (l : ℝ) (b : Bool) (q : V 4) := P.read l b (P.inv q)

/-- Inside a (nondegenerate) scaled coordinate chart. -/
structure Window (l : ℝ) (z : V 4) : Prop extends P.Zoom l z where
  lp : 0 < l

theorem offset_eq (q : V 4) : offset q = Wedge.ret P.T q - P.seam := by
  unfold Wedge.ret seam A offset
  ring

variable {P} {l : ℝ} {z : V 4}

theorem Shot.win {l : Hy ℝ} {l₀ : ℝ} {z : Hy (V 4)} {z₀ : V 4} (h : P.Shot l l₀ z z₀) :
    Ev (P.Window l z) :=
  (h.zoom_ev.and h.lp).mono fun h => ⟨h.1,h.2⟩

namespace Window

variable (h : P.Window l z) (b : Bool)
include h

theorem eventually : ∀ᶠ v in 𝓝 z, P.Window l v :=
  h.toZoom.eventually.mono fun _ hv => ⟨hv,h.lp⟩

theorem recip_pos : 0 < recip l z := mul_pos h.lp h.pos

variable [Wedge.Chart]

theorem facts : Wedge.CartFacts P.m P.T (P.stat l b z) :=
  (h.strip b).zone.cartFacts (mul_pos h.belt.d.pos h.recip_pos) _

theorem low : P.stat l b z 0 ≤ 1/4 :=
  (abs_lt.mp h.belt.height_abs).2.le.trans (by norm_num)

theorem inv_cart : P.inv (P.cart l b z) = P.stat l b z := (h.facts b).inv_cart

theorem ret : Wedge.ret P.T (P.cart l b z) = z 1 :=
  (h.facts b).ret.trans (h.u_stat b)

theorem off : offset (P.cart l b z) = z 1 - P.seam := by
  rw [P.offset_eq, h.ret]

theorem cd_cart : ContDiffAt ℝ ∞ (P.cart l b) z :=
  (h.facts b).cd.comp z (h.cd_stat b)

theorem cd_back : ContDiffAt ℝ ∞ (P.back l b) (P.cart l b z) :=
  ContDiffAt.comp (f := P.inv) (P.cart l b z) (by rw [h.inv_cart]; exact h.cd_read b)
    (h.facts b).inv_cd

theorem back_cart : P.back l b (P.cart l b z) = z := by
  rw [back,h.inv_cart,h.read_stat b h.lp.ne']

theorem pm_cart [UIdx] : P.pm (P.cart l b z) = P.adjust l b z := by
  have he : sph.toSph (sp (P.stat l b z)) = theta b (ang z) :=
    Subtype.ext ((sph.incl_toSph (h.strip b).nz).trans (h.dir_stat b))
  unfold pm
  dsimp only
  rw [(show Wedge.inv _ _ _ = _ from h.inv_cart b), h.y_stat,h.u_stat,he]
  rfl

theorem back_ok : ∀ᶠ q in 𝓝 (P.cart l b z), P.Window l (P.back l b q) :=
  (h.cd_back b).continuousAt.eventually (by rw [h.back_cart]; exact h.eventually)

omit h in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar.Params.stat_read {p : V 4} (hp : Wedge.Zone P.m p)
    (hs : p ∈ stereoDom b) (hl : l ≠ 0) : P.stat l b (P.read l b p) = p := by
  change Wedge.w _ (Wedge.u _ p) (l * (y p / l))
    (sph.param b (sph.proj b (dir (sp p)))) = _
  rw [mul_div_cancel₀ _ hl,sph.param_proj b (rad_eq_one.mp (rad_dir hp.sp_ne)) hs.2,
    hp.1.retFacts.w_id]

theorem stat_back : P.stat l b ∘ P.back l b =ᶠ[𝓝 (P.cart l b z)] P.inv := by
  have he : ∀ᶠ p in 𝓝 (P.inv (P.cart l b z)), P.stat l b (P.read l b p) = p := by
    rw [h.inv_cart]
    filter_upwards [(h.strip b).zone.eventually,(isOpen_stereoDom b).mem_nhds (h.stereo_mem b)]
      with p hp hs using stat_read b hp hs h.lp.ne'
  exact (h.facts b).inv_cd.continuousAt.eventually he

theorem cart_back : P.cart l b ∘ P.back l b =ᶠ[𝓝 (P.cart l b z)] id :=
  ((h.stat_back b).fun_comp (Wedge.cart P.m P.T)).trans (h.facts b).cart_inv

theorem back_adjust : ∀ᶠ q in 𝓝 (P.cart l b z), ∀ [UIdx], P.adjust l b (P.back l b q) = P.pm q := by
  filter_upwards [h.back_ok b,h.cart_back b] with q hq he i
  rw [← hq.pm_cart]
  exact congrArg P.pm he

theorem distance_eq : Wedge.r P.m (P.stat l b z) = distance l z := by
  rw [Wedge.r_eq (h.low b),h.y_stat,h.u_stat,distance]

theorem distance_pos : 0 < distance l z :=
  h.distance_eq false ▸ (h.facts false).r_pos

theorem clock : P.cart l b z 0 = P.T + (1 / recip l z + z 1 / 2) := by
  rw [cart,Wedge.cart_zero,Wedge.s_eq (h.low b),h.y_stat,h.u_stat]

theorem space : sp (P.cart l b z) = distance l z • point b z := by
  rw [cart,Wedge.sp_cart,h.distance_eq,h.dir_stat,point]

theorem eq :
    P.cart l b z = tx (P.T + (1 / recip l z + z 1 / 2)) (distance l z • point b z) := by
  rw [← h.clock b, ← h.space,tx_sp]

theorem above : P.T < P.cart l b z 0 := by
  have h1 : P.stat l b z 0 < 1 := (h.strip b).height.2
  rw [cart, Wedge.cart_zero, lt_add_iff_pos_right]
  exact lt_of_le_of_ne ((h.facts b).s_nonneg.mpr h1.le) (Ne.symm fun he =>
    h1.ne ((h.facts b).s_zero.mp he))

end Window
end Params

/-! ## Its Jacobian -/

theorem cd_point (b : Bool) {k : ℕ∞ω} : ContDiff ℝ k (point b) :=
  (sph.contDiff_param ..).comp cd_ang

namespace Params.Window

variable [Wedge.Chart] {P : Params} {l : ℝ} {z : V 4} (h : P.Window l z) (b : Bool)
include h

private theorem rate {s : ℝ} {f : ℝ → V 4} {v : V 4} (hf : HasDerivAt f v s) (he : f s = z) :
    HasDerivAt (P.cart l b ∘ f)
      (tx (-(v 0) / (l*(z 0)^2) + v 1/2)
        ((-(v 0) / (l*(z 0)^2) - v 1/2) • point b z +
          distance l z • fderiv ℝ (sph.param b) (ang z) (ang v))) s := by
  subst z
  have hi (i : Fin 4) : HasDerivAt (fun t => f t i) (v i) s :=
    (hasFDerivAt_apply i (f s)).comp_hasDerivAt s hf
  have hr : HasDerivAt (fun t => 1 / recip l (f t)) (-(v 0) / (l*(f s 0)^2)) s := by
    have ha := ((hi 0).const_mul l).inv h.recip_pos.ne'
    have hl := h.lp.ne'
    have hp := h.pos.ne'
    have he : -(l * v 0) / (l * f s 0)^2 = -(v 0) / (l*(f s 0)^2) := by field_simp
    simp only [recip, one_div, ← he]
    exact ha
  have hu := (hi 1).div_const 2
  have hd := ((sph.contDiff_param b 1).contDiffAt.differentiableAt (by decide)).hasFDerivAt
    |>.comp_hasDerivAt s hf.sp.sp
  have hw := (hr.sub hu).smul hd
  rw [add_comm (_ : V 3)] at hw
  exact (((hr.add hu).const_add P.T).tx hw).congr_of_eventuallyEq
    ((hf.continuousAt.eventually h.eventually).mono fun _ hv => hv.eq b)

theorem speed (v : V 4) :
    fderiv ℝ (P.cart l b) z v =
      tx (-(v 0) / (l*(z 0)^2) + v 1/2)
        ((-(v 0) / (l*(z 0)^2) - v 1/2) • point b z +
          distance l z • fderiv ℝ (sph.param b) (ang z) (ang v)) := by
  have hf : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  exact ((h.cd_cart b).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf (by simp) |>.unique
      (h.rate b hf (by simp))

theorem positive {v : V 4} (hv : 0 < tick l z v) :
    0 < fderiv ℝ (P.cart l b) z v 0 := by
  rw [h.speed, tx_zero]
  have hp := mul_pos h.lp (pow_pos h.pos 2)
  have he : -(v 0) / (l*(z 0)^2) + v 1/2 = tick l z v / (l*(z 0)^2) := by
    rw [tick, add_div,mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
  rw [he]
  exact div_pos hv hp

end Params.Window

/-! ## Properties of the adjusted map -/

namespace Params

private theorem transfer {J A : Mat 4 4} (hd : (A * J).det ≠ 0) (c : Cone 4)
    (ht : ∀ v : V 4, v ≠ 0 → c.causal ((A * J) *ᵥ v) → 0 < (J *ᵥ v) 0) :
    A.det ≠ 0 ∧ (c.pull A).temporal (Pi.single 0 1) := by
  rw [Matrix.det_mul,mul_ne_zero_iff] at hd
  refine ⟨hd.1, ?_⟩
  intro w hw hn
  obtain ⟨v,rfl⟩ := mulVec_surjective_iff_det_ne.mpr hd.2 w
  rw [c.pull_causal hd.1,Matrix.mulVec_mulVec] at hw
  have hv : v ≠ 0 := by rintro rfl; exact hn (Matrix.mulVec_zero _)
  rw [single_dotProduct, one_mul]
  exact ht v hv hw

variable [Wedge.Chart] {P : Params}

namespace Window
variable [UIdx] {l : ℝ} {z : V 4} (h : P.Window l z) {b : Bool}
include h

theorem cd_pm (hc : ContDiffAt ℝ 120 (P.adjust l b) z) :
    ContDiffAt ℝ 120 P.pm (P.cart l b z) := by
  rw [← h.back_cart b] at hc
  exact (hc.comp _ ((h.cd_back b).of_le (by decide))).congr_of_eventuallyEq
    ((h.back_adjust b).mono fun _ he => he.symm)

theorem jac (hc : DifferentiableAt ℝ P.pm (P.cart l b z)) :
    jacmat P.pm (P.cart l b z) * jacmat (P.cart l b) z = jacmat (P.adjust l b) z := by
  rw [← jacmat_comp hc ((h.cd_cart b).differentiableAt (by decide))]
  exact Filter.EventuallyEq.jacmat_eq (h.eventually.mono fun _ hv => hv.pm_cart b)

end Window

theorem Shot.ok [Wedge.RefAPI] [FarAPI] {l : Hy ℝ} {l₀ : ℝ} {z : Hy (V 4)} {z₀ : V 4}
    (h : P.Shot l l₀ z z₀) (b : Bool) :
    Ev (Ok P.m P.T P.g P.pm (P.cart l b z)) := by
  have ha := h.adjust_scaled b
  filter_upwards [h.win, h.strip b, ha.pos_height, ha.jet.cd,
    h.seam_side b, h.det b, h.tick_pos b] with i hw hs hp hc he hd ht
  have hpm := hw.cd_pm hc
  have hj := hw.jac (hpm.differentiableAt (by decide))
  have hx := transfer (hj ▸ hd) (cone (P.g (P.adjust l b z)) (P.adjust l b z))
    (fun v hv hca => by
      rw [hj,jacmat_mulVec] at hca
      rw [jacmat_mulVec]
      exact hw.positive b (ht v hv hca))
  constructor
  · rw [hw.pm_cart]; exact hs.nz
  · rw [hw.pm_cart]; exact ⟨hp,hs.height.2.le⟩
  · rw [hw.pm_cart]; exact hs.label
  · rw [hw.pm_cart,y_adjust hs.nz, show Wedge.inv _ _ _ = _ from hw.inv_cart b,hw.y_stat]
  · rw [hw.pm_cart,hw.off,sub_nonpos]; exact he.1
  · rw [hw.pm_cart,hw.off,sub_eq_zero]; exact he.2
  · exact hpm.of_le (by decide)
  · exact hx.1
  · rw [hw.pm_cart]; exact hx.2
  · exact fun h => ((hw.above b).ne' h).elim

theorem Window.tends [Wedge.RefAPI] [FarAPI] {l : ℝ} {z : V 4}
    (h : P.Window l z) (b : Bool) :
    TendsCAt 110 uf (@pm P) P.inv (P.cart l b z) := by
  have ht : TendsCAt 120 uf (fun i => @adjust P i l b) (P.stat l b) z := by
    apply TendsCAt.of_nearJet (n := 120)
    intro v hv
    exact (Shot.adjust_scaled (show P.Shot l l v z from
      ⟨.of_forall h.lp,.const _,hv,h.toZoom⟩) b).jet
  rw [← h.back_cart b] at ht
  exact ((((h.cd_back b).of_le (by decide)).tendsCAt.andThen ht).congr
    ((tendsto_snd.eventually (h.back_adjust b)).mono fun z he => @he z.1)
    (h.stat_back b)).of_le (by decide)

end Params

/-! ## The exterior; off the adjustment region -/

namespace Params

/-- Exterior point. -/
def Area (P : Params) (q : V 4) : Prop := Exterior P.T q

def slack (P : Params) (q : V 4) := y (P.inv q)
def label (P : Params) (q : V 4) := Wedge.u P.m (P.inv q)

/-- Closed bounds necessary for adjustment to have any effect. -/
def Core (P : Params) (q : V 4) : Prop :=
  P.slack q ≤ P.width/2 ∧ |P.label q-P.seam| ≤ 2

variable {P : Params} {q : V 4}

namespace Area

variable (h : P.Area q)
include h

theorem upper : Wedge.ret P.T q < P.seam + 4 := by
  linarith [P.offset_eq q,h.2]

theorem outer : Wedge.Outer P.m P.T q :=
  ⟨P.mass,h.1,h.upper.trans P.room⟩

variable [Wedge.Chart]

theorem facts : Wedge.InvFacts P.m P.T q := h.outer.invFacts

theorem domain : Wedge.Zone P.m (P.inv q) := h.facts.zone

theorem height : P.inv q 0 ∈ Ioc 0 1 := ⟨h.facts.pos,h.facts.high⟩

theorem here : Wedge.CartFacts P.m P.T (P.inv q) :=
  h.domain.cartFacts h.facts.pos _

theorem there : Wedge.cart P.m P.T (P.inv q) = q := h.facts.cart_inv

theorem cd : ContDiffAt ℝ ∞ P.inv q :=
  h.there ▸ h.here.inv_cd

theorem slack_pos : 0 < P.slack q := by
  rw [slack,Wedge.y_eq h.domain.sp_ne]
  exact div_pos h.height.1 h.domain.D_pos

theorem ret : Wedge.ret P.T q = P.label q :=
  (congrArg _ h.there).symm.trans h.here.ret

theorem off : offset q = P.label q - P.seam := (P.offset_eq q).trans (by rw [h.ret])

theorem before : t (P.inv q) < P.edge :=
  lt_of_eq_of_lt h.domain.1.retFacts.t
    (Wedge.Chart.tA_strictMonoOn P.mass h.domain.1.retFacts.cut P.room (h.ret.ge.trans_lt h.upper))

theorem stationary (hq : ¬P.Core q) : ∀ᶠ x in 𝓝 q, ∀ [UIdx], P.pm x = P.inv x := by
  have he : ∀ᶠ x in 𝓝 q, P.width/2 ≤ P.slack x ∨ 2 ≤ |P.label x-P.seam| := by
    unfold Core at hq
    rcases not_and_or.mp hq with hr | hu
    · have hc : ContinuousAt P.slack q :=
        (differentiableAt_y h.domain.sp_ne).continuousAt.comp h.cd.continuousAt
      exact (hc.eventually (le_mem_nhds (not_le.mp hr))).mono fun _ => Or.inl
    · have hc : ContinuousAt P.label q :=
        h.domain.1.retFacts.cd.continuousAt.comp h.cd.continuousAt
      exact ((hc.sub continuousAt_const).abs.eventually
        (le_mem_nhds (not_le.mp hu))).mono fun _ => Or.inr
  filter_upwards [h.cd.continuousAt.eventually h.domain.eventually,he] with x hx he i
  change pack (y (P.inv x)) (P.blend (P.slack x) (P.label x) (sph.toSph (sp (P.inv x)))) = _
  rw [blend,weight_zero he,mix_zero,labelVec,label,hx.1.retFacts.Dof_u,
    sph.incl_toSph hx.sp_ne,Wedge.D,rad_smul_dir,pack_sp hx.sp_ne]

theorem tends_out (hq : ¬P.Core q) : TendsCAt 110 uf (@pm P) P.inv q :=
  (h.cd.of_le (by decide)).tendsCAt.congr
    ((tendsto_snd.eventually (h.stationary hq)).mono fun z he => (@he z.1).symm) .rfl

theorem jac :
    jacmat P.inv q * jacmat (Wedge.cart P.m P.T) (P.inv q) = 1 := by
  have he : P.inv ∘ Wedge.cart P.m P.T =ᶠ[𝓝 (P.inv q)] id := by
    filter_upwards [h.domain.eventually,(continuous_apply _).continuousAt.eventually
      (lt_mem_nhds h.height.1)] with p hp hpos
    exact (hp.cartFacts hpos _).inv_cart
  have hi := he.jacmat_eq
  have hc : ContDiffAt ℝ ∞ P.inv (Wedge.cart P.m P.T (P.inv q)) := h.here.inv_cd
  rwa [jacmat_id,jacmat_comp (hc.differentiableAt (by decide))
    (h.here.cd.differentiableAt (by decide)), h.there] at hi

omit h [Wedge.Chart] in
private theorem combo {p : V 4} {m : Mat 4 4} (h : DN m p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (cone m p).temporal (a • dt p - b • dy p) := by
  intro v hv hn
  have ht := h.mono_dt v hv
  have hy := h.mono_neg_dy v hv
  rw [neg_dotProduct] at hy
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    sub_eq_add_neg,← mul_neg]
  rcases ht.lt_or_eq with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos ha ht) (mul_nonneg hb.le hy)
  · have hs := h.temporal v hv hn
    rw [sub_dotProduct, ← ht, zero_sub] at hs
    rw [← ht,mul_zero,zero_add]
    exact mul_pos hb hs

theorem ok_out [UIdx] (hq : ¬P.Core q) (hd : DN (P.g (P.inv q)) (P.inv q)) :
    Ok P.m P.T P.g P.pm q := by
  have he : P.pm =ᶠ[𝓝 q] P.inv := (h.stationary hq).mono fun _ hx => hx
  have h0 := he.self_of_nhds
  obtain ⟨a,ha,b,hb,hw⟩ := h.here.dt
  have ht := transfer (J := jacmat _ (P.inv q)) (A := jacmat P.inv q)
    (by rw [h.jac,Matrix.det_one]; exact one_ne_zero)
    (cone (P.g (P.inv q)) (P.inv q)) (fun v hv hc => by
      rw [h.jac,Matrix.one_mulVec] at hc
      change 0 < jacmat _ _ 0 ⬝ᵥ v
      rw [hw]
      exact combo hd ha hb v hc hv)
  have hr := h.domain.1.retFacts
  have hm := Wedge.Chart.tA_strictMonoOn P.mass
  have hs := P.seam_lt.trans P.room
  constructor
  · rw [h0]; exact h.domain.sp_ne
  · rw [h0]; exact h.height
  · rw [h0]; exact h.before
  · rw [h0]
  · rw [h0,hr.t,h.off,sub_nonpos]; exact hm.le_iff_le hr.cut hs
  · rw [h0,hr.t,h.off,sub_eq_zero]; exact hm.eq_iff_eq hr.cut hs
  · exact (h.cd.of_le (by decide)).congr_of_eventuallyEq he
  · rw [he.jacmat_eq]; exact ht.1
  · rw [h0,he.jacmat_eq]; exact ht.2
  · exact fun _ => he

end Area
end Params

/-! ## Covering the core -/

namespace Params

variable (P : Params)

/-- Compact box of possible zoom coordinates. -/
def box : Set (V 4) :=
  (fun q : ℝ × V 2 => tx 1 (tx q.1 q.2)) ''
    (Metric.closedBall P.seam 2 ×ˢ Metric.closedBall 0 1)

theorem compact : IsCompact P.box :=
  ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).image
    (continuous_const.tx (continuous_fst.tx continuous_snd))

variable {P}

theorem box_small {z : V 4} (hz : z ∈ P.box) : ‖ang z‖ < 2 := by
  obtain ⟨_,⟨_,ha⟩,rfl⟩ := hz
  rw [Metric.mem_closedBall, dist_zero_right] at ha
  exact ha.trans_lt (by norm_num)

variable [Wedge.Chart]

theorem zoom {z : V 4} (hz : z ∈ P.box) {l : ℝ} (hl : l ∈ Icc 0 (P.width/2)) :
    P.Zoom l z := by
  obtain ⟨q,⟨hu,_⟩,rfl⟩ := hz
  refine ⟨zero_lt_one, (show |q.1-P.seam| ≤ 2 from hu).trans_lt (by norm_num), ?_⟩
  change |l*1| < _
  rw [mul_one,abs_of_nonneg hl.1]
  exact hl.2.trans_lt (half_lt_self P.wide)

omit [Wedge.Chart] in
private theorem cover_stereo {p : V 4} (hp : sp p ≠ 0) :
    ∃ b, p ∈ stereoDom b ∧ ‖sph.proj b (dir (sp p))‖ ≤ 1 := by
  obtain ⟨b,z,rfl,h⟩ := stereo_cover hp
  refine ⟨b,stereo_mem ..,?_⟩
  change ‖ang (toStereo b (stereo b z))‖ ≤ _
  rw [toStereo_stereo]
  exact h

theorem Area.cover {q : V 4} (h : P.Area q) (hq : P.Core q) :
    ∃ b, ∃ z ∈ P.box, P.cart (P.slack q) b z = q := by
  obtain ⟨b,hs,ha⟩ := cover_stereo h.domain.sp_ne
  refine ⟨b,P.read (P.slack q) b (P.inv q),?_,?_⟩
  · rw [read, show y (P.inv q) = P.slack q from rfl,
      div_self h.slack_pos.ne']
    exact ⟨(_, _), ⟨hq.2,Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le ha)⟩, rfl⟩
  · rw [cart,stat_read b h.domain hs h.slack_pos.ne',h.there]

omit [Wedge.Chart] in
private theorem ev_bool {Q : Hy (Bool → Prop)} (h : Ev (∃ b, Q b)) : ∃ b, Ev (Q b) :=
  (ev_or.mp (show Ev (Q false ∨ Q true) from h.mono fun ⟨b,hb⟩ => by
    cases b with
    | false => exact Or.inl hb
    | true => exact Or.inr hb)).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

theorem shot {q : Hy (V 4)} (ha : Ev (P.Area q)) (hq : Ev (P.Core q)) :
    ∃ (b : Bool) (l₀ : ℝ) (z : Hy (V 4)) (z₀ : V 4),
      P.Shot (P.slack q) l₀ z z₀ ∧ Ev (P.cart (P.slack q) b z = q) ∧ ‖ang z₀‖ < 2 := by
  have hp : Ev (0 < P.slack q) := ha.mono fun h => h.slack_pos
  obtain ⟨l₀,hl₀,hl⟩ := near_of_isCompact (x := P.slack q) isCompact_Icc
    ((hp.and hq).mono fun h => ⟨h.1.le,h.2.1⟩)
  obtain ⟨b,hb⟩ := ev_bool ((ha.and hq).mono fun h => h.1.cover h.2)
  obtain ⟨z,hz⟩ := ev_exists.mp hb
  obtain ⟨z₀,hz₀,hn⟩ := near_of_isCompact P.compact hz.left
  exact ⟨b,l₀,z,z₀,⟨hp,hl,hn,zoom hz₀ hl₀⟩,hz.right,box_small hz₀⟩

section
variable (P) [Wedge.RefAPI] [FarAPI]

theorem pm_tends (q : V 4) (hq : Exterior P.T q) :
    TendsCAt 110 uf (@pm P) P.inv q := by
  have ha : P.Area q := hq
  by_cases hc : P.Core q
  · obtain ⟨b,z,hz,he⟩ := ha.cover hc
    rw [← he]
    exact Window.tends ⟨zoom hz ⟨ha.slack_pos.le,hc.1⟩,ha.slack_pos⟩ b
  · exact ha.tends_out hc

theorem pm_ok : Ev (∀ q, Exterior P.T q → Ok P.m P.T P.g P.pm q) := by
  apply ev_forall.mpr
  intro q
  rw [ev_imp]
  intro (ha : Ev (P.Area q))
  by_cases hc : Ev (P.Core q)
  · obtain ⟨b,l₀,z,z₀,h,he,-⟩ := shot ha hc
    filter_upwards [h.ok b,he] with i hi he
    exact he ▸ hi
  · filter_upwards [ha,ev_not.mpr hc,P.raw] with i ha hc hr
    obtain ⟨_,hr⟩ := hr
    exact ha.ok_out hc (hr.vac _ ha.domain.sp_ne ha.height ha.before).dn.self_of_nhds

end
end Params

/-! ## Covering late in the collar -/

/-- Setup for scaled estimates late in the collar. -/
structure Chart where
  P : Params
  s : Scale
  b : Bool

namespace Chart

variable (B : Chart)

abbrev l : Hy ℝ := B.s.lam
abbrev map : Hy (V 4 → V 4) := B.P.cart B.l B.b

structure Lens (z : Hy (V 4)) (z₀ : V 4) : Prop extends B.P.Shot B.l 0 z z₀ where
  label : |z₀ 1-B.P.seam| < 3/2
  stereo : ‖ang z₀‖ < 2

end Chart

namespace Params

private theorem escape {q : Hy (V 4)} (ht : Near atTop (q 0)) :
    Tendsto @q uf (cocompact (V 4)) := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  refine tendsto_atTop_mono' _ (.of_forall ?_) ht.tendsto
  intro i
  exact (le_abs_self _).trans (norm_le_pi_norm (@q i) 0)

variable [Wedge.Chart]

theorem cover_late (P : Params) {q : Hy (V 4)} (ht : Near atTop (q 0))
    (hq : Ev (|offset q| ≤ 1)) :
    ∃ (s : Scale) (b : Bool) (z : Hy (V 4)) (z₀ : V 4),
      (Chart.mk P s b).Lens z z₀ ∧ Ev (P.cart s.lam b z = q) := by
  have ha : Ev (P.Area q) :=
    ((ht.ev (eventually_ge_atTop P.T)).and hq).mono fun h => ⟨h.1,(le_abs_self _).trans h.2⟩
  have hs : Near (𝓝 0) (P.slack q) :=
    (Wedge.Chart.tendsto_y_inv ..).comp
      (tendsto_inf.2 ⟨escape ht,tendsto_principal.mpr (ha.mono fun h => h.outer)⟩)
  have hc : Ev (P.Core q) := by
    filter_upwards [ha,hq,hs.ev (ge_mem_nhds (half_pos P.wide))] with i ha hq hs
    rw [ha.off] at hq
    exact ⟨hs,hq.trans (by norm_num)⟩
  obtain ⟨b,l₀,z,z₀,h,he,hz₀⟩ := shot ha hc
  obtain rfl := h.scale.unique hs
  refine ⟨⟨_,h.lp,hs⟩,b,z,z₀,⟨h,?_,hz₀⟩,he⟩
  have hb : |z₀ 1-P.seam| ≤ 1 := by
    apply le_of_tendsto (((h.point.apply 1).tendsto.sub tendsto_const_nhds).abs)
    filter_upwards [h.win,he,hq] with i hw he hq
    rw [← he,hw.off] at hq
    exact hq
  exact hb.trans_lt (by norm_num)

end Params

/-! ## Scaled position variables -/

/-- Distance times `recip`. -/
def span (l : ℝ) (z : V 4) := 1 - recip l z * z 1 / 2

namespace Params

/-- Time times `recip`. -/
def age (P : Params) (l : ℝ) (z : V 4) := 1 + recip l z * (P.T + z 1 / 2)

def ratio (P : Params) (l : ℝ) (z : V 4) := span l z / P.age l z

namespace Window

variable {P : Params} {l : ℝ} {z : V 4} (h : P.Window l z)
include h

theorem span_eq : recip l z * distance l z = span l z := by
  rw [distance,mul_sub,mul_one_div_cancel h.recip_pos.ne',mul_div_assoc',span]

variable [Wedge.Chart]

theorem span_pos : 0 < span l z :=
  h.span_eq ▸ mul_pos h.recip_pos h.distance_pos

variable (b : Bool)

theorem t_pos : 0 < P.cart l b z 0 :=
  lt_trans (lt_of_lt_of_le (by norm_num) P.time) (h.above b)

theorem age_eq : recip l z * P.cart l b z 0 = P.age l z := by
  rw [h.clock,mul_add,mul_add,mul_one_div_cancel h.recip_pos.ne',age]
  ring

theorem age_pos : 0 < P.age l z :=
  h.age_eq false ▸ mul_pos h.recip_pos (h.t_pos false)

theorem l_time : l * P.cart l b z 0 = P.age l z / z 0 :=
  (eq_div_iff h.pos.ne').mpr (by rw [mul_right_comm,← h.age_eq b]; rfl)

theorem ratio_pos : 0 < P.ratio l z :=
  div_pos h.span_pos h.age_pos

theorem ratio_eq : P.ratio l z = (P.cart l b z 0)⁻¹ * distance l z := by
  rw [ratio, ← h.span_eq, ← h.age_eq b,mul_div_mul_left _ _ h.recip_pos.ne', inv_mul_eq_div]

theorem n_eq : LR.n (P.cart l b z) = P.ratio l z • point b z := by
  rw [LR.n,LR.t,h.space,h.ratio_eq b,mul_smul]

end Window
end Params

namespace Chart

abbrev Y (B : Chart) : Hy (V 4 → ℝ) := recip B.l
abbrev R (B : Chart) : Hy (V 4 → ℝ) := span B.l

namespace Lens

variable {B : Chart} {z : Hy (V 4)} {z₀ : V 4} (h : B.Lens z z₀)
include h

theorem tiny : NearJet 120 B.Y (fun _ => 0) z z₀ :=
  h.recip_jet.congr (.of_forall .rfl) (.of_forall fun _ => zero_mul _)

theorem jet_R : NearJet 120 B.R (fun _ => 1) z z₀ := by
  have hi := h.tiny.mul ((NearJet.id h.point).apply 1)
  have hh := hi.post ((contDiffAt_const (c := (1:ℝ))).sub (contDiffAt_id.div_const 2))
  exact hh.congr (.of_forall .rfl)
    (.of_forall fun _ => by simp)

theorem jet_age : NearJet 120 (B.P.age B.l) (fun _ => 1) z z₀ := by
  have hu := ((NearJet.id (n := 120) h.point).apply 1).post
    ((contDiffAt_const (c := B.P.T)).add (contDiffAt_id.div_const 2))
  exact ((NearJet.fixed h.point).add (h.tiny.mul hu)).congr (.of_forall .rfl)
    (.of_forall fun _ => by simp)

theorem jet_ratio : NearJet 120 (B.P.ratio B.l) (fun _ => 1) z z₀ :=
  (((h.jet_R.prodMk h.jet_age).post
    (contDiffAt_fst.div contDiffAt_snd one_ne_zero))).congr (.of_forall .rfl)
    (.of_forall fun _ => div_one _)

variable [Wedge.Chart]

theorem near_time : Near (𝓝 (1 / z₀ 0)) (B.l * B.map z 0) :=
  (h.jet_age.near.div (h.point.apply 0) h.zoom.pos.ne').congr
    (h.win.mono fun hw => (hw.l_time _).symm)

/-- Weight conversion, including fractional powers. -/
theorem power (d : ℕ) :
    B.s.power d ≲ (B.map z 0) ^ (-(d:ℝ)/4) := by
  have hp : 0 < 1 / z₀ 0 := one_div_pos.mpr h.zoom.pos
  have hn : Near (𝓝 ((1/z₀ 0)^((d:ℝ)/4))) ((B.l * B.map z 0)^((d:ℝ)/4)) :=
    h.near_time.tendsto.rpow_const (.inl hp.ne')
  calc
    _ ≐ ((B.l * B.map z 0)^((d:ℝ)/4)) * ((B.map z 0) ^ (-(d:ℝ)/4)) := ?_
    _ ≲ 1 * ((B.map z 0) ^ (-(d:ℝ)/4)) := (bounded_one hn).mul (.refl _)
    _ ≐ _ := .of_ev_eq (.of_forall (one_mul _))
  apply SameOrder.of_ev_eq
  filter_upwards [h.win,B.s.root_pos,B.s.power_raw] with i hw hr he
  have ht : 0 < B.map z 0 := hw.t_pos _
  rw [Real.mul_rpow hw.lp.le ht.le,mul_assoc,← Real.rpow_add ht, neg_div,add_neg_cancel,
    Real.rpow_zero,mul_one, ← (show B.s.root ^ (4:ℕ) = B.l from he),
    ← Real.rpow_natCast_mul hr.le,show (4:ℕ) * ((d:ℝ)/4) = (d:ℝ) by push_cast; ring,
    Real.rpow_natCast,Scale.power,zpow_natCast]

end Lens
end Chart

/-! ## Transition from LR charts -/

/-- The inverse scaled chart is regular in LR coordinates:
the direction via LR's `n`, and the label by a difference of
squares rather than subtracting two large quantities. -/
private def zoneKey (T l : ℝ) (q : V 4) := l * (q 0 - T - Wedge.ret T q / 2)

theorem rad_point (b : Bool) (z : V 4) : rad (point b z) = 1 :=
  sph.rad_incl (theta b (ang z))

namespace Params.Window

variable [Wedge.Chart] {P : Params} {l : ℝ} {z : V 4} (h : P.Window l z) (b : Bool)
include h

private theorem key : zoneKey P.T l (P.cart l b z) = (z 0)⁻¹ := by
  rw [zoneKey,h.ret,h.clock,add_sub_cancel_left,add_sub_cancel_right,recip]
  have := h.lp.ne'
  field_simp

private theorem inverse_formula :
    tx (zoneKey P.T l (P.cart l b z))⁻¹
      (tx (Wedge.ret P.T (P.cart l b z)) (sph.proj b (dir (LR.n (P.cart l b z))))) = z := by
  rw [h.key,h.ret,h.n_eq,dir_smul h.ratio_pos,dir_eq (rad_point ..),
    point,sph.proj_param,inv_inv]
  exact putU_self z

private theorem inverse_germ :
    ∀ᶠ q in 𝓝 (P.cart l b z), P.back l b q =
      tx (zoneKey P.T l q)⁻¹ (tx (Wedge.ret P.T q) (sph.proj b (dir (LR.n q)))) := by
  filter_upwards [h.back_ok b,h.cart_back b] with q hq he
  have hf := hq.inverse_formula b
  rw [show P.cart _ _ _ = q from he] at hf
  exact hf.symm

end Params.Window

private theorem ret_Q {q : V 4} (hq : LR.Inside q) (T : ℝ) :
    Wedge.ret T q = LR.Q q * (1 + rad (LR.n q))⁻¹ - T := by
  have hp := hq.t_pos
  have h1 : 0 < 1 + rad (LR.n q) := add_pos_of_pos_of_nonneg zero_lt_one (rad_nonneg _)
  unfold Wedge.ret
  rw [show q 0 = LR.t q from rfl, ← div_eq_mul_inv]
  congr 1
  apply (eq_div_iff h1.ne').mpr
  rw [LR.n,rad_smul,abs_of_pos (inv_pos.mpr hp),LR.Q,← rad_sq]
  field_simp
  ring

namespace Chart.Lens

variable {B : Chart} {z : Hy (V 4)} {z₀ : V 4} (h : B.Lens z z₀)
include h

theorem color : Ev (|z 1-B.P.seam| < 3/2) :=
  (h.point.apply 1).ev
    ((continuous_id.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds h.label))

variable [Wedge.Chart]

private theorem good : LR.Good (B.map z) := by
  change Ev (LR.Inside (B.map z))
  filter_upwards [h.win,h.color] with i hw hu
  have ht := hw.off B.b
  unfold offset at ht
  change rad (sp (B.P.cart _ _ _)) < B.P.cart _ _ _ 0
  linarith [(abs_lt.mp hu).1]

private theorem bounded_Q : LR.Q (B.map z) ≲ 1 := by
  refine bound_one_iff.mpr ⟨7,?_⟩
  filter_upwards [h.win,h.color,h.good.ev] with i hw hu hi
  rw [abs_of_pos hi.Q_pos]
  refine hi.Q_le_twice.trans ?_
  have ht : LR.t (B.map z) - rad (sp (B.map z)) - 2 = _ := hw.off B.b
  linarith [(abs_lt.mp hu).2]

private theorem near_n : Near (𝓝 (point B.b z₀)) (LR.n (B.map z)) := by
  have hn := h.jet_ratio.near.smul (h.point.map_nhds ((cd_point B.b (k := 0)).continuous.continuousAt))
  rw [one_smul] at hn
  exact hn.congr (h.win.mono fun hw => (hw.n_eq _).symm)

private theorem transition (k : ℕ) :
    LR.J k 1 (B.P.back B.l B.b) (B.map z) := by
  have hp := h.good
  have hn : point B.b z₀ ≠ 0 :=
    sph.incl_ne_zero (theta B.b (ang z₀))
  have hd : sph.denom B.b (dir (point B.b z₀)) ≠ 0 := by
    rw [dir_eq (rad_point ..),point,sph.denom_param]
    exact (sph.factor_pos _).ne'
  have ha := hp.j_n.map_jet (k := k) hp (JetAt.of_near
    ((sph.contDiffAt_proj _ _ hd).comp _ (contDiffAt_dir hn)) h.near_n)
  have hg := hp.j_n.map_jet (k := k) hp (JetAt.of_near
    (((contDiffAt_const (c := (1:ℝ))).add (contDiffAt_rad hn)).inv
      (by rw [rad_point]; norm_num)) h.near_n)
  have hu : LR.J k 1 (Wedge.ret B.P.T) (B.map z) :=
    (((hp.j_Q.mono h.bounded_Q).smul_one_left hg).sub (.std _)).congr_inside hp
      (fun _ hq => ret_Q hq B.P.T)
  have ht : LR.J k 1 (fun q => B.l * LR.t q) (B.map z) :=
    ((LR.J.const_real (.refl B.l)).mul (LR.j_t _)).mono (bounded_one h.near_time)
  have hl : LR.J k 1 (fun _ => B.l) (B.map z) := .const_real (bounded_one h.scale)
  have hk : LR.J k 1 (zoneKey B.P.T B.l) (B.map z) := by
    refine ((ht.sub (hl.smul_one_left (.std B.P.T))).sub
      (hl.smul_one_left (hu.smul_one_left (.std (2:ℝ)⁻¹)))).congr_all ?_
    intro i q
    simp only [zoneKey,mul_sub,LR.t,div_eq_mul_inv,smul_eq_mul]
  have hkn : Near (𝓝 (z₀ 0)⁻¹) (zoneKey B.P.T B.l (B.map z)) :=
    ((h.point.apply 0).inv h.zoom.pos.ne').congr (h.win.mono fun hw => (hw.key _).symm)
  have hi := hk.map_jet hp (JetAt.of_near
    (contDiffAt_id.inv (inv_ne_zero h.zoom.pos.ne')) hkn)
  exact (hi.tx ((hu.prodMk ha).map (txCLE 2).toContinuousLinearMap)).congr hp
    (h.win.mono fun hw => hw.inverse_germ _)

private theorem to_J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {k : ℕ} {q : Hy (V 4)} {w : Hy ℝ}
    (hq : Ev (B.map z = q)) (d : ℕ) (hf : Est B.s k d z (fun x => f (B.map x)))
    (hw : Ev (w = q 0 ^ (-(d:ℝ)/4))) :
    LR.J k w f q := by
  have hj : LR.J k (B.s.power d) f (B.map z) :=
    ((h.transition k).map_jet h.good (hf.jet.congr_point
      (h.win.mono fun hw => (hw.back_cart _).symm))).congr h.good
        (h.win.mono fun hw => (hw.cart_back _).mono fun _ he => congrArg f he.symm)
  have hb : B.s.power d ≲ w := by
    refine (h.power d).trans (.of_ev_eq ?_)
    filter_upwards [hq,hw] with i he hw
    rw [he,hw]
  exact (hj.mono hb).jet.congr (hq.mono fun he => by rw [he])

/-- Transfer of scaled estimates to the LR charts. -/
theorem weak {g : Hy Field} {q : Hy (V 4)}
    (hq : Ev (B.map z = q))
    (hf : Est B.s 64 2 z (fun x => LR.dev g (B.map x)))
    (hd : Est B.s 63 4 z (fun x => pd 0 g (B.map x)))
    (hl : Est B.s 64 5 z (fun x => LR.dev g (B.map x) *ᵥ LR.L (B.map x)))
    (ht : Est B.s 63 5 z (fun x => (eta 4 * pd 0 g (B.map x)).trace)) :
    Weak g q := by
  refine ⟨h.to_J hq 2 hf ?_, h.to_J hq 4 hd ?_, h.to_J hq 5 hl ?_, h.to_J hq 5 ht ?_⟩
  · exact .of_forall (by norm_num)
  · filter_upwards [hq,h.good.t_pos] with i he hp
    unfold LR.t at hp
    rw [← he, show -(↑(4:ℕ):ℝ)/4 = -1 by norm_num,Real.rpow_neg hp.le,Real.rpow_one]
  · exact .of_forall (by norm_num)
  · exact .of_forall (by norm_num)

end Chart.Lens

/-! ## Cartesian null frame and algebra -/

open _root_.Matrix

abbrev idx (i : Fin 2) : Fin 4 := i.succ.succ

@[elab_as_elim]
def cases4 {motive : Fin 4 → Sort*} (z : motive 0) (u : motive 1)
    (a : ∀ i, motive (idx i)) (i : Fin 4) : motive i :=
  Fin.cases z (Fin.cases u a) i

theorem idx_ne_zero (i : Fin 2) : idx i ≠ 0 := Fin.succ_ne_zero _
theorem idx_ne_one (i : Fin 2) : idx i ≠ 1 := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
theorem idx_inj {i j : Fin 2} : idx i = idx j ↔ i = j := by simp [idx]

theorem sum4 (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + ∑ i, f (idx i)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  rfl

theorem σ_eq (G : Mat 4 4) (i j : Fin 2) : σ G i j = G (idx i) (idx j) := rfl

theorem trace_pull {n : ℕ} (G H : Mat n n) {A : Mat n n} (h : A.det ≠ 0) :
    ((pull G A)⁻¹ * pull H A).trace = (G⁻¹ * H).trace := by
  have he : A⁻¹ᵀ * Aᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ h.isUnit,transpose_one]
  rw [inv_pull,pull, ← mul_assoc, ← mul_assoc, mul_assoc _ A⁻¹ᵀ, he, mul_one,
    trace_mul_cycle, ← mul_assoc, mul_nonsing_inv _ h.isUnit,one_mul]

/-- Gram block for a null basis. -/
def gram (Q : Mat 2 2) : Mat 4 4 :=
  of fun i => Fin.cases (Pi.single 1 (-1))
    (Fin.cases (Pi.single 0 (-1)) (fun i => tx 0 (tx 0 (Q i)))) i

namespace gram
variable (Q : Mat 2 2)

theorem row0 : gram Q 0 = Pi.single 1 (-1) := rfl
theorem row1 : gram Q 1 = Pi.single 0 (-1) := rfl
theorem row (i : Fin 2) : gram Q (idx i) = tx 0 (tx 0 (Q i)) := rfl

theorem a0 (i : Fin 2) : gram Q (idx i) 0 = 0 := rfl
theorem a1 (i : Fin 2) : gram Q (idx i) 1 = 0 := rfl
theorem aa (i j : Fin 2) : gram Q (idx i) (idx j) = Q i j := rfl

variable (G : Mat 4 4)

theorem mul0 (j : Fin 4) : (gram Q * G) 0 j = -G 1 j := by
  rw [mul_apply,row0,sum4]
  simp [idx_ne_one]

theorem mul1 (j : Fin 4) : (gram Q * G) 1 j = -G 0 j := by
  rw [mul_apply,row1,sum4]
  simp

theorem mula (i : Fin 2) (j : Fin 4) :
    (gram Q * G) (idx i) j = ∑ k, Q i k * G (idx k) j := by
  rw [mul_apply,sum4,a0,a1,zero_mul,zero_mul,zero_add,zero_add]
  rfl

theorem mulaa (i j : Fin 2) :
    (gram Q * G) (idx i) (idx j) = (Q * σ G) i j :=
  mula Q G i _

theorem trace_mul : (gram Q * G).trace = -G 1 0 + (-G 0 1 + (Q * σ G).trace) := by
  simp only [Matrix.trace,diag_apply]
  rw [sum4,mul0,mul1]
  simp only [mulaa]

theorem screen : σ (gram Q) = Q := rfl

variable {Q}
theorem cancel (hd : Q.det ≠ 0) : gram Q⁻¹ * gram Q = 1 := by
  ext i j
  cases i using cases4 with
  | z => rw [mul0,row1,one_apply,Pi.single_apply]; simp [eq_comm]; split <;> simp
  | u => rw [mul1,row0,one_apply,Pi.single_apply]; simp [eq_comm]; split <;> simp
  | a i =>
    cases j using cases4 with
    | z => rw [mula,one_apply,ite_eq_right (idx_ne_zero i)]; simp [a0]
    | u => rw [mula,one_apply,ite_eq_right (idx_ne_one i)]; simp [a1]
    | a j =>
      rw [mulaa,screen,nonsing_inv_mul _ hd.isUnit,one_apply,one_apply]
      simp only [idx_inj]

theorem inv (hd : Q.det ≠ 0) : (gram Q)⁻¹ = gram Q⁻¹ :=
  inv_eq_left_inv (cancel hd)

theorem det (hd : Q.det ≠ 0) : (gram Q).det ≠ 0 := by
  have he := congrArg Matrix.det (cancel hd)
  rw [det_mul,det_one] at he
  exact right_ne_zero_of_mul (he.symm ▸ one_ne_zero)

end gram

def roundMetric (z : V 4) := SkyChart.qStereo (ang z)

theorem round_det (z : V 4) : (roundMetric z).det ≠ 0 := by
  rw [roundMetric,SkyChart.qStereo,det_smul,det_one,mul_one]
  exact (pow_pos (pow_pos (sph.factor_pos _) _) _).ne'

theorem round_cd {k : ℕ∞ω} : ContDiff ℝ k roundMetric :=
  (((sph.contDiff_factor _).comp cd_ang).pow 2).smul contDiff_const

theorem round_putU (u : ℝ) (z : V 4) : roundMetric (putU u z) = roundMetric z := rfl

def tangent (b : Bool) (i : Fin 2) (z : V 4) := pd i (sph.param b) (ang z)

theorem tangent_cd (b : Bool) (i : Fin 2) : ContDiff ℝ ∞ (tangent b i) :=
  ((sph.contDiff_param b ∞).pd i (by decide)).comp cd_ang

def frame (b : Bool) (z : V 4) : Mat 4 4 :=
  (of fun i => Fin.cases (tx 1 (point b z))
    (Fin.cases (tx (1/2) ((-1/2 : ℝ) • point b z)) (fun j => tx 0 (tangent b j z))) i)ᵀ

namespace frame

variable (b : Bool) (z : V 4)

theorem col0 : (frame b z).col 0 = tx 1 (point b z) := rfl

theorem col1 : (frame b z).col 1 = tx (1/2) ((-1/2 : ℝ) • point b z) := rfl

theorem col (i : Fin 2) : (frame b z).col (idx i) = tx 0 (tangent b i z) := rfl

theorem put (u : ℝ) : frame b (putU u z) = frame b z := rfl

theorem cd : ContDiff ℝ ∞ (frame b) := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z => (frame b z).col i) := by
    intro i
    cases i using cases4 with
    | z => simp only [col0]; exact contDiff_const.tx (cd_point b)
    | u => simp only [col1]; exact contDiff_const.tx (contDiff_const.fun_smul (cd_point b))
    | a i => simp only [col]; exact contDiff_const.tx (tangent_cd b i)
  exact show ContDiff ℝ ∞ (fun z i j => (frame b z).col j i) from
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mp (hc j) i

private theorem unit : point b z ⬝ᵥ point b z = 1 := sph.param_unit ..

private theorem orth (i : Fin 2) : tangent b i z ⬝ᵥ point b z = 0 := by
  have hp := (sph.contDiff_param b 1).differentiable (by decide) (ang z)
  have he := pd_dotProduct (d := i) hp hp
  rw [show (fun a => sph.param b a ⬝ᵥ sph.param b a) = (fun _ : V 2 => 1)
      from funext (sph.param_unit b),pd_const,dotProduct_comm (sph.param b (ang z))] at he
  unfold tangent point
  linarith

private theorem orth' (i : Fin 2) : point b z ⬝ᵥ tangent b i z = 0 :=
  (dotProduct_comm ..).trans (orth ..)

private theorem inner (i j : Fin 2) :
    tangent b i z ⬝ᵥ tangent b j z = roundMetric z i j := by
  rw [tangent,tangent,pd,pd,sph.dot_fderiv_param,single_dotProduct,one_mul,
    roundMetric,SkyChart.qStereo,Matrix.smul_apply,smul_eq_mul,Pi.single_apply,one_apply]

theorem gram_eq : pull (eta 4) (frame b z) = gram (roundMetric z) := by
  ext i j
  rw [pull_apply]
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [col0,col1,col,bil_eta_tx,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      unit,orth,orth',inner,gram.row0,gram.row1,gram.a0,gram.a1,gram.aa] <;>
    norm_num [idx_ne_one]

theorem det : (frame b z).det ≠ 0 :=
  (pull_det_ne_iff.mp ((gram_eq b z).symm ▸ gram.det (round_det z))).2

theorem cd_inv : ContDiff ℝ ∞ (fun z => (frame b z)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun _ => (cd b).contDiffAt.matrix_inv (det b _)

theorem trace (G : Mat 4 4) :
    let F := pull G (frame b z)
    (eta 4 * G).trace = -F 1 0 + (-F 0 1 + ((roundMetric z)⁻¹ * σ F).trace) := by
  have he := trace_pull (eta 4) G (det b z)
  rw [inv_eta,gram_eq,gram.inv (round_det z),gram.trace_mul] at he
  exact he.symm

end frame

theorem ang0 : ang (Pi.single 0 1) = 0 := by rw [ang,sp_single_zero,sp_zero]
theorem ang1 : ang (Pi.single 1 1) = 0 := by
  rw [ang,show (1:Fin 4) = (0 : Fin 3).succ from rfl,sp_single_succ,sp_single_zero]
theorem anga (i : Fin 2) : ang (Pi.single (idx i) 1) = Pi.single i 1 := by
  rw [ang,idx,sp_single_succ,sp_single_succ]

/-- Coefficient relating the physical null frame to the zoom
coordinate basis, with conformal weight taken out. -/
def coeff (l : ℝ) (z : V 4) (i : Fin 4) : ℝ :=
  Fin.cases (-(z 0)) (Fin.cases (recip l z)⁻¹ (fun _ => (span l z)⁻¹)) i

theorem coeff0 (l : ℝ) (z : V 4) : coeff l z 0 = -(z 0) := rfl
theorem coeff1 (l : ℝ) (z : V 4) : coeff l z 1 = (recip l z)⁻¹ := rfl
theorem coeffa (l : ℝ) (z : V 4) (i : Fin 2) :
    coeff l z (idx i) = (span l z)⁻¹ := rfl

namespace Params.Window

variable [Wedge.Chart] {P : Params} {l : ℝ} {z : V 4} (h : P.Window l z) (b : Bool)
include h

theorem column (i : Fin 4) :
    (frame b z).col i = (coeff l z i * recip l z) • pd i (P.cart l b) z := by
  rw [pd,h.speed]
  cases i using cases4 with
  | z =>
    have he : -(z 0) * recip l z * (-1 / (l * z 0 ^ 2)) = 1 := by
      have := h.pos.ne'
      have := h.lp.ne'
      unfold recip; field_simp
    rw [coeff0,frame.col0,ang0]
    simp [← tx_smul,smul_smul,he, -neg_mul]
  | u =>
    rw [coeff1,frame.col1,ang1,inv_mul_cancel₀ h.recip_pos.ne',one_smul]
    simp [neg_div]
  | a i =>
    rw [coeffa,frame.col,anga,Pi.single_eq_of_ne (idx_ne_zero i).symm,
      Pi.single_eq_of_ne (idx_ne_one i).symm,neg_zero,zero_div,zero_div,zero_add,
      sub_zero,zero_smul,zero_add,← tx_smul,mul_zero,smul_smul,mul_assoc,
      h.span_eq,inv_mul_cancel₀ h.span_pos.ne',one_smul]
    rfl

theorem metric {G K : Mat 4 4}
    (hK : K = recip l z ^ 2 • pull G (jacmat (P.cart l b) z))
    (i j : Fin 4) :
    pull G (frame b z) i j = (coeff l z i * coeff l z j) * K i j := by
  rw [hK,Matrix.smul_apply,smul_eq_mul,pull_apply,pull_apply,h.column,h.column,
    bil_smul_left,bil_smul_right]
  change _ = _ * (_ * bil G (pd i _ z) (pd j _ z))
  ring

omit h [Wedge.Chart] in
private theorem line (r : ℝ) :
    tx 1 (r • point b z) =
      ((1+r)/2) • (frame b z).col 0 + (1-r) • (frame b z).col 1 := by
  rw [frame.col0,frame.col1,← tx_smul,← tx_smul,← tx_add,smul_smul,← add_smul]
  rw [show (1+r)/2*1 + (1-r)*(1/2) = 1 by ring,
    show (1+r)/2 + (1-r)*(-1/2) = r by ring]

theorem long :
    LR.L (P.cart l b z) =
      ((1+P.ratio l z)/2) • (frame b z).col 0 + (1-P.ratio l z) • (frame b z).col 1 := by
  rw [LR.L,h.n_eq,line]

theorem partial_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (hf : DifferentiableAt ℝ f (P.cart l b z)) :
    pd 0 f (P.cart l b z) =
      ((1/2) * (-(z 0) * recip l z)) • pd 0 (f ∘ P.cart l b) z +
        pd 1 (f ∘ P.cart l b) z := by
  have he := line (z := z) b 0
  rw [zero_smul,tx_single_zero,add_zero,sub_zero,h.column,h.column,coeff0,coeff1,
    smul_smul,inv_mul_cancel₀ h.recip_pos.ne',one_smul,one_smul] at he
  conv_lhs => rw [pd, he,map_add,map_smul]
  unfold pd
  rw [fderiv_comp _ hf ((h.cd_cart b).differentiableAt (by decide))]
  rfl

end Params.Window

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar

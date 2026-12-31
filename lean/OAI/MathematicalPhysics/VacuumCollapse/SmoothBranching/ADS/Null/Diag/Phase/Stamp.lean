module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase.Book

/-!
# A piece of the scalar potential

`stamp` charges a surface to a dyadic pair as a phase symbol.
This is the symbolic analogue of the entry test against that
surface: the same band weight and same direction.

We also include the reflected piece, since we will want an operator
respecting reflection regardless of the data.

* Lipschitz bounds and support
* Budget testing via a surface test against a single ray;
  here we also give a version without band weight
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Years.TimePrice RM.BudgetPrice

open scoped Matrix

/-! ## Recording a surface as a symbol -/

def twist (i : Bool) (x : S3) := if i then S3.mirror x else x
def spin (i : Bool) (x : S3) (ξ : V 3) := if i then Reflection.rot x *ᵥ ξ else ξ

section
variable [StagePt]

def record (e : Event) (z : ℝ × ℝ) (i : Bool) (K : Surface) : VSym := fun s t x ξ =>
  let y : ESU := (t, twist i x)
  let η := spin i x ξ
  e.tile.R • scaleBand z.1 z.2 s y η • K y (direction s η)

def stamp (e : Event) (z : ℝ × ℝ) (i : Bool) (K : Surface) : PartVeil where
  p := z.1
  R := e.tile.R
  tc := e.center.1
  sym := record e z i K

variable (e : Event) (z : ℝ × ℝ) (i : Bool)

def write : Surface →ₗ[ℂ] VSym where
  toFun := record e z i
  map_add' := by intros; funext s t x ξ; simp only [record,Pi.add_apply,smul_add]
  map_smul' c K := by
    funext s t x ξ
    simp only [record,Pi.smul_apply,RingHom.id_apply,smul_comm c (_ : ℝ)]

theorem write_continuous : Continuous (write e z i) := by
  refine continuous_pi fun s => continuous_pi fun t => continuous_pi fun x =>
    continuous_pi fun ξ => ?_
  exact ((continuous_apply _).comp (continuous_apply _)).const_smul _ |>.const_smul _

theorem stamp_symmetric {K : Surface} (h : ∀ y u, conj (K y u) = K y u) :
    (stamp e z i K).Symmetric where
  real := by
    intros
    simp only [stamp,record,Complex.real_smul,map_mul,Complex.conj_ofReal,h]
  even s t x ξ := by
    have hs : spin i x (-ξ) = -(spin i x ξ) := by
      unfold spin; split; exact Matrix.mulVec_neg ..; rfl
    simp only [stamp,record,hs,scale_neg,direction,Sense.val_neg,neg_smul,smul_neg,neg_neg]

theorem stamp_mirror (K : Surface) :
    (stamp e z false K).toMirror = stamp e z true K := rfl

end

/-! ## Momentum reflection -/

theorem rot_eq (x : S3) : Reflection.rot x = -(S3.rotate x⁻¹) := rfl

theorem spin_rad (i x ξ) : rad (spin i x ξ) = rad ξ := by
  rw [spin]; split
  · rw [rot_eq,Matrix.neg_mulVec,rad_neg,S3.rotate_rad]
  · rfl

section

private theorem rmul (x y : V 4) : rad (mulQ x y) = rad x * rad y := by
  rw [rad,dot_mulQ,Real.sqrt_mul (by rw [←rad_sq]; positivity)]
  rfl

private theorem lift_rad (v : V 3) : rad (packQ v 0) = rad v := by
  rw [rad,dot_packQ,mul_zero,add_zero]; rfl

private theorem delta_inv (x y : S3) :
    rad (x⁻¹.val - y⁻¹.val) = rad (x.val-y.val) := by
  have e : x⁻¹.val - y⁻¹.val = conjQ (x.val-y.val) := (map_sub conjQL _ _).symm
  rw [e,rad,dot_conjQ]; rfl

private theorem rotate_diff (x y : S3) (ξ : V 3) :
    rad (S3.rotate x *ᵥ ξ - S3.rotate y *ᵥ ξ) ≤ 2 * rad ξ * rad (x.val - y.val) := by
  have ps (u v : V 3) : packQ (u-v) 0 = packQ u 0 - packQ v 0 := by
    funext i; fin_cases i <;> first | rfl | exact (sub_self (0 : ℝ)).symm
  have l (u v w : V 4) : mulQ u w - mulQ v w = mulQ (u-v) w := (map_sub (rightQ _) _ _).symm
  have r (u v w : V 4) : mulQ w u - mulQ w v = mulQ w (u-v) := (map_sub (leftQ _) _ _).symm
  rw [← lift_rad, ps, ← S3.adj_pure, ← S3.adj_pure, S3.adj, S3.adj]
  rw [← sub_add_sub_cancel _ (mulQ (mulQ y.val (packQ ξ 0)) x⁻¹.val)]
  refine (rad_add_le ..).trans ?_
  rw [l,l,r,rmul,rmul,rmul,rmul,lift_rad,delta_inv]
  rw [show rad x⁻¹.val = 1 from sph.rad_incl _, show rad y.val = 1 from sph.rad_incl _]
  exact le_of_eq (by ring)

private theorem two (ξ : V 3) : rad ξ ≤ 2 * ‖ξ‖ :=
  (rad_le ξ).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num))
    (norm_nonneg _))

private theorem two' (x y : S3) : rad (x.val - y.val) ≤ 2 * dist x y := by
  change _ ≤ 2 * ‖x.val-y.val‖
  exact (rad_le _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num))
    (norm_nonneg _))

theorem twist_lip (i x y) : dist (twist i x) (twist i y) ≤ 2 * dist x y := by
  unfold twist; split
  · change ‖-x⁻¹.val - -y⁻¹.val‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev]
    exact (norm_le_rad _).trans ((delta_inv ..).trans_le (two' x y))
  · exact le_mul_of_one_le_left dist_nonneg one_le_two

theorem spin_lip (i x y) {ξ : V 3} (h : rad ξ ≤ 2) (η) :
    ‖spin i x ξ - spin i y η‖ ≤ 8 * dist x y + 2 * ‖ξ - η‖ := by
  have he : spin i y ξ - spin i y η = spin i y (ξ - η) := by
    unfold spin; split
    · exact (Matrix.mulVec_sub ..).symm
    · rfl
  refine (norm_le_rad _).trans ?_
  rw [← sub_add_sub_cancel _ (spin i y ξ)]
  refine (rad_add_le ..).trans (add_le_add ?_ ?_)
  · unfold spin; split
    · rw [rot_eq, rot_eq, Matrix.neg_mulVec,Matrix.neg_mulVec,
        ← neg_sub', rad_neg]
      refine (rotate_diff ..).trans ?_
      rw [delta_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h zero_le_two) (two' ..)
        (rad_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [sub_self,rad_zero]; positivity
  · rw [he,spin_rad]; exact two _

theorem twist_width (i t x) : Leak.width (t,twist i x) = Leak.width (t,x) := by
  unfold twist; split
  · have he : S3.xyz (S3.mirror x) = S3.xyz x := by
      change -(imQ (conjQ _)) = _
      rw [conjQ,imQ_packQ,neg_neg]; rfl
    unfold Leak.width; dsimp only; rw [he]
  · rfl

end

section
open scoped RealArith
variable [Request] [Design]

/-! ## Symbol geometry -/

section
variable [Moment] [StagePt]
  {e : Event} {z : ℝ × ℝ} {i : Bool} {K : Surface} {L C : ℝ}

local notation "R" => e.tile.R
local notation "p" => z.fst
local notation "sym" => PartVeil.sym (stamp e z i K)

theorem recorded_per (hb : BandLaw p z.2 L) (hp : Per K) (s : Sense) :
    Function.Periodic (sym s) Yperiod := by
  intro t
  funext x ξ
  let y : ESU := (t,twist i x)
  change R • scaleBand _ _ _ (ESU.shift Period.len y) _ • K (ESU.shift Period.len y) _ = _
  rw [hb.per,hp]; rfl

theorem recorded_pin (hp : Pin e K) {s t x ξ} (h : sym s t x ξ ≠ 0) :
    cdist (t,twist i x) e.center ≤ 0.000001 * R :=
  hp _ (direction s (spin i x ξ)) fun g => h (by simp only [stamp,record,g,smul_zero])

theorem recorded_band (hb : BandLaw p z.2 L) {s t x ξ}
    (h : sym s t x ξ ≠ 0) : rad ξ ∈ Ioo (1/4) 2 := by
  have hg : scaleBand p z.2 s (t,twist i x) (spin i x ξ) ≠ 0 := fun g =>
    h (by simp only [stamp,record,g,zero_smul,smul_zero])
  rw [← spin_rad i x]; exact hb.support hg

variable (hp : 0 < z.1) (hr : e.tile.R ∈ Ioc 0 1) (hb : BandLaw z.1 z.2 L)
  (hq : QueryLip e K C)
include hp hr hb hq

theorem recorded_size (s t x ξ) : ‖sym s t x ξ‖ ≤ R * (p * C) := by
  simp only [stamp,record,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hb.bound ..) (hq.size ..) (norm_nonneg _) hp.le) hr.1.le

variable (hL : 0 < L)
include hL

theorem recorded_lip (s t x ξ t' x' ξ') :
    ‖sym s t x ξ - sym s t' x' ξ'‖ ≤
      (200 + 200 * L) * R * (p * C) * ((|t-t'| + dist x x')/R + ‖ξ-ξ'‖) := by
  have hR := hr.1
  have hc := (norm_nonneg _).trans (hq.size e.center (direction s ξ))
  wlog hn : sym s t x ξ ≠ 0 generalizing t x ξ t' x' ξ'
  · by_cases hn' : sym s t' x' ξ' ≠ 0
    · rw [norm_sub_rev,abs_sub_comm,dist_comm,norm_sub_rev ξ]
      exact this _ _ _ _ _ _ hn'
    rw [not_ne_iff.mp hn, not_ne_iff.mp hn',sub_zero,norm_zero]
    positivity
  let D := (|t-t'| + dist x x')/R + ‖ξ-ξ'‖
  let y : ESU := (t,twist i x)
  let y' : ESU := (t',twist i x')
  let η := spin i x ξ
  let η' := spin i x' ξ'
  have hu := recorded_band hb hn
  have hspan := le_div_self (add_nonneg (abs_nonneg (t-t')) dist_nonneg (b := dist x x')) hR hr.2
  have ha := abs_nonneg (t-t')
  have hd : 0 ≤ dist x x' := dist_nonneg
  have hf := norm_nonneg (ξ-ξ')
  have hd' : 0 ≤ D := by unfold D; positivity
  have ht : dist y y'/R ≤ 2 * D := by
    unfold D; rw [mul_add, ← mul_div_assoc]
    refine le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (max_le ?_ ?_) hR.le) (by positivity)
    · change |t-t'| ≤ _
      rarith [ha,hd]
    · exact (twist_lip ..).trans (by rarith [ha])
  have hw : ‖η - η'‖ ≤ 8 * D :=
    (spin_lip _ _ _ hu.2.le _).trans (by unfold D; rarith [ha,hspan,hf])
  have ht' := (le_div_self dist_nonneg hR hr.2).trans ht
  have hb' : |scaleBand p z.2 s y η - scaleBand p z.2 s y' η'| ≤ L * p * (200 * D) :=
    (hb.lip ..).trans (mul_le_mul_of_nonneg_left (by rarith [ht',hw,hd']) (by positivity))
  have hk' : ‖K y (direction s η) - K y' (direction s η')‖ ≤ C * (200 * D) := by
    refine (hq.diff ..).trans (mul_le_mul_of_nonneg_left ?_ hc)
    refine (add_le_add ((div_le_div_of_nonneg_right (cdist_le ..) hR.le).trans ht)
      (direction_lip s ((spin_rad ..).trans_ge hu.1.le) η')).trans ?_
    rarith [hw,hd']
  let w := scaleBand p z.2 s y η
  let v := K y (direction s η)
  let w' := scaleBand p z.2 s y' η'
  let v' := K y' (direction s η')
  change ‖R • w • v - R • w' • v'‖ ≤ _ * D
  rw [← smul_sub,norm_smul_of_nonneg hR.le, ← sub_add_sub_cancel _ (w • v'), ← smul_sub, ← sub_smul]
  have h₁ : ‖w • (v-v')‖ ≤ p * (C * (200 * D)) := by
    rw [norm_smul]
    exact mul_le_mul (hb.bound ..) hk' (norm_nonneg _) hp.le
  have h₂ : ‖(w-w') • v'‖ ≤ L * p * (200 * D) * C := by
    rw [norm_smul]
    exact mul_le_mul hb' (hq.size ..) (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add h₁ h₂)) hR.le).trans_eq
    (by ring)

end

variable [Scene]

section
variable [Stage] [Mosaic] [Pace] [SiteAPI]
  {e : Hy Event} {z : Hy (ℝ × ℝ)}
  {K : Hy Surface}

local notation "p" => z.fst
local notation "R" => e.tile.R

namespace Scheduled
variable (he : Scheduled e) (hz : Ticket e z)
include he hz

theorem stamp_scale (i : Hy Bool) : PartVeil.Scale (stamp e z i K) where
  p_pos := (he.pCoin hz).pos
  R_pos := he.radiusCoin.pos
  R_le := he.radius.mono And.right
  high := by
    change Ev (_ ≤ p * R)
    price [he.many hz]
  p_poly := (he.pCoin hz).poly.1

omit he hz [Pace] [SiteAPI] [Mosaic] in
theorem stamp_time (hp : Ev (Pin e K)) (i : Hy Bool) :
    Ev (∀ s t x ξ, (stamp e z i K).sym s t x ξ ≠ 0 → arc t e.center.1 ≤ 0.000001 * R) := by
  filter_upwards [hp] with _ hp
  exact fun _ _ _ _ h => (le_max_left ..).trans (recorded_pin hp h)

variable [CovSizeAPI] [CutAPI]

theorem stamp_basic {a : Hy ℝ} (hk : Fine e K a)
    (hprice : p * a ≲[faint] N ^ (0.00001 : ℝ)) (i : Hy Bool) :
    PartVeil.Basic (stamp e z i K) := by
  have hr := he.radius
  obtain ⟨c,hc,hq⟩ := hk.query (hr.mono And.left)
  obtain ⟨L,hL,hb⟩ := bandLaw_ev
  have ht : Ev (R * (p * c) ≤ N ^ (0.0001 : ℝ) ∧
      (200 + 200 * L) * R * (p * c) ≤ N ^ (0.0001 : ℝ)) := by
    unfold softTax at hc
    price [hc,hprice,hr]
  have hp := (he.pCoin hz).pos
  have hb' : Ev (BandLaw p z.2 L) := by
    filter_upwards [hb,he.size hz] with _ hb h using hb _ _ h.1 h.2.2
  refine ⟨he.stamp_scale hz i,⟨?_,?_,?_⟩,?_,?_⟩
  · filter_upwards [hb',hk.zone (hr.mono And.left)] with _ hb hk
    exact recorded_per hb hk.per
  · filter_upwards [stamp_time (z := z) hk.pin i,hr] with _ h hr
    exact fun _ _ _ _ g => (h _ _ _ _ g).trans
      (mul_le_of_le_one_left hr.1.le (by norm_num))
  · filter_upwards [hb'] with _ hb
    intro s t x ξ g
    obtain ⟨h₁,h₂⟩ := recorded_band hb g
    exact ⟨by rarith [h₁,two ξ],(norm_le_rad _).trans (h₂.le.trans (by norm_num))⟩
  · filter_upwards [hp,hr,hb',hq,ht] with _ hp hr hb hq ht
    exact fun _ _ _ _ => (recorded_size hp hr hb hq ..).trans ht.1
  · filter_upwards [hp,hr,hb',hq,ht] with _ hp hr hb hq ht
    intros
    apply (recorded_lip hp hr hb hq hL ..).trans
    have := hr.1
    exact mul_le_mul_of_nonneg_right ht.2 (by positivity)

end Scheduled

theorem Station.stamp_placed [Span] [GoodSpan] [MosaicOK] [Leak.Rays.Stripe]
    (he : Station e) (hz : Ticket e z) (hp : Ev (Pin e K)) (i : Hy Bool) :
    PartVeil.Placed (stamp e z i K) := by
  have hs : e.tile.G ≐ P e.center.1 := by
    have eq (u : Event) : u.center.1 = u.tile.center.1 := by
      unfold Event.center Event.turn; split <;> rfl
    simp only [eq]
    exact MosaicOK.gear he.one (he.event.mono fun h => ((mem_events _).mp h).2) he.factor
  constructor
  · change Ev (P e.center.1 * _ ≤ p)
    price [hs,hz.ends]
  · change Ev (p ≤ P e.center.1 * _)
    price [hs,hz.ends]
  · change _ ≲[faint] P e.center.1 * R
    price [hs,he.gear,he.radius]
  intro s t x ξ h
  change Leak.width (t,x) ≲[faint] R
  have hw : Ev (0 ≤ Leak.width (t,x) ∧ Leak.width (t,x) ≤ 5 * R) := by
    obtain ⟨_,_,g⟩ := he.site
    filter_upwards [hp,g,h] with _ hp g h
    refine ⟨Leak.Rays.Stripe.width_nonneg _,?_⟩
    rw [← twist_width i]
    linarith only [recorded_pin hp h, g.place, g.pos,
      (le_abs_self _).trans (Leak.Rays.Stripe.width_dist (t,twist i x) e.center)]
  price [hw]

end

end

/-! ## Ray tests -/

def payment (w : ℝ → ℂ) := √(lpNorm w 2 volume * lpNorm (deriv w) 2 volume)

structure SmallTest (w : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 w
  supp : ∃ t₀ : ℝ, Function.support w ⊆ Icc t₀ (t₀ + 0.01)

namespace SmallTest
variable {w : ℝ → ℂ} (h : SmallTest w)
include h

theorem path : Tpath w :=
  let ⟨_,hs⟩ := h.supp
  ⟨h.smooth,.of_support_subset_isCompact isCompact_Icc hs⟩

theorem diam {t u} (ht : w t ≠ 0) (hu : w u ≠ 0) : |t-u| ≤ 0.01 := by
  obtain ⟨_,hs⟩ := h.supp
  have ⟨a,b⟩ := hs ht
  have ⟨c,d⟩ := hs hu
  rw [abs_le]; constructor <;> linarith

theorem poincare : lpNorm w 2 volume ≤ lpNorm (deriv w) 2 volume := by
  refine (Tcook.lp_mono (h.path.diff_path 1).memLp ?_).trans
    (by simpa only [abs_one,one_mul] using h.path.lp_diff_le_deriv 1)
  intro t
  by_cases ht : w t = 0
  · rw [ht,norm_zero]; positivity
  have hu : w (t+1) = 0 := by
    by_contra hn
    linarith [(le_abs_self _).trans (h.diam hn ht)]
  rw [tdiff,hu,zero_sub,norm_neg]

theorem cost : T 1 w ≤ √2 * payment w := by
  apply (T_le_atom _ h.path).trans
  unfold Tatom Tgraph pathMass payment
  rw [← Real.sqrt_mul zero_le_two,inv_one,max_self,one_mul]
  apply Real.sqrt_le_sqrt
  rw [mul_left_comm 2,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h.poincare le_rfl) lpNorm_nonneg

theorem payment_eq : payment w = √(PartVeil.ltwo w * PartVeil.ltwo (deriv w)) := by
  unfold payment PartVeil.ltwo
  rw [Tcook.lp_two h.path.continuous.aestronglyMeasurable,
    Tcook.lp_two h.path.continuous_deriv.aestronglyMeasurable]

theorem clipped {tc R b : ℝ} {v : ℝ → ℝ} (hv : ShortPath tc R b v) :
    T R (v • w) ≤ 4 * b * payment w := by
  refine (T_smul_fun R hv.path h.path 1).trans ?_
  have hb := (norm_nonneg _).trans (hv.bound tc)
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left ((T_le_atom _ hv.path).trans hv.atom) (Real.sqrt_nonneg 2))
    h.cost (T_nonneg ..) (by positivity)).trans
  apply le_of_eq
  calc
    _ = (√2)^2 * 2 * b * payment w := by ring
    _ = _ := by rw [Real.sq_sqrt zero_le_two]; ring

end SmallTest

def Fly (g : VFlow) (x : ℝ → Directions) : Prop :=
  ∀ s t, x t = route g s (x s) t

section
variable [Period]
local notation "P" => Period.len

structure Air (g : Ray.Metric) : Prop where
  good : Ray.Good g
  per : Per g
  mirror (x : ESU) :
    (ESU.mirrorRot x)ᵀ * g (ESU.mirror x) * ESU.mirrorRot x = g x
  len : 2 ≤ P

variable {g : Ray.Metric} {x : ℝ → Directions}

omit [Period] in
theorem Fly.continuous [Ray.FlowTheory] (hx : Fly (Ray.flow g) x)
    (hg : Ray.Good g) : Continuous x := by
  rw [funext (hx 0)]
  exact route_continuous hg _ _

theorem Fly.shift [Ray.FlowTheory] (hx : Fly (Ray.flow g) x)
    (hg : Air g) (n : ℤ) :
    Fly (Ray.flow g) (fun t => x (t + n • P)) := by
  intro s t
  unfold route
  rw [hg.good.flow_shift hg.good _ s t (n • P) (angle_ne _)]
  · exact hx ..
  · exact fun _ _ q => ((hg.per.periodic q).zsmul n _).symm

variable {e : Event}
local notation "R" => e.tile.R

def lifted (u : Event) (h : ℝ) : LocalScale :=
  ⟨(u.center.1+h,u.center.2),u.tile.R⟩

theorem SmallTest.shift {w} (hw : SmallTest w) (hlen : 2 ≤ P) (hr : R ∈ Ioc 0 1) :
    ∃ n : ℤ, ∀ t, w t ≠ 0 → arc t e.center.1 ≤ 0.000001 * R →
      (lifted e (n • P)).cutoff t = 1 := by
  by_cases ha : ∃ u, w u ≠ 0 ∧ arc u e.center.1 ≤ 0.000001 * R
  · obtain ⟨u,hu,hu'⟩ := ha
    obtain ⟨n,he⟩ := exists_fold (u - e.center.1)
    refine ⟨-n,fun t ht h => LocalScale.cutoff_one _ hr.1 ?_⟩
    change |t - (e.center.1 + -n • P)| ≤ 0.0005 * R
    rw [neg_smul, ← sub_eq_add_neg,show t - (e.center.1 - n • P) = t - e.center.1 + n • P by ring]
    unfold arc at hu' h
    rw [he] at hu'
    have hs : |t - e.center.1 + n • P| < P/2 := by
      obtain ⟨a,b⟩ := abs_le.mp (hw.diam ht hu)
      obtain ⟨c,d⟩ := abs_le.mp hu'
      rw [abs_lt]; constructor <;> linarith [hr.2]
    rw [← fold_add_zsmul _ n, fold_self hs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hr.1.le)
  · exact ⟨0,fun _ ht h => (ha ⟨_,ht,h⟩).elim⟩

omit [Period] in
theorem slide (h : ℝ) (f : ℝ → ℂ) : (∫ t, f (t+h)) = ∫ t, f t :=
  (measurePreserving_add_right _ h).integral_comp
    (MeasurableEquiv.addRight h).measurableEmbedding f

theorem take_net [Ray.FlowTheory] (hg : Air g) (hr : R ∈ Ioc 0 1) {K : Surface} (hk : Zone e K)
    {w} (hw : SmallTest w) (hx : Fly (Ray.flow g) x) {b : ℝ} {v : ℝ → ℝ}
    (hv : ∀ s : LocalScale, s.R ∈ Ioc 0 1 →
      ShortPath s.c.1 s.R b (fun t => s.cutoff t * v t)) :
    ∃ l : Net, l.Good e (Ray.flow g) ∧ l.credit e ≤ 4 * b * payment w ∧
      l.integral K = ∫ t, (v t • w t) * K (t, (x t).1) (x t).2 := by
  obtain ⟨n,hn⟩ := hw.shift hg.len hr
  let h := n • P
  let s := lifted e h
  let mvt t := s.cutoff t * v t
  let f := mvt • w
  let a : Strand := ⟨fun t => x (t+h), fun t => f (t+h)⟩
  have hz : ShortPath s.c.1 R b mvt := hv s hr
  have hf : Tpath f := hz.path.smul hw.path
  have ha : a.Good e (Ray.flow g) := by
    refine ⟨(hf.shift h).diff, ?_, fun t _ => hx.shift hg n _ t⟩
    intro t ht
    have hm : s.cutoff (t+h) ≠ 0 := by
      intro hy
      apply ht
      change (s.cutoff _ * _) • w _ = _
      rw [hy,zero_mul,zero_smul]
    have hr' : |t+h-(e.center.1+h)| ≤ _ := s.cutoff_supp hr.1 _ hm
    rw [add_sub_add_right_eq_sub] at hr'
    exact hr'
  refine ⟨[a],fun r g => (List.mem_singleton.mp g).symm ▸ ha,?_,?_⟩
  · simp only [Net.credit,List.map_cons,List.map_nil,List.sum_singleton]
    exact (T_shift R hf h).trans_le (hw.clipped hz)
  · simp only [Net.integral,List.map_cons,List.map_nil,List.sum_singleton,
      strand_integral hg.good hk.continuous ha]
    have he t (z : Directions) : K (t,z.1) z.2 = K (t+h,z.1) z.2 :=
      congrFun (((hk.per.periodic z.1).zsmul n t).symm) z.2
    rw [← slide h (fun t => (v t • w t) * K (t, (x t).1) (x t).2)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change (((s.cutoff _ * _) • _) * K (t,(x (t+h)).1) (x (t+h)).2) = _
    rw [he t]
    dsimp only
    by_cases hw : w (t + h) = 0
    · rw [hw,smul_zero,smul_zero]
    by_cases hk' : K (t+h,(x (t+h)).1) (x (t+h)).2 = 0
    · rw [hk',mul_zero,mul_zero]
    have hone : s.cutoff (t+h) = 1 :=
      hn _ hw ((le_max_left ..).trans (hk.pin _ _ hk'))
    rw [hone,one_mul]

end

/-! ## Stamps on rays -/

section
variable [StagePt]

omit [StagePt] in
theorem spin_smul (i x ξ) (c : ℝ) :
    spin i x (c • ξ) = c • spin i x ξ := by
  unfold spin; split
  · exact Matrix.mulVec_smul ..
  · rfl

variable {e : Event} {z : ℝ × ℝ}

theorem stamp_val (hp : 0 < z.1) (hr : 0 < e.tile.R) (i K s t x ξ) :
    (stamp e z i K).val s t x ξ =
      bandWeight z.1 z.2 s t (twist i x) (spin i x ξ) •
        K (t,twist i x) (direction s (spin i x ξ)) := by
  simp only [stamp,PartVeil.val,record,spin_smul,scale_restore hp.ne',
    direction_smul _ (inv_pos.mpr hp), inv_smul_smul₀ hr.ne']

variable [Period] [Ray.FlowTheory] [Ray.GaugeTheory]
  {g : Ray.Metric} {s : Sense}

omit [StagePt] in
theorem twist_ride (hg : Air g) {x} (hx : Ride g s x) (i : Bool) :
    Ride g s (fun t => (twist i (x t).1, spin i (x t).1 (x t).2)) where
  ne t := rad_pos_iff.mp ((spin_rad ..).trans_gt (rad_pos_iff.mpr (hx.ne t)))
  move t u := by
    cases i
    · exact hx.move ..
    · change Ray.flow _ _ _ _ (Ray.mirror (x t)) = Ray.mirror (x u)
      rw [hg.good.flow_mirror hg.good hg.mirror _ _ _ (hx.ne t),hx.move]

theorem stamp_net (hg : Air g) (hp : 0 < z.1) (hr : e.tile.R ∈ Ioc 0 1) {M} (hm : 0 < M)
    (h : RideLaw g z.1 z.2 M) {K : Surface} (hk : Zone e K)
    {w} (hw : SmallTest w) (i s t₀) {q : Ray.Point} (hq : q.2 ≠ 0) :
    ∃ l : Net, l.Good e (Ray.flow g) ∧ l.credit e ≤
        4 * (rideFee M * z.1) * √(PartVeil.ltwo w * PartVeil.ltwo (deriv w)) ∧
      l.integral K = ∫ t, (stamp e z i K).ray (Ray.flow g) s t₀ q t * w t := by
  let z' t := Ray.flow g s t₀ t q
  let y t : Ray.Point := (twist i (z' t).1,spin i (z' t).1 (z' t).2)
  have hy : Ride g s y := twist_ride hg (Ride.of_flow hg.good _ _ hq) i
  let x t := ((y t).1, direction s (y t).2)
  have hx : Fly (Ray.flow g) x := fun _ _ => hy.follow hg.good ..
  rw [← hw.payment_eq]
  obtain ⟨l,hl,b,r⟩ := take_net hg hr hk hw hx
    (fun _ hR => h.clipped hy hp hm (LocalScale.cutoff_short _ hR))
  refine ⟨l,hl,b,r.trans (integral_congr_ae (.of_forall fun t => ?_))⟩
  dsimp only
  rw [PartVeil.ray,stamp_val hp hr.1,smul_mul_assoc,smul_mul_assoc,mul_comm (w t)]
  rfl

end

variable [Request] [Design] [Scene] [Yard]

class Climate : Prop where
  air : Ev (Air Yard.dome)

theorem climate [Pace] [Stage] [StageCost] [Soft.Geo.Match] [YardOptics] [YardOK] :
    Climate where
  air := by
    have h : Ev (2 ≤ Yperiod) := by price [Yperiod_bounds]
    filter_upwards [YardOptics.circ.close.good,YardOK.setup,
      Soft.Geo.Match.both,per_bothSolder,h] with _ hg hs hd hp h
    refine ⟨hg,?_,hs.circ.mirror,h⟩
    intro y
    rw [← hd,← hd,hp]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.climate

variable {e : Hy Event} {K : Hy Surface} {a : Hy ℝ}

theorem Gauss.attains (h : Gauss e K a) {w : Hy ℂ} {b : Hy ℝ}
    (ht : Ev (∃ l : Net, l.Good e (Ray.flow Yard.dome) ∧
      l.credit e ≤ b ∧ l.integral K = w)) :
    ‖w‖ ≲[faint] a * b := by
  obtain ⟨l,hl⟩ := ev_exists.mp ht
  refine (Budget.Bound.of_ev_eq ?_).trans (h.testPaid (n := l)
    ⟨hl.mono fun h => h.1, .of_le (.of_forall (page_credit_nn ..)) (hl.mono fun h => h.2.1)⟩)
  exact hl.mono fun h => congrArg _ h.2.2.symm

variable [Climate] [Ray.FlowTheory]

theorem Gauss.ray (h : Gauss e K a) (hr : Ev (e.tile.R ∈ Ioc 0 1))
    (hk : Ev (Zone e K)) {x : Hy (ℝ → Directions)} (hx : Ev (Fly (Ray.flow Yard.dome) x))
    {w : Hy (ℝ → ℂ)} (hw : Ev (SmallTest w)) :
    ‖∫ t, w t * K (t,(x t).1) (x t).2‖ ≲[faint] a * payment w := by
  refine (h.attains (b := 4 * LocalScale.cutoffFee * payment w) ?_).trans
    (.mul .rfl (.mul_left (.const _) .rfl))
  filter_upwards [Climate.air,hr,hk,hx,hw] with _ hg hr hk hx hw
  simpa only [one_smul] using take_net hg hr hk hw hx (b := LocalScale.cutoffFee)
    (v := fun _ => 1) (by simpa only [mul_one] using LocalScale.cutoff_short)

theorem Gauss.light [Stage] [Pace] [Mosaic] [SiteAPI] [RakeData] [Pages] [Ray.GaugeTheory]
    (h : Gauss e K a) (he : Scheduled e) {z : Hy (ℝ × ℝ)} (hz : Ticket e z)
    (hk : Ev (Zone e K)) {b : Hy ℝ} (hb : z.1 * a ≲[faint] b) (i : Hy Bool) :
    PartVeil.LightOn (stamp e z i K) (Ray.flow Yard.dome) b := by
  intro s t₀ q hq w hw hs
  obtain ⟨M,hm⟩ := Pages.law (he.shape hz)
  refine (h.attains (b := 4 * (rideFee M * z.1) *
    √(PartVeil.ltwo w * PartVeil.ltwo (deriv w))) ?_).trans ?_
  · filter_upwards [Climate.air,hm,hk,hq,hw,hs] with _ hg hm hk hq hw hs
    exact stamp_net hg hm.pos hm.radius hm.fee hm.law hk
      (show SmallTest w from ⟨hw,_,hs⟩) i s t₀ hq
  · price [hb]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase

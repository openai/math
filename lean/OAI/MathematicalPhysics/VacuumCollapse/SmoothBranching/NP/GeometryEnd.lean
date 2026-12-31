module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGeometryPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.TailCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# The y-end chart

Near spatial infinity use coordinates y=(T,X) conformally asymptoting to
Minkowski in a sector with vertex zero, through both sides of past null
infinity. These coordinates also straighten both the initial surface
and the past null cone: writing ρ for static spatial radius,

* U = |X|−T = 2/ρ,
* V = |X|+T = U Y/F with Y the other static coordinate.

Then Y = 0 is the past null cone V = 0, and Y = F is T = 0. The
static angle gives the X direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith TangentTactic

open _root_.Set _root_.Filter Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace End
open Cone.Extensions
open scoped DecArith SmoothAt

def U (y : V 4) : ℝ := rad (sp y) - y 0
def Vv (y : V 4) : ℝ := rad (sp y) + y 0
def θ (y : V 4) : V 3 := dir (sp y)
def x (y : V 4) : V 3 := (2 / U y) • θ y

def φ (m : ℝ) (y : V 4) : V 4 :=
  tx (Vv y / U y * Static.F m (x y)) (x y)

structure Angle (y : V 4) : Prop where
  low : -U y / 100 ≤ Vv y
  high : Vv y ≤ 101/100 * U y
  pos : 0 < U y

def Band (y : V 4) : Prop :=
  -U y / 100 < Vv y ∧ Vv y < 101/100 * U y

/-! ### Sector geometry -/

variable {m d : ℝ} {y : V 4}

lemma continuous_U : Continuous U :=
  (continuous_rad.comp continuous_sp).sub (continuous_apply _)

lemma continuous_Vv : Continuous Vv :=
  (continuous_rad.comp continuous_sp).add (continuous_apply _)

lemma Band.near (h : Band y) : ∀ᶠ y' in 𝓝 y, Band y' :=
  ((isOpen_lt (continuous_U.neg.div_const _) continuous_Vv).inter
    (isOpen_lt continuous_Vv (continuous_const.mul continuous_U))).mem_nhds h

lemma Band.angle (h : Band y) : Angle y :=
  ⟨h.1.le, h.2.le, by rarith [h.1, h.2]⟩

lemma U_smul (hd : 0 < d) (y : V 4) : U (d • y) = d * U y := by
  simp [U, sp_smul, rad_smul, abs_of_pos hd, mul_sub]

lemma Vv_smul (hd : 0 < d) (y : V 4) : Vv (d • y) = d * Vv y := by
  simp [Vv, sp_smul, rad_smul, abs_of_pos hd, mul_add]

lemma θ_smul (hd : 0 < d) (y : V 4) : θ (d • y) = θ y := by
  simp [θ, sp_smul, dir_smul hd]

lemma Band.smul (h : Band y) (hd : 0 < d) : Band (d • y) := by
  rw [Band, U_smul hd, Vv_smul hd]
  exact ⟨by rarith [hd * h.1], by rarith [hd * h.2]⟩

lemma band_of_ratio (hx : sp y ≠ 0) (hr : ratioY y ∈ Icc (-(1001/1000)) (1/1000)) :
    Band y := by
  have hl := (le_ratioY_iff hx).mp hr.1
  have hu := (ratioY_le_iff hx).mp hr.2
  unfold Band U Vv
  constructor <;> rarith [hl, hu, rad_pos_iff.mpr hx]

lemma uv_add (y : V 4) : U y + Vv y = 2 * rad (sp y) := by unfold U Vv; rarith

lemma uv_sub (y : V 4) : Vv y - U y = 2 * y 0 := by unfold U Vv; rarith

lemma uv_gap (y : V 4) : gap y = (7 * U y - 3 * Vv y) / 10 := by
  unfold gap U Vv
  darith

namespace Angle

variable (a : Angle y)
include a

lemma smul (hd : 0 < d) : Angle (d • y) := by
  constructor
  · rw [U_smul hd, Vv_smul hd]; rarith [hd * a.low]
  · rw [U_smul hd, Vv_smul hd]; rarith [hd * a.high]
  · rw [U_smul hd]; exact mul_pos hd a.pos

lemma rad_pos : 0 < rad (sp y) := by rarith [a.pos, a.low, uv_add y]

lemma ne : sp y ≠ 0 := rad_pos_iff.mp a.rad_pos

lemma gap_range : gap y ∈ Ioo (U y / 3) (U y) := by
  rw [uv_gap]
  exact ⟨by rarith [a.high, a.pos], by rarith [a.low, a.pos]⟩

lemma gap_pos : 0 < gap y := by rarith [a.gap_range.1, a.pos]

lemma ratio_le : ratioY y < 1/100 := by
  rw [ratioY, div_lt_iff₀ a.rad_pos]
  rarith [uv_add y, uv_sub y, a.high, a.pos]

lemma norm_le : ‖y‖ ≤ 2 * U y := by
  conv_lhs => rw [← tx_sp y, norm_tx, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by rarith [a.low, a.pos, uv_sub y],
    by rarith [a.high, a.pos, uv_sub y]⟩)
    ((norm_le_rad _).trans (by rarith [uv_add y, a.high, a.pos]))

end Angle

lemma compact_angle {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCompact {y | Angle y ∧ gap y ∈ Icc a b} := by
  apply (isCompact_closedBall (0 : V 4) (6*b)).of_isClosed_subset
  · have : {y | Angle y ∧ gap y ∈ Icc a b} =
        {y | -U y / 100 ≤ Vv y} ∩ {y | Vv y ≤ 101/100 * U y} ∩ gap ⁻¹' Icc a b := by
      ext y
      exact ⟨fun ⟨⟨l, h, _⟩, g⟩ => ⟨⟨l, h⟩, g⟩, fun ⟨⟨l, h⟩, g⟩ =>
        ⟨⟨l, h, by
          change -U y / 100 ≤ Vv y at l
          rarith [ha, g.1, l, uv_gap y]⟩, g⟩⟩
    rw [this]
    exact ((isClosed_le (continuous_U.neg.div_const _) continuous_Vv).inter
      (isClosed_le continuous_Vv (continuous_const.mul continuous_U))).inter
      (isClosed_Icc.preimage continuous_gap)
  · rintro y ⟨h, hg⟩
    rw [mem_closedBall_zero_iff]
    rarith [h.norm_le, h.gap_range.1, hg.2]

def tail : Filter (V 4) := comap gap (𝓝 0) ⊓ 𝓟 {y | Band y}

lemma eventually_tail {P : V 4 → Prop} :
    (∀ᶠ y in tail, P y) ↔ ∃ c > 0, ∀ y, Band y → gap y < c → P y := by
  rw [tail, eventually_inf_principal, eventually_comap, Metric.eventually_nhds_iff]
  simp only [Real.dist_eq, sub_zero]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, fun y hy hg =>
    h (by simpa [abs_of_pos hy.angle.gap_pos]) y rfl hy⟩,
    fun ⟨c, hc, h⟩ => ⟨c, hc, fun _ hg y e hy => h y hy (e.trans_lt (lt_of_abs_lt hg))⟩⟩

lemma tail_near {P : V 4 → Prop} (h : ∀ᶠ y in tail, P y) :
    ∀ᶠ y in tail, ∀ᶠ y' in 𝓝 y, P y' := by
  obtain ⟨c, hc, h⟩ := eventually_tail.mp h
  refine eventually_tail.mpr ⟨c, hc, fun y hy hg => ?_⟩
  filter_upwards [hy.near, continuous_gap.continuousAt.eventually (gt_mem_nhds hg)]
    with y' h₁ h₂ using h y' h₁ h₂

lemma tail_band : ∀ᶠ y in tail, Band y :=
  eventually_tail.mpr ⟨1, zero_lt_one, fun _ h _ => h⟩

lemma tail_gap : Tendsto gap tail (𝓝 0) :=
  tendsto_comap_iff.mp (tendsto_id'.mpr inf_le_left)

lemma tail_late : Tendsto late tail (𝓝 topTime) := by
  unfold late
  simpa only [sub_zero] using (tendsto_const_nhds (x := topTime)).sub tail_gap

lemma rad_x (hu : 0 < U y) (hn : sp y ≠ 0) : rad (x y) = 2 / U y := by
  rw [x, θ, rad_smul, abs_of_pos (by positivity), rad_dir hn, mul_one]

lemma dir_x (hu : 0 < U y) : dir (x y) = θ y := by
  rw [x, θ, dir_smul (by positivity), dir_dir]

lemma tail_large : Tendsto (fun y => rad (x y)) tail atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨c, hc, hb⟩ : ∃ c, 0 < c ∧ b < c := ⟨max 0 b + 1,
    (le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  refine eventually_tail.mpr ⟨2 / c / 3, by positivity, fun y hy hg => hb.le.trans ?_⟩
  have ha := hy.angle
  rw [rad_x ha.pos ha.ne, le_div_iff₀ ha.pos, mul_comm, ← le_div_iff₀ hc]
  rarith [ha.gap_range.1, hg]

/-! ### Static chart and inverse -/

open Static

def ray (ρ s : ℝ) (n : V 3) : V 4 :=
  tx ((s-1)/ρ) (((1+s)/ρ) • n)

def inv (m : ℝ) (q : V 4) : V 4 :=
  ray (rad (sp q)) (q 0 / F m (sp q)) (dir (sp q))

@[simp] lemma φ_sp : sp (φ m y) = x y := sp_tx ..

@[simp] lemma φ_zero : φ m y 0 = Vv y / U y * F m (x y) := rfl

variable {q : V 4} {ρ s : ℝ} {n : V 3}
@[simp] lemma ray_zero : ray ρ s n 0 = (s-1)/ρ := rfl

@[simp] lemma ray_sp : sp (ray ρ s n) = ((1+s)/ρ) • n := sp_tx ..

lemma ray_eq (hu : 0 < U y) : ray (2 / U y) (Vv y / U y) (θ y) = y := by
  have e₁ : (Vv y / U y - 1)/(2/U y) = y 0 := by field_simp; rarith [uv_sub y]
  have e₂ : (1 + Vv y / U y)/(2/U y) = rad (sp y) := by field_simp; rarith [uv_add y]
  rw [ray, e₁, e₂, θ, rad_smul_dir, tx_sp]

section
variable (hr : 0 < ρ) (hs : -1 < s) (hn : rad n = 1)
include hr hs hn

lemma rad_ray : rad (sp (ray ρ s n)) = (1+s)/ρ := by
  rw [ray_sp, rad_smul, abs_of_pos (div_pos (by rarith [hs]) hr), hn, mul_one]

lemma U_ray : U (ray ρ s n) = 2/ρ := by
  rw [U, rad_ray hr hs hn, ray_zero, ← sub_div]
  congr 1; rarith

lemma Vv_ray : Vv (ray ρ s n) = s * (2/ρ) := by
  rw [Vv, rad_ray hr hs hn, ray_zero, ← add_div, ← mul_div_assoc]
  congr 1; rarith

lemma θ_ray : θ (ray ρ s n) = n := by
  rw [θ, ray_sp, dir_smul (div_pos (by rarith [hs]) hr), dir, hn, inv_one, one_smul]

lemma x_ray : x (ray ρ s n) = ρ • n := by
  rw [x, U_ray hr hs hn, θ_ray hr hs hn, div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)]

end
def Valid (m : ℝ) (y : V 4) : Prop :=
  0 < U y ∧ sp y ≠ 0 ∧ Zone m (φ m y)

section
variable [Static.API]

lemma F_pos {x} (h : Outer m x) : 0 < F m x := by rarith [(API.outerFacts h).F_lower]

omit [Static.API] in
lemma Angle.s_range (a : Angle y) : Vv y / U y ∈ Icc (-1/100) (101/100) :=
  ⟨(le_div_iff₀ a.pos).mpr (by rarith [a.low]), (div_le_iff₀ a.pos).mpr a.high⟩

omit [Static.API] in
lemma band_iff (hu : 0 < U y) : Band y ↔ Vv y / U y ∈ Ioo (-1/100) (101/100) := by
  rw [Band, mem_Ioo, lt_div_iff₀ hu, div_lt_iff₀ hu]
  rw [show -U y / 100 = -1/100 * U y by rarith]

lemma zone_iff_suff (ho : Outer m (sp q))
    (hs : q 0 / F m (sp q) ∈ Icc (-1/100) (101/100)) : Zone m q := by
  have hf := API.outerFacts ho
  rw [mem_Icc, le_div_iff₀ (F_pos ho), div_le_iff₀ (F_pos ho)] at hs
  exact ⟨ho, by rarith [hs.1, hf.F_upper], by rarith [hs.2, hf.F_upper]⟩

lemma Angle.valid (a : Angle y) (ho : Outer m (x y)) : Valid m y := by
  refine ⟨a.pos, a.ne, zone_iff_suff (by simpa) ?_⟩
  rw [φ_zero, φ_sp, mul_div_cancel_right₀ _ (F_pos ho).ne']
  exact a.s_range

lemma Angle.flat (a : Angle y) : Valid 0 y :=
  a.valid ⟨le_rfl, by rw [mul_zero, rad_x a.pos a.ne]; exact div_pos (by norm_num) a.pos⟩

omit [Static.API] in
lemma Valid.outer (h : Valid m y) : Outer m (x y) := φ_sp ▸ h.2.2.outer

lemma Valid.s_eq (h : Valid m y) :
    φ m y 0 / F m (sp (φ m y)) = Vv y / U y := by
  rw [φ_sp, φ_zero, mul_div_cancel_right₀ _ (F_pos h.outer).ne']

lemma Valid.inv_eq (h : Valid m y) : inv m (φ m y) = y := by
  rw [inv, h.s_eq, φ_sp, rad_x h.1 h.2.1, dir_x h.1, ray_eq h.1]

lemma valid_inv (hz : Zone m q) : Valid m (inv m q) ∧ φ m (inv m q) = q := by
  have hr := hz.outer.rad_pos
  have hs : -1 < q 0 / F m (sp q) :=
    (lt_div_iff₀ (F_pos hz.outer)).mpr
      (by rarith [hz.2.1, (API.outerFacts hz.outer).F_lower])
  have hn := rad_dir hz.sp_ne
  have hu : 0 < 2 / rad (sp q) := by positivity
  have e : φ m (inv m q) = q := by
    rw [φ, inv, x_ray hr hs hn, rad_smul_dir, U_ray hr hs hn, Vv_ray hr hs hn,
      mul_div_cancel_right₀ _ hu.ne', div_mul_cancel₀ _ (F_pos hz.outer).ne', tx_sp]
  refine ⟨⟨by rwa [inv, U_ray hr hs hn], rad_pos_iff.mp ?_, by rwa [e]⟩, e⟩
  rw [inv, rad_ray hr hs hn]
  exact div_pos (by rarith [hs]) hr

end

/-! ### Smooth profiles and scaling

Pointwise smooth factorization through the two mass parameters, stable under
composition and spatial derivatives. Useful through the zero-mass limit.
-/

section

variable {A B C D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def Profile (f : ℝ → A → B) (m : ℝ) (a : A) : Prop :=
  ∃ g : ((ℝ × ℝ) × A) → B, ContDiffAt ℝ ∞ g (massPar m, a) ∧
    ∀ᶠ t in 𝓝 (m, a), g (massPar t.1, t.2) = f t.1 t.2

namespace Profile

variable {a : A} {f : ℝ → A → B}

lemma fixed {g : A → B} (hg : ContDiffAt ℝ ∞ g a) : Profile (fun _ => g) m a :=
  ⟨_, hg.comp _ contDiffAt_snd, Eventually.of_forall fun _ => rfl⟩

lemma ofMass (h : SmoothMass f m a) : Profile f m a := h.factor

lemma cd (h : Profile f m a) : ContDiffAt ℝ ∞ (f m) a := by
  obtain ⟨g, hg, he⟩ := h
  refine (hg.comp _ (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq ?_
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he).mono fun _ => Eq.symm

lemma continuous [API] (h : Profile f m a) :
    ContinuousAt (fun t : ℝ × A => f t.1 t.2) (m, a) := by
  obtain ⟨g, hg, he⟩ := h
  exact (hg.continuousAt.comp (x := (m, a)) (f := fun t : ℝ × A => (massPar t.1, t.2))
    ((API.massPar_continuous.continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd)).congr he

lemma zip {g : ℝ → A → C} (hf : Profile f m a) (hg : Profile g m a) :
    Profile (fun t x => (f t x, g t x)) m a := by
  obtain ⟨_, hf, ef⟩ := hf
  obtain ⟨_, hg, eg⟩ := hg
  refine ⟨_, hf.prodMk hg, ?_⟩
  filter_upwards [ef, eg] with _ h h' using Prod.ext h h'

lemma post (hf : Profile f m a) (g : B → C) (hg : ContDiffAt ℝ ∞ g (f m a)) :
    Profile (fun t x => g (f t x)) m a := by
  obtain ⟨_, hf, ef⟩ := hf
  rw [← ef.self_of_nhds] at hg
  exact ⟨_, hg.comp _ hf, ef.mono fun _ => congrArg g⟩

lemma comp [API] {g : ℝ → B → C} (hg : Profile g m (f m a)) (hf : Profile f m a) :
    Profile (fun t x => g t (f t x)) m a := by
  have ct := hf.continuous
  obtain ⟨f', hf, ef⟩ := hf
  obtain ⟨g', hg, eg⟩ := hg
  rw [← ef.self_of_nhds] at hg
  refine ⟨_, hg.comp (f := fun t => (t.1, f' t)) (massPar m, a) (contDiffAt_fst.prodMk hf), ?_⟩
  filter_upwards [ef, (continuousAt_fst.prodMk ct).eventually eg] with t h h'
  simp only [Function.comp_apply, h]
  exact h'

lemma fd (hf : Profile f m a) : Profile (fun t => fderiv ℝ (f t)) m a := by
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨fun t => fderiv ℝ (fun x => g (t.1, x)) t.2, ?_, ?_⟩
  · refine ContDiffAt.fderiv ?_ contDiffAt_snd (le_refl ∞)
    exact hg.comp (f := fun t : ((ℝ × ℝ) × A) × A => (t.1.1, t.2)) ((massPar m, a), a)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  · filter_upwards [he.eventually_nhds] with t h
    exact EventuallyEq.fderiv_eq ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h)

end Profile
end

lemma Profile.jac {f : ℝ → V 4 → V 4} (h : Profile f m y) :
    Profile (fun t => jacmat (f t)) m y :=
  h.fd.post (fun L => Matrix.of fun i j => L (Pi.single j 1) i) (by smooth_at)

def G (m : ℝ) (y : V 4) : Mat 4 4 :=
  (U y / 2)^2 • pullback (φ m) (Static.h m) y

def w (m : ℝ) (y : V 4) : ℝ := Vv y / 2 * F m (x y)
def omega (m : ℝ) (y : V 4) : ℝ := U y / 2 * w m y

namespace Valid

variable (h : Valid m y)
include h

lemma cd_U : ContDiffAt ℝ ∞ U y :=
  (contDiffAt_rad_sp h.2.1).sub (contDiff_apply ℝ ℝ 0).contDiffAt

lemma cd_Vv : ContDiffAt ℝ ∞ Vv y :=
  (contDiffAt_rad_sp h.2.1).add (contDiff_apply ℝ ℝ 0).contDiffAt

lemma cd_θ : ContDiffAt ℝ ∞ θ y :=
  (contDiffAt_dir h.2.1).comp _ contDiff_sp.contDiffAt

lemma cd_x : ContDiffAt ℝ ∞ x y :=
  (contDiffAt_const.div h.cd_U h.1.ne').smul h.cd_θ

variable [API]

lemma profile_F : Profile (fun t y => F t (x y)) m y :=
  (Profile.ofMass (API.outerFacts h.outer).F_smooth).comp (.fixed h.cd_x)

lemma profile_φ : Profile φ m y :=
  ((Profile.fixed ((h.cd_Vv.div h.cd_U h.1.ne').prodMk h.cd_x)).zip h.profile_F).post
    (fun p => tx (p.1.1 * p.2) p.1.2) (by smooth_at)

lemma profile_w : Profile w m y :=
  ((Profile.fixed h.cd_Vv).zip h.profile_F).post (fun p => p.1 / 2 * p.2) (by smooth_at)

lemma profile_omega : Profile omega m y :=
  ((Profile.fixed h.cd_U).zip h.profile_w).post (fun p => p.1 / 2 * p.2) (by smooth_at)

lemma profile_G : Profile G m y :=
  let S := (Profile.ofMass (API.zoneFacts h.2.2).h_smooth).comp h.profile_φ
  ((Profile.fixed h.cd_U).zip (S.zip h.profile_φ.jac)).post
    (fun p => (p.1 / 2)^2 • pull p.2.1 p.2.2) (by unfold pull; smooth_at)

lemma near : ∀ᶠ y in 𝓝 y, Valid m y :=
  (continuous_U.continuousAt.eventually (lt_mem_nhds h.1)).and
    ((continuous_sp.continuousAt.eventually_ne h.2.1).and
      (h.profile_φ.cd.continuousAt.eventually h.2.2.eventually))

end Valid

lemma cd_inv [API] (hz : Zone m q) : ContDiffAt ℝ ∞ (inv m) q := by
  have cf := (API.outerFacts hz.outer).F_smooth.cd.comp q contDiff_sp.contDiffAt
  have cs := (contDiff_apply ℝ ℝ 0).contDiffAt.div cf (F_pos hz.outer).ne'
  have ct := (contDiffAt_dir (k := ∞) hz.sp_ne).comp q contDiff_sp.contDiffAt
  have cr := contDiffAt_rad_sp (k := ∞) hz.sp_ne
  have hn := hz.outer.rad_pos.ne'
  exact ((cs.sub contDiffAt_const).div cr hn).tx
    (((contDiffAt_const.add cs).div cr hn).smul ct)

lemma x_smul (hd : 0 < d) (y : V 4) : x (d • y) = d⁻¹ • x y := by
  rw [x, x, U_smul hd, θ_smul hd, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  rarith

lemma x_smul' (hd : 0 < d) (y : V 4) : d • x (d • y) = x y := by
  rw [x_smul hd, smul_inv_smul₀ hd.ne']

lemma F_smul (hd : 0 < d) (m : ℝ) (y : V 4) :
    F m (x (d • y)) = F (d*m) (x y) := by rw [← Static.F_smul hd, x_smul' hd]

lemma φ_smul (hd : 0 < d) (m : ℝ) (y : V 4) :
    dil d (φ m (d • y)) = φ (d*m) y := by
  rw [φ, dil_tx, Vv_smul hd, U_smul hd, mul_div_mul_left _ _ hd.ne', F_smul hd, x_smul' hd, φ]

lemma valid_smul (hd : 0 < d) : Valid m (d • y) ↔ Valid (d*m) y := by
  rw [Valid, U_smul hd, sp_smul, smul_ne_zero_iff, mul_pos_iff_of_pos_left hd,
    and_iff_right hd.ne', ← zone_dil hd, φ_smul hd, Valid]

lemma w_smul (hd : 0 < d) : w m (d • y) = d * w (d*m) y := by
  rw [w, Vv_smul hd, F_smul hd, w]; rarith

lemma omega_smul (hd : 0 < d) : omega m (d • y) = d^2 * omega (d*m) y := by
  rw [omega, U_smul hd, w_smul hd, omega]; rarith

lemma jac_dilate (d : ℝ) (y : V 4) : jacmat (fun v => d • v) y = d • 1 := by
  ext i j
  rw [jacmat_apply]
  tangent_deriv
  simp [Matrix.one_apply, Pi.single_apply]

lemma G_smul [API] (hd : 0 < d) (hy : Valid m (d • y)) :
    G m (d • y) = G (d*m) y := by
  have cφ := hy.profile_φ.cd.differentiableAt (by decide)
  have cd : DifferentiableAt ℝ (dil d) (φ m (d • y)) :=
    (differentiableAt_apply ..).tx (differentiable_sp.differentiableAt.const_smul d)
  have cs : DifferentiableAt ℝ (fun v => d • v) y := differentiableAt_id.const_smul d
  have e : φ (d*m) = (dil d ∘ φ m) ∘ fun v => d • v := (funext (φ_smul hd m)).symm
  rw [G, G, e, U_smul hd, pullback_comp (cd.comp _ cφ) cs]
  conv_rhs =>
    rw [pullback, jac_dilate, pull_smul, pull_one, pullback_comp cd cφ, pullback,
      (API.zoneFacts hy.2.2).pull_dil hd]
  rw [pullback, smul_smul]
  congr 1; rarith

lemma static_vac [API] (hz : Zone m q) : RegVac (Static.h m) Far.y q where
  metric := (API.zoneFacts hz).metric
  lorentz := (API.zoneFacts hz).dn.toLorentz
  cd := Far.contDiffAt_y hz.sp_ne
  dense := by
    rw [mem_closure_iff_frequently]
    by_contra hn
    have he : (fun p : V 4 => p 0) =ᶠ[𝓝 q] 0 :=
      (not_frequently.mp hn).mono fun _ h => Far.y_eq_zero.mp (not_not.mp h)
    have := he.pd_eq (i := 0)
    rw [pd_proj, pd_zero] at this
    simp at this
  ricci hn := API.ricci_phys hz (fun h => hn (Far.y_eq_zero.mpr h))

namespace Valid

variable (h : Valid m y)
include h

lemma rad : SmoothBranching.rad (sp (φ m y)) = 2 / U y := by
  rw [φ_sp, rad_x h.1 h.2.1]

lemma ang : Raw.ang (φ m y) = θ y := by rw [Raw.ang, φ_sp, dir_x h.1]

lemma exp : Real.exp (Far.t (φ m y)) = U y / 2 := by
  rw [Far.t, Real.exp_neg, Real.exp_log h.2.2.outer.rad_pos, h.rad, inv_div]

lemma far : Far.y (φ m y) = w m y := by
  rw [Far.y, h.exp, φ_zero, w]
  have := h.1
  field_simp

variable [API]

lemma dφ : DifferentiableAt ℝ (φ m) y := h.profile_φ.cd.differentiableAt (by decide)

lemma dt (v : V 4) :
    Far.dt (φ m y) ⬝ᵥ fderiv ℝ (φ m) y v = fderiv ℝ U y v / U y := by
  have e : U =ᶠ[𝓝 y] fun y => 2 * Real.exp ((Far.t ∘ φ m) y) := by
    filter_upwards [h.near] with y hy
    rw [Function.comp_apply, hy.exp]; rarith
  have d := (Far.differentiableAt_t h.2.2.sp_ne).comp _ h.dφ
  rw [eq_div_iff h.1.ne', e.fderiv_eq,
    fderiv_const_mul d.exp, fderiv_exp d,
    fderiv_comp _ (Far.differentiableAt_t h.2.2.sp_ne) h.dφ]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, h.exp, Far.fderiv_t, smul_eq_mul]
  rarith

lemma dy (v : V 4) :
    Far.dy (φ m y) ⬝ᵥ fderiv ℝ (φ m) y v = fderiv ℝ (w m) y v := by
  have e : Far.y ∘ φ m =ᶠ[𝓝 y] w m := h.near.mono fun _ => far
  rw [← e.fderiv_eq, fderiv_comp _ (Far.differentiableAt_y h.2.2.sp_ne) h.dφ,
    ContinuousLinearMap.comp_apply, Far.fderiv_y]

lemma dang (v : V 4) :
    fderiv ℝ Raw.ang (φ m y) (fderiv ℝ (φ m) y v) = fderiv ℝ θ y v := by
  have e : Raw.ang ∘ φ m =ᶠ[𝓝 y] θ := h.near.mono fun _ => ang
  rw [← e.fderiv_eq, fderiv_comp _ _ h.dφ, ContinuousLinearMap.comp_apply]
  exact (differentiableAt_dir h.2.2.sp_ne).comp _ differentiable_sp.differentiableAt

lemma bil_G (u v : V 4) :
    bil (G m y) u v = lap m (φ m y) / 2 *
      (fderiv ℝ U y u * fderiv ℝ (w m) y v + fderiv ℝ (w m) y u * fderiv ℝ U y v) +
      (U y / 2 * L m (φ m y))^2 * (fderiv ℝ θ y u ⬝ᵥ fderiv ℝ θ y v) := by
  rw [G, smul_bil, pullback, bil_pull, jacmat_mulVec, jacmat_mulVec,
    (API.zoneFacts h.2.2).bil_h, h.rad, h.dt, h.dt, h.dy, h.dy, h.dang, h.dang]
  have := h.1
  field_simp

end Valid

/-! ### Polar differentials -/

def dR (y v : V 4) : ℝ := θ y ⬝ᵥ sp v

section
variable (hy : sp y ≠ 0)
include hy

lemma dU (v : V 4) : fderiv ℝ U y v = dR y v - v 0 := by
  unfold U
  tangent_deriv
  · rw [fderiv_rad hy]; rfl
  · exact differentiableAt_rad hy

lemma dVv (v : V 4) : fderiv ℝ Vv y v = dR y v + v 0 := by
  unfold Vv
  tangent_deriv
  · rw [fderiv_rad hy]; rfl
  · exact differentiableAt_rad hy

omit hy in
lemma dR_self : dR y y = rad (sp y) := dir_dot _

lemma dU_self : fderiv ℝ U y y = U y := by rw [dU hy, dR_self, U]

lemma dVv_self : fderiv ℝ Vv y y = Vv y := by rw [dVv hy, dR_self, Vv]

lemma θ_unit : θ y ⬝ᵥ θ y = 1 := rad_eq_one.mp (rad_dir hy)

lemma dθ (v : V 4) :
    rad (sp y) • fderiv ℝ θ y v = sp v - dR y v • θ y := by
  have he : fderiv ℝ θ y v = fderiv ℝ dir (sp y) (sp v) := by
    unfold θ
    tangent_deriv
    · rfl
    · exact differentiableAt_dir hy
  rw [he, fderiv_dir hy, smul_inv_smul₀ (rad_pos_iff.mpr hy).ne']
  rfl

lemma dθ_self : fderiv ℝ θ y y = 0 := by
  have e := dθ hy y
  rw [dR_self, θ, rad_smul_dir, sub_self] at e
  exact (smul_eq_zero.mp e).resolve_left (rad_pos_iff.mpr hy).ne'

lemma dθ_metric (u v : V 4) :
    rad (sp y)^2 * (fderiv ℝ θ y u ⬝ᵥ fderiv ℝ θ y v) =
      sp u ⬝ᵥ sp v - dR y u * dR y v := by
  calc
    _ = (rad (sp y) • fderiv ℝ θ y u) ⬝ᵥ (rad (sp y) • fderiv ℝ θ y v) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; rarith
    _ = _ := by
      simp only [dθ hy, dR, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, θ_unit hy, dotProduct_comm (sp u) (θ y)]
      rarith

end

variable [API]

lemma w_flat : w 0 = Vv := by funext y; rw [w, API.F_flat]; rarith

lemma omega_flat (y : V 4) : omega 0 y = bil (eta 4) y y / 2 := by
  rw [omega, w_flat, U, Vv, bil_eta]
  rarith [rad_sq (sp y)]

lemma G_flat (h : Valid 0 y) : G 0 y = eta 4 := by
  refine bil_ext fun u v => ?_
  have he : U y / 2 * L 0 (φ 0 y) = rad (sp y) := by
    rw [API.L_flat h.2.2, φ_zero, API.F_flat]
    have := h.1
    field_simp
    rarith [uv_add y]
  have hn := h.2.1
  rw [h.bil_G, he, API.lap_flat, w_flat, dθ_metric hn, bil_eta, dU hn, dU hn, dVv hn, dVv hn]
  rarith

lemma Valid.omega_pos (h : Valid m y) : 0 < omega m y ↔ 0 < Vv y := by
  rw [omega, mul_pos_iff_of_pos_left (half_pos h.1), w,
    mul_pos_iff_of_pos_right (F_pos h.outer), div_pos_iff_of_pos_right (by norm_num)]

lemma Valid.omega_zero (h : Valid m y) : omega m y = 0 ↔ Vv y = 0 := by
  simp [omega, w, h.1.ne', (F_pos h.outer).ne']

def out (y : V 4) : V 4 := tx 1 (θ y)

section
variable (hy : sp y ≠ 0)
include hy

omit [API]

lemma dR_out : dR y (out y) = 1 := by rw [dR, out, sp_tx, θ_unit hy]

lemma dU_out : fderiv ℝ U y (out y) = 0 := by rw [dU hy, dR_out hy]; exact sub_self _

lemma dVv_out : fderiv ℝ Vv y (out y) = 2 := by rw [dVv hy, dR_out hy]; exact one_add_one_eq_two

lemma dθ_out : fderiv ℝ θ y (out y) = 0 := by
  have e := dθ hy (out y)
  rw [dR_out hy, out, sp_tx, one_smul, sub_self] at e
  exact (smul_eq_zero.mp e).resolve_left (rad_pos_iff.mpr hy).ne'

end

namespace Valid

variable (h : Valid m y)
include h

lemma out_null : bil (G m y) (out y) (out y) = 0 := by
  simp [h.bil_G, dU_out h.2.1, dθ_out h.2.1]

omit [API] in
lemma dx (v : V 4) :
    fderiv ℝ x y v = (2 / U y) • fderiv ℝ θ y v -
      (2 / U y^2 * fderiv ℝ U y v) • θ y := by
  unfold x
  tangent_deriv
  · rw [add_comm, sub_eq_add_neg, ← neg_smul]
    congr 2; rarith
  · exact h.cd_U.differentiableAt (by decide)
  · exact h.1.ne'
  · exact h.cd_θ.differentiableAt (by decide)

omit [API] in
lemma dx_out : fderiv ℝ x y (out y) = 0 := by
  simp [h.dx, dθ_out h.2.1, dU_out h.2.1]

lemma dw (v : V 4) : fderiv ℝ (w m) y v = fderiv ℝ Vv y v / 2 * F m (x y) +
    Vv y / 2 * fderiv ℝ (F m) (x y) (fderiv ℝ x y v) := by
  unfold w
  tangent_deriv
  · rfl
  · exact h.cd_Vv.differentiableAt (by decide)
  · exact h.cd_x.differentiableAt (by decide)
  · exact (API.outerFacts h.outer).F_smooth.cd.differentiableAt (by decide)

lemma dw_out : fderiv ℝ (w m) y (out y) = F m (x y) := by
  rw [h.dw, h.dx_out, dVv_out h.2.1, map_zero]; rarith

lemma dw_self (hz : Vv y = 0) : fderiv ℝ (w m) y y = 0 := by
  simp [h.dw, dVv_self h.2.1, hz]

lemma d_omega (v : V 4) : fderiv ℝ (omega m) y v =
    fderiv ℝ U y v / 2 * w m y + U y / 2 * fderiv ℝ (w m) y v := by
  unfold omega
  tangent_deriv
  · rfl
  · exact h.cd_U.differentiableAt (by decide)
  · exact h.profile_w.cd.differentiableAt (by decide)

lemma d_omega_out : 0 < fderiv ℝ (omega m) y (out y) := by
  rw [h.d_omega, dU_out h.2.1, zero_div, zero_mul, zero_add, h.dw_out]
  exact mul_pos (half_pos h.1) (F_pos h.outer)

lemma d_omega_self (hz : Vv y = 0) : fderiv ℝ (omega m) y y = 0 := by
  rw [h.d_omega, h.dw_self hz]
  simp [w, hz]

lemma radial_null (hz : Vv y = 0) (v : V 4) :
    bil (G m y) y v = lap m (φ m y) * fderiv ℝ (omega m) y v := by
  rw [h.bil_G, h.dw_self hz, dθ_self h.2.1, dU_self h.2.1, h.d_omega,
    show w m y = 0 by simp [w, hz], zero_dotProduct]
  rarith

end Valid

lemma tail_valid (hm : 0 ≤ m) : ∀ᶠ y in tail, Valid m y := by
  filter_upwards [tail_band, tail_large.eventually (eventually_gt_atTop (20000*m))]
    with y hy hr using hy.angle.valid ⟨hm, hr⟩

omit [API] in
lemma Angle.normalize (a : Angle y) :
    Angle ((gap y)⁻¹ • y) ∧ gap ((gap y)⁻¹ • y) ∈ Icc 1 1 := by
  have hp := inv_pos.mpr a.gap_pos
  refine ⟨a.smul hp, ?_⟩
  rw [gap_smul hp.le, inv_mul_cancel₀ a.gap_pos.ne']
  exact left_mem_Icc.mpr le_rfl

lemma tail_G (hm : 0 ≤ m) : Tendsto (G m) tail (𝓝 (eta 4)) := by
  intro s hs
  change ∀ᶠ y in tail, G m y ∈ s
  have he : ∀ᶠ b in 𝓝 0, ∀ y ∈ {y | Angle y ∧ gap y ∈ Icc 1 1}, G b y ∈ s := by
    apply (compact_angle zero_lt_one 1).eventually_forall_of_forall_eventually
    rintro y ⟨ha, _⟩
    exact ha.flat.profile_G.continuous.tendsto (by rwa [G_flat ha.flat])
  have hg : Tendsto (fun y => gap y * m) tail (𝓝 0) := by
    simpa only [zero_mul] using tail_gap.mul_const m
  filter_upwards [hg.eventually he, tail_valid hm, tail_band] with y hy hv ha
  have hp := ha.angle.gap_pos
  have e : gap y • (gap y)⁻¹ • y = y := smul_inv_smul₀ hp.ne' y
  change G m y ∈ s
  rw [← e, G_smul hp (by rwa [e])]
  exact hy _ ha.angle.normalize

structure Temporal (m : ℝ) (y : V 4) : Prop where
  sliced : Sliced (G m y)
  late : (Cone.ofSlice (G m y)).temporal (grad late y)
  ratio : -(1/2) ≤ ratioY y → (Cone.ofSlice (G m y)).temporal (grad ratioY y)

lemma tail_temporal (hm : 0 ≤ m) : ∀ᶠ y in tail, Temporal m y := by
  have he : ∀ᶠ c in 𝓝 (Cone.minkowski 4), ∀ p ∈
      {y | Angle y ∧ gap y ∈ Icc 1 1} ×ˢ Icc (-(1/2)) (1/2),
      c.temporal (slant p.2 p.1) := by
    apply ((compact_angle zero_lt_one 1).prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨y, s⟩ ⟨⟨ha, _⟩, hl, hu⟩
    have ht := slant_temporal (a := s)
      (lt_of_le_of_lt (abs_le.mpr ⟨hl, hu⟩) (by norm_num)) ha.ne
    let p := (Cone.minkowski 4, y, s)
    have cd : ContinuousAt (fun z => θ z.2.1) p :=
      ((contDiffAt_dir (k := ∞) ha.ne).comp _ contDiff_sp.contDiffAt).continuousAt.comp
        (x := p) (f := fun z : Cone 4 × V 4 × ℝ => z.2.1) continuousAt_snd.fst
    have cc : ContinuousAt (fun z => slant z.2.2 z.2.1) p :=
      continuousAt_const.tx (continuousAt_snd.snd.neg.smul cd)
    exact (continuous_fst.tendsto p).eventually_temporal cc.tendsto ht
  have hs : ∀ᶠ y in tail, (G m y).IsSymm := by
    filter_upwards [tail_valid hm] with y hy
    exact ((API.zoneFacts hy.2.2).metric.isSymm.pull _).smul _
  have hc := (tail_G hm).cone_ofSlice (sliced_eta _) hs
  filter_upwards [hc.eventually he,
    (tail_G hm).eventually_sliced (sliced_eta _) hs, tail_band] with y h h' hy
  have ts (a : ℝ) (ha : a ∈ Icc (-(1/2)) (1/2)) :
      (Cone.ofSlice (G m y)).temporal (slant a y) := by
    rw [← slant_smul a (inv_pos.mpr hy.angle.gap_pos)]
    exact h (_, a) ⟨hy.angle.normalize, ha⟩
  constructor
  · exact h'
  · rw [grad_late hy.angle.ne]; exact ts _ (by constructor <;> norm_num)
  · intro hl
    rw [grad_ratioY hy.angle.ne]
    exact (ts _ ⟨hl, by rarith [hy.angle.ratio_le]⟩).smul (inv_pos.mpr hy.angle.rad_pos)

end End

/-! ### Transition with the leg -/

lemma det_of_local_leftInv {n : ℕ} {f g : V n → V n} {p}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g (f p))
    (he : g ∘ f =ᶠ[𝓝 p] id) :
    (jacmat f p).det ≠ 0 ∧ jacmat g (f p) = (jacmat f p)⁻¹ := by
  have eq := he.jacmat_eq
  rw [jacmat_comp hg hf, jacmat_id] at eq
  refine ⟨fun h => ?_, (Matrix.inv_eq_left_inv eq).symm⟩
  have := congrArg Matrix.det eq
  simp [h] at this

namespace Leg

open End

def toLeg (l : Leg) (y : V 4) : V 4 := l.bend (φ l.m y)

def toEnd (l : Leg) (p : V 4) : V 4 := End.inv l.m (l.bend p)

def rat (l : Leg) (p : V 4) : ℝ := l.bend p 0 / Static.F l.m (sp p)

def rangeEnd (l : Leg) (p : V 4) : Prop := l.rat p ∈ Ioo (-1/100) (101/100)

def endFilter (l : Leg) : Filter (V 4) := map l.toLeg tail

structure Late (l : Leg) (y : V 4) : Prop where
  leg : l.Good ∞
  band : Band y
  far : l.r < rad (x y)

@[simp] lemma sp_toLeg (l : Leg) (y : V 4) : sp (l.toLeg y) = x y := by simp [toLeg]

@[simp] lemma bend_toLeg (l : Leg) (y : V 4) : l.bend (l.toLeg y) = φ l.m y :=
  l.bend_bend _

variable {l : Leg} {y p : V 4}

lemma Good.late (hl : l.Good ∞) : ∀ᶠ y in tail, l.Late y := by
  filter_upwards [tail_band, tail_large.eventually (eventually_gt_atTop l.r)]
    with y a b using ⟨hl, a, b⟩

lemma large : Tendsto (fun p => rad (sp p)) l.endFilter atTop := by
  simpa [endFilter, tendsto_map'_iff, Function.comp_def] using tail_large

namespace Late
variable (h : l.Late y)
include h

lemma angle : Angle y := h.band.angle

lemma raw : l.r < rad (sp (l.toLeg y)) := by rw [sp_toLeg]; exact h.far

variable [Static.API]

lemma valid : Valid l.m y := h.angle.valid (h.leg.outer h.far)

lemma zone : Static.Zone l.m (l.bend (l.toLeg y)) := by
  rw [bend_toLeg]; exact h.valid.2.2

lemma near : ∀ᶠ z in 𝓝 y, l.Late z := by
  filter_upwards [h.band.near, (continuous_rad.continuousAt.comp
    h.valid.cd_x.continuousAt).eventually (lt_mem_nhds h.far)]
    with z a b using ⟨h.leg, a, b⟩

lemma rat_eq : l.rat (l.toLeg y) = Vv y / U y := by
  rw [rat, bend_toLeg, sp_toLeg, ← φ_sp (m := l.m)]
  exact h.valid.s_eq

lemma range : l.rangeEnd (l.toLeg y) := by
  rw [rangeEnd, h.rat_eq]; exact (band_iff h.angle.pos).mp h.band

lemma inv : l.toEnd (l.toLeg y) = y := by rw [toEnd, bend_toLeg, h.valid.inv_eq]

lemma cd : ContDiffAt ℝ ∞ l.toLeg y :=
  (Static.API.bend_cd _ h.valid.2.2.outer).comp _ h.valid.profile_φ.cd

lemma cd_inv : ContDiffAt ℝ ∞ l.toEnd (l.toLeg y) :=
  (End.cd_inv h.zone).comp _ (Static.API.bend_cd _ (h.leg.outer h.raw))

lemma diff : DifferentiableAt ℝ l.toLeg y := h.cd.differentiableAt (by decide)

lemma diff_inv : DifferentiableAt ℝ l.toEnd (l.toLeg y) :=
  h.cd_inv.differentiableAt (by decide)

lemma leftInv : l.toEnd ∘ l.toLeg =ᶠ[𝓝 y] id := h.near.mono fun _ hz => hz.inv

lemma det : (jacmat l.toLeg y).det ≠ 0 := (det_of_local_leftInv h.diff h.diff_inv h.leftInv).1

lemma jac_inv : jacmat l.toEnd (l.toLeg y) = (jacmat l.toLeg y)⁻¹ :=
  (det_of_local_leftInv h.diff h.diff_inv h.leftInv).2

lemma nhds : map l.toLeg (𝓝 y) = 𝓝 (l.toLeg y) :=
  map_nhds_of_det h.cd h.det

lemma rightInv : l.toLeg ∘ l.toEnd =ᶠ[𝓝 (l.toLeg y)] id := by
  rw [← h.nhds]
  exact eventually_map.mpr (h.leftInv.mono fun _ => congrArg l.toLeg)

omit [Static.API] in
lemma depth : l.depth (l.toLeg y) = (1 - Vv y / U y) * Static.F l.m (x y) := by
  rw [h.leg.depth_tail h.raw, sp_toLeg, bend_toLeg, φ_zero]; rarith

end Late

variable [Static.API]

namespace Good

variable (hl : l.Good ∞)
include hl

lemma late_inv (hf : l.r < rad (sp p)) (hr : l.rangeEnd p) :
    l.Late (l.toEnd p) ∧ l.toLeg (l.toEnd p) = p := by
  rw [rangeEnd, rat, ← sp_bend l p] at hr
  have hz := zone_iff_suff (by rw [sp_bend]; exact hl.outer hf)
    (Ioo_subset_Icc_self hr)
  obtain ⟨hv, he⟩ := valid_inv hz
  have e : l.toLeg (l.toEnd p) = p := by rw [toLeg, toEnd, he, bend_bend]
  refine ⟨⟨hl, (band_iff hv.1).mpr ?_, ?_⟩, e⟩
  · rwa [← hv.s_eq, he]
  · rwa [← sp_toLeg l, e]

lemma end_late : ∀ᶠ p in l.endFilter, l.Late (l.toEnd p) ∧ l.toLeg (l.toEnd p) = p :=
  eventually_map.mpr (hl.late.mono fun _ h => by rw [h.inv]; exact ⟨h, rfl⟩)

lemma end_to : Tendsto l.toEnd l.endFilter tail :=
  tendsto_map'_iff.mpr (tendsto_id.congr' (hl.late.mono fun _ h => h.inv.symm))

lemma end_near {P : V 4 → Prop} (h : ∀ᶠ p in l.endFilter, P p) :
    ∀ᶠ p in l.endFilter, ∀ᶠ q in 𝓝 p, P q :=
  eventually_map.mpr ((hl.late.and (tail_near (eventually_map.mp h))).mono
    fun _ hy => hy.1.nhds ▸ eventually_map.mpr hy.2)

lemma end_range : ∀ᶠ p in l.endFilter, l.rangeEnd p :=
  eventually_map.mpr (hl.late.mono fun _ h => h.range)

lemma eventually_end {P : V 4 → Prop} :
    (∀ᶠ p in l.endFilter, P p) ↔
      ∃ r > l.r, ∀ p, r < rad (sp p) → l.rangeEnd p → P p := by
  constructor
  · intro hp
    obtain ⟨c, hc, h⟩ := eventually_tail.mp (eventually_map.mp hp)
    refine ⟨max (l.r+1) (2/c), (lt_add_one _).trans_le (le_max_left ..), ?_⟩
    intro p hf hr
    obtain ⟨hf, hc'⟩ := max_lt_iff.mp hf
    obtain ⟨hy, e⟩ := hl.late_inv ((lt_add_one _).trans hf) hr
    rw [← e, sp_toLeg, rad_x hy.angle.pos hy.angle.ne] at hc'
    have hu : U (l.toEnd p) < c := by
      rw [div_lt_div_iff₀ hc hy.angle.pos] at hc'
      rarith [hc']
    exact e ▸ h _ hy.band (hy.angle.gap_range.2.trans hu)
  · rintro ⟨r, -, h⟩
    filter_upwards [large.eventually (eventually_gt_atTop r), hl.end_range]
      with p hf hr using h _ hf hr

lemma K_end (hp : p ∈ l.K) (hf : l.r < rad (sp p)) : l.rangeEnd p := by
  obtain ⟨h₁, h₂⟩ := (hl.K_tail p hf).mp hp
  have ho := F_pos (hl.outer hf)
  rw [rangeEnd, rat, mem_Ioo, lt_div_iff₀ ho, div_lt_iff₀ ho]
  constructor <;> rarith [ho, h₁, h₂]

lemma depth_end (hd : l.depth p ∈ Icc (-1/100) (1/100))
    (hf : l.r < rad (sp p)) : l.rangeEnd p := by
  have ho := F_pos (hl.outer hf)
  rw [rangeEnd, rat, mem_Ioo, lt_div_iff₀ ho, div_lt_iff₀ ho]
  constructor <;> rarith [(Static.API.outerFacts (hl.outer hf)).F_lower,
    hl.depth_tail hf, hd.1, hd.2]

lemma on_K_end {P : V 4 → Prop} (h : ∀ᶠ p in l.endFilter, P p) :
    ∃ r > l.r, ∀ p ∈ l.K, r < rad (sp p) → P p :=
  let ⟨r, hr, h'⟩ := hl.eventually_end.mp h
  ⟨r, hr, fun p hp hf => h' p hf (hl.K_end hp (hr.trans hf))⟩

end Good

def endFactor (l : Leg) (p : V 4) : ℝ := (rad (sp p))⁻¹ / l.R

namespace Late
variable (h : l.Late y)
include h

omit [Static.API] in
lemma factor_pos : 0 < l.endFactor (l.toLeg y) :=
  div_pos (inv_pos.mpr (h.leg.outer h.raw).rad_pos) h.leg.R_pos

omit [Static.API] in
lemma factor_eq : l.endFactor (l.toLeg y) * l.R = U y / 2 := by
  rw [endFactor, div_mul_cancel₀ _ h.leg.R_pos.ne', sp_toLeg,
    rad_x h.angle.pos h.angle.ne, inv_div]

lemma omega_eq : omega l.m y = l.endFactor (l.toLeg y) * l.Ω (l.toLeg y) := by
  rw [omega, h.leg.Ω_tail _ h.raw h.zone, bend_toLeg, h.valid.far, ← mul_assoc, h.factor_eq]

lemma g_eq : G l.m y = l.endFactor (l.toLeg y)^2 • pullback l.toLeg l.g y := by
  rw [pullback, h.leg.g_tail _ h.raw h.zone, smul_pull, smul_smul, ← mul_pow, h.factor_eq]
  rw [G]
  apply congrArg (_ • ·)
  change _ = pullback l.toLeg (pullback l.bend (Static.h l.m)) y
  have db : DifferentiableAt ℝ l.bend (l.toLeg y) :=
    (Static.API.bend_cd _ (h.leg.outer h.raw)).differentiableAt (by decide)
  rw [← pullback_comp db h.diff, show l.bend ∘ l.toLeg = _ from funext (bend_toLeg l)]

lemma K_iff : l.toLeg y ∈ l.K ↔ ratioY y ∈ Icc (-1) 0 := by
  rw [h.leg.K_tail _ h.raw, bend_toLeg, φ_zero, sp_toLeg]
  have hp := F_pos h.valid.outer
  rw [mem_Icc, mul_nonneg_iff_of_pos_right hp, mul_le_iff_le_one_left hp,
    le_div_iff₀ h.angle.pos, div_le_one h.angle.pos,
    mem_Icc, le_ratioY_iff h.angle.ne, ratioY_le_iff h.angle.ne, U, Vv]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> rarith [a, b]

lemma vac [CurvatureAPI] : RegVac l.g l.Ω (l.toLeg y) := by
  refine (((static_vac h.zone).pull (f := l.bend) (Static.API.bend_cd _ (h.leg.outer h.raw))
    (Static.API.bend_det _ (h.leg.outer h.raw))).scale contDiffAt_const h.leg.R_pos.ne').congr
    ?_ ?_
  · rw [← h.nhds]; exact eventually_map.mpr
      (h.near.mono fun _ hz => h.leg.g_tail _ hz.raw hz.zone)
  · rw [← h.nhds]; exact eventually_map.mpr
      (h.near.mono fun _ hz => h.leg.Ω_tail _ hz.raw hz.zone)

omit [Static.API] h in
lemma toLeg_expr (l : Leg) :
    l.toLeg = fun y => tx (Static.B l.m l.R (x y) - Vv y / U y * Static.F l.m (x y)) (x y) := by
  funext y
  rw [toLeg, bend, Static.bend, φ_sp, φ_zero]

lemma jac_out : fderiv ℝ l.toLeg y (out y) = tx (-(2 / U y * Static.F l.m (x y))) 0 := by
  rw [toLeg_expr]
  tangent_deriv
  · simp [h.valid.dx_out, dU_out h.angle.ne, dVv_out h.angle.ne, div_eq_mul_inv]
  · exact h.valid.cd_x.differentiableAt (by decide)
  · exact ((Static.API.outerFacts h.valid.outer).B_cd _).differentiableAt (by decide)
  · exact h.valid.cd_Vv.differentiableAt (by decide)
  · exact h.valid.cd_U.differentiableAt (by decide)
  · exact h.angle.pos.ne'
  · exact (Static.API.outerFacts h.valid.outer).F_smooth.cd.differentiableAt (by decide)

lemma det_inv : (jacmat l.toEnd (l.toLeg y)).det ≠ 0 := by
  rw [h.jac_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero h.det

end Late

/-- The raw future cone as pulled back from y, even when raw time-slicing
is not known in the exterior. -/
def endCone (l : Leg) (y : V 4) : Cone 4 :=
  (((Cone.ofSlice (G l.m y)).pull (jacmat l.toEnd (l.toLeg y))).scale
    ((l.endFactor (l.toLeg y))^2)⁻¹)

namespace Late
variable (h : l.Late y)
include h

lemma cone_metric : (l.endCone y).g = l.g (l.toLeg y) := by
  rw [endCone, Cone.scale_g, Cone.pull_g, Cone.ofSlice_g, h.g_eq, pullback, smul_pull,
    inv_smul_smul₀ (pow_ne_zero _ h.factor_pos.ne')]
  rw [← pull_mul, h.jac_inv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
    pull_one]

omit [Static.API] in
lemma factorInvPos : 0 < ((l.endFactor (l.toLeg y))^2)⁻¹ :=
  inv_pos.mpr (sq_pos_of_pos h.factor_pos)

lemma cone_good (hs : Sliced (G l.m y)) : (l.endCone y).Good :=
  (hs.good.pull h.det_inv).scale h.factorInvPos

lemma temporal (f : V 4 → ℝ) (df : DifferentiableAt ℝ f y)
    (ht : (Cone.ofSlice (G l.m y)).temporal (grad f y)) :
    (l.endCone y).temporal (grad (f ∘ l.toEnd) (l.toLeg y)) := by
  change (l.endCone y).temporal (grad (fun p => f (l.toEnd p)) _)
  rw [endCone, grad_comp_transpose (by rwa [h.inv]) h.diff_inv, h.inv,
    Cone.scale_temporal _ h.factorInvPos, Cone.pull_temporal _ h.det_inv]
  exact ht

lemma jac_out_neg : fderiv ℝ l.toLeg y (out y) 0 < 0 := by
  rw [h.jac_out, tx_zero, neg_lt_zero]
  exact mul_pos (div_pos (by norm_num) h.angle.pos) (F_pos h.valid.outer)

lemma cone_out (hs : Sliced (G l.m y)) :
    (l.endCone y).causal (fderiv ℝ l.toLeg y (out y)) := by
  rw [endCone, Cone.scale_causal _ h.factorInvPos, Cone.pull_causal _ h.det_inv,
    ← jacmat_mulVec, h.jac_inv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr h.det), Matrix.one_mulVec, hs.causal_iff]
  exact ⟨h.valid.out_null.le, zero_le_one⟩

lemma cone_eq (hs : Sliced (G l.m y)) (hr : Sliced (l.g (l.toLeg y))) :
    l.endCone y = (Cone.ofSlice (l.g (l.toLeg y))).reverse := by
  have ho := h.cone_out hs
  refine (h.cone_good hs).eq_of_causal hr.good.reverse h.cone_metric ho ?_
    (fun e => h.jac_out_neg.ne (congrFun e 0))
  rw [Cone.reverse_causal, hr.causal_iff, bil_neg_neg, Pi.neg_apply, neg_nonneg,
    ← h.cone_metric]
  exact ⟨ho.1, h.jac_out_neg.le⟩

omit [Static.API] in
lemma cd_factor : ContDiffAt ℝ ∞ l.endFactor (l.toLeg y) :=
  ((contDiffAt_rad_sp (h.leg.outer h.raw).ne_zero).inv
    (h.leg.outer h.raw).rad_pos.ne').div_const _

lemma face (hz : l.Ω (l.toLeg y) = 0)
    (dΩ : DifferentiableAt ℝ l.Ω (l.toLeg y)) :
    let v := fderiv ℝ l.toLeg y y
    fderiv ℝ l.Ω (l.toLeg y) ≠ 0 ∧
    fderiv ℝ l.Ω (l.toLeg y) v = 0 ∧
    ∀ u, fderiv ℝ l.Ω (l.toLeg y) u = 0 → bil (l.g (l.toLeg y)) v u = 0 := by
  have he : omega l.m =ᶠ[𝓝 y] fun y => l.endFactor (l.toLeg y) * l.Ω (l.toLeg y) :=
    h.near.mono fun _ k => k.omega_eq
  have hf (u) : fderiv ℝ (omega l.m) y u =
      l.endFactor (l.toLeg y) * fderiv ℝ l.Ω (l.toLeg y) (fderiv ℝ l.toLeg y u) := by
    rw [he.fderiv_eq]
    tangent_deriv
    · simp [hz]
    · exact h.diff
    · exact h.cd_factor.differentiableAt (by decide)
    · exact dΩ
  have hz' := h.valid.omega_zero.mp (by rw [h.omega_eq, hz, mul_zero])
  refine ⟨fun e => h.valid.d_omega_out.ne' (by simp [hf, e]), ?_, ?_⟩
  · exact (mul_eq_zero.mp ((hf y).symm.trans
      (h.valid.d_omega_self hz'))).resolve_left h.factor_pos.ne'
  · intro u hu
    let w := (jacmat l.toLeg y)⁻¹ *ᵥ u
    have hw : fderiv ℝ l.toLeg y w = u := by
      rw [← jacmat_mulVec]
      unfold w
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
        Matrix.one_mulVec]
    have hn := h.valid.radial_null hz' w
    rw [hf, hw, hu, mul_zero, mul_zero, h.g_eq, smul_bil, pullback, bil_pull, jacmat_mulVec,
      jacmat_mulVec, hw] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ h.factor_pos.ne')

end Late

lemma Good.base_toEnd (hl : l.Good ∞) {x} (hx : l.r < rad x) :
    l.toEnd (l.base x) = tx 0 ((2 / rad x ^ 2) • x) := by
  rw [toEnd, End.inv, sp_bend, sp_base, bend_zero, sp_base, base_zero, hl.b_tail x hx,
    sub_sub_cancel, div_self (F_pos (hl.outer hx)).ne', ray, sub_self, zero_div,
    dir, smul_smul]
  rw [show (1+1)/rad x * (rad x)⁻¹ = 2 / rad x ^ 2 by
    rw [sq, div_mul_eq_div_div, ← div_eq_mul_inv]
    norm_num]

end Leg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

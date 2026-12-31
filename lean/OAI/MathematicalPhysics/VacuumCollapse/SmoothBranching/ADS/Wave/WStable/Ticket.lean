module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Helix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Dew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Taylor

/-!
# Ticket through second order

Align the two metric coefficients over K, including the tilt. Control
the cubic remainder on disk points and allow variation of phase.

First we give estimates on the lens and organize their transfer.
Then come path estimates just for K quantities in the gauge
alignment, culminating in a `Ticket.Note`: our pump metric can
be calculated up to a cubic-size error from the first two free
coefficients, the lens and the tilt.

Then assemble the corresponding real data in `Mail` and transfer
this estimate (`Sent.peek`). This transfer is still in two parts:
a single phase, at this stage in values, and a K estimate for small
changes of phase. The resulting window estimate with derivatives,
for the actual long pump, comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

/-!
## The alignment lens

Estimates on the small change of coordinates and associated gain
between free-mode and pump gauges. Realization from zoom-field gauges
that are analytic in the lab phase.
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

/-! ## Amplitude estimates -/

lemma thin_pos : 0 < Fₘ := by price []

lemma width_pos : 0 < Uₘ := by price []

lemma sqrt_step [UIdx] : √M = stepR (Pₘ/2) := by
  rw [Real.sqrt_eq_rpow, M_step, one_div_mul_eq_div]

lemma RPrice.inv_root : RPrice (-(Pₘ/2)) (√M)⁻¹ := by
  simp only [sqrt_step, ← stepR_neg]
  exact .step _

section
variable [OptNorm]

lemma opt_pos : 0 < √(2*qOpt) := by have := OptNorm.pos; positivity

lemma glow_eq [UIdx] : glow = √M / √(2*qOpt) := Real.sqrt_div M_pos.le _

lemma glow_pos [UIdx] : 0 < glow := by
  rw [glow_eq]; exact div_pos (Real.sqrt_pos.mpr M_pos) opt_pos

lemma glow_sq [UIdx] : glow ^ 2 = M / (2*qOpt) :=
  Real.sq_sqrt (div_nonneg M_pos.le (mul_nonneg zero_le_two OptNorm.pos.le))

lemma RPrice.alpha : RPrice (Pₘ/2) glow := by
  simp only [glow_eq, sqrt_step, div_eq_mul_inv _ (√(2*qOpt))]
  simpa only [add_zero] using (RPrice.step (Pₘ/2)).mul (RPrice.const (√(2*qOpt))⁻¹)

lemma RPrice.inv_alpha : RPrice (-(Pₘ/2)) glow⁻¹ := by
  simp only [glow_eq, inv_div, div_eq_mul_inv (√(2*qOpt))]
  simpa only [zero_add] using (RPrice.const _).mul RPrice.inv_root

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ} {f : Hy (V 4 → E)} {x : Hy (V 4)} {p q r : ℝ}

lemma Faint.le_M (h : Faint p r f x) (hr : 0 ≤ r)
    (hq : q * Pₘ < p-k*r) : Ev (SmoothBranching.jnorm k f x ≤ M ^ q) :=
  ((h.jnorm hr k).le_M hq).mono fun e => (le_abs_self _).trans e

lemma Faint.le_glow [OptNorm] (h : Faint p r f x) (hr : 0 ≤ r)
    (hq : q * Pₘ < -(Pₘ/2) + (p-k*r)) : Ev (SmoothBranching.jnorm k f x ≤ glow * M ^ q) :=
  ((RPrice.inv_alpha.mul (h.jnorm hr k)).le_M hq).mono fun e =>
    (inv_mul_le_iff₀ glow_pos).mp ((le_abs_self _).trans e)

lemma low_step [UIdx] : low = stepR (-(c 175 : ℝ)) := by rw [stepR_eq]; rfl

lemma Faint.le_low (h : Faint p r f x) (hr : 0 ≤ r)
    (hq : -(c 175 : ℝ) < p-k*r) : Ev (SmoothBranching.jnorm k f x ≤ low) := by
  simp only [low_step]
  exact ((h.jnorm hr k).le hq).mono fun e => (le_abs_self _).trans e

lemma Veil.here (hx : Ev (0 ≤ defZ x)) : Veil (x 0) x :=
  ⟨hx,by simp only [sub_self]; exact .zero⟩

/-! ## Displacement -/

end

open Dew
variable [Collar.Theory] {f : Hy Brush} {x : Hy (V 4)}

structure Spray (f : Hy Brush) : Prop extends Rag f where
  period : Ev (Function.Periodic f (tx (2*π) 0))
  mirror : Ev (∀ x, f (ice x) = ice (f x))
  faint (x : Hy (V 4)) : Faint (Pₘ/2-Fₘ) Fₘ f x

namespace Spray

variable (h : Spray f)
include h

lemma pristine : Ev (Pristine f) :=
  (h.smooth.and h.compact).mono fun ⟨hs,hc⟩ => ⟨hs,fun _ hx =>
    (Still.Z.smooth.continuous.continuousAt.eventually
      (gt_mem_nhds (hx.trans_lt (stepR_pos _)))).mono fun _ he => hc _ he.le⟩

lemma mist {s : Hy ℝ} : Mist s Fₘ (Pₘ/2-Fₘ) f := fun x _ => h.faint x

lemma cd_gain : Ev (ContDiff ℝ ∞ (gain f)) := h.pristine.mono fun h => h.gain_cd

lemma faint_gain (x : Hy (V 4)) :
    Faint (Pₘ/2-Fₘ-Fₘ) Fₘ (gain f - 1) x := by
  by_cases hx : Ev (0 ≤ defZ x)
  · exact gain_mist h.pristine thin_pos.le h.mist (by price []) _ (Veil.here hx)
  refine (Faint.const RPrice.zero).congr ?_
  filter_upwards [h.compact,ev_not.mpr hx] with _ hc hx
  filter_upwards [Still.Z.smooth.continuous.continuousAt.eventually (gt_mem_nhds (not_le.mp hx))]
    with y hy using sub_eq_zero.mpr (gain_one (hc _ (hy.le.trans (stepR_pos _).le)))

lemma pos : Ev (∀ x, 0 < gain f x) := by
  refine ev_forall.mpr fun x => ?_
  have h₁ := (h.faint_gain x).val.near_of_sub (x:=gain f x) (.const (1:ℝ)) (by price [])
  exact h₁ (lt_mem_nhds zero_lt_one)

lemma ratio : Ev (∀ x, defZ ((id+f : Brush) x) = gain f x * defZ x) :=
  h.pristine.mono fun h => h.ratio

lemma fleck {s : Hy ℝ} : Fleck s Uₘ (0.499*Pₘ) (id+f) (gain f) where
  width := width_pos.le
  gap := by price []
  drift := by
    simp only [add_sub_cancel_left]
    exact (h.mist.narrow (by price [])).mono (by price [])
  gain x _ := ((h.faint_gain x).narrow (by price [])).mono (by price [])
  maps hx := by
    filter_upwards [h.pos, h.ratio, hx.wall] with _ hp hr hx
    rw [hr]
    exact mul_nonneg (hp _).le hx

lemma shift : Ev (∀ x, (id+f : Brush) (x+tx (2*π) 0) = (id+f : Brush) x + tx (2*π) 0) :=
  h.period.mono fun h x => by rw [Pi.add_apply,h,Pi.add_apply,id_eq,add_right_comm]; rfl

lemma ice_lens : Ev (∀ x, (id+f : Brush) (ice x) = ice ((id+f : Brush) x)) :=
  h.mirror.mono fun h x => by rw [Pi.add_apply,h,Pi.add_apply,map_add]; rfl

lemma ice_gain : Ev (∀ x, gain f (ice x) = gain f x) :=
  (h.pristine.and h.ice_lens).mono fun h x => by
    rw [gain_by h.1,gain_by h.1 x,h.2,defZ_ice,defZ_ice]

lemma gain_period : Ev (Function.Periodic (gain f) (tx (2*π) 0)) :=
  h.period.mono fun h x => by simp [gain, Dew.trim, h x, defZ, sp_add]

lemma collar : Ev (∀ x, defZ x ≤ (M ^ (-0.001:ℝ))⁻¹ →
    (id+f : Brush) x = x ∧ gain f x = 1) := by
  simp only [M_step, ← stepR_neg]
  filter_upwards [h.compact, (RPrice.step (-(-0.001*Pₘ))).le
    (show Fₘ < _ by price [])] with _ hc he x hx
  have a := hc x (hx.trans ((le_abs_self _).trans he))
  exact ⟨by rw [Pi.add_apply,a,add_zero,id_eq], gain_one a⟩

lemma small_lens [OptNorm] :
    Ev (∀ x, jnorm 21 ((id+f : Brush) - id) x ≤ glow * M ^ (-0.001:ℝ)) := by
  simp only [add_sub_cancel_left]
  exact ev_forall.mpr fun x => (h.faint x).le_glow thin_pos.le (by price [])

lemma small_gain [OptNorm] :
    Ev (∀ x, jnorm 21 (gain f - 1) x ≤ glow * M ^ (-0.001:ℝ)) :=
  ev_forall.mpr fun x => (h.faint_gain x).le_glow thin_pos.le (by price [])

end Spray

end

/-! ## Pullbacks and time reversal -/

section

open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

lemma tug_comp {φ ψ : Brush} (hf : Differentiable ℝ φ) (hg : Differentiable ℝ ψ)
    (a b g) :
    tug φ a (tug ψ b g) = tug (ψ ∘ φ) (a * (b ∘ φ)) g := by
  funext x
  simp only [tug, lever_app, pull, jacmat_comp (hg _) (hf _), Matrix.transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, Function.comp_apply, Pi.mul_apply, mul_pow,
    ← smul_assoc, smul_eq_mul, mul_inv, Matrix.mul_assoc]

lemma tug_comm {φ ψ τ : Brush}
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ ψ)
    (ht : Differentiable ℝ τ) (hc : ∀ x, φ (τ x) = τ (ψ x)) {a b : V 4 → ℝ}
    (h : ∀ x, a (τ x) = b x) (g) :
    tug τ 1 (tug φ a g) = tug ψ b (tug τ 1 g) := by
  rw [tug_comp ht hf, tug_comp hg ht, show φ ∘ τ = τ ∘ ψ from funext hc,
    show a ∘ τ = b from funext h, one_mul, show (1 : V 4 → ℝ) ∘ ψ = (1 : V 4 → ℝ) from rfl, mul_one]

lemma tug_one (φ g x) : tug φ 1 g x = pull (g (φ x)) (jacmat φ x) := by
  simp [tug,lever_app]

lemma jac_matrix (a : Mat 4 4) (x) : jacmat (a.mulVec) x = a := by
  ext i j
  let L := LinearMap.toContinuousLinearMap a.mulVecLin
  change fderiv ℝ L x (Pi.single j 1) i = _
  rw [L.fderiv]
  exact congrFun (Matrix.mulVec_single_one a j) i

lemma tug_add_right (g) (t : V 4) : tug (· + t) 1 g = fun x => g (x+t) := by
  funext x
  have : jacmat (· + t) x = jacmat id x := by
    change jacLin _ = jacLin _
    simp
  rw [tug_one,this,jacmat_id,pull,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

lemma tug_ice (g x) : tug ice 1 g x = pull (g (ice x)) (-eta 4) := by
  rw [tug_one, show jacmat ice x = _ from jac_matrix _ x]

def night : V 4 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap (eta 4).mulVecLin

lemma night_night (x) : night (night x) = x := Canvas.timeFlip_timeFlip _

lemma night_tx (t x) : night (tx t x) = tx (-t) x := Canvas.timeFlip_tx ..

lemma night_z (x) : defZ (night x) = defZ x := Quill.z_timeFlip

lemma night_ice (x) : night (ice x) = ice (night x) := by
  rw [← tx_sp x, ice_tx, night_tx, night_tx, ice_tx]

lemma tug_night (g) : tug night 1 g = aurora g := by
  funext x
  rw [tug_one, show jacmat night x = _ from jac_matrix _ x]; rfl

lemma aurora_twice (g) : aurora (aurora g) = g := by
  rw [← tug_night, ← tug_night, tug_comp night.differentiable night.differentiable,
    show night ∘ night = id from funext night_night, one_mul]
  exact tug_id _

def after (f : Brush) : Brush := night ∘ f ∘ night

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

open Dew
variable [Collar.Theory]
namespace Spray
variable {f : Hy Brush} (h : Spray f)
include h

lemma reverse : Spray (after f) where
  smooth := h.smooth.mono fun h => night.contDiff.comp (h.comp night.contDiff)
  compact := h.compact.mono fun h x hx => by
    rw [after,Function.comp_apply,Function.comp_apply,h _ (by rwa [night_z]),map_zero]
  mirror := h.mirror.mono fun h x => by
    simp only [after,Function.comp_apply,night_ice,h]
  period := h.period.mono fun h x => by
    simp only [after,Function.comp_apply,map_add,night_tx]
    rw [show tx (-(2*π)) 0 = -(tx (2*π) 0) by rw [← tx_neg, neg_zero]]
    rw [h.neg]
  faint x := ((h.faint _).comp_sub (Faint.linear night)).map night

lemma after_tug :
    Ev (∀ g, aurora (tug (id+f) (gain f) g) =
      tug (id+after f) (gain (after f)) (aurora g)) := by
  filter_upwards [h.pristine,h.reverse.pristine] with _ h k g
  have c (x) : (id + f : Brush) (night x) = night ((id + after f : Brush) x) := by
    simp [after,night_night]
  rw [← tug_night, ← tug_night]
  refine tug_comm (differentiable_id.add (h.smooth.differentiable (by simp)))
    (differentiable_id.add (k.smooth.differentiable (by simp))) night.differentiable c ?_ g
  intro x
  rw [gain_by h, gain_by k, c, night_z, night_z]

def pen [UIdx] (f : Brush) : Brush := (√M)⁻¹ • after f

lemma pen_smooth : Ev (ContDiff ℝ ∞ (pen f)) :=
  h.reverse.smooth.mono fun h => contDiff_const.smul h

lemma pen_period : Ev (Function.Periodic (pen f) (tx (2*π) 0)) :=
  h.reverse.period.mono fun h x => by rw [pen,Pi.smul_apply,Pi.smul_apply,h]

lemma pen_compact : Ev (∀ x, defZ x ≤ low⁻¹ → pen f x = 0) := by
  simp only [low_step, ← stepR_neg, neg_neg]
  filter_upwards [h.reverse.compact,
    (RPrice.step (c 175)).le (show Fₘ < _ by price [])] with _ hc he x hx
  rw [pen,Pi.smul_apply,hc x (hx.trans ((le_abs_self _).trans he)),smul_zero]

lemma pen_small : Ev (∀ x, jnorm 100 (pen f) x ≤ low) :=
  ev_forall.mpr fun x =>
    ((Faint.const RPrice.inv_root).smul (h.reverse.faint x)).le_low thin_pos.le (by price [])

lemma dawn {s : Hy ℝ} :
    Mist s Uₘ (0.999*Pₘ)
      (aurora (tug (id+f) (gain f) bg) - bg - √M • sweep (pen f)) := by
  have a := sweep_err h.reverse.pristine thin_pos.le (h.reverse.mist (s:=s)) (by price [])
  refine (((a.narrow (by price [])).mono (by price []))).eq ?_
  filter_upwards [h.after_tug,h.reverse.pristine] with _ he hk
  rw [he,aurora_bg,pen,hk.sweep_smul,smul_inv_smul₀ (Real.sqrt_pos.mpr M_pos).ne']

end Spray

/-! ## Lens comparison in zoom -/

open Ward

structure Slip (φ : KBrush) (f : Hy Brush) : Prop extends Spray f where
  model : ModelsOn φ (id+f) Set.univ

namespace Slip

variable {φ : KBrush} {f : Hy Brush} (h : Slip φ f)
include h

lemma lens_tame : TameZ (id+f) (Set.univ : Set (KV 4)) := by
  intro x _ y hy n
  obtain ⟨p,hp⟩ := show ∃ p, p ≤ 0 ∧ RPrice p y from by
    obtain ⟨p,hp⟩ := exists_price x
    exact ⟨min p 0,min_le_right .., hy.price_norm_iff.mp (hp.mono (min_le_left ..))⟩
  have hi : Faint p Fₘ id y := .of_shift hp.2
    (Faint.shift.mono (hp.1.trans thin_pos.le))
  have hf := hi.add ((h.faint y).mono (hp.1.trans (by price [])))
  exact ⟨hf.cd.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top), (hf.iter n).moderate⟩

variable {x : KV 4} {y : Hy (V 4)}

lemma jac [TransferTheory] (hy : Reads x y) :
    Reads (Cal.Jac φ x) (jacmat (id+f) y) := by
  intro i j
  change Reads (difZ (fun z => φ z i) x (Pi.single j 1)) _
  rw [((h.model.hasDifZ_of_tame h.lens_tame .univ _).apply i).difZ]
  have hj : Reads (Pi.single j (1:K) : KV 4) (Pi.single j 1) := by
    intro k
    by_cases e : k = j
    · subst k; simp; exact .one
    · simp [e]; exact .zero
  exact h.model.reads_difZ h.lens_tame .univ hy hj i

lemma slide_rate (hy : Reads x y) :
    Reads (slideRatio φ x) (gain f y)⁻¹ := by
  have hz := Lining.reads_z hy
  unfold slideRatio
  split
  · refine Reads.one.congr ?_
    filter_upwards [h.compact,hz.ev_lt (Reads.mon Fₘ) (by rw [‹kZ x = 0›]; exact mon_pos _)]
      with _ hc he
    rw [gain_one (hc y he.le), inv_one]
  · have hz' := Lining.reads_z (h.model trivial hy)
    have ht := (h.faint_gain y).val.near_of_sub (x:=gain f y) (.const 1) (by price [])
    obtain ⟨a,ha⟩ := (RPrice.via_near (ht.inv one_ne_zero)).moderate.exists_norm_value (A:=K)
    have e : kZ x = a * kZ (φ x) := by
      refine hz.eq (ha.mul hz') ?_
      filter_upwards [h.pos,h.ratio] with _ hp hr
      rw [hr,inv_mul_cancel_left₀ (hp y).ne']
    have ne : kZ (φ x) ≠ 0 := right_ne_zero_of_mul (by rw [← e]; assumption)
    rw [e, mul_div_cancel_right₀ _ ne]
    exact ha

theorem pull [TransferTheory] {g : KV 4 → KMat 4 4} {r : Hy Rep}
    (hg : ModelsOn g r Set.univ) :
    ModelsOn (pullK φ g) (tug (id+f) (gain f) r) Set.univ := by
  intro x _ y hy
  simp only [tug, pullK, lever_app, ← inv_pow, SmoothBranching.pull]
  have hj := h.jac hy
  exact ((h.slide_rate hy).pow 2).smul
    ((Reads.mul (fun i j => hj j i) (hg trivial (h.model trivial hy))).mul hj)

end Slip

variable [OptNorm]

def dust [UIdx] (f g : Brush) : Brush := glow • (f + glow • g)

lemma dust_slip {α} {X Y} {f g : Hy Brush} (ha : Reads α glow)
    (hf : Lining X f) (hg : Lining Y g) :
    Slip (slide X Y α) (dust f g) where
  smooth := (hf.smooth.and hg.smooth).mono fun ⟨h,k⟩ =>
    contDiff_const.smul (h.add (contDiff_const.smul k))
  compact := (hf.compact.and hg.compact).mono fun ⟨h,k⟩ x hx => by
    simp [dust,h _ hx,k _ hx]
  period := (hf.period.and hg.period).mono fun ⟨h,k⟩ x => by simp [dust,h x,k x]
  mirror := (hf.mirror.and hg.mirror).mono fun ⟨h,k⟩ x => by simp [dust,h,k]
  faint x := (Faint.const RPrice.alpha).smul
    ((hf.faint x).add (((Faint.const RPrice.alpha).smul (hg.faint x)).mono (by price [])))
  model x _ y hy := by
    rw [slide,pow_two,mul_smul,add_assoc,← smul_add]
    exact hy.add (ha.smul ((hf.model trivial hy).add (ha.smul (hg.model trivial hy))))

variable [Loom] {X Y : Lab.TField (KV 4)} {α : K} {p : ℝ}

def foil (X Y : Lab.TField (KV 4)) (α : K) (θ) := slide (X θ) (Y θ) α

theorem sew_slip [FilterTheory] [TransferTheory]
    (hx : Warp p X) (hy : Warp p Y) (hp : p < Fₘ) (ha : Reads α glow) :
    ∃ f : Hy (RawPhase → Brush), ∀ {θ} {a : Hy RawPhase}, Reads θ a →
      Slip (foil X Y α θ) (f a) := by
  obtain ⟨f,hf⟩ := warp_sew hx hp
  obtain ⟨g,hg⟩ := warp_sew hy hp
  exact ⟨fun a => dust (f a) (g a),fun h => dust_slip ha (hf h) (hg h)⟩

variable [ArcTheory]

omit [OptNorm]

lemma phase_gap {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {w : Phase → A} {q r : ℝ} {θ ψ : Phase}
    (h : Hol w (disc p ψ)) (hb : Price r w)
    (hg : Price q (θ-ψ)) (hp : p < q) :
    Price (r+q-p) (w θ - w ψ) := by
  have a : Hol (fun t : K => w (ψ + t • (θ-ψ))) (disc (p-q) 0) := by
    intro t ht hd
    refine h (Phase.arc_iff.mpr (fun i => (Arc.const (ψ i)).add (ht.smul (.const ((θ-ψ) i))))) ?_
    intro u hu
    have b : High (p-q) (t u) := by
      rw [← sub_zero (t u)]; exact hd hu
    change High p (_-_)
    rw [add_sub_cancel_left]
    exact (b.smul_price hg).mono (by rw [sub_add_cancel])
  have d1 : (1 : K) ∈ disc (p-q) 0 := by
    change High _ (_ - _)
    rw [sub_zero]; exact Price.one.high (sub_neg.mpr hp)
  simpa only [one_smul,add_sub_cancel,zero_smul,add_zero,sub_sub_eq_add_sub] using
    a.price_sub_disc (q:=0) (fun _ _ => hb.apply _) d1 mem_disc_self (by rw [sub_zero]; exact Price.one)

lemma warp_gap {θ ψ : Phase} (hx : Warp p X) (hp : p < Fₘ)
    (hd : Price (0.998 * Pₘ) (θ-ψ)) (x) :
    Price (0.997 * Pₘ) (X θ x - X ψ x) := by
  have a : Hol (fun φ => X φ x) (disc p ψ) := by
    intro t ht h
    refine hx.regular.hol (ψ,x) trivial (ht.pair (.const x)) ?_
    rw [kBall_eq_disc]
    intro u hu
    have b : High p (t u - ψ) := h hu
    exact b.pair (show High p (x-x) by rw [sub_self]; exact .zero)
  exact (phase_gap a (fun φ => (hx.price.apply φ).apply x) hd (hp.trans (by price []))).mono
    (by price [hp])

lemma foil_gap {θ ψ : Phase} (hx : Warp p X) (hy : Warp p Y) (hp : p < Fₘ)
    (ha : Price (Pₘ/2) α) (hd : Price (0.998 * Pₘ) (θ-ψ)) (x) :
    Price (1.497 * Pₘ) (foil X Y α θ x - foil X Y α ψ x) := by
  rw [foil,foil,slide,slide,add_sub_add_comm,add_sub_add_left_eq_sub,← smul_sub,← smul_sub,pow_two]
  exact ((ha.smul (warp_gap hx hp hd x)).mono (by price [])).add
    (((ha.mul ha).smul (warp_gap hy hp hd x)).mono (by price []))

omit [Loom] [ArcTheory]

lemma Veil.sample {s : Hy ℝ} {x : Hy (V 4)} (hx : Veil s x) (hs : Moderate s) :
    ∃ z : KV 4, Reads z x := by
  obtain ⟨z,hz⟩ := hx.anchor.moderate.exists_norm_value (A:=KV 4)
  exact ⟨_, (hz.add (hs.reads.ktx .zero)).congr (.of_forall (sub_add_cancel ..))⟩

def Alike (s : Hy ℝ) (f g : Hy Brush) := Mist s Uₘ (1.497*Pₘ) (f-g)

lemma Slip.alike {φ ψ} {f g : Hy Brush} (hf : Slip φ f) (hg : Slip ψ g)
    (hd : ∀ x, Price (1.497*Pₘ) (φ x - ψ x))
    {s : Hy ℝ} (hs : Moderate s) : Alike s f g := by
  refine (((hf.mist.sub hg.mist).narrow (by price [])).interp width_pos.le fun x hx => ?_)
  obtain ⟨z,hz⟩ := hx.sample hs
  have h := (hf.model trivial hz).sub (hg.model trivial hz)
  simp only [Pi.add_apply,add_sub_add_left_eq_sub] at h
  exact h.price_norm_iff.mp (hd z)

def liftFog (f : Brush) (g : Rep) := tug (id+f) (gain f) g

lemma Spray.diff {f g : Hy Brush} (hf : Spray f) (hg : Spray g)
    {s : Hy ℝ} (h : Alike s f g)
    {r} {w : Hy Rep} (hw : Mist s Uₘ r w) :
    Mist s Uₘ (r + 1.496*Pₘ) (liftFog f w - liftFog g w) := by
  have k := gain_gap hf.pristine hg.pristine width_pos.le
    (hg.mist.narrow (by price [])) (by price []) h (by price [])
  refine (hf.fleck.pull_sub hg.fleck hw ?_ k (by price [])).mono ?_
  · simp only [add_sub_add_left_eq_sub]
    exact Mist.mono h (by price [])
  · exact add_le_add le_rfl (by price [])

end

/-!
## Alignment in K
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

open Lab Ward

lemma tube_shell : kTube = shell 0 1 := by
  ext x
  change ksp x ⬝ᵥ ksp x ≤ 1 ↔ 0 ≤ krad (ksp x) ∧ krad (ksp x) ≤ 1
  rw [← krad_sq,and_iff_right (krad_nonneg _)]
  simpa only [one_pow] using sq_le_sq₀ (krad_nonneg (ksp x)) (zero_le_one' K)

namespace Ticket
local notation "D₀" => disc (3*Fₘ) (0:K)

section
variable {A : Type} [Prices A] [Arcs A]

structure Path (f : K → A) (r : ℝ := 0) : Prop where
  hol : Hol f D₀
  price (a) : a ∈ D₀ → Price r (f a)

namespace Path
variable {p q : ℝ} {f g : K → A}

lemma mono (h : Path f p) (le : q ≤ p) : Path f q :=
  ⟨h.hol, fun a ha => (h.price a ha).mono le⟩

variable [AddCommGroup A] [Module K A] [Cart A]

lemma const {x : A} (hx : Price p x) : Path (fun _ => x) p :=
  ⟨.const _,fun _ _ => hx⟩

lemma add (h : Path f p) (k : Path g p) : Path (fun a => f a + g a) p :=
  ⟨h.hol.add k.hol, fun a ha => (h.price a ha).add (k.price a ha)⟩

lemma smul {w} (h : Path w p) (k : Path f q) :
    Path (fun a => (w a : K) • f a) (p+q) :=
  ⟨h.hol.smul k.hol, fun a ha => (h.price a ha).smul (k.price a ha)⟩

lemma smul₀ {w} (h : Path w) (k : Path f) : Path (fun a => (w a : K) • f a) :=
  (h.smul k).mono (by rw [zero_add])

lemma mul {v w} (h : Path v p) (k : Path w q) :
    Path (fun a => (v a : K) * w a) (p+q) := h.smul k

lemma id : Path (fun a => a) (3*Fₘ) := ⟨.id,fun a ha => by
  rw [← sub_zero a]; exact (mem_disc.mp ha).price⟩

lemma smallId : Path (fun a => a) := id.mono (by price [])

lemma quad : Path (fun a => a^2) (3*Fₘ) := by
  simp only [pow_two]; exact (id.mul id).mono (by price [])

variable {H J : K → KMat 4 4}

lemma mm (h : Path H) (k : Path J) : Path (fun a => H a * J a) :=
  ⟨h.hol.mul k.hol, fun a ha => ((h.price a ha).mul (k.price a ha)).mono (by rw [zero_add])⟩

lemma trans (h : Path H) : Path (fun a => (H a)ᵀ) where
  price a ha i j := h.price a ha j i
  hol _ ar hs i j := h.hol ar hs j i

end Path
end

variable [KGeom]

lemma bg_price (x : KV 4) : Price 0 (kBg x) := by
  have h : Price 0 (KSph.factor (space x)) := by
    have := (KGeom.price_kZ x).add (Price.one (A:=K))
    rwa [kZ,sub_add_cancel] at this
  intro i j
  rw [kBg,Matrix.diagonal_apply]
  split
  · split
    · exact Price.one.neg
    · exact (h.pow 2).mono (by simp)
  · exact .zero

lemma Path.neg {f : K → K} (h : Path f) : Path (fun a => -f a) :=
  ⟨h.hol.neg,fun a ha => (h.price a ha).neg⟩

lemma Path.minus {f g : K → K} (h : Path f) (k : Path g) :
    Path (fun a => f a - g a) :=
  ⟨h.hol.sub k.hol,fun a ha => (h.price a ha).sub (k.price a ha)⟩

lemma Path.mat {f : K → KMat 4 4} (h : ∀ i j, Path (fun a => f a i j)) : Path f where
  hol _ ar hs i j := (h i j).hol ar hs
  price a ha i j := (h i j).price a ha

lemma path_tilt {d0 : K → K} {w : K → KV 3} {z : KV 3}
    (hd : Path d0) (hw : Path w) (hz : Price 0 z) :
    Path (fun a => Collar.tilt (d0 a) (w a) z) := by
  have m (i j) : Path (fun a => w a i * z j) :=
    have e : Path (fun a => w a i) := ⟨fun _ h g => hw.hol h g i, fun a ha => hw.price a ha i⟩
    e.smul₀ (.const (hz j))
  apply Path.mat
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Collar.tilt, Collar.block_zero, Collar.block_succ, Collar.put_zero,
      Collar.put_succ, Pi.zero_apply, Pi.neg_apply]
  · exact (Path.const Price.one).add hd
  · exact .const .zero
  · rename_i i
    apply Path.neg
    unfold Collar.spin
    split <;> try split
    all_goals exact (m ..).minus (m ..)
  · exact .const (Price.one (A:=KMat 3 3) _ _)

structure Plane (p : ℝ) (X : KBrush) : Prop where
  scale : p < Fₘ
  hol (x) : Hol X (disc p x)
  price : Price (-p) X
  compact (x) : kZ x ≤ mon p → X x = 0

section
variable {p : ℝ} {X Y : KBrush}
variable (hx : Plane p X) (hy : Plane p Y)
include hx hy

lemma hol_slide (x) : Hol (fun a => slide X Y a x) D₀ :=
  ((Hol.const x).add (Hol.id.smul (Hol.const (X x)))).add
    ((Hol.id.pow _).smul (Hol.const (Y x)))

lemma drift {x a} (ha : a ∈ D₀) : High Fₘ (slide X Y a x - x) := by
  rw [slide,add_assoc,add_sub_cancel_left]
  exact ((Path.id.price _ ha).smul (hx.price.apply _)).add
      ((Path.quad.price _ ha).smul (hy.price.apply _)) |>.high (by price [hx.scale])

lemma near {x} (ht : x ∈ kTube) :
    Set.MapsTo (fun a => slide X Y a x) D₀ (kThick 0 kTube) := fun _ ha =>
  ⟨x,ht,by rw [kBall_eq_disc]; exact (drift hx hy ha).mono thin_pos.le⟩

lemma slide_bg {x} (ht : x ∈ kTube) : Path (fun a => kBg (slide X Y a x)) :=
  ⟨KGeom.tightZ_kBg.hol.comp (hol_slide hx hy x) (near hx hy ht),
   fun _ _ => bg_price _⟩

variable [ArcTheory]

lemma slide_rate {x} (ht : x ∈ kTube) : Path (fun a => slideRatio (slide X Y a) x) := by
  unfold slideRatio
  by_cases hz : kZ x = 0
  · simp only [hz,ite_true]; exact .const .one
  simp only [hz,ite_false]
  by_cases he : kZ x ≤ mon p
  · simp only [slide,hx.compact _ he,hy.compact _ he,smul_zero,add_zero,div_self hz]
    exact .const .one
  have low : Low p (kZ x) := fun h => he ((le_abs_self _).trans h.abs_lt_mon.le)
  obtain ⟨q,hq⟩ := between (KGeom.price_kZ _) low
  have e (a) (ha : a ∈ D₀) : ExactPrice q (kZ (slide X Y a x)) := by
    have m := KGeom.tightZ_kZ.mapsTo thin_pos.le x ht
    simp only [kBall_eq_disc] at m
    have b := mem_disc.mp (m (drift hx hy ha))
    simpa only [add_sub_cancel] using hq.add (b.mono ((hq.price.le low).trans hx.scale.le))
  simp only [div_eq_mul_inv]
  exact ⟨(Hol.const _).mul ((KGeom.tightZ_kZ.hol.comp
    (hol_slide hx hy _) (near hx hy ht)).inv e), fun a ha => by
      simpa only [add_neg_cancel] using hq.price.mul (e a ha).inv.price⟩

end

variable [ArcTheory] {p : ℝ} {X Y : KBrush}

lemma Plane.jac (h : Plane p X) (x) : Price (-(3*Fₘ)) (Cal.Jac X x) := by
  intro i j
  have hv : Price 0 (Pi.single j (1:K) : KV 4) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact (((h.hol x).apply i).price_difZ_disc (fun y _ => (h.price.apply y) i)
    mem_disc_self hv).mono (by price [h.scale])

lemma jac_slide (hx : Plane p X) (hy : Plane p Y) (a x) :
    Cal.Jac (slide X Y a) x = 1 + a • Cal.Jac X x + a^2 • Cal.Jac Y x := by
  ext i j
  have fx : HolAt (fun z => X z i) x := ⟨_, (hx.hol x).apply i⟩
  have fy : HolAt (fun z => Y z i) x := ⟨_, (hy.hol x).apply i⟩
  have fz : HolAt (fun z => z i) x := ⟨p, Hol.id.apply i⟩
  change difZ (fun z => z i + a • X z i + a^2 • Y z i) x (Pi.single j 1) = _
  rw [(fz.add ((HolAt.const _).smul fx)).difZ_add ((HolAt.const _).smul fy),
    fz.difZ_add ((HolAt.const _).smul fx),fx.difZ_const_smul,fy.difZ_const_smul,
    HolAt.id.difZ_apply,difZ_id,Pi.single_apply,
    Matrix.add_apply,Matrix.add_apply,Matrix.one_apply]
  rfl

lemma path_jac (hx : Plane p X) (hy : Plane p Y) (x) :
    Path (fun a => Cal.Jac (slide X Y a) x) := by
  simp only [jac_slide hx hy]
  exact ((Path.const Price.one).add ((Path.id.smul (.const (hx.jac x))).mono
    (by rw [add_neg_cancel]))).add ((Path.quad.smul (.const (hy.jac x))).mono
      (by rw [add_neg_cancel]))

abbrev Tensor := KV 4 → KMat 4 4

lemma path_med (hx : Plane p X) (hy : Plane p Y) {g : Tensor} (hr : RegularZ p g Set.univ)
    (hg : Price (-p) g) (x) : Path (fun a => g (slide X Y a x)) (-p) := by
  refine ⟨(hr.hol x trivial).comp (hol_slide hx hy x) ?_,fun _ _ => hg.apply _⟩
  rw [kBall_eq_disc]
  exact fun _ ha => (drift hx hy ha).mono hx.scale.le

variable [SecMetric]

lemma path_aligned (hx : Plane p X) (hy : Plane p Y) {w h j}
    (hm : MedPairK p w h j) {x} (ht : x ∈ kTube) :
    Path (fun a => alignedK X Y h j a x) := by
  have f := path_med hx hy hm.reg1 hm.price1 x
  have g := path_med hx hy hm.reg2 hm.price2 x
  have k : Path (fun a => a^2/2) (3*Fₘ) := by
    simp only [div_eq_mul_inv]
    have : Price 0 (2:K)⁻¹ := by
      simpa [show K.real 2 = 2 from (Reads.real _).uniq (Reads.ofNat 2)] using Price.real 2⁻¹
    exact (Path.quad.mul (.const this)).mono (by price [])
  have r := ((slide_bg hx hy ht).add ((Path.id.smul f).mono (by price [hx.scale]))).add
    ((k.smul g).mono (by price [hx.scale]))
  have e := slide_rate hx hy ht
  have d := path_jac hx hy x
  have e2 : Path (fun a => slideRatio (slide X Y a) x ^ 2) := by
    simp only [pow_two]
    exact e.smul₀ e
  exact e2.smul₀ ((d.trans.mm r).mm d)

lemma aligned_zero (hx : Plane p X) (hy : Plane p Y) (h j x) :
    alignedK X Y h j 0 x = kBg x := by
  rw [alignedK,pullK,jac_slide hx hy,slideRatio]
  simp only [slide,zero_smul,add_zero,pow_two,zero_mul,zero_div]
  split <;> simp [*]

lemma shift_nil {F : Type} [Field F] (x : Collar.V4 F) :
    Collar.shift 0 0 x = Collar.g x := by
  have h : Collar.tilt 0 0 (Collar.tail x) = 1 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Collar.tilt, Collar.block_succ, Collar.put_succ, Collar.spin, Matrix.one_apply]
    exact Ne.symm (Fin.succ_ne_zero _)
  simp [Collar.shift,h]

variable [Loom] [OptNorm]

def tilt (σ : Speed) (a : K) : Tensor :=
  Collar.shift (dial σ a).d0 (dial σ a).Ω

lemma tilt_zero (σ x) : tilt σ 0 x = kBg x := by
  rw [tilt, dial, pow_two,zero_mul,zero_mul,zero_div,zero_smul]
  exact shift_nil x

lemma tilt_even (σ a x) : tilt σ (-a) x = tilt σ a x := by
  simp [tilt,dial]

lemma tilt_path {σ : Speed} (h : Price (-(c 130 : ℝ)) σ) {x} (ht : x ∈ kTube) :
    Path (fun a => tilt σ a x) := by
  have d : Path (fun a => a^2 * (2 * K.real qOpt) / K.pi) (3*Fₘ) := by
    have e : Price 0 K.pi⁻¹ := by simpa [K.pi] using Price.real π⁻¹
    simp only [div_eq_mul_inv]
    exact ((Path.quad.mul (.const ((Price.ofNat 2).mul (Price.real qOpt)))).mul
      (.const e)).mono (by simp)
  have hs := Speed.price_iff.mp h
  have t := path_tilt ((d.smul (.const hs.1)).mono (by price []))
    ((d.smul (.const hs.2.1)).mono (by price [])) (KGeom.price_kTube ht)
  exact (t.trans.mm (.const (bg_price x))).mm t

local notation "P₀" => (-(c 130 : ℝ))

lemma path_g {f : Fabric} (hf : f.Good) (θ) {x} (ht : x ∈ kTube) :
    Path (fun a => f.g a θ x) P₀ := by
  rw [tube_shell] at ht
  obtain ⟨p,hp,hf⟩ := hf.free
  have le := hp.trans (show _ ≤ 3*Fₘ by price [])
  exact ⟨(hf.hol θ x ht).mono (fun _ ha => (mem_disc.mp ha).mono le),
    fun a ha => (hf.price a (by rw [← sub_zero a]; exact (mem_disc.mp ha).mono le)
      θ x ht).mono (neg_le_neg hp)⟩

lemma Path.expansion {v : K → KMat 4 4} (h : Path v P₀) {a : K} (ha : Price (Pₘ/2) a) :
    Price (1.499*Pₘ) (v a - (v 0 + a • coeffZ v 1 + a^2 • coeffZ v 2)) := by
  have e := h.hol.price_sub_sum_range h.price (by price []) ha 3
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_smul,
    coeffZ_zero,pow_one] at e
  exact e.mono (by price [])

lemma compare {g b v : K → KMat 4 4} (hg : Path g P₀) (hb : Path b) (hv : Path v)
    (be : ∀ a, b (-a) = b a) (e : g 0 = b 0)
    (e1 : Cal.coeffM 1 g 0 = Cal.coeffM 1 v 0)
    (e2 : Cal.coeffM 2 (fun a => g a - b a) 0 = Cal.coeffM 2 v 0)
    {a : K} (ha : Price (Pₘ/2) a) :
    Price (1.499*Pₘ) (v a + (b a - v 0) - g a) := by
  have le : P₀ ≤ 0 := by price []
  have hs : Path (fun a => g a - b a) P₀ :=
    ⟨hg.hol.sub hb.hol, fun a h => (hg.price a h).sub ((hb.mono le).price a h)⟩
  rw [Cal.coeffM_zoom ⟨_,hg.hol⟩, Cal.coeffM_zoom ⟨_,hv.hol⟩] at e1
  rw [Cal.coeffM_zoom ⟨_,hs.hol⟩, Cal.coeffM_zoom ⟨_,hv.hol⟩] at e2
  have d : coeffZ b 1 = 0 := by
    have j := hb.hol.coeffZ_scale (-1) 1
    simp only [neg_one_mul,be,pow_one,neg_smul,one_smul] at j
    have : (2:K) • coeffZ b 1 = 0 := by
      rw [two_smul, ← eq_neg_iff_add_eq_zero]
      exact j
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have e' : coeffZ (fun a => g a - b a) 1 = coeffZ v 1 := by
    rw [← e1, coeffZ_one, HolAt.difZ_sub ⟨_,hg.hol⟩ ⟨_,hb.hol⟩, ← coeffZ_one b,
      d,sub_zero,coeffZ_one]
  have s := hs.expansion ha
  rw [e',e2,e,sub_self] at s
  convert ((hv.mono le).expansion ha).sub s using 1
  abel

/-! ## Packaging -/

structure Note (f : Fabric) (θ : Phase) (h j : Tensor) (φ : KBrush) : Prop where
  med : ∃ p, MedPairK p (f.x θ) h j
  compare (x) (ht : x ∈ kTube) : Price (1.499*Pₘ)
    (pullK φ (kBg + f.α • h + (f.α^2/2) • j) x +
      (tilt f.σ f.α x - kBg x) - f.metric θ x)

structure Spacing (f : Fabric) (φ : Phase → KBrush) : Prop where
  note (θ) : ∃ h j, Note f θ h j (φ θ)
  gap {θ ψ} (hd : Price (0.998*Pₘ) (θ-ψ)) (x) :
    Price (1.497*Pₘ) (φ θ x - φ ψ x)

variable [Collar.Theory]

lemma plane {X} (h : Warp p X) (hp : p < Fₘ) (θ) : Plane p (X θ) :=
  ⟨hp,warp_hol h θ,h.price.apply θ,h.compact θ⟩

theorem issue [AlignTheory] [FilterTheory] [TransferTheory] {f : Fabric} (hf : f.Good) :
    ∃ φ, Spacing f φ ∧ ∃ u : Hy (RawPhase → Brush), ∀ {θ} {a : Hy RawPhase},
      Reads θ a → Slip (φ θ) (u a) := by
  obtain ⟨p,hp,h⟩ := hf.free
  obtain ⟨X,Y,hX,hY,hθ⟩ := AlignTheory.align h
  have he : 10^60*p < Fₘ := by price [hp]
  have ha := (reads_price hf.glow).mpr RPrice.alpha
  refine ⟨foil X Y f.α, ⟨?_,fun hd => foil_gap hX hY he ha hd⟩, sew_slip hX hY he hf.glow⟩
  intro θ
  obtain ⟨i,j,hm,heq⟩ := hθ θ
  have hx := plane hX he θ
  have hy := plane hY he θ
  refine ⟨i,j,⟨_,hm⟩,fun x ht => ?_⟩
  have e : f.g 0 θ x = tilt f.σ 0 x := by
    rw [tube_shell] at ht
    rw [tilt_zero,h.zero θ x ht]
  have c := compare (path_g hf θ ht) (tilt_path hf.sigma_price ht)
    (path_aligned hx hy hm ht) (fun _ => tilt_even ..) e
    (heq x ht).1 (heq x ht).2 ha
  rw [aligned_zero hx hy] at c
  exact c

/-- Cost of moving the phase on a lab window. -/
theorem drift_metric {f : Fabric} (hf : f.Good) {θ ψ : Phase}
    (hd : Price (0.998 * Pₘ) (θ-ψ)) {x} (ht : x ∈ kTube) :
    Price (1.496*Pₘ) (f.metric θ x - f.metric ψ x) := by
  obtain ⟨p,hp,h⟩ := hf.free
  have hs : x ∈ shell 0 1 := tube_shell ▸ ht
  let w (φ) := f.metric φ x - kBg x
  have ha := (reads_price hf.glow).mpr RPrice.alpha
  have hw : Price (0.499*Pₘ) w := by
    intro φ
    unfold w Fabric.metric
    rw [← h.zero φ x hs]
    have g := path_g hf φ ht
    have hd : Price (Pₘ/2) (f.α - 0) := by rw [sub_zero]; exact ha
    exact (g.hol.price_sub_disc g.price (hd.high (by price [])) mem_disc_self hd).mono (by price [])
  have hr := h.regular _ (ha.high (hp.trans_lt (by price [])))
  have hol : Hol w (disc p ψ) := by
    intro t ht h
    refine (hr.hol (ψ,x) ⟨trivial,hs⟩ (ht.pair (.const x)) ?_).sub (.const _)
    rw [kBall_eq_disc]
    intro u hu
    exact (show High p (t u-ψ) from h hu).pair (show High p (x-x) by rw [sub_self]; exact .zero)
  have gap := phase_gap hol hw hd (hp.trans_lt (by price []))
  unfold w at gap
  rw [sub_sub_sub_cancel_right] at gap
  exact gap.mono (by price [hp])

end Ticket

/-! ## Reading tickets -/
namespace Ticket
variable [Collar.Theory]

lemma reads_bg {x} {y : Hy (V 4)} (h : Reads x y) : Reads (kBg x) (bg y) := by
  have e : Reads (KSph.factor (space x)) (sph.factor (sp y)) := by
    simpa only [kZ,defZ,sub_add_cancel] using ((Lining.reads_z h).add .one)
  intro i j
  dsimp only [bg,kBg]
  rw [Matrix.diagonal_apply]
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    by_cases hi : i = 0
    · simp only [hi,ite_true]; exact Reads.one.neg
    simp only [hi,ite_false]; exact e.pow _
  · simp only [hij,ite_false]; exact .zero

lemma model_shift {d : K} {w : KV 3} {t : Hy ℝ} {v : Hy (V 3)}
    (ht : Reads d t) (hv : Reads w v) :
    ModelsOn (Collar.shift d w) (Collar.shift t v) Set.univ := by
  intro x _ y hy
  have hs : Reads (Collar.spin w (space x)) (Collar.spin v (sp y)) := by
    intro i
    fin_cases i <;> exact ((hv _).mul (hy.ksp _)).sub ((hv _).mul (hy.ksp _))
  have b : Reads (Collar.tilt d w (space x)) (Collar.tilt t v (sp y)) := by
    intro i
    cases i using Fin.cases
    · exact (Reads.one.add ht).ktx .zero
    · simp only [Collar.tilt,Collar.block_succ]
      exact (hs _).neg.ktx (Reads.one (A:=KMat 3 3) _)
  exact (Reads.mul (fun i j => b j i) (reads_bg hy)).mul b

end Ticket
end

/-! ## Real data in one window -/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real CanvasNotation
sb_fix_matrix

/-- Screw parameters, unscaled. -/
structure Spindle where
  d0 : ℝ
  «ω» : V 3

variable [Request] [Design]

section
variable [Moment]

structure Postcard extends Spindle where
  tune : Tune
  ink : Brush

variable [OptNorm]

def flick : ℝ := glow ^ 2 * (2 * qOpt) / π

def Spindle.clock (m : Spindle) : ℝ := flick * m.d0

def Spindle.axis (m : Spindle) : V 3 := flick • m.ω

def Spindle.base (m : Spindle) : Rep := Collar.shift m.clock m.axis

def Postcard.meter (p : Postcard) : Meter := ⟨flick,p.d0,p.ω,p.tune⟩

def Postcard.prism (p : Postcard) : Prism :=
  ⟨glow,p.d0,p.ω,(Tune.data p.tune).1,id + p.ink,Dew.gain p.ink⟩

end

set_option linter.unusedSectionVars false

variable [Block] [OptNorm]

lemma flick_eq [UIdx] : flick = M * π⁻¹ := by
  have h := OptNorm.pos
  rw [flick,glow_sq,div_mul_cancel₀ _ (by positivity),div_eq_mul_inv]

lemma flick_pos [UIdx] : 0 < flick := by
  rw [flick_eq]; exact mul_pos M_pos (by positivity)

lemma price_flick : RPrice Pₘ flick := by
  simp only [flick_eq]
  have : RPrice Pₘ M := (RPrice.step _).congr (.of_forall (by intro; rw [M, stepR_eq]; rfl))
  simpa only [add_zero] using this.mul (RPrice.const _)

structure Quiet (m : Hy Spindle) : Prop where
  clock : RPrice (-Fₘ) m.d0
  axis : RPrice (-Fₘ) m.ω

structure Safe (p : Family Postcard) : Prop where
  spindle : Quiet p.toSpindle
  spray : Spray p.ink
  nice : Ev p.meter.Nice
  tune : RPrice (-Fₘ) p.tune

variable [SecMetric] [Loom] {f : Fabric}

structure Sets (f : Fabric) (m : Hy Spindle) : Prop where
  d0 : Reads f.σ.d0 m.d0
  omega : Reads f.σ.Ω m.ω

structure Sent (f : Fabric) (φ : Phase → KBrush) (θ : Phase) (p : Family Postcard) : Prop where
  spindle : Sets f p.toSpindle
  slip : Slip (φ θ) p.ink
  nice : Ev p.meter.Nice
  sings : Sings (f.x θ) p.tune

lemma sets_exists (f : Fabric) : ∃ m, Sets f m :=
  ⟨⟨rep f.σ.d0,rep f.σ.Ω⟩, .rep _, .rep _⟩

lemma Sets.reads {m} (h : Sets f m) (hf : f.Good) :
    Reads f.speed.d0 m.clock ∧ Reads f.speed.Ω m.axis := by
  simp only [Spindle.clock, Spindle.axis, flick_eq]
  exact ⟨hf.reads_kick.mul h.d0, hf.reads_kick.smul h.omega⟩

open Tune Pack

variable [SchAPI] [OscAPI] [BridgeTheory]

lemma Fabric.Good.band (h : f.Good) (θ) : Band (c 130) (f.x θ) :=
  let ⟨_,hp,hf⟩ := h.free; (hf.wave_band θ).mono hp hp

lemma singing_bound [KIPTheory] {x : WallOsc} {v : BTune} {p : ℝ}
    (h : Sings x v) (hb : Band (c 130) x) (hp : Price p x) :
    RPrice (p - 4*c 130/2) v := by
  refine h.norm_price.mp ?_
  have hc : Nat.card (Cart.Index Sp) = 4 := by
    change Nat.card (Sigma (fun _ : Fin 4 => Unit)) = _
    simp [Nat.card_eq_fintype_card]
  simpa only [hc, Nat.cast_ofNat] using hb.price_knorm2 hp

lemma Sent.safe [KIPTheory] {φ θ p} (hf : f.Good) (h : Sent f φ θ p) :
    Safe p where
  spindle :=
    let hs := Speed.price_iff.mp (hf.sigma_price.mono (show -Fₘ ≤ _ by price []))
    ⟨h.spindle.d0.price_norm_iff.mp hs.1, h.spindle.omega.price_norm_iff.mp hs.2.1⟩
  spray := h.slip.toSpray
  nice := h.nice
  tune :=
    let ⟨_,hp,ha⟩ := hf.free
    (singing_bound h.sings (hf.band _) (ha.wave_price.apply θ)).mono (by price [hp])

structure Rhyme (s : Hy ℝ) (p q : Family Postcard) : Prop where
  spindle : Ev (p.toSpindle = q.toSpindle)
  alike : Alike s p.ink q.ink
  tune : RPrice (0.997*Pₘ) (p.tune - q.tune)

variable [ArcTheory] [Collar.Theory]

lemma Ticket.Spacing.rhyme [KIPTheory] {φ θ ψ p q}
    (h : Spacing f φ) (hf : f.Good) (hp : Sent f φ θ p) (hq : Sent f φ ψ q)
    (he : Ev (p.toSpindle = q.toSpindle))
    (hd : Price (0.998*Pₘ) (θ-ψ)) {s} (hs : Moderate s) : Rhyme s p q where
  spindle := he
  alike := hp.slip.alike hq.slip (h.gap hd) hs
  tune := by
    obtain ⟨_,le,a⟩ := hf.free
    have b : Band (c 130) (f.x θ - f.x ψ) := (hf.band _).sub (hf.band _)
    exact (singing_bound (hp.sings.sub hq.sings) b
      (fun z => phase_gap (a.wave_hol ψ z) (fun _ => (a.wave_price.apply _).apply z)
        hd (le.trans_lt (by price [])))).mono (by price [le])

/-- The same spindle and phase reads for every card. -/
structure Mail (f : Fabric) (m : Hy Spindle) (φ : Phase → KBrush)
    (p : Family (fun [UIdx] => RawPhase → Postcard)) : Prop where
  spacing : Ticket.Spacing f φ
  spindle [UIdx] (a) : (p a).toSpindle = m
  nice [UIdx] (a) : (p a).meter.Nice
  sent {θ} {a : Hy RawPhase} : Reads θ a → Sent f φ θ (p a)

private def edit [UIdx] (v : Tune) : Tune := cut (low/2) ((2:ℝ)⁻¹ • (v + inv v))

private lemma nice_edit [UIdx] {v : Tune} (h : Tune.real v) (m u) :
    (Postcard.mk m (edit v) u).meter.Nice where
  real := by
    refine Tune.real.cut ?_ _
    rw [Tune.real,map_smul,map_add,h,h.inv]
  even := by
    change inv (edit v) = _
    rw [edit,inv_cut,inv.map_smul_of_tower,map_add,inv_inv,add_comm]; rfl
  band := by change cut _ (edit v) = _; rw [edit,cut_cut,min_self]; rfl

variable [RotateTheory] [FockTheory] [ModeTheory]

private lemma sings_edit (hf : f.Good) {θ} {v : BTune} (h : Sings (f.x θ) v) :
    Sings (f.x θ) (edit v) := by
  have hk := Keeps.step (hf.band θ) (by price []) Fₘ (by price [])
  have e := h.invert
  rw [hf.even] at e
  have k := (h.add e).smul ((Reads.ofNat 2).inv (by norm_num))
  rw [← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)] at k
  refine k.cut fun _ _ hj hz => ?_
  have t := (RPrice.const (2:ℝ)).mul (RPrice.step (-Fₘ))
  filter_upwards [hk hj hz,t.le (show -(c 175:ℝ) < _ by price [])] with _ a b
  refine a.trans ?_
  rw [low_step, le_div_iff₀' zero_lt_two]
  exact (le_abs_self _).trans b

theorem mail_exists [Ward.AlignTheory] [FilterTheory] [TransferTheory] [KGeom] {m}
    (hf : f.Good) (hm : Sets f m) : ∃ φ p, Mail f m φ p := by
  obtain ⟨φ,hφ,u,hu⟩ := Ticket.issue hf
  obtain ⟨_,_,h⟩ := hf.free
  obtain ⟨v,hv,hv'⟩ := play_lift (U:=Set.univ) (h.wave_lifts.mono (Set.subset_univ _))
    (fun θ _ => h.wave_pos θ) (fun θ _ => hf.band θ)
    (fun θ _ => Score.keep_mid ((hf.band θ).mono (by price []) (by price [])))
  exact ⟨φ,(fun a => ⟨m,edit (v a),u a⟩),hφ,(fun _ => rfl),
    (fun a => nice_edit (hv a) m (u a)),fun ht =>
      ⟨hm,hu ht,.of_forall (nice_edit (hv _) _ _),sings_edit hf (hv' trivial ht)⟩⟩

end

/-! ## Transfer of the window approximation -/

open Ultra ZoomCalc Ticket Ward Lab
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped Matrix Matrix.Norms.Elementwise CanvasNotation
sb_fix_matrix

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [OptNorm] [SecMetric] [Loom]

structure Glance (f : Fabric) (θ : Phase) (p : Family Postcard) : Prop where
  spindle : Sets f p.toSpindle
  sings : Sings (f.x θ) p.tune
  safe : Safe p
  peek (x) (hx : x ∈ shell 0 1) :
    ∃ r, Price (1.49*Pₘ) (r - f.metric θ x) ∧
      ∀ y : Hy (V 4), Reads x y → Ev (0 ≤ defZ y) → Reads r (p.prism.image y)

variable [OscAPI] [SchAPI] [Pack.BridgeTheory] [Pack.KIPTheory]
variable [Collar.Theory] [TransferTheory] {f : Fabric} {φ : Phase → KBrush}
variable {θ : Phase} {p : Family Postcard}

lemma Glance.shows (h : Glance f θ p) : f.Shows θ p.prism :=
  fun x hx =>
    let ⟨_,hr,g⟩ := h.peek x hx
    ⟨_,hr.mono (by price []),g⟩

lemma Glance.view (h : Glance f θ p) (he : Ev p.prism.Ready) :
    f.View θ p.prism where
  ready := he
  d0 := h.spindle.d0
  omega := h.spindle.omega
  wave := h.sings.lift

theorem Sent.peek (hf : f.Good) (hs : Ticket.Spacing f φ)
    (h : Sent f φ θ p)
    (hb : ∀ s, Mist s Uₘ (0.998*Pₘ) (p.base-bg)) :
    Glance f θ p := by
  refine ⟨h.spindle,h.sings,h.safe hf,?_⟩
  obtain ⟨i,j,hn⟩ := hs.note θ
  obtain ⟨_,hm⟩ := hn.med
  let G := kBg + f.α • i + (f.α^2/2) • j
  let B := tilt f.σ f.α - kBg
  obtain ⟨ht,hv⟩ := h.spindle.reads hf
  have b : ModelsOn B (p.base-bg) Set.univ :=
    fun _ hx _ hy => (model_shift ht hv hx hy).sub (reads_bg hy)
  have g : ModelsOn G (p.prism.dress - (p.base-bg)) Set.univ := by
    have he : Ev (Grav.State p.prism.wave) := .of_forall (Tune.data_state p.tune).pos
    intro z hz y hy
    have i1 := hm.models1 h.sings.lift he hz hy
    have i2 := hm.models2 h.sings.lift he hz hy
    refine (((reads_bg hy).add (hf.glow.smul i1)).add
      (((hf.glow.pow 2).div (Reads.ofNat 2) (by norm_num)).smul i2)).congr (.of_forall ?_)
    intro
    change bg y + glow • p.prism.k1 y + (glow^2/2) • line12 p.prism.wave p.prism.wave y =
      p.base y + glow • p.prism.k1 y + glow^2 • ((1/2:ℝ) • line12 p.prism.wave p.prism.wave y)
        - (p.base y - bg y)
    rw [smul_smul,mul_one_div]
    abel
  intro x hx
  by_cases hy : ∃ y : Hy (V 4), Reads x y ∧ Ev (0 ≤ defZ y)
  swap
  · exact ⟨f.metric θ x,by rw [sub_self]; exact .zero,
      fun y h1 h2 => (hy ⟨y,h1,h2⟩).elim⟩
  obtain ⟨y,hy,hz⟩ := hy
  have err : Price (1.49*Pₘ) (pullK (φ θ) B x - B x) :=
    ((h.slip.pull b trivial hy).sub (b trivial hy)).price_norm_iff.mpr
      (((h.slip.fleck.pull_err (hb _)).val (Veil.here hz)).mono (by price []))
  have main : Price (1.49*Pₘ) (pullK (φ θ) G x + B x - f.metric θ x) :=
    (hn.compare x (tube_shell.symm ▸ hx)).mono (by price [])
  refine ⟨pullK (φ θ) G x + pullK (φ θ) B x,
    by convert main.add err using 1; abel,
    fun z hz _ => ((h.slip.pull g trivial hz).add
      (h.slip.pull b trivial hz)).congr (.of_forall ?_)⟩
  intro
  dsimp only
  rw [tug_sub, Pi.sub_apply, sub_add_cancel]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

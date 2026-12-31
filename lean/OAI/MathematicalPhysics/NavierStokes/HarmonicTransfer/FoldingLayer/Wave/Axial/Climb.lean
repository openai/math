module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.Calculus.Gevrey.Calculus
public import OAI.Analysis.Calculus.JetBounds.Special
import Mathlib.LinearAlgebra.Transvection.Basic


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Wave.Axial

open Set
open Real (smoothTransition)

abbrev Space := Fin 3 → ℝ
abbrev Map := Space ≃ Space
def e : Space := Pi.single 2 1
def wide (x : Space) : ℝ := max |x 0| |x 1|

def Volume (b : Space → Space) : Prop :=
  Differentiable ℝ b ∧ ∀ x, (fderiv ℝ b x).det = 1

theorem Volume.refl : Volume id :=
  ⟨differentiable_id, fun _ => by rw [fderiv_id]; exact LinearMap.det_id⟩

theorem Volume.trans {b d} (hb : Volume b) (hd : Volume d) : Volume (d ∘ b) :=
  ⟨hd.1.comp hb.1, fun x => by
    rw [fderiv_comp x (hd.1 _) (hb.1 _)]
    apply (LinearMap.det_comp _ _).trans
    exact (congrArg₂ (· * ·) (hd.2 _) (hb.2 _)).trans (one_mul _)⟩

def zoom (s : ℝ) (h : 0 < s) (f : Map) : Map where
  toFun x := s • f (s⁻¹ • x)
  invFun x := s • f.symm (s⁻¹ • x)
  left_inv x := by
    dsimp only
    rw [inv_smul_smul₀ h.ne', Equiv.symm_apply_apply, smul_inv_smul₀ h.ne']
  right_inv x := by
    dsimp only
    rw [inv_smul_smul₀ h.ne', Equiv.apply_symm_apply, smul_inv_smul₀ h.ne']

theorem Volume.zoom {s : ℝ} {f : Map} (hf : Volume f) (hs : 0 < s) : Volume (zoom s hs f) := by
  change Volume (fun x => s • f (s⁻¹ • x))
  have d := hf.1
  refine ⟨by fun_prop, fun x => ?_⟩
  suffices fderiv ℝ (fun y => s • f (s⁻¹ • y)) x = fderiv ℝ f (s⁻¹ • x) by rw [this, hf.2]
  erw [(((d _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s⁻¹)).const_smul s).fderiv]
  ext1
  simp [smul_inv_smul₀ hs.ne']

/-! ## Template and Gevrey isotopy -/

/-- Parameters of the pump: width scale, base height,
vertical thrust. -/
structure Pump where
  w : ℝ
  h : ℝ
  z : ℝ
  pos : 0 < w
  low : 0 ≤ h
  high : w ≤ 1000
  lift : z ∈ Icc 0 7

namespace Pump

variable (p : Pump)

def cap := cutBall (0 : ℝ) p.w (2 * p.w)
private theorem double : p.w < 2 * p.w := by linarith [p.pos]

def vertical (t : ℝ) (x : Space) : ℝ :=
  p.z * smoothTransition (2 * t - 1 / 2) * (p.cap (x 0) * p.cap (x 1))

def horizontal (x : Space) : ℝ :=
  (4 * p.w) * (smoothTransition (4 * (x 2 - p.h) + 3) * smoothTransition (25 - x 2))

def side : Space := Pi.single 0 1

theorem v_same (t x) (a : ℝ) : p.vertical t (x + a • e) = p.vertical t x := by
  simp [vertical, e]

theorem h_same (x) (a : ℝ) : p.horizontal (x + a • side) = p.horizontal x := by
  simp [horizontal, side]

def shear (f : Space → ℝ) (v : Space) (h : ∀ x (a : ℝ), f (x + a • v) = f x) : Map where
  toFun x := x + f x • v
  invFun x := x + (-f x) • v
  left_inv x := by dsimp only; rw [h, neg_smul, add_neg_cancel_right]
  right_inv x := by dsimp only; rw [h, neg_smul, neg_add_cancel_right]

def up (t : ℝ) := shear _ _ (p.v_same t)
def over := shear _ _ p.h_same

/-- Commutator of vertical and horizontal shears. -/
def move (t : ℝ) : Map :=
  ((p.over.trans (p.up t).symm).trans p.over.symm).trans (p.up t)

private theorem volume {f : Space → ℝ} {v : Space}
    (h : ∀ x (a : ℝ), f (x + a • v) = f x)
    (d : Differentiable ℝ f) : Volume (fun x => x + f x • v) := by
  refine ⟨by fun_prop, fun x => ?_⟩
  erw [((hasFDerivAt_id x).fun_add ((d x).hasFDerivAt.smul_const v)).fderiv]
  have z : fderiv ℝ f x v = 0 := by
    have hv : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hd := (d x).hasFDerivAt.comp_hasDerivAt_of_eq _ hv (by simp)
    simp only [Function.comp_def, h] at hd
    exact hd.unique (hasDerivAt_const ..)
  exact (LinearMap.transvection.det (fderiv ℝ f x).toLinearMap v).trans
    ((congrArg (1 + ·) z).trans (add_zero _))

private theorem gev_v : LocallyGevrey (Function.uncurry p.vertical) := by
  intro q
  unfold Function.uncurry vertical cap cutBall
  simp only [Real.norm_eq_abs, sq_abs]
  fun_prop

private theorem gev_h : LocallyGevrey p.horizontal := by
  intro q
  unfold horizontal
  fun_prop

theorem volume_move (t) : Volume (p.move t) :=
  have hu : Differentiable ℝ (p.vertical t) := without_expected_type
    p.gev_v.differentiable.comp ((differentiable_const t).prodMk differentiable_id)
  have hh := p.gev_h.differentiable
  (((volume p.h_same hh).trans (volume (fun x a => congrArg Neg.neg (p.v_same t x a))
    hu.neg)).trans (volume (fun x a => congrArg Neg.neg (p.h_same x a))
    hh.neg)).trans (volume (p.v_same t) hu)

theorem gev : LocallyGevrey (fun q : ℝ × Space => p.move q.1 q.2) := by
  intro q
  have g₁ := gevreyAt_snd.add
    ((p.gev_h.gevreyAt.comp (gevreyAt_snd (p := q))).smul (gevreyAt_const (c := side)))
  have g₂ := g₁.add
    ((p.gev_v.gevreyAt.comp (gevreyAt_fst.prodMk g₁)).neg.smul (gevreyAt_const (c := e)))
  have g₃ := g₂.add ((p.gev_h.gevreyAt.comp g₂).neg.smul (gevreyAt_const (c := side)))
  exact g₃.add ((p.gev_v.gevreyAt.comp (gevreyAt_fst.prodMk g₃)).smul (gevreyAt_const (c := e)))

theorem gev_inv : LocallyGevrey (fun q : ℝ × Space => (p.move q.1).symm q.2) := by
  intro q
  have g₁ := gevreyAt_snd.add ((p.gev_v q).neg.smul (gevreyAt_const (c := e)))
  have g₂ := g₁.add ((p.gev_h.gevreyAt.comp g₁).smul (gevreyAt_const (c := side)))
  have g₃ := g₂.add ((p.gev_v.gevreyAt.comp (gevreyAt_fst.prodMk g₂)).smul (gevreyAt_const (c := e)))
  exact g₃.add ((p.gev_h.gevreyAt.comp g₃).neg.smul (gevreyAt_const (c := side)))

open Real.smoothTransition

theorem early {t} (ht : t ≤ 1 / 4) : p.move t = Equiv.refl Space := by
  have h : p.up t = Equiv.refl Space := Equiv.ext fun x => by
    change x + p.vertical t x • e = x
    rw [vertical, zero_of_nonpos (by linarith), mul_zero, zero_mul, zero_smul, add_zero]
  simp [move, h]

theorem late {t} (ht : 3 / 4 ≤ t) : p.move t = p.move 1 := by
  have h : p.up t = p.up 1 := Equiv.ext fun x => by
    change x + p.vertical t x • e = x + p.vertical 1 x • e
    unfold vertical
    rw [one_of_one_le (by linarith), one_of_one_le (by norm_num)]
  rw [move, h, ← move]

private theorem weight {x y r : ℝ} (hx : x ∈ Icc 0 r) (hy : y ∈ Icc 0 1) :
    x * y ∈ Icc 0 r :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

private theorem val (x) : smoothTransition x ∈ Icc 0 1 := ⟨nonneg _, le_one _⟩
private theorem cap_val (x) : p.cap x ∈ Icc 0 1 := ⟨cutBall_nonneg, cutBall_le_one⟩

private theorem vb (t x) : p.vertical t x ∈ Icc 0 7 :=
  weight (weight p.lift (val _)) (weight (p.cap_val _) (p.cap_val _))

private theorem hb (x) : p.horizontal x ∈ Icc 0 (4 * p.w) :=
  weight ⟨by have := p.pos; positivity, le_rfl⟩ (weight (val _) (val _))

private theorem cap_zero {x : ℝ} (h : 2 * p.w ≤ |x|) : p.cap x = 0 :=
  cutBall_zero p.pos.le p.double (by simpa)

private theorem v_zero (t) {x} (hx : 2 * p.w ≤ wide x) : p.vertical t x = 0 := by
  rcases le_max_iff.mp hx with h | h
  · rw [vertical, p.cap_zero h, zero_mul, mul_zero]
  · rw [vertical, p.cap_zero h, mul_zero, mul_zero]

private theorem h_zero {x : Space} (hx : x 2 ≤ p.h - 3 / 4 ∨ 25 ≤ x 2) : p.over x = x := by
  suffices p.horizontal x = 0 by
    simp [over, shear, this]
  rcases hx with h | h
  · rw [horizontal, zero_of_nonpos (by linarith), zero_mul, mul_zero]
  · rw [horizontal, zero_of_nonpos (sub_nonpos.mpr h), mul_zero, mul_zero]

private theorem idle_z (t) {x : Space} (hx : x 2 ≤ p.h - 3 / 4 ∨ 32 ≤ x 2) :
    p.move t x = x := by
  have hx' : x 2 ≤ p.h - 3 / 4 ∨ 25 ≤ x 2 := hx.imp_right (le_trans (by norm_num))
  let y := (p.up t).symm x
  have ez : y 2 = x 2 + -p.vertical t x := by simp [y, up, shear, e]
  have hy : p.over y = y := p.h_zero (by
    rw [ez]
    obtain ⟨_, _⟩ := p.vb t x
    exact hx.imp (by intro; linarith) (by intro; linarith))
  change p.up t (p.over.symm ((p.up t).symm (p.over x))) = x
  rw [p.h_zero hx', show p.over.symm ((p.up t).symm x) = y from
    p.over.injective ((p.over.apply_symm_apply _).trans hy.symm)]
  exact Equiv.apply_symm_apply _ _

private theorem pop (t) {x} (h : 2 * p.w ≤ wide (p.over x)) :
    p.move t x = x + p.vertical t x • e := by
  have fix : (p.up t).symm (p.over x) = p.over x := by
    simp [up, shear, p.v_zero t h]
  change p.up t (p.over.symm ((p.up t).symm (p.over x))) = p.up t x
  rw [fix, Equiv.symm_apply_apply]

private theorem idle_w (t) {x} (h : 6 * p.w ≤ wide x) : p.move t x = x := by
  have hw := p.pos
  have hx : 2 * p.w ≤ wide (p.over x) := by
    simp only [wide, over, shear, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, side]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), smul_eq_mul,
      mul_one, mul_zero, add_zero]
    apply le_max_iff.mpr
    rcases le_max_iff.mp h with h | h
    · left
      obtain ⟨lo, hi⟩ := p.hb x
      rw [le_abs] at h ⊢
      exact h.imp (by intro; linarith) (by intro; linarith)
    · exact .inr (by linarith)
  rw [p.pop t hx, p.v_zero t (by linarith), zero_smul, add_zero]

/-- Moved points lie in the pump cylinder. -/
theorem support {t x} (h : p.move t x ≠ x) :
    wide x < 6 * p.w ∧ p.h - 3 / 4 < x 2 ∧ x 2 < 32 :=
  ⟨lt_of_not_ge fun a => h (p.idle_w t a),
   lt_of_not_ge fun a => h (p.idle_z t (.inl a)),
   lt_of_not_ge fun a => h (p.idle_z t (.inr a))⟩

theorem drop (t x) : x 2 - 7 ≤ p.move t x 2 := by
  let a := p.over x
  let b := (p.up t).symm a
  let c := p.over.symm b
  have ha : a 2 = x 2 := by simp [a, over, shear, side]
  have hb : b 2 = a 2 + -p.vertical t a := by simp [b, up, shear, e]
  have hc : c 2 = b 2 := by simp [c, over, shear, side]
  have hd : p.move t x 2 = c 2 + p.vertical t c := by
    change (c + p.vertical t c • e) 2 = _
    simp [e]
  rw [hd, hc, hb, ha]
  linarith only [(p.vb t a).2, (p.vb t c).1]

/-- Full thrust over the center. -/
theorem raise {x : Space} (hw : wide x ≤ p.w)
    (lo : p.h - 1 / 2 ≤ x 2) (hi : x 2 ≤ 20) :
    p.move 1 x = x + p.z • e := by
  obtain ⟨w₀, w₁⟩ := max_le_iff.mp hw
  have cap1 {y : ℝ} (hy : |y| ≤ p.w) : p.cap y = 1 :=
    cutBall_one p.double (by simpa)
  have hx : 2 * p.w ≤ wide (p.over x) := by
    apply le_trans _ (le_max_left ..)
    apply le_trans _ (le_abs_self _)
    have h : p.horizontal x = 4 * p.w := by
      rw [horizontal, one_of_one_le (by linarith), one_of_one_le (by linarith), one_mul, mul_one]
    have h' : p.over x 0 = x 0 + 4 * p.w := by simp [over, shear, side, h]
    linarith [(abs_le.mp w₀).1, p.pos]
  rw [p.pop _ hx, vertical, cap1 w₀, cap1 w₁, one_of_one_le (by norm_num),
    one_mul, mul_one, mul_one]

end Pump

theorem norm_eq (x : Space) : ‖x‖ = max (wide x) |x 2| := by
  simp [Pi.norm_def, Fin.univ_succ, wide, ← max_assoc]

theorem Pump.norm_bound (p : Pump) {t x} (h : p.move t x ≠ x) :
    ‖x‖ ≤ 10000 := by
  obtain ⟨a, b, c⟩ := p.support h
  rw [norm_eq, max_le_iff, abs_le]
  exact ⟨by linarith [p.high], by linarith [p.low], by linarith⟩

/-! ## Uniform positive-jet widths -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : E → F} {r s : ℝ}

/-- Uniform cost for positive jet degrees, with multiplicative
composition rule. Spatial dilation of both argument and value
cannot hurt the width. So we can zoom the templates to geometric
scales, and the cumulative width will shrink only geometrically. -/
structure Width (r : ℝ) (f : E → F) : Prop where
  pos : 0 < r
  le : r ≤ 1
  jet (k x) : jetSeminorm k 2 r f x ≤ 1
  smooth (k : ℕ) (x) : ContDiffAt ℝ k f x

theorem Width.mono (h : Width r f) (hs : 0 < s) (hle : s ≤ r) : Width s f :=
  ⟨hs, hle.trans h.le, fun _ _ => (jetSeminorm_mono le_rfl le_rfl hle).trans (h.jet ..), h.smooth⟩

theorem Width.id : Width 1 (id : E → E) :=
  ⟨one_pos, le_rfl, fun _ _ => jetSeminorm_id_le zero_le_one,
    fun _ _ => contDiffAt_id⟩

theorem Width.shrink (h : Width r f) (k x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    jetSeminorm k 2 (s * r) f x ≤ s :=
  (jetSeminorm_shrink hs hs').trans (mul_le_of_le_one_right hs (h.jet ..))

theorem Width.comp {g : F → G} (hg : Width s g) (hf : Width r f) : Width (s * r) (g ∘ f) :=
  ⟨mul_pos hg.pos hf.pos, ProductBound.le_one hg.le hf.pos.le hf.le, fun _ _ =>
    (jetSeminorm_comp (hg.smooth _ _) (hf.smooth _ _)).trans
      ((jetSeminorm_mono le_rfl le_rfl (hf.shrink _ _ hg.pos.le hg.le)).trans (hg.jet ..)),
    fun _ _ => (hg.smooth _ _).comp _ (hf.smooth _ _)⟩

theorem Width.slice {g : E × F → G} (hg : Width s g) (e : E) : Width s (fun y => g (e, y)) := by
  have h : Width 1 (fun y : F => (e, y)) := by
    refine ⟨one_pos, le_rfl, fun k y => ?_, fun _ _ => by fun_prop⟩
    apply (jetSeminorm_prodMk contDiffAt_const contDiffAt_id).trans
    rw [jetSeminorm_const, zero_add]
    exact Width.id.jet ..
  simpa [Function.comp_def] using hg.comp h

theorem Width.zoom (hf : Width r f) (hs : 1 ≤ s) :
    Width r (fun x => s • f (s⁻¹ • x)) := by
  let g (x : E) := s⁻¹ • x
  have j (k : ℕ) (x) : ContDiffAt ℝ k (fun y => f (g y)) x :=
    (hf.smooth k (g x)).comp _ (by unfold g; fun_prop)
  refine ⟨hf.pos, hf.le, fun k x => ?_, fun k x => (j k x).const_smul _⟩
  have hpos : 0 < s := one_pos.trans_le hs
  have jg : jetSeminorm k 2 r g x ≤ s⁻¹ * r := by
    erw [jetSeminorm_const_smul s⁻¹ contDiffAt_id, norm_inv, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left
      (jetSeminorm_id_le hf.pos.le) (by positivity)
  change jetSeminorm k 2 r (fun y => s • f (g y)) x ≤ 1
  rw [jetSeminorm_const_smul _ (j k x), Real.norm_of_nonneg hpos.le, ← le_inv_mul_iff₀ hpos, mul_one]
  apply (jetSeminorm_comp (hf.smooth k (g x)) (by unfold g; fun_prop)).trans
  exact (jetSeminorm_mono le_rfl le_rfl jg).trans
    (hf.shrink _ _ (by positivity) (inv_le_one_of_one_le₀ hs))

end

open Filter Metric Topology

private theorem width_of_support {f : ℝ × Space → Space} {L : ℝ}
    (g : LocallyGevrey f)
    (idout : ∀ q, q.1 < 0 ∨ L < ‖q.2‖ → f q = q.2)
    (late : ∀ q, 1 < q.1 → f q = f (1, q.2)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Width s f := by
  let π := ContinuousLinearMap.snd ℝ ℝ Space
  have gv : LocallyGevrey (fun q => f q - π q) := fun _ => (g _).sub gevreyAt_snd
  obtain ⟨r, hr, A, hA, j⟩ := gv.gOn.jetOn ((isCompact_Icc (a := 0) (b := 2)).prod
    (isCompact_closedBall (0 : Space) L))
  let C := max 1 (A + max 0 r * ‖π‖)
  have hi : 1 ≤ C := le_max_left ..
  have pos : 0 < C := one_pos.trans_le hi
  filter_upwards [Ioc_mem_nhdsGT (show 0 < C⁻¹ * r by positivity),
    Ioc_mem_nhdsGT one_pos] with s hs low
  refine ⟨hs.1, low.2, fun k q => ?_, fun k _ => (contDiff_infty.mp g.contDiff k).contDiffAt⟩
  refine (jetSeminorm_mono le_rfl le_rfl hs.2).trans
    ((jetSeminorm_shrink (by positivity) (inv_le_one_of_one_le₀ hi)).trans
      ((inv_mul_le_one₀ pos).mpr ?_))
  have v := JetBoundOn.frozen (j k) hA.le isClosed_closedBall
    (fun p hp => sub_eq_zero.mpr (idout p (by simpa using hp)))
    (fun p hp => congrArg (· - π p) (late p hp)) q
  rw [show f = fun x => (f x - π x) + π x from funext fun _ => (sub_add_cancel ..).symm]
  exact (jetSeminorm_add v.smooth π.contDiff.contDiffAt).trans (le_max_of_le_right
    (add_le_add v.hle (jetSeminorm_clm _)))

theorem Pump.width (p : Pump) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Width r (fun q : ℝ × Space => p.move q.1 q.2) ∧
      Width r (fun q : ℝ × Space => (p.move q.1).symm q.2) := by
  have out (q : ℝ × Space) (h : q.1 < 0 ∨ 10000 < ‖q.2‖) : p.move q.1 q.2 = q.2 := by
    rcases h with h | h
    · rw [p.early (by linarith)]
      rfl
    · exact not_ne_iff.mp (fun hn => h.not_ge (p.norm_bound hn))
  rw [eventually_and]
  exact ⟨width_of_support p.gev out fun q h =>
    congrArg (fun f : Map => f q.2) (p.late (by linarith)),
    width_of_support p.gev_inv (fun q h => (p.move q.1).injective
      ((Equiv.apply_symm_apply ..).trans (out q h).symm)) fun q h =>
      congrArg (fun f : Map => f.symm q.2) (p.late (by linarith))⟩

/-! ## Iteration -/

def thin : Pump :=
  ⟨1 / 10000, 0, 1, by norm_num, le_rfl, by norm_num, by constructor <;> norm_num⟩

def fat : Pump :=
  ⟨1000, 1, 7, by norm_num, zero_le_one, le_rfl, ⟨by norm_num, le_rfl⟩⟩

def pump : ℕ → Pump
  | 0 => thin
  | _ + 1 => fat

def Bid (D : ℕ) :=
  ∀ j, Width ((8 ^ D)⁻¹) (fun q : ℝ × Space => (pump j).move q.1 q.2) ∧
    Width ((8 ^ D)⁻¹) (fun q : ℝ × Space => ((pump j).move q.1).symm q.2)

theorem ready : ∃ D, Bid D := by
  have tend : Tendsto (fun D : ℕ => ((8 : ℝ) ^ D)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨D, d, e⟩ := (tend.eventually (thin.width.and fat.width)).exists
  exact ⟨D, fun | 0 => d | _ + 1 => e⟩

/-- Absolute exponent for the cumulative width estimate. -/
def fee : ℕ := ready.choose
theorem rates : Bid fee := ready.choose_spec

/-- Sequence of lifts with starting scale `h`. -/
structure Rise where
  h : ℝ
  box : h ∈ Icc 32 256

namespace Rise
variable (r : Rise)

/-- Working scale of each step. For positive steps
also the pocket height coming into the step. -/
def scale (j : ℕ) := r.h * 8 ^ (j - 1)

theorem scale_ge (j) : 32 ≤ r.scale j :=
  r.box.1.trans (le_mul_of_one_le_right ((by norm_num : (0 : ℝ) ≤ 32).trans r.box.1)
    (one_le_pow₀ (by norm_num)))

theorem unit (j) : 1 ≤ r.scale j := (r.scale_ge j).trans' (by norm_num)
theorem pos (j) : 0 < r.scale j := one_pos.trans_le (r.unit j)

theorem scale_mono : Monotone r.scale :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right h _))
    ((by norm_num : (0 : ℝ) ≤ 32).trans r.box.1)

theorem first : r.scale 0 = r.h := by simp [scale]
theorem one : r.scale 1 = r.h := by simp [scale]

theorem next (j) : r.scale (j + 2) = 8 * r.scale (j + 1) := by
  simp [scale, pow_succ]
  ring

/-- One epoch. -/
def run (j : ℕ) (t) := zoom (r.scale j) (r.pos j) ((pump j).move t)

theorem run_eq (j t x) :
    r.run j t x = r.scale j • (pump j).move t ((r.scale j)⁻¹ • x) := rfl

/-- Cumulative endpoint maps. -/
def climb : ℕ → Map
  | 0 => Equiv.refl Space
  | j + 1 => (climb j).trans (r.run j 1)

theorem climb_succ (j x) : r.climb (j + 1) x = r.run j 1 (r.climb j x) := rfl

theorem volume (j) : Volume (r.climb j) := by
  induction j with
  | zero => exact Volume.refl
  | succ j ih =>
    exact without_expected_type ih.trans (((pump j).volume_move 1).zoom (r.pos j))

private theorem w_scale (j x) :
    wide ((r.scale j)⁻¹ • x) = wide x / r.scale j := by
  simp only [wide, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (r.pos j),
    div_eq_inv_mul,
    mul_max_of_nonneg _ _ (inv_nonneg.mpr (r.pos j).le)]

private theorem z_scale (j) (x : Space) :
    ((r.scale j)⁻¹ • x) 2 = x 2 / r.scale j := by simp [div_eq_inv_mul]

variable {j : ℕ} {t : ℝ} {x : Space}

private theorem moved (h : r.run j t x ≠ x) :
    (pump j).move t ((r.scale j)⁻¹ • x) ≠ (r.scale j)⁻¹ • x :=
  fun hh => h (by rw [run_eq, hh, smul_inv_smul₀ (r.pos j).ne'])

theorem near (h : r.run j t x ≠ x) : ‖x‖ ≤ 10000 * r.scale j := by
  have b := (pump j).norm_bound (r.moved h)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (r.pos j).le, ← div_eq_inv_mul] at b
  exact (div_le_iff₀ (r.pos j)).mp b

theorem support (h : r.run j t x ≠ x) :
    wide x < 6 * (pump j).w * r.scale j ∧
    ((pump j).h - 3 / 4) * r.scale j < x 2 ∧
    x 2 < 32 * r.scale j := by
  have b := (pump j).support (r.moved h)
  rwa [w_scale, z_scale, div_lt_iff₀ (r.pos j), lt_div_iff₀ (r.pos j),
       div_lt_iff₀ (r.pos j)] at b

theorem drop (j t) (x : Space) :
    x 2 - 7 * r.scale j ≤ r.run j t x 2 := by
  have b := mul_le_mul_of_nonneg_left ((pump j).drop t ((r.scale j)⁻¹ • x)) (r.pos j).le
  rw [mul_sub, z_scale, mul_div_cancel₀ _ (r.pos j).ne', mul_comm _ 7] at b
  exact b

theorem raise (hw : wide x ≤ (pump j).w * r.scale j)
    (lo : ((pump j).h - 1 / 2) * r.scale j ≤ x 2)
    (hi : x 2 ≤ 20 * r.scale j) :
    r.run j 1 x = x + (r.scale j * (pump j).z) • e := by
  rw [run_eq, Pump.raise, smul_add, smul_inv_smul₀ (r.pos j).ne', smul_smul]
  · rwa [w_scale, div_le_iff₀ (r.pos j)]
  · rwa [z_scale, le_div_iff₀ (r.pos j)]
  · rwa [z_scale, div_le_iff₀ (r.pos j)]

theorem idle (hw : 1 / 4 ≤ wide x) (hz : x 2 ≤ 7) (j t) : r.run j t x = x := by
  by_contra h
  obtain ⟨w, z, _⟩ := r.support h
  cases j with
  | zero =>
    rw [first] at w
    change wide x < 6 * (1 / 10000) * r.h at w
    linarith [r.box.2]
  | succ j =>
    change (1 - 3 / 4) * r.scale (j + 1) < x 2 at z
    linarith [r.scale_ge (j + 1)]

theorem anchored (hw : 1 / 4 ≤ wide x) (hz : x 2 ≤ 7) (j) : r.climb j x = x := by
  induction j <;> simp [climb, *, r.idle hw hz]

theorem far {n : ℕ} (hj : j ≤ n + 1) (hx : 10000 * r.scale n < ‖x‖) : r.climb j x = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [climb_succ, ih (by omega)]
    by_contra h
    exact hx.not_ge ((r.near h).trans (mul_le_mul_of_nonneg_left
      (r.scale_mono (Nat.le_of_succ_le_succ hj)) (by norm_num)))

/-- Backward radius estimate, independent of the number of steps. -/
theorem concise (j x) :
    ‖x‖ ≤ 10000 * max 256 (4 * ‖r.climb j x‖) := by
  induction j with
  | zero =>
    change _ ≤ 10000 * max 256 (4 * ‖x‖)
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact le_max_of_le_right (by linarith [norm_nonneg x])
  | succ j ih =>
    rw [climb_succ]
    by_cases h : r.run j 1 (r.climb j x) = r.climb j x
    · rwa [h]
    have hx : ‖x‖ ≤ 10000 * r.scale j := by
      by_contra! hfar
      apply h
      rw [← climb_succ, r.far le_rfl hfar, r.far (Nat.le_succ _) hfar]
    apply hx.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hw := (r.support ((r.run j 1).injective.ne h)).2.1
    cases j with
    | zero => exact le_max_of_le_left (r.first.trans_le r.box.2)
    | succ j =>
      apply le_max_of_le_right
      change (1 - 3 / 4) * _ < _ at hw
      rw [norm_eq]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_max_of_le_right (le_abs_self _)) (by norm_num))
      linarith

theorem pocket (j) (hx : ‖x‖ ≤ 1 / 10000) :
    r.climb (j + 1) x = x + r.scale (j + 1) • e := by
  rw [norm_eq] at hx
  obtain ⟨hw, hz⟩ := max_le_iff.mp hx
  obtain ⟨z, z'⟩ := abs_le.mp hz
  induction j with
  | zero =>
    have hs := r.scale_ge 0
    change r.run 0 1 x = _
    rw [r.raise]
    · rw [show (pump 0).z = 1 from rfl, mul_one, first, one]
    · change _ ≤ 1 / 10000 * r.scale 0
      linarith only [hs, hw]
    · change (0 - 1 / 2) * _ ≤ _
      linarith only [hs, z]
    · linarith only [hs, z']
  | succ j ih =>
    have hs := r.scale_ge (j + 1)
    rw [climb_succ, ih, r.raise]
    · rw [show (pump (j + 1)).z = 7 from rfl, next, add_assoc, ← add_smul]
      rw [show ∀ a : ℝ, a + a * 7 = 8 * a by intro; ring]
    · have hx' : wide x ≤ 1000 * r.scale (j + 1) := by linarith only [hs, hw]
      change _ ≤ 1000 * r.scale (j + 1)
      simpa [wide, e] using hx'
    · change (1 - 1 / 2) * _ ≤ _
      simp [e]
      linarith only [hs, z]
    · simp [e]
      linarith only [hs, z']

/-- Backward through the shuttle: in a high cone implies out high.
Transport slightly more information to do induction. -/
theorem high (hw : wide x ≤ 25 * x 2) (hz : 10000 ≤ x 2) (j) :
    r.scale (j + 1) ≤ r.climb (j + 1) x 2 ∧
    wide (r.climb (j + 1) x) ≤ max (1000 * r.scale (j + 1)) (25 * r.climb (j + 1) x 2) := by
  induction j with
  | zero =>
    have h : r.climb 1 x = x := by
      change r.run 0 1 x = x
      by_contra hn
      have hi := (r.support hn).2.2
      rw [first] at hi
      linarith [r.box.2]
    rw [h, one]
    exact ⟨by linarith [r.box.2], le_max_of_le_right hw⟩
  | succ j ih =>
    obtain ⟨lo, w⟩ := ih
    rw [climb_succ, next]
    have hs := r.pos (j + 1)
    generalize r.climb (j + 1) x = y at *
    constructor
    · rcases le_total (y 2) (20 * r.scale (j + 1)) with hi | hi
      · have w' : wide y ≤ 1000 * r.scale (j + 1) := by
          rwa [max_eq_left (by linarith)] at w
        rw [r.raise w' _ hi]
        · rw [show (pump (j + 1)).z = 7 from rfl]
          simp [e]
          linarith
        · change (1 - 1 / 2) * _ ≤ _
          linarith
      · linarith [r.drop (j + 1) 1 y]
    · by_cases h : r.run (j + 1) 1 y = y
      · rw [h]
        apply w.trans
        gcongr
        linarith
      · have w' := (r.support ((r.run (j + 1) 1).injective.ne h)).1
        change _ < 6 * 1000 * _ at w'
        exact le_max_of_le_left (by linarith)

end Rise

/-- Choose the starting height to fit a target height. -/
theorem aim (y : ℝ) : ∃ r : Rise, ∃ k : ℕ, 32 ≤ y → r.scale (k + 1) = y := by
  by_cases h : 32 ≤ y
  · obtain ⟨k, a, b⟩ := exists_nat_pow_near
      (show (1 : ℝ) ≤ y / 32 by linarith) (show (1 : ℝ) < 8 by norm_num)
    refine ⟨⟨y / 8 ^ k, ?_⟩, k, fun _ => ?_⟩
    · rw [pow_succ] at b
      exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
        (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    · simp [Rise.scale]
  · exact ⟨⟨32, by constructor <;> norm_num⟩, 0, fun p => (h p).elim⟩

theorem Rise.count (r : Rise) (k : ℕ) : (8 : ℝ) ^ (k + 1) ≤ r.scale (k + 1) := by
  simp only [pow_succ', scale, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (8 : ℝ) ≤ 32).trans r.box.1) (by positivity)

theorem Rise.width (r : Rise) {j k : ℕ} (hj : j ≤ k + 1) :
    Width ((r.scale (k + 1) ^ fee)⁻¹) (r.climb j) ∧
      Width ((r.scale (k + 1) ^ fee)⁻¹) (r.climb j).symm := by
  suffices Width (((8 ^ fee)⁻¹) ^ j) (r.climb j) ∧
      Width (((8 ^ fee)⁻¹) ^ j) (r.climb j).symm by
    have h : (r.scale (k + 1) ^ fee)⁻¹ ≤ ((8 ^ fee)⁻¹) ^ j := by
      rw [inv_pow, pow_right_comm]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        ((pow_le_pow_right₀ (by norm_num) hj).trans (r.count k)) _)
    have p := r.pos (k + 1)
    exact ⟨this.1.mono (by positivity) h, this.2.mono (by positivity) h⟩
  clear hj k
  induction j with
  | zero => rw [pow_zero]; exact ⟨Width.id, Width.id⟩
  | succ j ih =>
    constructor
    · rw [pow_succ']
      exact without_expected_type (((rates j).1.slice 1).zoom (r.unit j)).comp ih.1
    · rw [pow_succ]
      exact without_expected_type ih.2.comp (((rates j).2.slice 1).zoom (r.unit j))

end HarmonicTransfer.FoldingLayer.Wave.Axial

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolColumns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox

/-!
# Arch launches: screen torque and leaf area

In this file we do the oscillator estimates. There are two main
numerical conclusions: a definite torque and a definite area in
the traveling screen. Both are for the leaf; the torque already
concerns just the first (aperture) column, whereas area will use
the focus condition via the second column too.

* We recover derivative bounds for the first column using a few
  samples of the Jacobi approximation and known zero-order bounds
  from the aligned geometry.
* With covariant-derivative corrections this pays the torque.
* At launch the focus condition controls the derivative of the
  second column via a 2×2 system. Again use Jacobi approximation,
  getting definite leaf area by exploiting even the very small
  margin on the sign of the first column's angular component.

Here the hypotheses are not in terms of the whole optical setup;
this isolates a screen estimate.

Lastly we use these estimates to pay for all the lens hypotheses,
using the shaft identities. The reader looking for the final
criterion can begin with `Lit.optics` and `Picture.expose`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Probe ZoomCalc.KRing ZoomCalc.KTrigBox KArith

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

open Geod.Round Tally Lookout Turnover
open ZoomCalc.Cart hiding uIcc
open ZoomCalc.BigZ
variable [Zoom]

/-! ## Oscillator identities -/

theorem sinh_neg (t : K) : sinh (-t) = -sinh t := by
  rw [sinh,sinh,neg_neg]; kring +merge

theorem cosh_neg (t : K) : cosh (-t) = cosh t := by
  rw [cosh,cosh,neg_neg,add_comm]

theorem bounded_exp {t : K} (ht : |t| ≤ 4) : ExpOK t ∧ ExpOK (-t) := by
  have p : ExpOK (4:K) := by simpa only [map_ofNat] using ExpOK.real 4
  exact ⟨p.of_le ((le_abs_self t).trans ht),p.of_le ((neg_le_abs t).trans ht)⟩

private theorem hyper_add {y t : K} (hs : |y| ≤ 4) (ht : |t| ≤ 4) :
    sinh (y+t) = sinh y * cosh t + cosh y * sinh t ∧
    cosh (y+t) = cosh y * cosh t + sinh y * sinh t := by
  unfold sinh cosh
  rw [neg_add, K.exp_add (bounded_exp hs).1 (bounded_exp ht).1,
    K.exp_add (bounded_exp hs).2 (bounded_exp ht).2]
  constructor <;> kring +merge

def twist (x v : Vec2 K) (t : K) : Vec2 K :=
  ![x 0 * sinh t + v 0 * cosh t, -(x 1 * K.sin t) + v 1 * K.cos t]

theorem osc_shift (x v) {y t} (hy : |y| ≤ (4:K)) (ht : |t| ≤ (4:K)) :
    osc x v (y+t) = osc (osc x v y) (twist x v y) t ∧
    twist x v (y+t) = twist (osc x v y) (twist x v y) t := by
  simp only [osc,twist, Matrix.cons_val_zero,Matrix.cons_val_one,
    (hyper_add hy ht).1,(hyper_add hy ht).2,K.sin_add,K.cos_add]
  constructor <;> apply congrArg₂ (fun a b : K => ![a,b]) <;> kring +merge

theorem osc_dif [ElemTheory] (x v) {t} (ht : |t| ≤ (4:K)) :
    HasDifZ (osc x v) t 1 (twist x v t) := by
  have d := HasDifZ.id (x := t) (v := 1)
  have p := d.exp (bounded_exp ht).1
  have q := d.neg.exp (bounded_exp ht).2
  have half := HasDifZ.const (x := t) (v := (1:K)) (2:K)⁻¹
  have c : HasDifZ cosh t 1 (sinh t) := by
    unfold cosh sinh
    simpa only [div_eq_mul_inv,mul_one,mul_neg,mul_zero,add_zero,sub_eq_add_neg] using
      (p.add q).mul half
  have b : HasDifZ sinh t 1 (cosh t) := by
    unfold cosh sinh
    simpa only [div_eq_mul_inv,mul_one,mul_neg,mul_zero,add_zero,sub_neg_eq_add] using
      (p.sub q).mul half
  rw [hasDifZ_pi_iff]
  intro i
  fin_cases i
  · simpa only [zero_mul,zero_add] using!
      ((HasDifZ.const (x 0)).mul c).add ((HasDifZ.const (v 0)).mul b)
  · simpa only [mul_one,zero_mul,zero_add,mul_neg] using!
      ((HasDifZ.const (x 1)).mul d.cos).add ((HasDifZ.const (v 1)).mul d.sin)

/-! ## A short sample to bootstrap the error -/

theorem osc_short [GenericTheory] (x v : Vec2 K) :
    size v ≤ 10 * (size (osc x v 0.15) + 2 * size x) := by
  have z :
      0.1 ≤ sinh 0.15 ∧ 0.1 ≤ K.sin 0.15 ∧ |cosh 0.15| ≤ 2 ∧ |K.cos 0.15| ≤ 2 := by ktrigbox
  have bound (a b : K) (i : Fin 2) (ha : |a| ≤ 2) (hb : 0.1 ≤ b)
      (eq : osc x v 0.15 i = x i * a + v i * b) :
      |v i| ≤ 10 * (size (osc x v 0.15) + 2 * size x) := by
    have low : 0.1 * |v i| ≤ |v i * b| := by
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self b)) (abs_nonneg _)
    have d : 0.1 * |v i| ≤ size (osc x v 0.15) + 2 * size x := by
      rw [show v i * b = osc x v 0.15 i - x i * a by rw [eq]; abel] at low
      refine low.trans ((abs_sub ..).trans (add_le_add (size_vector_le_iff.mp le_rfl i) ?_))
      rw [abs_mul,mul_comm]
      exact mul_le_mul ha (size_vector_le_iff.mp le_rfl i) (abs_nonneg _) (by karith)
    karith [d]
  rw [size_vector_le_iff]
  intro i
  fin_cases i
  · exact bound _ _ _ z.2.2.1 z.1 rfl
  · exact bound _ _ _ z.2.2.2 z.2.1 rfl

def energyOf (x : K → Vec2 K) := max (size (x 0)) (size (difZ x 0 1))

theorem energy_estimate [GenericTheory] (x : K → Vec2 K) {e : K} (he : e ≤ 0.01)
    (f : follows 0.15 e x) (h₀ : size (x 0) ≤ 20) (h : size (x 0.15) ≤ 20) :
    energyOf x ≤ 800 := by
  let y := osc (x 0) (difZ x 0 1) 0.15
  have nn : 0 ≤ energyOf x := (size_nonneg _).trans (le_max_left ..)
  have ym : size y ≤ 20 + 0.01 * energyOf x := by
    rw [← sub_sub_self (x 0.15) y]
    exact (size_sub_le ..).trans (add_le_add h (f.1.trans (mul_le_mul_of_nonneg_right he nn)))
  have v : size (difZ x 0 1) ≤ 10 * (size y + 2 * size (x 0)) := osc_short ..
  have b : energyOf x ≤ 600 + 0.1 * energyOf x :=
    max_le (by karith [h₀,nn]) (by karith [ym,v,h₀])
  karith [b]

theorem orient_abs (σ) (x : K) : |sign σ * x| = |x| := by rw [abs_mul,abs_sign,one_mul]

/-! ## Set the screen -/

variable [Request] [Design] [Block]

namespace Rack
variable (r : Rack)

/-- The conversion for the traveling screen:
`t` is the runway parameter, `count b t` the screen parameter. -/
def count (b t : K) := b * (t-r.i.hinge)

theorem count_hinge (b) : r.count b r.i.hinge = 0 := by simp [count]

/-- Screen-estimate hypotheses. The last is the focus condition
converted to an equation on leaf momenta. -/
structure Picture (b : K) (o : Screen) : Prop where
  speed : sign r.σ * b ∈ Icc 0.989 1.011
  bright : ∀ t ∈ r.f.runway, r.Bright t (o.xu (r.count b t))
  foot : o.xv 0 0 ∈ Icc 0.57 0.59 ∧ |o.xv 0 1| ≤ r.f.m^998
  u : ∀ t ∈ r.f.runway, follows (r.count b t) (r.f.m^994) o.xu
  v : ∀ t ∈ r.f.runway, follows (r.count b t) (r.f.m^994) o.xv
  metric : ∀ t ∈ r.f.runway,
    size (o.A (r.count b t)-1) ≤ r.f.m^994 ∧
    size (difZ o.A (r.count b t) 1) ≤ r.f.m^994 ∧
    size (o.D (r.count b t)) ≤ r.f.m^994
  hol : ∀ t ∈ r.f.runway, HolAt o.xu (r.count b t)
  symm : ((o.leaf 0)ᵀ * o.momenta 0).IsSymm
  focus : o.xv 0 ⬝ᵥ o.cov o.xv 0 = 0

theorem scale_pos : 0 < r.f.scale := by rodprobe r.h.ruler [r.scale_range]

theorem zero_mem [GenericTheory] : (0:K) ∈ r.f.runway := r.h.runway_length (by constructor <;> karith)
theorem one_mem [GenericTheory] : (1:K) ∈ r.f.runway := r.h.runway_length (by constructor <;> karith)
theorem neg_mem [GenericTheory] : (-1:K) ∈ r.f.runway := r.h.runway_length (by constructor <;> karith)

theorem time_box {t} (ht : t ∈ r.f.runway) : t ∈ Icc (-1.571) 1.571 :=
  abs_le.mp (r.h.span_bound (r.h.runway_span ht))

variable {r}

theorem Bright.x {t x} (h : r.Bright t x) :
    |x 0 / r.f.scale - sinh t| ≤ 1e-6 := by
  rw [div_sub' r.scale_pos.ne',abs_div,abs_of_pos r.scale_pos,
    div_le_iff₀ r.scale_pos]
  exact h.radial

theorem Bright.bound [GenericTheory] {t x} (h : r.Bright t x) (ht : t ∈ r.f.runway) :
    size x ≤ 20 := by
  rw [size_vector_le_iff]
  have c : |K.cos t| ≤ 1.1 := by ktrigbox [r.time_box ht]
  intro i
  fin_cases i
  · change |x 0| ≤ _
    rodprobe r.h.ruler [h.radial,r.scale_range,r.sinh_bound (r.h.runway_span ht)]
  · change |x 1| ≤ _
    rw [← orient_abs r.σ (x 1)]
    rodprobe r.h.ruler [h.angular,id c]

namespace Picture
variable {b : K} {o : Screen} (p : r.Picture b o)
include p

theorem abs_speed : |b| ∈ Icc 0.989 1.011 := by
  rw [← orient_abs r.σ b]
  rodprobe r.h.ruler [p.speed]

variable {t : K}

theorem abs_count (ht : t ∈ r.f.runway) : |r.count b t| ≤ 4 := by
  unfold count
  rodprobe r.h.ruler [p.abs_speed,r.time_box ht,r.i.hinge_abs]

theorem scaled_box (ht : t ∈ r.f.runway) : b*t ∈ Icc (-1.6) 1.6 := by
  rodprobe r.h.ruler [p.abs_speed,r.time_box ht]

variable [GenericTheory]

theorem at_hinge : r.Bright r.i.hinge (o.xu 0) := by
  simpa only [count_hinge] using p.bright _ (r.h.runway_hinge r.i)

theorem energy : energyOf o.xu ≤ 800 := by
  let t := (r.i.hinge : K) + 0.15 / b
  have hm : t ∈ r.f.runway := by
    apply r.h.runway_length
    unfold t
    rodprobe r.h.ruler [p.abs_speed,r.i.hinge_abs]
  have ht : r.count b t = 0.15 := by
    rw [count, show t-_ = 0.15 / b from add_sub_cancel_left ..,
      mul_div_cancel₀ _ (abs_pos.mp (by rodprobe r.h.ruler [p.abs_speed]))]
  apply energy_estimate _ (e := r.f.m^994) (by rodprobe r.h.ruler)
  · rw [← ht]; exact p.u t hm
  · exact p.at_hinge.bound (r.h.runway_hinge r.i)
  · rw [← ht]; exact (p.bright t hm).bound hm

/-! ## Recenter the oscillator

Use runway zero as changeover point for the approximation. In
particular samples symmetric around zero isolate the sine parts.
-/

def constant (_p : r.Picture b o) : Vec2 K :=
  osc (o.xu 0) (difZ o.xu 0 1) (r.count b 0)

def impulse (_p : r.Picture b o) : Vec2 K :=
  twist (o.xu 0) (difZ o.xu 0 1) (r.count b 0)

def model (t : K) := osc p.constant p.impulse (b*t)
def wind (t : K) := twist p.constant p.impulse (b*t)

theorem shift (ht : t ∈ r.f.runway) :
    osc (o.xu 0) (difZ o.xu 0 1) (r.count b t) = p.model t ∧
    twist (o.xu 0) (difZ o.xu 0 1) (r.count b t) = p.wind t := by
  rw [show r.count b t = r.count b 0 + b*t by unfold count; kring]
  exact osc_shift _ _ (p.abs_count r.zero_mem) (by rodprobe r.h.ruler [p.scaled_box ht])

private theorem noise : r.f.m^994 * energyOf o.xu ≤ r.f.m^993 :=
  (mul_le_mul_of_nonneg_left p.energy (pow_nonneg r.h.ruler.pos.le _)).trans
    (by rodprobe r.h.ruler)

theorem positions (ht : t ∈ r.f.runway) :
    size (o.xu (r.count b t) - p.model t) ≤ r.f.m^993 := by
  rw [← (p.shift ht).1]
  exact (p.u _ ht).1.trans p.noise

theorem slopes [ElemTheory] [ArcTheory] (ht : t ∈ r.f.runway) :
    size (difZ o.xu (r.count b t) 1 - p.wind t) ≤ r.f.m^993 := by
  rw [← (p.shift ht).2,
    ← (((p.hol t ht).hasDifZ 1).sub (osc_dif _ _ (p.abs_count ht))).difZ]
  exact (p.u _ ht).2.trans p.noise

theorem signal (ht : t ∈ r.f.runway) :
    |p.model t 0 / r.f.scale - sinh t| ≤ 1e-5 ∧
    |sign r.σ * p.model t 1 + 12.5 * K.cos t| ≤ 1e-5 := by
  have e := size_vector_le_iff.mp (p.positions ht)
  simp only [Pi.sub_apply] at e
  have h := p.bright _ ht
  constructor
  · apply (abs_sub_le _ (o.xu (r.count b t) 0 / r.f.scale) _).trans
    rw [← sub_div]
    rodprobe r.h.ruler [e 0,h.x,r.scale_range]
  · rw [← sub_neg_eq_add]
    apply (abs_sub_le _ (sign r.σ * o.xu (r.count b t) 1) _).trans
    rw [← mul_sub,orient_abs, sub_neg_eq_add]
    rodprobe r.h.ruler [e 1,h.angular]

theorem baseline :
    |p.constant 0 / r.f.scale| ≤ 1e-5 ∧
    sign r.σ * p.constant 1 ∈ Icc (-12.51) (-12.49) := by
  have h := p.signal r.zero_mem
  simp [model,osc,sinh,cosh] at h
  rodprobe r.h.ruler [id h]

theorem samples :
    (p.model 1 0 - p.model (-1) 0)/r.f.scale ∈ Icc 2.33 2.37 ∧
    |p.model 1 1 - p.model (-1) 1| ≤ 0.0001 := by
  have a := p.signal r.one_mem
  have d := p.signal r.neg_mem
  rw [sinh_neg,K.cos_neg] at d
  constructor
  · rw [sub_div]
    have v : sinh (1:K) ∈ Icc 1.17 1.18 := by ktrigbox
    rodprobe r.h.ruler [a.1,d.1,id v]
  · rw [← orient_abs r.σ,mul_sub,← add_sub_add_right_eq_sub
      (sign r.σ * p.model 1 1) (sign r.σ * p.model (-1) 1) (12.5 * K.cos 1)]
    rodprobe r.h.ruler [a.2,d.2]

omit [Request] [Design] [Block] [GenericTheory] p in
theorem signed_waves (σ : Bool) (x : K) :
    sign σ * sinh x = sinh (sign σ*x) ∧
    sign σ * K.sin x = K.sin (sign σ*x) := by
  cases σ <;> simp [sign,sinh_neg,K.sin_neg]

theorem amplitudes :
    sign r.σ * (p.impulse 0 / r.f.scale) ∈ Icc 0.93 1.07 ∧
    |p.impulse 1| ≤ 0.001 := by
  have i : sign r.σ * sinh b ∈ Icc 1.14 1.21 := by rw [(signed_waves _ _).1]; ktrigbox [p.speed]
  have j : sign r.σ * K.sin b ∈ Icc 0.82 0.86 := by rw [(signed_waves _ _).2]; ktrigbox [p.speed]
  have k : |K.sin b| ∈ Icc 0.82 0.86 := by
    rw [← orient_abs r.σ]
    rodprobe r.h.ruler [id j]
  have r0 : p.model 1 0 - p.model (-1) 0 = 2 * p.impulse 0 * sinh b := by
    simp [model,osc,sinh_neg,cosh_neg]; kring +merge
  have r1 : p.model 1 1 - p.model (-1) 1 = 2 * p.impulse 1 * K.sin b := by
    simp [model,osc,K.sin_neg,K.cos_neg]; kring +merge
  constructor
  · rw [← mul_div_cancel_right₀ (sign _ * _) (show 2 * (sign r.σ * sinh b) ≠ 0 by
      rodprobe r.h.ruler [id i])]
    rw [show sign r.σ * (p.impulse 0 / r.f.scale) * (2 * (sign r.σ * sinh b)) =
      (p.model 1 0 - p.model (-1) 0)/r.f.scale by rw [r0]; kring [sign_mul r.σ]]
    rodprobe r.h.ruler [id i,p.samples.1]
  · have a := p.samples.2
    rw [r1,abs_mul,abs_mul] at a
    apply le_of_mul_le_mul_right _ (show 0 < |K.sin b| by rodprobe r.h.ruler [id k])
    exact ((mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |(2:K)| by rodprobe r.h.ruler))
      (abs_nonneg _)).trans a).trans (by rodprobe r.h.ruler [id k])

theorem gust (ht : t ∈ r.f.runway) :
    sign r.σ * (p.wind t 0 / r.f.scale) ∈ Icc 0.81 3.5 ∧
    |p.wind t 1 - 12.5 * K.sin (sign r.σ * (b*t))| ≤ 0.02 := by
  have z : |sinh (b*t)| ≤ 3 ∧ cosh (b*t) ∈ Icc 0.9 3 := by
    ktrigbox [p.scaled_box ht]
  simp only [wind,twist,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · rw [add_div,mul_add,mul_div_right_comm,mul_div_right_comm (p.impulse 0),
      ← mul_assoc (sign _) (_ / _) (cosh _)]
    rodprobe r.h.ruler [p.baseline.1,p.amplitudes.1,id z,abs_sign r.σ]
  · rw [← (signed_waves _ _).2,← orient_abs r.σ]
    have e : ∀ a c d : K, sign r.σ * (-(a*c) + d - 12.5 * (sign r.σ * c)) =
        -(sign r.σ * a + 12.5) * c + sign r.σ * d := by
      intros; kring [sign_mul r.σ]
    rw [e]
    rodprobe r.h.ruler [p.baseline.2,p.amplitudes.2,
      K.abs_sin_le_one (b*t),K.abs_cos_le_one (b*t),abs_sign r.σ]

theorem wind_size (ht : t ∈ r.f.runway) : size (p.wind t) ≤ 20 := by
  rw [size_vector_le_iff]
  intro i
  fin_cases i
  · change |p.wind t 0| ≤ 20
    rw [← div_mul_cancel₀ (p.wind t 0) r.scale_pos.ne',abs_mul,← orient_abs r.σ (_ / _)]
    rodprobe r.h.ruler [(p.gust ht).1,r.scale_range]
  · change |p.wind t 1| ≤ 20
    rodprobe r.h.ruler [(p.gust ht).2,K.abs_sin_le_one (sign r.σ * (b*t))]

/-! ## Metric adjustments -/

theorem A_size (ht : t ∈ r.f.runway) : size (o.A (r.count b t)) ≤ 2 := by
  rw [← sub_add_cancel (o.A _) 1]
  rodprobe r.h.ruler [(p.metric t ht).1]

theorem correction (ht : t ∈ r.f.runway) (x : K → Vec2 K)
    (hx : size (x (r.count b t)) ≤ 20) :
    size (o.cov x (r.count b t) - o.A (r.count b t) *ᵥ difZ x (r.count b t) 1) ≤
      r.f.m^993 := by
  rw [Screen.cov, Screen.y,add_assoc,add_sub_cancel_left]
  rodprobe r.h.ruler [p.metric t ht,hx]

theorem load (ht : t ∈ r.f.runway) {x} (hx : size x ≤ 20) :
    size (o.A (r.count b t) *ᵥ x - x) ≤ r.f.m^993 := by
  have e : o.A (r.count b t) *ᵥ x - x = (o.A (r.count b t) - 1) *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e]
  rodprobe r.h.ruler [(p.metric t ht).1,hx]

section
variable [ArcTheory] [ElemTheory]

theorem cov_wind (ht : t ∈ r.f.runway) :
    size (o.cov o.xu (r.count b t) - p.wind t) ≤ r.f.m^992 := by
  refine (size_sub_le_size_sub_add_size_sub _
    (o.A (r.count b t) *ᵥ difZ o.xu (r.count b t) 1) _).trans ?_
  refine (add_le_add (p.correction ht _ ((p.bright _ ht).bound ht))
    (size_sub_le_size_sub_add_size_sub _ (o.A (r.count b t) *ᵥ p.wind t) _)).trans ?_
  rw [← Matrix.mulVec_sub]
  rodprobe r.h.ruler [p.A_size ht,p.slopes ht,p.load ht (p.wind_size ht)]

end

/-! ## Torque -/

-- We read off torque from four entries in the determinant.
-- This lemma shows the elementary macroscopic geometry.

omit p [GenericTheory] in
private theorem wheel {X Z V W ω : K} (ht : t ∈ r.f.runway)
    (hx : |X - sinh t| ≤ 0.001)
    (hz : |Z + 12.5 * K.cos t| ≤ 0.001)
    (hd : Z ≤ 0.001)
    (hv : V ∈ Icc 0.8 4)
    (hw : |W - 12.5 * K.sin (ω*t)| ≤ 0.03)
    (ho : ω ∈ Icc 0.989 1.011) :
    X * W - Z * V ∈ Icc 0.1 100 := by
  constructor
  · rcases le_total 0.4 t with u | u
    · have z : t ∈ Icc 0.4 1.571 := ⟨u,(r.time_box ht).2⟩
      have w : 0.3 ≤ sinh t ∧ 0.2 ≤ K.sin (ω*t) := by ktrigbox [z,ho]
      rodprobe r.h.ruler [hx,hw,id w,hv,hd]
    rcases le_total t (-0.4) with v | v
    · have z : t ∈ Icc (-1.571) (-0.4) := ⟨(r.time_box ht).1,v⟩
      have w : sinh t ≤ -0.3 ∧ K.sin (ω*t) ≤ -0.2 := by ktrigbox [z,ho]
      rodprobe r.h.ruler [hx,hw,id w,hv,hd]
    have w : |sinh t| ≤ 0.5 ∧ |K.sin (ω*t)| ≤ 0.6 ∧ 0.8 ≤ K.cos t := by
      ktrigbox [And.intro v u,ho]
    rodprobe r.h.ruler [hx,hw,id w,hv,hz]
  · rodprobe r.h.ruler [hx,hz,hv,hw,K.abs_sin_le_one (ω*t),K.abs_cos_le_one t,
      r.sinh_bound (r.h.runway_span ht)]

variable [ArcTheory] [ElemTheory]

private theorem turn_bounds (ht : t ∈ r.f.runway) :
    let y := o.cov o.xu (r.count b t)
    sign r.σ * (y 0 / r.f.scale) ∈ Icc 0.8 4 ∧
    |y 1 - 12.5 * K.sin (sign r.σ * b*t)| ≤ 0.03 := by
  intro y
  have d := size_vector_le_iff.mp (p.cov_wind ht)
  have v : ∀ i, |y i - p.wind t i| ≤ r.f.m^992 := d
  constructor
  · rw [← sub_add_cancel (y 0) (p.wind t 0),add_div,mul_add]
    rodprobe r.h.ruler [id (v 0),r.scale_range,abs_sign r.σ,(p.gust ht).1]
  · rw [mul_assoc]
    apply (abs_sub_le _ (p.wind t 1) _).trans
    rodprobe r.h.ruler [id (v 1),(p.gust ht).2]

omit p [GenericTheory] [ArcTheory] [ElemTheory] in
private theorem area_eq (r : Rack) (x y : Vec2 K) :
    det2 x y / r.f.scale =
      (x 0/r.f.scale) * y 1 - (sign r.σ * x 1) * (sign r.σ * (y 0/r.f.scale)) := by
  simp [det2,cols,Matrix.det_fin_two]
  kring +merge [sign_mul r.σ]

theorem torque (ht : t ∈ r.f.runway) :
    let τ := r.count b t
    det2 (o.A τ *ᵥ o.xu τ) (o.cov o.xu τ) ∈ Icc (r.f.m^992) 1 := by
  let x := o.A (r.count b t) *ᵥ o.xu (r.count b t)
  let y := o.cov o.xu (r.count b t)
  have z := p.bright t ht
  have d : ∀ i, |x i - o.xu (r.count b t) i| ≤ r.f.m^993 :=
    size_vector_le_iff.mp (p.load ht (z.bound ht))
  have a : det2 x y / r.f.scale ∈ Icc 0.1 100 := by
    rw [area_eq]
    refine wheel ht ?_ ?_ ?_ (p.turn_bounds ht).1 (p.turn_bounds ht).2 p.speed
    · apply (abs_sub_le _ (o.xu (r.count b t) 0 / r.f.scale) _).trans
      rw [← sub_div]
      rodprobe r.h.ruler [id (d 0),r.scale_range,z.x]
    · rw [← sub_neg_eq_add]
      apply (abs_sub_le _ (sign r.σ * o.xu (r.count b t) 1) _).trans
      rw [← mul_sub,orient_abs,sub_neg_eq_add]
      rodprobe r.h.ruler [id (d 1),z.angular]
    · rw [← sub_add_cancel (x 1) (o.xu (r.count b t) 1),mul_add]
      rodprobe r.h.ruler [id (d 1),abs_sign r.σ,z.dark]
  change det2 x y ∈ _
  rw [← div_mul_cancel₀ (det2 x y) r.scale_pos.ne']
  rodprobe r.h.ruler [id a,r.scale_range]

/-! ## The second column -/

section
omit [ArcTheory] [ElemTheory]

theorem metric_det (ht : t ∈ r.f.runway) :
    (o.A (r.count b t)).det ∈ Icc 0.9 1.1 := by
  have d : |(o.A (r.count b t)).det - (1 : Mat2 K).det| ≤ 0.1 := by
    rodprobe r.h.ruler [p.A_size ht,(p.metric _ ht).1]
  rw [Matrix.det_one] at d
  rodprobe r.h.ruler [id d]

theorem foot_size : size (o.xv 0) ≤ 1 := by
  rw [size_vector_le_iff]
  intro i
  fin_cases i
  · change |o.xv 0 0| ≤ _
    rodprobe r.h.ruler [p.foot.1]
  · change |o.xv 0 1| ≤ _
    rodprobe r.h.ruler [p.foot.2]

omit [GenericTheory] p in
private theorem leaf_det (r : Rack) (o : Screen) (τ) :
    sign r.σ * (o.leaf τ).det =
      o.xu τ 0 * (sign r.σ * o.xv τ 1) - (sign r.σ * o.xu τ 1) * o.xv τ 0 := by
  simp [Screen.leaf,cols,Matrix.det_fin_two]
  kring +merge

omit [GenericTheory] in
theorem tiny (ht : t ∈ r.f.runway) : |o.xu (r.count b t) 0| ≤ r.f.m^989 := by
  rodprobe r.h.ruler [(p.bright t ht).radial,r.sinh_bound (r.h.runway_span ht),r.scale_range]

theorem launch_det : 1 ≤ |(o.leaf 0).det| := by
  have x := p.tiny (r.h.runway_hinge r.i)
  rw [count_hinge] at x
  rw [← orient_abs r.σ, leaf_det]
  have v : 0.2 ≤ K.cos r.i.hinge := by ktrigbox [abs_le.mp r.i.hinge_abs]
  rodprobe r.h.ruler [p.at_hinge.angular,id v,id x,p.foot,abs_sign r.σ]

end

-- Read off the launch momentum pairing using symmetry of leaf
-- momentum and smallness of width radial turn and lever angle.

theorem launch_pairing :
    |o.xu 0 ⬝ᵥ o.cov o.xv 0| ≤ r.f.m^988 := by
  have u : o.xu 0 ⬝ᵥ o.cov o.xv 0 = o.xv 0 ⬝ᵥ o.cov o.xu 0 := by
    have s₀ := p.symm.apply 1 0
    simpa [Screen.leaf,Screen.momenta,cols,Matrix.mul_apply,dotProduct,Fin.sum_univ_two] using s₀
  rw [u,dotProduct,Fin.sum_univ_two]
  have h := p.turn_bounds (r.h.runway_hinge r.i)
  simp only [count_hinge] at h
  have v : |o.cov o.xu 0 0| ≤ r.f.m^989 := by
    rw [← div_mul_cancel₀ (o.cov o.xu 0 0) r.scale_pos.ne',abs_mul,← orient_abs r.σ]
    rodprobe r.h.ruler [h.1,r.scale_range]
  rodprobe r.h.ruler [h.2,id v,p.foot,K.abs_sin_le_one (sign r.σ * b * r.i.hinge)]

omit [Request] [Design] [Block] [GenericTheory] [ElemTheory] [ArcTheory] p in
private theorem solve (o : Screen) {x : Vec2 K} (h : o.xv 0 ⬝ᵥ x = 0) :
    (o.leaf 0).det * x 0 = o.xv 0 1 * (o.xu 0 ⬝ᵥ x) ∧
    (o.leaf 0).det * x 1 = -(o.xv 0 0 * (o.xu 0 ⬝ᵥ x)) := by
  simp [Screen.leaf,cols,Matrix.det_fin_two,dotProduct,Fin.sum_univ_two] at h ⊢
  constructor <;> kring +merge [h]

theorem launch_cov : size (o.cov o.xv 0) ≤ r.f.m^987 := by
  rw [size_vector_le_iff]
  intro i
  refine (le_mul_of_one_le_left (abs_nonneg _) p.launch_det).trans ?_
  rw [← abs_mul]
  have z := solve o p.focus
  rcases (show i = 0 ∨ i = 1 from (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i) with rfl | rfl
  · rw [z.1]
    rodprobe r.h.ruler [p.foot.2,p.launch_pairing]
  · rw [z.2]
    rodprobe r.h.ruler [p.foot.1,p.launch_pairing]

theorem launch_dif : size (difZ o.xv 0 1) ≤ r.f.m^985 := by
  have h := r.h.runway_hinge r.i
  have c := p.correction h o.xv
  have s₀ := p.A_size h
  have d := p.metric_det h
  rw [count_hinge] at c s₀ d
  have v : size (o.A 0 *ᵥ difZ o.xv 0 1) ≤ r.f.m^986 := by
    apply (size_le_size_sub_add _ (o.cov o.xv 0)).trans
    rodprobe r.h.ruler [p.launch_cov,c (p.foot_size.trans (by karith))]
  have hd : (o.A 0).det ≠ 0 := by rodprobe r.h.ruler [id d]
  rw [← Matrix.one_mulVec (difZ o.xv 0 1),
    ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),← Matrix.mulVec_mulVec]
  rodprobe r.h.ruler [id d,id s₀,id v]

-- Propagate just as far as we need, using the oscillator from
-- launch and keeping the tiny angular order of magnitude.

theorem shape (ht : t ∈ r.f.runway) :
    o.xv (r.count b t) 0 ∈ Icc 0.5 25 ∧
    |o.xv (r.count b t) 1| ≤ r.f.m^984 := by
  let τ := r.count b t
  change o.xv τ 0 ∈ _ ∧ |o.xv τ 1| ≤ _
  have h : size (o.xv τ - osc (o.xv 0) (difZ o.xv 0 1) τ) ≤ r.f.m^993 :=
    (p.v _ ht).1.trans (by rodprobe r.h.ruler [p.launch_dif,p.foot_size])
  have x := size_vector_le_iff.mp h 0
  have z := size_vector_le_iff.mp h 1
  simp [osc] at x z
  have g : |τ| ≤ 3 := by
    unfold τ count
    rodprobe r.h.ruler [p.abs_speed,r.time_box ht,r.i.hinge_abs]
  have y : cosh τ ∈ Icc 0.9 30 ∧ |sinh τ| ≤ 30 := by ktrigbox [abs_le.mp g]
  constructor
  · rodprobe r.h.ruler [id x,id y,p.foot.1,size_vector_le_iff.mp p.launch_dif 0]
  · rodprobe r.h.ruler [id z,p.foot.2,size_vector_le_iff.mp p.launch_dif 1,
      K.abs_sin_le_one τ,K.abs_cos_le_one τ]

theorem area (ht : t ∈ r.f.runway) :
    r.f.m^1959 ≤ sign r.σ * (o.leaf (r.count b t)).det := by
  rw [leaf_det]
  rodprobe r.h.ruler [p.shape ht,(p.bright _ ht).dark,abs_sign r.σ,p.tiny ht]

theorem leaf_size (ht : t ∈ r.f.runway) :
    size (o.leaf (r.count b t)) ≤ 25 := by
  have m := size_vector_le_iff.mp ((p.bright _ ht).bound ht)
  rw [size_matrix_le_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Screen.leaf,cols] <;>
    rodprobe r.h.ruler [p.shape ht,m 0,m 1]

end Picture
end Rack

/-! ## From torque to a lens label

We will payment-test any of our shafts at an endpoint. In fact we
only need to combine a handful of estimates with the Shaft APIs. -/

namespace Rack
variable (r : Rack)

/-- Expenses besides screen estimates. -/
structure Ticket (x : Shaft) (t : K) : Prop where
  ready : ∃ h w, x.Ready h w t
  metric : (x.g t).det ∈ Icc (-1.1) (-0.9)
  jac : |(x.jac t).det| ∈ Icc (r.f.d^s 612) (r.f.d^s 612)⁻¹
  j : x.d.j x.ℓ 0 ∈ Icc 0.9 1.1
  basis : size x.lo ≤ (r.f.d^s 612)⁻¹
  det : r.f.d^s 612 ≤ |x.lo.det|
  tile : r.f.d^s 626 ≤ |x.tv|
  tilt : 1 ≤ |difZ x.f.tilt x.ℓ x.u|

structure Exposure (x : Shaft) (t : K) : Prop where
  gram : size (x.G t) ≤ 1e6
  symm : (x.G t).IsSymm
  det : r.f.m^5000 ≤ (x.G t).det
  diag : r.f.m^5000 ≤ x.G t 0 0
  torque : Chirp.numerator (x.G t) (difZ x.G t 1) ∈ Icc (r.f.m^5000) 1e6

/-- We verify endpoint claims under these pointwise estimates on
the whole prefix. (For positivity of ratio.) -/
structure Lit (x : Shaft) (t : K) : Prop where
  prefix_ok : ∀ y ∈ uIcc 0 t, r.Ticket x y ∧ r.Exposure x y

section
omit [Request] [Design] [Block]

-- Factor this identity to avoid comparing other entries
-- while reducing the projection.

theorem gram_top (g : Mat4 K) (v a : K4) :
    gram g v a 0 0 = Geod.bil g v v := rfl

theorem gram_change (g : Mat4 K) (v a b : K4) :
    gram g v a 0 0 = gram g v b 0 0 := (gram_top ..).trans (gram_top ..).symm

theorem det_mix (H A : Mat2 K) : (mix H A).det = H.det^2 * A.det := by
  rw [mix,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  kring

theorem mix_one (A : Mat2 K) : mix 1 A = A := by simp [mix]

theorem complete {A : Mat2 K} (symm : A.IsSymm) (H : Mat2 K) :
    A 0 0 * mix H A 0 0 = (A 0 0 * H 0 0 + A 0 1 * H 1 0)^2 + A.det * H 1 0 ^ 2 := by
  simp only [mix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.det_fin_two]
  kring +merge [symm.apply 0 1]

end

namespace Picture
variable [GenericTheory] [ElemTheory] [ArcTheory]
variable {r} {b : K} {o : Screen} (p : r.Picture b o)
include p

section
variable {t : K} (ht : t ∈ r.f.runway)
include ht

omit [ArcTheory] [ElemTheory] in
private theorem diag (symm : (o.A (r.count b t)).IsSymm) :
    let τ := r.count b t
    r.f.m^5000 ≤ 9 * mix (o.leaf τ) (o.A τ) 0 0 := by
  have d := size_matrix_le_iff.mp (p.metric _ ht).1 0 0
  simp only [Matrix.sub_apply,Matrix.one_apply_eq] at d
  have h : 0 < o.A (r.count b t) 0 0 := by rodprobe r.h.ruler [id d]
  dsimp only
  apply le_of_mul_le_mul_left _ h
  rw [mul_left_comm _ (9:K), complete symm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by karith))
  have u := (p.bright _ ht).dark
  simp only [Screen.leaf,cols,Matrix.of_apply,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [← sq_abs (o.xu _ 1), ← orient_abs r.σ]
  rodprobe r.h.ruler [id d,p.metric_det ht,id u]

-- This pays the physical shear numerator. Orientation matters:
-- the time change and leaf area carry matching sign.

private theorem spin (q : o.Torque (r.count b t))
    (w : o.weight (r.count b t,0) = 1/9)
    (s₀ : sign r.σ * o.pace (r.count b t) ∈ Icc 1 3) :
    let y := o.time (r.count b t)
    Chirp.numerator (o.G y) (difZ o.G y 1) ∈ Icc (r.f.m^5000) 1e6 := by
  have e := q.num 1
  simp only [mul_one,mix_one,w] at e
  have l τ : Geod.column (o.leaf τ) 0 = o.xu τ := by ext i; fin_cases i <;> rfl
  have m τ : Geod.column (o.momenta τ) 0 = o.cov o.xu τ := by ext i; fin_cases i <;> rfl
  rw [l,m] at e
  dsimp only
  have h : 0 < sign r.σ * ((1/9)^2 * o.pace (r.count b t)) := by
    rw [mul_left_comm]
    rodprobe r.h.ruler [s₀]
  have e' := congrArg (sign r.σ * ·) e
  rw [← mul_assoc,← mul_assoc _ (2*_),
      mul_left_comm (sign _) 2] at e'
  rw [(eq_div_iff h.ne').mpr ((mul_comm ..).trans e'),mul_left_comm _ _ (o.pace _)]
  rodprobe r.h.ruler [s₀,p.torque ht,p.area ht,p.leaf_size ht,abs_sign r.σ]
theorem expose (q : o.Torque (r.count b t))
    (f : o.Facts (r.count b t)) (w : o.weight (r.count b t,0) = 1/9)
    (s₀ : sign r.σ * o.pace (r.count b t) ∈ Icc 1 3) :
    r.Exposure o.toShaft (o.time (r.count b t)) := by
  have e : o.G (o.time (r.count b t)) =
      (9:K) • mix (o.leaf (r.count b t)) (o.A (r.count b t)) := by
    rw [f.leaf_gram,w,smul_smul,show (9:K)*(1/9) = 1 by karith, one_smul]
  refine ⟨?_,?_,?_,?_,p.spin ht q w s₀⟩
  · rw [e,mix]
    rodprobe r.h.ruler [p.leaf_size ht,p.A_size ht]
  · rw [e]
    unfold Matrix.IsSymm
    simp [mix,f.symm_a.eq,Matrix.mul_assoc]
  · rw [e, Matrix.det_smul,Fintype.card_fin,det_mix,← sq_abs (o.leaf _).det,
       ← orient_abs r.σ]
    rodprobe r.h.ruler [p.area ht,p.metric_det ht]
  · rw [e]
    exact p.diag ht f.symm_a

end
end Picture

namespace Lit
variable {r} {x : Shaft} {t : K} (h : r.Lit x t)
include h

theorem ticket : r.Ticket x t := (h.prefix_ok _ right_mem_uIcc).1

theorem exposure : r.Exposure x t := (h.prefix_ok _ right_mem_uIcc).2

theorem restrict {s} (hs : s ∈ uIcc 0 t) : r.Lit x s :=
  ⟨fun _ hy => h.prefix_ok _ (uIcc_subset_uIcc left_mem_uIcc hs hy)⟩

theorem jac_ne : (x.jac t).det ≠ 0 := abs_pos.mp ((pow_pos r.h.d_pos _).trans_le h.ticket.jac.1)

variable [ShaftAPI]

-- For the leaf : central ratio we choose the positive square
-- root: the determinants give nonvanishing on the prefix, and
-- the lifted coefficient takes the positive branch at launch.

theorem ratio : (x.G t).det = (x.b t)^2 * (x.C t).det := by
  obtain ⟨_,_,a⟩ := h.ticket.ready
  have e : (x.change t).det = x.b t := by simp [Shaft.change,Matrix.det_fin_two]
  rw [(a.law h.jac_ne).gram]
  change (mix _ _).det = _
  rw [det_mix,e]

theorem b_ne : x.b t ≠ 0 := by
  have g : (x.G t).det ≠ 0 := by rodprobe r.h.ruler [h.exposure.det]
  contrapose! g
  rw [h.ratio,g]; simp

theorem b_pos [IntegrationTheory] : 0 < x.b t := by
  obtain ⟨_,_,a⟩ := h.ticket.ready
  by_contra! n
  have l : LiftsOn x.b (uIcc 0 t) := (a.solves (fun _ hs => (h.restrict hs).jac_ne)).lifts.apply 1
  obtain ⟨y,hy,v⟩ := intermediate_valueZ l (y := 0) (by
    rw [a.initial.b_zero]
    exact mem_uIcc_of_ge n zero_le_one)
  exact (h.restrict hy).b_ne v

variable [GenericTheory] [LensTheory]

omit [ShaftAPI] in
theorem central :
    (x.C t).det ∈ Icc (r.f.d^s 612.1) (r.f.d^s 612.1)⁻¹ := by
  have y := h.ticket
  obtain ⟨_,_,a⟩ := y.ready
  have e := a.volume.det
  have n : (x.d.j x.ℓ 0)^2 ≠ 0 := by rodprobe r.h.ruler [y.j]
  rw [← neg_eq_iff_eq_neg, mul_comm _ (x.C t).det, eq_comm, ← eq_div_iff n] at e
  rw [e, ← sq_abs (x.jac t).det, ← sq_abs x.lo.det]
  rodprobe r.h.ruler [y.jac,y.j,y.metric,y.det,y.basis]

theorem bounds [IntegrationTheory] :
    x.b t ∈ Icc (r.f.d^s 612.2) (r.f.d^s 612.2)⁻¹ := by
  have n : (x.C t).det ≠ 0 := by rodprobe r.h.ruler [h.central]
  have e : (x.b t)^2 = (x.G t).det / (x.C t).det := (eq_div_iff n).mpr h.ratio.symm
  constructor
  · apply le_of_sq_le_sq _ h.b_pos.le
    rw [e]
    rodprobe r.h.ruler [h.central,h.exposure.det]
  · apply le_of_sq_le_sq _ (by rodprobe r.h.ruler)
    rw [e]
    rodprobe r.h.ruler [h.central,h.exposure.gram]

omit [ShaftAPI] in
theorem square :
    r.f.d^s 627 ≤ Geod.bil (x.g t)⁻¹ (x.grad t) (x.grad t) := by
  obtain ⟨_,_,a⟩ := h.ticket.ready
  have g : x.C t 0 0 = x.G t 0 0 := gram_change _ _ _ _
  rw [a.volume.norm h.jac_ne, ← sq_abs x.tv, g]
  rodprobe r.h.ruler [h.ticket.tile,h.central,h.exposure.diag]

end Lit

section
omit [Request] [Design] [Block]

-- Single-entry bound of dual norm.

theorem dual_bound {A : Mat2 K} (hs : A.IsSymm) (hd : 0 < A.det) (z : Vec2 K) :
    z 0 ^ 2 ≤ A 0 0 * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := by
  let y := A⁻¹ *ᵥ z
  have e : z = A *ᵥ y := by
    unfold y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne'),
        Matrix.one_mulVec]
  change _ ≤ A 0 0 * (z ⬝ᵥ y)
  rw [e]
  have m :
      A 0 0 * ((A *ᵥ y) ⬝ᵥ y) =
      ((A *ᵥ y) 0)^2 + A.det * (y 1)^2 := by
    simp only [dotProduct,Matrix.mulVec, Fin.sum_univ_two, Matrix.det_fin_two]
    kring +merge [hs.apply 1 0]
  rw [m]
  exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))

end

namespace Lit
variable [GenericTheory] [ShaftAPI] [LensTheory] [IntegrationTheory]
variable {r} {x : Shaft} {t : K} (h : r.Lit x t)
include h

-- We only have to pay via one component of the gap, coming
-- from the tilt derivative in aperture.

theorem separated : r.f.d^s 627 * 2 ≤ Geod.bil (x.g t) (x.M t) (x.M t) := by
  obtain ⟨_,_,a⟩ := h.ticket.ready
  have u : 1 ≤ |x.gap 0| := by
    change 1 ≤ |x.twist / x.tv|
    rw [a.initial.twist,mul_div_cancel_right₀ _ a.axes.tv_ne]
    exact h.ticket.tilt
  have y := h.exposure
  have det : 0 < (x.G t).det := by rodprobe r.h.ruler [y.det]
  have diag : 0 < x.G t 0 0 := by rodprobe r.h.ruler [y.diag]
  rw [a.separation h.jac_ne h.b_ne]
  apply le_of_mul_le_mul_left _ diag
  rw [mul_left_comm _ (_^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (dual_bound y.symm det _) (sq_nonneg _))
  rw [← sq_abs (x.gap 0)]
  rodprobe r.h.ruler [y.gram,h.bounds,u]

end Lit

/-! ### Paint-budget arithmetic

Fix the chirp scales here. The mass scale is smaller than pitch,
so gain will be small (as well as not too small). Both absolutely
overwhelm any cost from the endpoint Grams and spin.

We also have to price covariantly transformed optical quantities.
All this works on pointwise bounds; we don't need differentiated
bounds on the frame-change functions. -/

variable [GenericTheory]

abbrev mass := r.f.d^s 614
abbrev pitch := r.f.d^s 613

theorem pays {b : ℝ} (hb : r.base ≤ b) {A : Mat2 K}
    (h : size A ≤ (r.f.d^s 626.6)⁻¹) : Price (-b) A :=
  price_size.mp ((((r.d_low 626.6).inv).of_le (size_nonneg _) h).mono (neg_le_neg hb))

namespace Lit
open scoped Ultra.Auction
variable {r} {x : Shaft} {t : K} (h : r.Lit x t)
include h

theorem charge :
    x.charge 1 r.mass t ∈ Icc (r.f.d^s 614.1) (r.f.d^s 613.9) := by
  rw [Shaft.charge,Shaft.F,mix_one,mass]
  rodprobe r.h.ruler [h.exposure.det,h.exposure.diag,h.exposure.gram]

theorem tilt : x.tilt 1 r.pitch t ∈ Icc (-1) 1 := by
  rw [Shaft.tilt,Shaft.F,mix_one,Chirp.shear,pitch]
  rodprobe r.h.ruler [h.exposure.diag,h.exposure.gram]

theorem rate :
    x.rate 1 r.pitch t ∈ Icc (r.f.d^s 613.1) (r.f.d^s 612.9) := by
  rw [Shaft.rate,Shaft.F,mix_one,mix_one,pitch]
  rodprobe r.h.ruler [h.exposure.diag,h.exposure.gram,h.exposure.torque]

theorem gain : x.gain 1 r.mass r.pitch t ∈ Icc (r.f.d^s 615) 1 := by
  rw [Shaft.gain]
  rodprobe r.h.ruler [h.rate,h.charge]

theorem lo_inv : size x.lo⁻¹ ≤ (r.f.d^s 612.1)⁻¹ := by
  rodprobe r.h.ruler [h.ticket.basis,h.ticket.det]

theorem gamma : size (x.gamma t) ≤ (r.f.d^s 612.2)⁻¹ := by
  unfold Shaft.gamma mix
  rodprobe r.h.ruler [h.lo_inv,h.exposure.gram]

theorem gamma_det : r.f.d^s 612.2 ≤ (x.gamma t).det := by
  rw [Shaft.gamma,det_mix,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_pow,← sq_abs]
  rodprobe r.h.ruler [h.ticket.det,h.ticket.basis,h.exposure.det]

theorem q : size (Chirp.q x.lo r.mass) ≤ (r.f.d^s 626.6)⁻¹ := by
  have s₀ : size (!![0,0; 0,r.mass]) ≤ 1 := by
    rw [size_matrix_le_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> rodprobe (unfold := [mass]) r.h.ruler
  unfold Chirp.q mix
  rodprobe r.h.ruler [id s₀,h.lo_inv]

theorem p : size (Chirp.p x.lo r.mass r.pitch) ≤ (r.f.d^s 626.6)⁻¹ := by
  have s₀ : size (!![0,-r.mass*r.pitch/2; -r.mass*r.pitch/2,0]) ≤ 1 := by
    rw [size_matrix_le_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      rodprobe (unfold := [mass,pitch]) r.h.ruler
  unfold Chirp.p mix
  rodprobe r.h.ruler [id s₀,h.lo_inv]

open Lens Stave
variable [ShaftAPI] [IntegrationTheory] [LensTheory]

theorem label {b : ℝ} {k : Gear} {o : Shot K}
    (hq : o.q x.ℓ = Chirp.q x.lo r.mass)
    (hp : o.p x.ℓ = Chirp.p x.lo r.mass r.pitch)
    (hb : r.base ≤ b) (hk : r.base ≤ k.η) (hc : r.base ≤ k.cost)
    (ho : o.port ≤ r.f.port) :
    x.Label 1 r.mass r.pitch b k o t where
  q := by rw [mul_one,hq]
  p := by rw [mul_one,hp]
  pos := pow_pos r.h.d_pos _
  det := by rw [Shaft.F,mix_one]; rodprobe r.h.ruler [h.exposure.det]
  diag := by rw [Shaft.F,mix_one]; rodprobe r.h.ruler [h.exposure.diag]
  core_low := (r.floor (by rodprobe r.h.ruler [h.ticket.jac])).mono hb
  opt_low := (r.floor (by rodprobe r.h.ruler [h.ticket.j])).mono hb
  ratio_lower := by rodprobe (unfold := [Forge.port]) r.h.ruler [ho,h.bounds]
  ratio_upper := by rodprobe (unfold := [Forge.port]) r.h.ruler [ho,h.bounds]
  screen := r.pays (le_min hk hb) (by rodprobe r.h.ruler [h.gamma])
  screen_inv := r.pays (le_min hk hb) (by rodprobe r.h.ruler [h.gamma_det,h.gamma])
  price_q := by rw [hq]; exact r.pays hb h.q
  price_p := by rw [hp]; exact r.pays hb h.p
  charge_low := (r.floor (by rodprobe r.h.ruler [h.charge])).mono hb
  tilt := h.tilt
  rate_pos := by rodprobe r.h.ruler [h.rate]
  rate_low := (r.floor (by rodprobe r.h.ruler [h.rate])).mono hb
  gain := flat (by rodprobe r.h.ruler [h.gain])
  gain_low := (r.floor (by rodprobe r.h.ruler [h.gain])).mono hc

attribute [local price_def] Forge.fee

/-- All the estimates needed for lens calibration, given a shaft
lit along the prefix. -/
theorem optics {q p}
    (hq : q x.ℓ = Chirp.q x.lo r.mass)
    (hp : p x.ℓ = Chirp.p x.lo r.mass r.pitch) :
    r.f.Optics ⟨x.d,x.f,q,p⟩ r.dw (x.ℓ,t) where
  square := h.square
  calibrated {k b w o} token qeq peq hb hk hc ho := by
    change Token w o x.d x.f _ at token
    change q = _ at qeq
    change p = _ at peq
    obtain ⟨_,_,a⟩ := h.ticket.ready
    have m : x.Marked w o t := ⟨token,a.basis⟩
    have n : r.base ≤ Forge.fee r.dw 627 := by price [r.h.now]
    subst q p
    refine ⟨m.center (h.label hq hp (n.trans hb) (n.trans hk) (n.trans hc) ho),?_⟩
    have v : o.chart.pos (x.ℓ,t) = x.d.Z (x.ℓ,t) :=
      let ⟨_,u⟩ := mem_nhdsZ.mp token.pos
      u mem_disc_self
    rw [Shot.separation,token.facts.mismatch,token.g,v]
    exact (le_div_iff₀ (by karith)).mpr h.separated

end Lit
end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorTNewtonIncline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ModelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Torque test on the half-circuits

Check the strict inequalities on the circle by elementary estimates,
then pass to near-circle data, assuming certain one-sided bounds on
force corrections. The corrections at the endpoints need not be small
in absolute value.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Ultra

open Glide Glide.Test.Torque

/-! ## Elementary estimates -/

namespace Reference

def C (t : ℝ) := Real.cos (√2 * t)
def S (t : ℝ) := Real.sin (√2 * t) / √2
def X (t : ℝ) := S t + 1/5
def Z (t : ℝ) := C t + (-2/5-t)/5
def A (t : ℝ) := C t + (2/5+t) * S t
def moment (t : ℝ) :=
  -(S t ^ 2 + S t / 5 + ((8/100) + t/5) * C t - ((8/100) + t/5)^2)

lemma S_neg (t : ℝ) : S (-t) = -S t := by simp [S, neg_div]
lemma C_neg (t : ℝ) : C (-t) = C t := by simp [C]

lemma sq (t : ℝ) : C t ^ 2 + 2 * S t ^ 2 = 1 := by
  rw [C,S,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rarith [Real.sin_sq_add_cos_sq (√2 * t)]

private lemma p : (314159/100000) ≤ π := by linarith [Real.pi_gt_d20]
private lemma q : π ≤ (314160/100000) := by linarith [Real.pi_lt_d20]

private lemma root : (141421/100000) ≤ √2 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

private lemma top : √2 ≤ (141422/100000) := by
  rw [Real.sqrt_le_iff]
  norm_num

lemma edgeC : -(61/100) ≤ C (π/2) ∧ C (π/2) ≤ -(603/1000) := by
  set y := √2 * (π/2) - π/2
  have h₁ : (6506/10000) ≤ y := by
    unfold y
    rarith [p,root,p*root]
  have h₂ : y ≤ (6507/10000) := by
    unfold y
    rarith [p,q,top,top*p]
  have h₀ : 0 ≤ y := by rarith [h₁]
  have hc : y ^ 3 ≤ (276/1000) := by
    rarith [pow_le_pow_left₀ h₀ h₂ 3]
  have hd : (275/1000) ≤ y ^ 3 := by
    rarith [pow_le_pow_left₀ (by norm_num) h₁ 3]
  have he : y ^ 5 ≤ (117/1000) := by
    rarith [pow_le_pow_left₀ h₀ h₂ 5]
  have hb := abs_le.mp (Real.sin_bound (x := y) (by rw [abs_of_nonneg h₀]; rarith [h₂]))
  rw [abs_of_nonneg h₀] at hb
  rw [C, show √2 * (π/2) = y + π/2 by unfold y; rarith, Real.cos_add_pi_div_two]
  constructor <;> rarith [hb.1,hb.2,hc,hd,he,h₁,h₂]

variable {t : ℝ}

private lemma Sin (ht : 0 ≤ t) (ht' : t ≤ π/2) : 0 ≤ S t :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rarith [top * ht, ht', p])) (by positivity)

private lemma low (ht : 0 ≤ t) (hu : t ≤ (63/100)) :
    (86/100)*t ≤ S t := by
  set x := √2*t
  have h : 0 ≤ x := by unfold x; positivity
  have a : x ≤ (892/1000) := by unfold x; rarith [top * ht, hu]
  have hb := (abs_le.mp (Real.sin_bound (x := x) (by rw [abs_of_nonneg h]; rarith [a]))).1
  rw [abs_of_nonneg h] at hb
  suffices (86/100)*x ≤ Real.sin x by
    apply (le_div_iff₀ (by positivity : 0 < √2)).mpr
    unfold x at this
    rarith [this]
  rarith [hb, h, pow_le_pow_left₀ h a 2 * h, pow_le_pow_left₀ h a 4 * h]

private def Win (t : ℝ) : Prop := 1/100 < A t ∧ moment t < -(1/100)

private lemma small (ht : 0 ≤ t) (hu : t ≤ (63/100)) : Win t ∧ Win (-t) := by
  have hs := low ht hu
  have hk : 0 ≤ S t := by rarith [hs,ht]
  have hm : S t ≤ t := (div_le_iff₀ (by positivity : 0 < √2)).mpr
    ((Real.sin_le (by positivity)).trans (mul_comm ..).le)
  have hc : 1 - t^2 ≤ C t := by
    unfold C
    rarith [Real.one_sub_sq_div_two_le_cos (x := √2*t),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2) * t^2]
  have hd : (6/10) ≤ C t := by rarith [hc, hu*ht, hu]
  have he : C t ≤ 1 := Real.cos_le_one _
  unfold Win A moment
  rw [C_neg,S_neg]
  refine ⟨⟨?_,?_⟩, ?_,?_⟩
  · rarith [hd,hk,ht*hk]
  · rarith [hd,hk,ht*hd,hk*hk,ht*hu,ht]
  · rarith [hd,hm,hu,hk*ht]
  · rarith [hs*hk,hs*ht,hm,hc,he*ht, sq_nonneg (t-(3/10)),ht*ht,ht]

private lemma middle (ht : (63/100) ≤ t) (ha : √2 * t ≤ π/2) :
    Win t ∧ Win (-t) := by
  have ht₀ : 0 ≤ t := by rarith [ht]
  have hu : t ≤ (112/100) := by rarith [root*ht₀,ha,q]
  have hs : (54/100) ≤ S t := by
    have hl := low (by norm_num) le_rfl
    refine le_trans (by rarith [hl] : (54/100) ≤ S (63/100)) ?_
    exact div_le_div_of_nonneg_right
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by rarith [p,root]) ha
        (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)
  have hc : 0 ≤ C t := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by rarith [p,ht₀,root*ht₀]) ha
  have hd : C t ≤ 1 := Real.cos_le_one _
  unfold Win A moment
  rw [C_neg,S_neg]
  refine ⟨⟨?_,?_⟩, ?_,?_⟩
  · rarith [hc,hs,ht,hs*ht]
  · rarith [hc,hs,hc*ht₀,hs*hs,ht₀*hu,hu]
  · rarith [hc,hs,ht,hs*ht]
  · rarith [hs,hs*hs,ht*hu,hu,hd*ht,hd]

private lemma outer_s (hs : 0 ≤ S t) (hc : -(61/100) ≤ C t) (hd : C t ≤ 0) :
    (559/1000) ≤ S t := by
  apply (sq_le_sq₀ (by norm_num) hs).mp
  rarith [sq t,hc,hc*hd]

private lemma outer (ht : 0 ≤ t) (hp : t ≤ π/2) (ha : π/2 ≤ √2 * t) :
    Win t ∧ Win (-t) := by
  have hu : t ≤ (1571/1000) := by rarith [hp,q]
  have hl : (111/100) ≤ t := by rarith [ha,p,top*ht]
  have hb : π/2 - √2*t ≤ C t := by
    have h := Real.sin_le (sub_nonneg.mpr ha)
    rw [Real.sin_sub_pi_div_two] at h
    unfold C
    rarith [h]
  have hc : -(61/100) ≤ C t := edgeC.1.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rarith [p,q,top*p,top])
      (mul_le_mul_of_nonneg_left hp (by positivity)))
  have hd : C t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le ha (by rarith [p,hu,top*ht])
  have hs := outer_s (Sin ht hp) hc hd
  unfold Win A moment
  rw [C_neg,S_neg]
  refine ⟨⟨?_,?_⟩, ?_,?_⟩
  · rarith [hc,hs,hs*ht,hl]
  · rarith [hs,hs*hs,hc,hc*ht,hu,hu*ht]
  · rarith [hb,p,top*ht,hc,hs,hs*hl]
  · rarith [hs,hs*hs,hd,hd*hl,hu,hu*ht]

lemma strict (ht : |t| ≤ π/2) : 1/100 < A t ∧ moment t < -(1/100) := by
  have h {t} (ht : 0 ≤ t) (hu : t ≤ π/2) : Win t ∧ Win (-t) := by
    rcases le_total t (63/100) with he|he
    · exact small ht he
    rcases le_total (√2*t) (π/2) with ha|ha
    · exact middle he ha
    · exact outer ht hu ha
  rcases le_total 0 t with he|he
  · exact (h he ((le_abs_self t).trans ht)).1
  · simpa [Win] using (h (neg_nonneg.mpr he) ((neg_le_abs t).trans ht)).2

private lemma edgeS : (559/1000) ≤ S (π/2) ∧ S (π/2) ≤ (565/1000) := by
  obtain ⟨hc,hd⟩ := edgeC
  have hs := Sin (by positivity) le_rfl
  refine ⟨outer_s hs hc (by rarith [hd]), (sq_le_sq₀ hs (by norm_num)).mp ?_⟩
  rarith [sq (π/2),hd,hd*hd]

lemma right : 0 ≤ X (π/2) ∧ X (π/2) ≤ -Z (π/2) := by
  unfold X Z
  constructor <;> rarith [edgeS.1,edgeS.2,edgeC.2,p]

lemma left : X (-(π/2)) ≤ 0 ∧ Z (-(π/2)) ≤ X (-(π/2)) := by
  unfold X Z
  rw [C_neg,S_neg]
  constructor <;> rarith [edgeS.1,edgeS.2,edgeC.2,q]

end Reference

/-! ## Radial and axial components -/

namespace Request

abbrev ψ (o : Request) := o.model.ψ
abbrev W (o : Request) := o.model.W

namespace Active

variable {o : Request} (a : o.Active) (hc : o.model.Calculus)
variable (c : ℝ)

include a hc

omit a in
lemma wave (s : ℝ) :
    Tan s (fun u => o.ψ u - o.ψ c) (o.ψ s - o.ψ c) (1 / o.ρ s^2) := by
  refine ⟨rfl, HasDerivAt.sub_const _ ?_⟩
  rw [show 1 / o.ρ s^2 = deriv o.model.ψ s from (hc.ψ_deriv s).symm]
  exact (hc.ψ_smooth.differentiable (by norm_num) s).hasDerivAt

lemma radius (s : ℝ) : HasDerivAt (radial o.model c)
    (o.ρ c * (deriv o.ρ s * Real.sin (o.ψ s - o.ψ c) + Real.cos (o.ψ s - o.ψ c) / o.ρ s)) s := by
  refine (((tan_smooth a.ρ_reg.smooth s).lmul (o.ρ c)).mul (wave hc c s).sin).deriv.congr_deriv ?_
  have h := (a.ρ_pos s).ne'
  field_simp

lemma radius_tan (s : ℝ) : Tan s (radial o.model c) (radial o.model c s)
    (deriv (radial o.model c) s) :=
  ⟨rfl, by rw [(a.radius hc c s).deriv]; exact a.radius hc c s⟩

lemma radius_two (s : ℝ) : Tan s (deriv (radial o.model c))
    (deriv (radial o.model c) s) (-o.model.k s * radial o.model c s) := by
  have h := (a.ρ_pos s).ne'
  have hr := D2.smooth a.ρ_reg.smooth s
  have hd := wave hc c s
  have ht := ((((hr.next.mul hd.sin).add (hd.cos.div hr.tan h)).lmul (o.ρ c)).eq
    fun u => (a.radius hc c u).deriv.symm)
  refine ht.as_eq ht.value.symm ?_
  change _ = -o.model.k s * (o.ρ c * o.ρ s * Real.sin (o.ψ s - o.ψ c))
  rw [eq_sub_of_add_eq (a.width s)]
  field_simp
  rarith

lemma axis (s : ℝ) : Tan s (axial o.model c) (axial o.model c s)
    (-o.model.f s * radial o.model c s) := by
  have h := D2.smooth a.ξ_reg.smooth s
  refine ((h.tan.mul (a.radius_two hc c s)).sub (h.next.mul (a.radius_tan hc c s))).change ?_
  rw [eq_sub_of_add_eq (a.center s)]
  rarith

lemma dx (s : ℝ) :
    deriv (x o.model c) s = deriv (radial o.model c) s + deriv o.ξ s / 5 :=
  ((a.radius_tan hc c s).deriv.add
    ((tan_smooth a.ξ_reg.smooth s).deriv.div_const 5)).deriv

omit a in
lemma longitudinal (s : ℝ) : HasDerivAt (shift o.model c)
    (1/o.A s^2 - o.model.f s * o.ξ s) s := by
  have h := (hc.W_smooth.differentiable (by norm_num) s).hasDerivAt
  rw [hc.W_deriv] at h
  exact (h.const_add _).sub_const _

lemma dz (s : ℝ) :
    deriv (z o.model c) s =
      o.r s * z o.model c s - o.b s * x o.model c s + 1 / o.A s / 5 := by
  have hy := (a.axis hc c s).deriv.add ((longitudinal hc c s).div_const 5)
  refine ((a.tan_A s).deriv.mul hy).deriv.trans ?_
  change o.r s * o.A s * y o.model c s +
    o.A s * (-(o.A s * o.b s / o.A s^2) * radial o.model c s +
      (1/o.A s^2 - o.A s * o.b s / o.A s^2 * o.ξ s)/5) =
    o.r s * (o.A s * y o.model c s) - o.b s * (radial o.model c s + o.ξ s/5) + _
  have h := (a.A_pos s).ne'
  field_simp
  rarith

end Active
end Request

/-! ## Regularity and clocks -/

private lemma extend_real {f : ℝ → ℝ} {k : ℝ} (h : Function.Odd f)
    (he : ∀ (s : ℝ) (m : ℤ), f (s+m*(2*π)) = f s + m*k) (s : ℝ) :
    f s = 2 * f π - f (2*π-s) := by
  have h₁ := he (-π) 1
  have h₂ := he (-s) 1
  rw [Int.cast_one, show -π+1*(2*π) = π by rarith, h] at h₁
  rw [Int.cast_one, show -s+1*(2*π) = 2*π-s by rarith, h] at h₂
  rarith [h₁,h₂]

private lemma extend_limit {f : Hy (ℝ → ℝ)} {k : ℝ}
    (hm : ∀ {s : Hy Arc} {θ : Arc}, s ⇝₀ θ → f s ⇝₀ k * θ)
    (he : Ev (∀ s, f s = 2 * f π - f (2*π-s)))
    {s : Hy ℝ} {θ : ℝ} (hs : s ⇝₀ θ) (hu : Ev (s ∈ Icc 0 (2*π))) :
    f s ⇝₀ k * θ := by
  have half_step {s : Hy ℝ} {θ : ℝ} (hs : s ⇝₀ θ) (hu : Ev (s ∈ half)) :
      f s ⇝₀ k * θ := by
    obtain ⟨u,eu⟩ := ev_exists.mp
      (show Ev (∃ u : Arc, (u:ℝ) = s) from hu.mono fun h => ⟨⟨_,h⟩,rfl⟩)
    obtain ⟨φ,hφ⟩ := exists_near_of_compactSpace u
    obtain rfl := (hφ.map_nhds continuous_subtype_val.continuousAt).eq_of_eq hs eu
    exact (hm hφ).congr (eu.mono fun h => congrArg _ h)
  rcases ev_or.mp (show Ev (s ≤ π ∨ π ≤ s) from .of_forall (le_total _ _)) with h|h
  · exact half_step hs ((hu.and h).mono fun e => ⟨e.1.1,e.2⟩)
  · have ht : Ev (2*π-s ∈ half) :=
      (hu.and h).mono fun e => ⟨by rarith [e.1.2], by rarith [e.2]⟩
    have hπ : f π ⇝₀ k * π := hm (.const finish)
    exact ((((Near.const 2).mul hπ).sub (half_step ((Near.const _).sub hs) ht)).qto
      (by rarith)).congr (he.mono fun e => (e _).symm)

variable {o : Hy Request} {t s : Hy ℝ} {θ : ℝ}

namespace Profile

variable (hp : Profile o t)
include hp

lemma valid : Ev o.model.Valid := by
  have hv : Ev (∀ s, 0 < (o.X s).v) := by
    refine ev_forall.mpr fun s => ?_
    obtain ⟨θ,hs⟩ := direction s
    exact (hp.v hs).tends.ev_pos zero_lt_one
  exact (hp.active.and hv).mono fun e => e.1.valid e.2

lemma calculus [J.ModelTheory] : Ev o.model.Calculus :=
  hp.valid.mono J.ModelTheory.calculus

lemma angle_limit : angle o.trace ⇝₀ angle circle :=
  hp.track.map_nhds circle_safe.angle_cd.continuousAt

lemma lag_limit {u : Hy Arc} {φ : Arc} (h : u ⇝₀ φ) :
    lag o.par o.trace u ⇝₀ (φ : ℝ) :=
  (hp.delay.trail_at h).qto (circle_lag _)

variable [J.ModelTheory]

lemma psi (hs : s ⇝₀ θ) (hu : Ev (s ∈ Icc 0 (2*π))) :
    o.model.ψ s ⇝₀ √2 * θ :=
  extend_limit (fun h => ((hp.angle_limit.trail_at h).qto (circle_angle _)).congr
    (hp.active.mono fun a => (a.psi_half _).symm))
    (hp.calculus.mono fun hc => extend_real hc.ψ_odd hc.ψ_quasi) hs hu

lemma W (hs : s ⇝₀ θ) (hu : Ev (s ∈ Icc 0 (2*π))) :
    o.model.W s ⇝₀ -θ :=
  (extend_limit (fun h => (hp.ell.tends.neg.mul (hp.lag_limit h)).congr
    (hp.active.mono fun a => (a.W_half _).symm))
    (hp.calculus.mono fun hc => extend_real hc.W_odd hc.W_quasi) hs hu).qto (neg_one_mul _)

end Profile

/-! ## One-sided corrections

At a limiting angle, suppose r,b have limits R,B. Off crossings we
have R=0 and B=2. At the crossings it suffices that B≤2 and R is
nonnegative on approach from the left and nonpositive from the right.
-/

def Pressure (o : Hy Request) (s : Hy ℝ) (θ : ℝ) :=
  ∃ R B, o.r s ⇝₀ R ∧ o.b s ⇝₀ B ∧
    B ≤ 2 ∧ (Ev (s ≤ θ) → 0 ≤ R) ∧ (Ev (θ ≤ s) → R ≤ 0)

def EdgePressure (o : Hy Request) :=
  ∀ {s : Hy ℝ} (j : Fin 2), s ⇝₀ ((edge j : ℝ)) → Pressure o s (edge j)

lemma Outlook.press {θ : ℝ} (h : Outlook o t o.world θ)
    (hs : s ⇝₀ θ) : Pressure o s θ :=
  ⟨0,2,(h.r hs.zxCis).tends, h.b hs.zxCis, le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩

lemma Turn.r {o : Request} {s u : ℝ} (h : Turn s u) (a : o.Active) :
    o.r s = o.r u :=
  congrArg o.par.r (h.keep a.per)

lemma Turn.b {o : Request} {s u : ℝ} (h : Turn s u) (a : o.Active) :
    o.b s = o.b u :=
  congrArg o.par.b (h.keep a.per)

lemma Example.press (h : Example o t) (he : EdgePressure o)
    (hs : s ⇝₀ θ) : Pressure o s θ := by
  by_cases hn : Real.sin θ = 0
  · obtain ⟨j,n,rfl⟩ := edge_class hn
    let u : Hy ℝ := s - n * (2*π)
    have hu : u ⇝₀ (edge j : ℝ) :=
      (hs.sub (.const _)).qto (add_sub_cancel_right ..)
    obtain ⟨R,B,hr,hb,h₂,hl,hg⟩ := he j hu
    have ht : ∀ [UIdx], Turn u s := by intro; exact .symm ⟨n,(sub_add_cancel ..).symm⟩
    exact ⟨R,B,hr.congr (h.active.mono fun a => ht.r a),
      hb.congr (h.active.mono fun a => ht.b a), h₂,
      fun e => hl (e.mono fun e => sub_le_iff_le_add.mpr e),
      fun e => hg (e.mono fun e => le_sub_iff_add_le.mpr e)⟩
  · exact (h.regular hn).press hs

structure Sample (o : Hy Request) (s : Hy ℝ) (R B : ℝ) : Prop where
  rate : o.r s ⇝₀ R
  bend : o.b s ⇝₀ B

lemma Example.sample (h : Example o t) (he : EdgePressure o)
    (s : Hy ℝ) : ∃ R B, Sample o s R B := by
  obtain ⟨_,_,hu,ht⟩ := sector s
  obtain ⟨R,B,hr,hb,-⟩ := h.press he hu
  exact ⟨R,B,
    hr.congr ((ht.and h.active).mono fun e => e.1.symm.r e.2),
    hb.congr ((ht.and h.active).mono fun e => e.1.symm.b e.2)⟩

namespace Profile
variable (hp : Profile o t)
include hp

lemma riseA (s : Hy ℝ) : o.A s ⇝₀ 1 := by
  obtain ⟨_,h⟩ := direction s
  exact hp.A h

lemma riseρ (s : Hy ℝ) : o.ρ s ⇝₀ r₀ := by
  obtain ⟨_,h⟩ := direction s
  exact hp.width h

lemma riseξ (s : Hy ℝ) : o.ξ s ⇝₀ 1 := by
  obtain ⟨_,h⟩ := direction s
  exact hp.center h

end Profile

namespace Sample

variable {R B : ℝ}
variable (h : Sample o s R B) (hp : Profile o t)
include h hp

lemma riseB : o.B s ⇝₀ B :=
  ((hp.riseA s).mul h.bend).qto (one_mul _)

lemma dA : deriv o.A s ⇝₀ R :=
  ((h.rate.mul (hp.riseA s)).qto (mul_one _)).congr
    (hp.active.mono fun a => (a.tan_A s).deriv.deriv.symm)

lemma dρ : deriv o.ρ s ⇝₀ -R*r₀ := by
  obtain ⟨_,hs⟩ := direction s
  have hm := hp.M hs
  refine (((((Near.const r₀).mul (hp.pu hs).tends).sub
    ((h.rate.mul hm).mul (hp.width hs))).div hm one_ne_zero).qto (by simp)).congr
      (hp.active.mono fun a => ?_)
  exact (div_eq_iff (a.M_pos s).ne').mpr (by rarith [a.dρ s])

lemma dξ : deriv o.ξ s ⇝₀ -R := by
  obtain ⟨_,hs⟩ := direction s
  have hm := hp.M hs
  refine ((((hp.pv hs).tends.sub ((h.rate.mul hm).mul (hp.center hs))).div
    hm one_ne_zero).qto (by simp)).congr (hp.active.mono fun a => ?_)
  exact (div_eq_iff (a.M_pos s).ne').mpr (by rarith [a.dξ s])

end Sample

/-! ## Applying the sign stability criterion -/

private lemma finite_against {x : Hy ℝ} {y : ℝ}
    (hx : x ⇝₀ y) {n : Hy ℕ} (hn : Near atTop n) : Ev (|x| ≤ n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt |y|
  exact ((hx.norm.ev_lt (.const _) hk).and (near_atTop.mp hn k)).mono
    fun h => h.1.le.trans (by exact_mod_cast h.2)

private lemma gap_test {x : Hy ℝ} {y : ℝ}
    (hx : x ⇝₀ y) {ε : ℝ} (he : 0 < ε) : Ev (|y - x| ≤ ε) :=
  (((Near.const y).sub hx).norm.ev_lt (.const ε) (by simpa)).mono fun h => h.le

private lemma off_angle {ε : ℝ} (he : 0 < ε)
    (hs : Ev (ε ≤ s ∧ s ≤ π - ε ∨ π + ε ≤ s ∧ s ≤ 2*π - ε)) :
    ∃ θ, s ⇝₀ θ ∧ Real.sin θ ≠ 0 := by
  rcases ev_or.mp hs with h|h
  · obtain ⟨θ,hθ,ht⟩ := isCompact_Icc.exists_near (x := s) (s := Icc (ε) (π-ε)) h
    exact ⟨_,ht,(Real.sin_pos_of_pos_of_lt_pi (he.trans_le hθ.1)
      (hθ.2.trans_lt (by rarith [he]))).ne'⟩
  · obtain ⟨θ,hθ,ht⟩ := isCompact_Icc.exists_near (x := s) (s := Icc (π+ε) (2*π-ε)) h
    have e : 0 < Real.sin (θ-π) := Real.sin_pos_of_pos_of_lt_pi
      (by rarith [he,hθ.1]) (by rarith [he,hθ.2])
    rw [Real.sin_sub_pi, neg_pos] at e
    exact ⟨_,ht,e.ne⟩

namespace Example
variable (h : Example o t)
include h

lemma bound (he : EdgePressure o) : ∃ M, Ev (o.model.Bound M) := by
  by_contra! hn
  obtain ⟨n,hN,hn⟩ := overspill (fun m => ¬o.model.Bound m)
    (fun _ => ev_not.mpr (hn _))
  apply (ev_not.mp hn)
  unfold J.Model.Bound
  refine ev_forall.mpr fun s => ?_
  obtain ⟨R,B,hs⟩ := h.sample he s
  have p := h.toProfile
  refine Ev.and (finite_against (p.riseA s) hN) ?_
  refine Ev.and (finite_against (hs.riseB p) hN) ?_
  refine Ev.and (finite_against (p.riseρ s) hN) ?_
  refine Ev.and (finite_against (p.riseξ s) hN) ?_
  refine Ev.and (finite_against (hs.dA p) hN) ?_
  refine Ev.and (finite_against (hs.dρ p) hN) ?_
  refine Ev.and (finite_against (hs.dξ p) hN) ?_
  exact Ev.and (finite_against ((p.riseA s).inv one_ne_zero) hN)
    (finite_against ((p.riseρ s).inv r₀_pos.ne') hN)

lemma close {ε : ℝ} (he : 0 < ε) : Ev (J.Model.logarithm.CloseOff o.model ε) := by
  unfold J.Model.CloseOff
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  obtain ⟨θ,ht,hn⟩ := off_angle he hs
  have hr := h.regular hn
  have hq : Sample o s 0 2 := ⟨(hr.r ht.zxCis).tends,hr.b ht.zxCis⟩
  have p := h.toProfile
  refine Ev.and (gap_test (p.riseA s) he) ?_
  refine Ev.and (gap_test (hq.riseB p) he) ?_
  refine Ev.and (gap_test (p.riseρ s) he) ?_
  refine Ev.and (gap_test (p.riseξ s) he) ?_
  simp only [J.Model.logarithm, deriv_const']
  exact Ev.and (gap_test (hq.dA p) he)
    (.and (gap_test ((hq.dρ p).qto (by simp)) he)
          (gap_test ((hq.dξ p).qto (by simp)) he))

lemma signs [J.ModelTheory] (he : EdgePressure o) : Ev o.model.SignTest := by
  obtain ⟨M,hm⟩ := h.bound he
  obtain ⟨_,hp,hs⟩ := J.ModelTheory.signs_open
    J.ModelTheory.log_valid J.ModelTheory.log_signs M
  exact (h.toProfile.valid.and (hm.and (h.close hp))).mono fun e =>
    hs _ e.1 e.2.1 e.2.2

end Example

/-! ## Passing to the torque test -/

variable [J.ModelTheory]

open Reference

lemma torque_limits (p : Profile o t)
    {R B c : ℝ} (hc : c ∈ Icc 0 (2*π))
    (hs : Sample o s R B)
    (ht : s ⇝₀ θ) (hu : Ev (s ∈ Icc 0 (2*π))) :
    area o.model c s ⇝₀ A (θ-c) ∧
      torque o.model c s ⇝₀ moment (θ-c) + 2*R*X (θ-c)*Z (θ-c) +
        (B-2)/2 * (Z (θ-c)^2 - X (θ-c)^2) := by
  have hv : o.model.ψ s - o.model.ψ c ⇝₀ √2 * (θ-c) :=
    ((p.psi ht hu).sub (p.psi (.const _) (.of_forall hc))).qto (by rarith)
  have hk : shift o.model c s ⇝₀ -2/5-(θ-c) :=
    ((((Near.const (-2/5)).add (p.W ht hu)).sub
      (p.W (.const _) (.of_forall hc)))).qto (by rarith)
  have hS : radial o.model c s ⇝₀ Reference.S (θ-c) := by
    refine (((p.riseρ c).mul (p.riseρ s)).mul hv.zxSin).qto ?_
    rw [Reference.S, ← pow_two, r₀_sq]
    rarith
  have both := p.active.and p.calculus
  have hdS : deriv (radial o.model c) s ⇝₀ C (θ-c) - R*Reference.S (θ-c) := by
    refine (((p.riseρ c).mul (((hs.dρ p).mul hv.zxSin).add
      (hv.zxCos.div (p.riseρ s) r₀_pos.ne'))).qto ?_).congr
        (both.mono fun h => (h.1.radius h.2 c s).deriv.symm)
    rw [C,Reference.S]
    rarith [r₀_sq * (R*Real.sin (√2*(θ-c))),
      mul_inv_cancel₀ r₀_pos.ne' * Real.cos (√2*(θ-c))]
  have ha : axial o.model c s ⇝₀ C (θ-c) :=
    (((p.riseξ s).mul hdS).sub ((hs.dξ p).mul hS)).qto (by rarith)
  have hx : x o.model c s ⇝₀ X (θ-c) :=
    hS.add ((p.riseξ s).div (.const 5) (by norm_num))
  have hz : z o.model c s ⇝₀ Z (θ-c) :=
    ((p.riseA s).mul (ha.add (hk.div (.const 5) (by norm_num)))).qto (one_mul _)
  have hxd : deriv (x o.model c) s ⇝₀ C (θ-c) - R*X (θ-c) :=
    ((hdS.add ((hs.dξ p).div (.const 5) (by norm_num))).qto
      (by rw [X]; rarith)).congr
      (both.mono fun h => (h.1.dx h.2 _ _).symm)
  have hzd : deriv (z o.model c) s ⇝₀ R * Z (θ-c) - B * X (θ-c) + 1 / 1 / 5 :=
    (((hs.rate.mul hz).sub (hs.bend.mul hx)).add
      (((Near.const 1).div (p.riseA s) one_ne_zero).div (.const 5) (by norm_num))).congr
      (both.mono fun h => (h.1.dz h.2 _ _).symm)
  have hb := (hs.riseB p).div ((Near.const 2).mul (p.riseA s)) (by norm_num)
  constructor
  · exact (((p.riseξ s).mul ha).sub (hk.mul hS)).qto (by rw [A]; rarith)
  · refine (((hx.mul hzd).sub (hz.mul hxd)).add
      (hb.mul ((hx.pow 2).add (hz.pow 2)))).qto ?_
    rw [X,Z,moment]
    rarith

lemma Example.torque_test (h : Example o t) (he : EdgePressure o)
    {c : ℝ} (hc : c = π/2 ∨ c = 3*π/2) : Ev (Test.Torque.Good o.model c) := by
  unfold Test.Torque.Good
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  have hc' : c ∈ Icc 0 (2*π) := by
    rcases hc with rfl|rfl <;> constructor <;> rarith [Real.pi_pos]
  have hi : Ev (s ∈ Icc (c-π/2) (c+π/2)) := hs.mono fun e =>
    ⟨by rarith [(abs_le.mp e).1], by rarith [(abs_le.mp e).2]⟩
  have hu : Ev (s ∈ Icc 0 (2*π)) := by
    rcases hc with rfl|rfl
    all_goals exact hi.mono fun e =>
      ⟨by rarith [e.1,Real.pi_pos], by rarith [e.2,Real.pi_pos]⟩
  obtain ⟨θ,hθ,ht⟩ := isCompact_Icc.exists_near hi
  have ha : |θ-c| ≤ π/2 := abs_le.mpr ⟨by rarith [hθ.1], by rarith [hθ.2]⟩
  have win := Reference.strict ha
  suffices hh : ∃ R B, Sample o s R B ∧
      moment (θ-c) + 2*R*X (θ-c)*Z (θ-c) + (B-2)/2 * (Z (θ-c)^2-X (θ-c)^2) < -(1/100) by
    obtain ⟨_,_,hs,hb⟩ := hh
    obtain ⟨h₁,h₂⟩ := torque_limits h.toProfile hc' hs ht hu
    exact ((Near.const _).ev_lt h₁ win.1).and (h₂.ev_lt (.const _) hb)
  rcases lt_or_eq_of_le ha with hin|hend
  · have hn : Real.sin θ ≠ 0 := by
      obtain ⟨hl,hu⟩ := abs_lt.mp hin
      rcases hc with rfl|rfl
      · exact (Real.sin_pos_of_pos_of_lt_pi (by rarith [hl]) (by rarith [hu])).ne'
      · have hv : 0 < Real.sin (θ-π) :=
          Real.sin_pos_of_pos_of_lt_pi (by rarith [hl]) (by rarith [hu])
        rw [Real.sin_sub_pi, neg_pos] at hv
        exact hv.ne
    have ho := h.regular hn
    exact ⟨0,2,⟨(ho.r ht.zxCis).tends,ho.b ht.zxCis⟩,by rarith [win.2]⟩
  obtain ⟨R,B,hr,hb,h₂,hl,hg⟩ := h.press he ht
  refine ⟨R,B,⟨hr,hb⟩,?_⟩
  suffices hsg : R*X (θ-c)*Z (θ-c) ≤ 0 ∧ X (θ-c)^2 ≤ Z (θ-c)^2 by
    rarith [hsg.1,h₂*hsg.2,win.2]
  rcases (abs_eq (by positivity)).mp hend with h₁|h₁
  · have hR := hl (hi.mono fun e => by rarith [h₁,e.2])
    rw [h₁]
    obtain ⟨hx,hz⟩ := Reference.right
    constructor
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hR hx) (by rarith [hx,hz])
    · rarith [hx*hz,hz*hz]
  · have hR := hg (hi.mono fun e => by rarith [h₁,e.1])
    rw [h₁]
    obtain ⟨hx,hz⟩ := Reference.left
    constructor
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos hR hx) (hz.trans hx)
    · rarith [hx*hz,hz*hz]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton

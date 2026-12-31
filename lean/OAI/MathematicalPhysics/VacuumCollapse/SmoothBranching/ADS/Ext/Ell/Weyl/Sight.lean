module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Puncture
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Signed reconstruction

The disk Ernst potential after Kelvin transform is analytic by
`Puncture`. We work on a compactification using direction n
and **signed** reciprocal radius s. We reconstruct F,χ there,
verify on the positive side and obtain explicit low order terms
in s determined by mass and current dipole. We then do the same
for the remaining metric fields via radial quadratures. In
particular this gives analytic continuation to s < 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Ultra
open scoped _root_.ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open _root_.Filter Topology
open scoped FastInstances.Normed

open _root_.Set Drum Mer Ink Disk Post Inlay Cal
open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Pin.time : Pin (ℝ × E) := ⟨ContinuousLinearMap.fst _ _ _,(1,0),rfl⟩

abbrev Dial := ℝ × P

def Front (q : Dial) : Prop := |q.1| ≤ 1/3 ∧ rad q.2 = 1

namespace Sight

/-! ### The meridian restriction of the Kelvin field -/

def bead (v : Dye) (x : P) : ℂ := gem v (wire x)

def mass (v : Dye) := (bead v 0).re

def spin (v : Dye) := (pd 1 (bead v) 0).im

structure Digest (v : Dye) : Prop where
  script {x} : 2.95 < rad x → Script v x
  diff : DifferentiableAt ℝ (bead v) 0
  k_zero {n : P} : rad n = 1 → Tendsto (fun s : ℝ => k v (s⁻¹ • n)) (𝓝[>] 0) (𝓝 0)

variable {v : Dye} {s : ℝ} {n x : P} {q : Dial}

lemma wire_smul (s : ℝ) (x) : wire (s • x) = s • wire x := by
  ext i; fin_cases i <;> simp [wire]

lemma bead_eq (hs : 0 < s) (hn : rad n = 1) (h : Script v (s⁻¹ • n)) :
    bead v (s • n) = s⁻¹ • mob (pair (F v (s⁻¹ • n)) (χ v (s⁻¹ • n))) := by
  have r : rad (wire (s • n)) = s := by rw [rad_wire, rad_smul, abs_of_pos hs, hn, mul_one]
  have e : mirror (wire (s • n)) = wire (s⁻¹ • n) := by
    rw [mirror,pole,r,wire_smul,wire_smul,← mul_smul,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]
  rw [bead,gem_of_ne _ (rad_pos_iff.mp (r.symm ▸ hs)),raw,kel,pole,r,e,disk,halfField,
    h.restrict.1,h.restrict.2,Complex.real_smul]

lemma right_unique {a b : ℝ → E} {u w : E}
    (ha : HasDerivAt a u 0) (hb : HasDerivAt b w 0)
    (he : a =ᶠ[𝓝[>] 0] b) : a 0 = b 0 ∧ u = w := by
  have h := tendsto_nhds_unique_of_eventuallyEq
    ha.continuousAt.continuousWithinAt hb.continuousAt.continuousWithinAt he
  refine ⟨h,tendsto_nhds_unique_of_eventuallyEq ha.tendsto_slope_zero_right
    hb.tendsto_slope_zero_right ?_⟩
  filter_upwards [he] with t ht
  rw [zero_add,ht,h]

lemma rad_ray (hs : 0 < s) (hn : rad n = 1) : rad (s⁻¹ • n) = s⁻¹ := by
  rw [rad_smul, hn, mul_one, abs_of_pos (inv_pos.mpr hs)]

lemma eventually_script (h : Digest v) (hn : rad n = 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Script v (s⁻¹ • n) := by
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually
    (eventually_gt_atTop (2.95:ℝ))] with s hs hl
  exact h.script ((rad_ray hs hn).symm ▸ hl)

lemma unit (i : Fin 2) : rad (Pi.single i (1:ℝ)) = 1 := by simp [rad_eq_one]

namespace Digest

variable (h : Digest v)
include h

lemma line (n) : HasDerivAt (fun t : ℝ => bead v (t • n)) (fderiv ℝ (bead v) 0 n) 0 := by
  have el : HasDerivAt (fun t : ℝ => t • n) n 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const n
  exact HasFDerivAt.comp_hasDerivAt _ (by simpa using h.diff.hasFDerivAt) el

lemma horizontal : pd 0 (bead v) 0 = 0 := by
  let n : P := Pi.single 0 1
  let f : Flip ℝ := .west
  have hn : rad n = 1 := unit 0
  have hm := (f.rad_run n).trans hn
  have hm' : f.run n = -n := vec_ext (neg_one_mul _) (by simp [Flip.run_z,n])
  have e : (fun s : ℝ => bead v (s • f.run n)) =ᶠ[𝓝[>] 0] (fun s => bead v (s • n)) := by
    filter_upwards [self_mem_nhdsWithin, eventually_script h hn, eventually_script h hm] with s hs hn' hm'
    rw [bead_eq hs hm hm', bead_eq hs hn hn', ← f.run_smul, hn'.F_run f, hn'.χ_west]
  have d := (right_unique (h.line _) (h.line _) e).2
  rw [hm',map_neg] at d
  exact neg_eq_self.mp d

lemma vertical : (bead v 0).im = 0 ∧ (pd 1 (bead v) 0).re = 0 := by
  let n : P := Pi.single 1 1
  let f : Flip ℝ := .opposite
  have hn : rad n = 1 := unit 1
  have hm := (f.rad_run n).trans hn
  have e : (fun s : ℝ => bead v (s • f.run n)) =ᶠ[𝓝[>] 0] (fun s => conj (bead v (s • n))) := by
    filter_upwards [self_mem_nhdsWithin, eventually_script h hn, eventually_script h hm] with s hs hn' hm'
    rw [bead_eq hs hm hm', bead_eq hs hn hn', ← f.run_smul, hn'.F_run f, (hn'.parity f).2]
    have p a b : pair a (f.z * b) = conj (pair a b) := Complex.ext rfl (by rw [show f.z = -1 from rfl,neg_one_mul]; rfl)
    rw [p,mob_conj]; simp [Complex.real_smul]
  have hd : HasDerivAt (fun s : ℝ => conj (bead v (s • n))) (conj (pd 1 (bead v) 0)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ (h.line n)
  obtain ⟨a,b⟩ := right_unique (h.line _) hd e
  rw [Flip.antipode,map_neg] at b
  simp only [zero_smul] at a
  exact ⟨Complex.conj_eq_iff_im.mp a.symm, neg_eq_self.mp (congrArg Complex.re b)⟩

lemma mass_eq : bead v 0 = mass v := Complex.ext rfl h.vertical.1

lemma deriv (n) : fderiv ℝ (bead v) 0 n = ⟨0, spin v * n 1⟩ := by
  have en : n = n 0 • (Pi.single 0 1 : P) + n 1 • Pi.single 1 1 := by
    apply vec_ext <;> simp
  conv_lhs => rw [en,map_add,map_smul,map_smul]
  change _ • pd 0 _ _ + _ • pd 1 _ _ = _
  rw [h.horizontal, smul_zero, zero_add]
  apply Complex.ext <;> simp [Complex.real_smul,h.vertical.2,spin,mul_comm]

end Digest

/-! ### Signed fields

Writing b = bead(s n), the half-plane potential becomes
1 − 2s b/(1+sb). Here we record its expansion through
second order by a regular division.
-/

def ray (v : Dye) (q : Dial) := bead v (q.1 • q.2)
def glaze (v : Dye) (q : Dial) := q.1 • ray v q
def tone (v : Dye) (q : Dial) := ray v q / (1 + glaze v q)
def tremor (v : Dye) := Pin.time.div (fun q => tone v q - bead v 0)

def light (v : Dye) (q : Dial) := -2 * (tone v q).re
def twist (v : Dye) (q : Dial) := 2 * (tremor v q).im

def flare (v : Dye) (q : Dial) := 1 + q.1 * light v q

lemma tone_zero (v) (h : q.1 = 0) : tone v q = bead v 0 := by simp [tone,glaze,ray,h]

lemma tremor_eq (v q) : q.1 • tremor v q = tone v q - bead v 0 :=
  Pin.time.cancel (f := fun q => tone v q - bead v 0) fun h => sub_eq_zero.mpr (tone_zero v h)

lemma light_eq (v q) : light v q = -2 * (mass v + q.1 * (tremor v q).re) := by
  rw [light,← sub_add_cancel (tone v q) (bead v 0),← tremor_eq]
  simp [Complex.real_smul,mass,add_comm]

lemma light_zero (v n) : light v (0,n) = -2 * mass v := by simp [light_eq]
lemma flare_zero (v n) : flare v (0,n) = 1 := by simp [flare]

lemma mob_glaze (hd : 1 + glaze v q ≠ 0) :
    mob (glaze v q) = 1 - (2*q.1) • tone v q := by
  rw [tone,mob, Complex.real_smul]
  field_simp
  rw [glaze,Complex.real_smul]
  push_cast
  ring

lemma flare_mob (hd : 1 + glaze v q ≠ 0) : flare v q = (mob (glaze v q)).re := by
  rw [mob_glaze hd]
  simp [flare, light, Complex.real_smul]
  ring

namespace Digest

variable (h : Digest v)
include h

lemma read (hs : 0 < s) (hn : rad n = 1) (hr : 2.95 < rad (s⁻¹ • n)) :
    F v (s⁻¹ • n) = flare v (s,n) ∧ χ v (s⁻¹ • n) = s^2 * twist v (s,n) := by
  let z := pair (F v (s⁻¹ • n)) (χ v (s⁻¹ • n))
  have hq : 0 < z.re := (h.script hr).pos
  have g : glaze v (s,n) = mob z := by
    simp only [glaze,ray,bead_eq hs hn (h.script hr),smul_inv_smul₀ hs.ne',z]
  have gd : 1 + glaze v (s,n) ≠ 0 := by rw [g]; exact ne_of_disk (disk_of_right hq)
  have e : mob (glaze v (s,n)) = z := by rw [g,mob_mob (ne_of_right hq)]
  refine ⟨by rw [flare_mob gd,e]; rfl, ?_⟩
  rw [mob_glaze gd,← sub_add_cancel (tone v (s,n)) (bead v 0), ← tremor_eq, h.mass_eq] at e
  apply neg_injective
  change z.im = _
  rw [← e]
  simp [twist, Complex.real_smul]
  ring

lemma tremor_zero (n) : tremor v (0,n) = ⟨-(mass v)^2, spin v * n 1⟩ := by
  let e := ((0:ℝ),n)
  have dr : DifferentiableAt ℝ (ray v) e :=
    (show DifferentiableAt ℝ (bead v) (e.1 • e.2) by simpa [e] using h.diff).comp e
      (differentiableAt_fst.fun_smul differentiableAt_snd)
  have g : 1 + glaze v e ≠ 0 := by simp [glaze,e]
  have dt : DifferentiableAt ℝ (tone v) e := by
    unfold tone
    simp only [div_eq_mul_inv]
    exact dr.fun_mul (((differentiableAt_const _).fun_add
      (differentiableAt_fst.fun_smul dr)).fun_inv g)
  have t := dt.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ n))
  rw [tremor,Pin.div_of_zero _ (by rfl), fderiv_sub_const]
  have d := t.unique ((h.line n).div (((hasDerivAt_id' (0:ℝ)).fun_smul (h.line n)).const_add 1) g)
  simp [glaze,h.mass_eq,h.deriv] at d
  refine d.trans ?_
  apply Complex.ext <;> simp [sq]

lemma twist_zero (n) : twist v (0,n) = (2*spin v) * n 1 := by rw [twist,h.tremor_zero,mul_assoc]

end Digest

/-! ### Scaled gradients -/

section polar

variable {d : ℕ}

def compass (x : V d) := ((rad x)⁻¹, dir x)

def point (q : ℝ × V d) (i : Fin d) :=
  (-q.1 * q.2 i, Pi.single i 1 - q.2 i • q.2)

def readout (b : ℝ) (f : ℝ × V d → E) (q : ℝ × V d) (i : Fin d) :=
  (b * q.2 i) • f q + fderiv ℝ f q (point q i)

variable {y : V d}

lemma cd_compass (hy : y ≠ 0) : ContDiffAt ℝ ω compass y :=
  ((contDiffAt_rad hy).inv (rad_pos_iff.mpr hy).ne').prodMk (contDiffAt_dir hy)

lemma pd_compass (hy : y ≠ 0) (i) :
    pd i compass y = (rad y)⁻¹ • point (compass y) i := by
  have dr : DifferentiableAt ℝ rad y :=
    (contDiffAt_rad hy).differentiableAt (by simp : (ω) ≠ 0)
  have di : DifferentiableAt ℝ (fun t => t⁻¹) (rad y) :=
    differentiableAt_inv (rad_pos_iff.mpr hy).ne'
  have dn : DifferentiableAt ℝ dir y :=
    (contDiffAt_dir hy).differentiableAt (by simp : (ω) ≠ 0)
  rw [show compass = (fun x : V d => (((fun t => t⁻¹) ∘ rad) x, dir x)) from rfl,
    pd_prodMk (di.comp y dr) dn,pd_comp di dr,fderiv_inv]
  simp [pd,fderiv_rad hy,fderiv_dir hy,point]
  ring

lemma pd_readout {f : ℝ × V d → E} (hy : y ≠ 0)
    (hf : DifferentiableAt ℝ f (compass y)) (b : ℝ) (i) :
    pd i (fun z => rad z ^ b • f (compass z)) y =
      rad y ^ (b-1) • readout b f (compass y) i := by
  have dr : DifferentiableAt ℝ rad y :=
    (contDiffAt_rad hy).differentiableAt (by simp : (ω) ≠ 0)
  have dc := (cd_compass hy).differentiableAt (by simp)
  have hp := rad_pos_iff.mpr hy
  have dp := dr.hasFDerivAt.rpow_const (p := b) (.inl hp.ne')
  refine (pd_smul dp.differentiableAt (hf.comp y dc)).trans ?_
  rw [pd_comp hf dc,pd_compass hy,map_smul,pd,dp.fderiv,smul_apply,
    fderiv_rad hy]
  simp only [dotProduct_single,mul_one,smul_eq_mul,Function.comp_apply]
  rw [readout,smul_add, Real.rpow_sub_one hp.ne']
  simp only [compass]
  module

lemma weave_readout [FiniteDimensional ℝ E] {Q : Prop} {c : Warp} {f : Hy (Run → ℝ × V d → E)}
    {a} (hf : Weave Q c f a) (b) :
    Weave Q c (fun i => readout b (f i)) a := by
  refine Weave.pi fun j => Weave.add (Weave.smul ?_ hf) (hf.fderiv.app (Weave.analytic ?_))
  · exact (Weave.const Blur.self.bounded).mul (Weave.id.snd.apply j)
  · have e : ContDiffAt ℝ ω (fun q : ℝ × V d => q.2 j) a :=
      contDiffAt_pi.mp contDiffAt_snd j
    exact (contDiffAt_fst.neg.mul e).prodMk (contDiffAt_const.sub (e.smul contDiffAt_snd))

end polar

def dawn (v : Dye) := readout (-1) (light v)
def dusk (v : Dye) := readout (-2) (twist v)

lemma Digest.physical (h : Digest v) (hx : 2.95 < rad x) :
    F v x = 1 + rad x ^ (-1:ℝ) • light v (compass x) ∧
    χ v x = rad x ^ (-2:ℝ) • twist v (compass x) := by
  have hp : 0 < rad x := by linarith
  have e : (rad x)⁻¹⁻¹ • dir x = x := by rw [inv_inv, rad_smul_dir]
  obtain ⟨a,b⟩ := h.read (inv_pos.mpr hp) (rad_dir (rad_pos_iff.mp hp)) (by rwa [e])
  rw [e] at a b
  rw [a,b,Real.rpow_neg_one,Real.rpow_neg hp.le, Real.rpow_two, ← inv_pow]
  exact ⟨rfl,rfl⟩

lemma Digest.gradient_pair (h : Digest v) (hx : 2.95 < rad x)
    (hl : DifferentiableAt ℝ (light v) (compass x))
    (ht : DifferentiableAt ℝ (twist v) (compass x)) :
    gradient (F v) x = (rad x)⁻¹^2 • dawn v (compass x) ∧
    gradient (χ v) x = (rad x)⁻¹^3 • dusk v (compass x) := by
  have hp : 0 < rad x := by linarith
  have he := (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ => h.physical
  constructor
  · ext i
    refine (Filter.EventuallyEq.pd_eq (eventually_and.mp he).1).trans ?_
    rw [pd_const_add,pd_readout (rad_pos_iff.mp hp) hl]
    rw [show (-1:ℝ)-1 = -2 by norm_num,Real.rpow_neg hp.le,Real.rpow_two, ← inv_pow]
    rfl
  · ext i
    refine (Filter.EventuallyEq.pd_eq (eventually_and.mp he).2).trans ?_
    rw [pd_readout (rad_pos_iff.mp hp) ht, show (-2:ℝ)-1 = -3 by norm_num,Real.rpow_neg hp.le,
      Real.rpow_ofNat, ← inv_pow]
    rfl

lemma tangent {f : ℝ × P → E} {L : P →L[ℝ] E}
    (hf : DifferentiableAt ℝ f (0,n))
    (hd : HasFDerivAt (fun z => f (0,z)) L n) (i) :
    fderiv ℝ f (0,n) (point (0,n) i) = L (Pi.single i 1 - n i • n) := by
  have h := hd.unique (hf.hasFDerivAt.comp n ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id n)))
  rw [h]
  simp [point]

lemma dawn_zero (hl : DifferentiableAt ℝ (light v) (0,n)) :
    dawn v (0,n) = (2 * mass v) • n := by
  have hd : HasFDerivAt (fun z => light v (0,z)) (0 : P →L[ℝ] ℝ) n := by
    simp only [light_zero]; exact hasFDerivAt_const _ _
  ext i
  rw [dawn,readout,tangent hl hd,light_zero]
  simp; ring

lemma Digest.dusk_zero (h : Digest v) (ht : DifferentiableAt ℝ (twist v) (0,n)) :
    dusk v (0,n) = (2 * spin v) • (Pi.single 1 1 - (3 * n 1) • n) := by
  let L : P →L[ℝ] ℝ := (2 * spin v) • ContinuousLinearMap.proj 1
  have hd : HasFDerivAt (fun z => twist v (0,z)) L n := by
    simp only [h.twist_zero]; exact L.hasFDerivAt
  ext i
  rw [dusk,readout,tangent ht hd,h.twist_zero]
  fin_cases i <;> simp [L] <;> ring

/-! ### Quadratures -/

/-- On the positive side this will represent
−∇A / (s² n₀), with the factor n₀ = x₀ s explicitly removed. -/
def ribbon (v : Dye) (q : Dial) : P :=
  (flare v q)⁻¹^2 • J (dusk v q)

/-- Analogously for −∇k / (s³ n₀). -/
def cord (v : Dye) (q : Dial) : P :=
  (-1/4 * (flare v q)⁻¹^2) • (ink (dawn v q) + q.1^2 • ink (dusk v q))

/-- Signed B/s² -/
def bow (v : Dye) (q : Dial) : ℝ :=
  ∫ t in (0:ℝ)..1, ribbon v (t*q.1,q.2) ⬝ᵥ q.2

/-- Signed k/s² -/
def knot (v : Dye) (q : Dial) : ℝ :=
  q.2 0 * ∫ t in (0:ℝ)..1, t * (cord v (t*q.1,q.2) ⬝ᵥ q.2)

structure Ready (v : Dye) (q : Dial) : Prop where
  positive : 0 < flare v q
  light : DifferentiableAt ℝ (light v) q
  twist : DifferentiableAt ℝ (twist v) q
  ribbon : ContDiffAt ℝ ω (ribbon v) q
  cord : ContinuousAt (cord v) q
  tremor : ContinuousAt (tremor v) q
  bow : ContinuousAt (bow v) q
  knot : ContinuousAt (knot v) q

structure Kit (v : Dye) : Prop extends Digest v where
  ready {q : Dial} : Front q → Ready v q

lemma ink_scale (a : ℝ) (w) : ink (a • w) = a^2 • ink w := by
  apply vec_ext <;> simp [ink] <;> ring

lemma compass_ray {d : ℕ} {m : V d} (hs : 0 < s) (hn : rad m = 1) :
    compass (s⁻¹ • m) = (s,m) := by
  have hp := inv_pos.mpr hs
  rw [compass, rad_smul, dir_smul hp, abs_of_pos hp, hn, mul_one, inv_inv, dir, hn, inv_one, one_smul]

lemma front {s : ℝ} (hs : s ∈ Icc 0 (1/3)) (hn : rad n = 1) : Front (s,n) :=
  ⟨(abs_of_nonneg hs.1).trans_le hs.2,hn⟩

lemma front_zero (hn : rad n = 1) : Front (0,n) := front ⟨le_rfl, by norm_num⟩ hn

lemma to_front (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) : Front (s,n) :=
  front (Ioc_subset_Icc_self hs) hn

lemma reach (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) :
    2.95 < rad (s⁻¹ • n) := by
  rw [rad_ray hs.1 hn]
  have := one_div_le_one_div_of_le hs.1 hs.2
  rw [one_div s] at this
  linarith

namespace Kit

variable (h : Kit v)
include h

lemma gradient_more (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) :
    gradient (A v) (s⁻¹ • n) = (-(s^2*n 0)) • ribbon v (s,n) ∧
    gradient (k v) (s⁻¹ • n) = (-(s^3*n 0)) • cord v (s,n) := by
  have r := h.ready (to_front hs hn)
  have far := reach hs hn
  have hp := h.script far
  have pair := h.gradient_pair far
  rw [compass_ray hs.1 hn,rad_ray hs.1 hn, inv_inv] at pair
  obtain ⟨dF,dχ⟩ := pair r.light r.twist
  rw [hp.dA,hp.dk,dF,dχ,(h.read hs.1 hn far).1,map_smul,ink_scale,ink_scale,ribbon,cord]
  simp only [Pi.smul_apply,smul_eq_mul]
  have : s ≠ 0 := hs.1.ne'
  have := r.positive.ne'
  constructor <;> ext <;> simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> field_simp

omit h in
lemma path {f : P → ℝ} {g : ℝ → P} {w : P}
    (hf : DifferentiableAt ℝ f (g s)) (hg : HasDerivAt g w s) :
    HasDerivAt (fun t => f (g t)) (gradient f (g s) ⬝ᵥ w) s := by
  rw [gradient_dot]
  exact hf.hasFDerivAt.comp_hasDerivAt _ hg

lemma radial (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) :
    HasDerivAt (fun t => A v (t⁻¹ • n)) (n 0 * (ribbon v (s,n) ⬝ᵥ n)) s ∧
    HasDerivAt (fun t => k v (t⁻¹ • n)) (n 0 * (s * (cord v (s,n) ⬝ᵥ n))) s := by
  have he : s ≠ 0 := hs.1.ne'
  have d : HasDerivAt (fun t : ℝ => t⁻¹ • n) ((-1/s^2) • n) s :=
    ((hasDerivAt_id' s).inv he).smul_const n
  obtain ⟨ea,ek⟩ := h.gradient_more hs hn
  have sc := h.script (reach hs hn)
  constructor
  · convert path sc.nice_A.smoothNear.differentiableAt d using 1
    rw [ea, dotProduct_smul,smul_dotProduct]
    simp only [smul_eq_mul]
    field_simp
  · convert path sc.nice_k.smoothNear.differentiableAt d using 1
    rw [ek, dotProduct_smul,smul_dotProduct]
    simp only [smul_eq_mul]
    field_simp

omit h in
lemma to_axis (n : P) : ∃ t, 0 ≤ t ∧ turn t n 0 = 0 := by
  let f (t : ℝ) := turn t n 0
  have hf : Continuous f :=
    (continuous_apply 0).comp (turn_cd.continuous.clm_apply continuous_const)
  have z : 0 ∈ f '' Icc 0 Real.pi := by
    rcases le_total (n 0) 0 with hp | hp
    · exact intermediate_value_Icc Real.pi_pos.le hf.continuousOn (by simp [f,hp])
    · exact intermediate_value_Icc' Real.pi_pos.le hf.continuousOn (by simp [f,hp])
  obtain ⟨t,ht,e⟩ := z
  exact ⟨_,ht.1,e⟩

/-- Integrate along a circular arc from the axis to see that
there is no constant term for A on any ray. -/
lemma A_zero (hn : rad n = 1) :
    Tendsto (fun s : ℝ => A v (s⁻¹ • n)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,hb,e⟩ := to_axis n
  let m (t : ℝ) := turn t n
  let g (q : ℝ × ℝ) := m q.2 0 * (ribbon v (q.1,m q.2) ⬝ᵥ J (m q.2))
  have unit t : rad (m t) = 1 := (rad_turn _ _).trans hn
  have cg s (hs : s ∈ Icc 0 (1/3)) t : ContDiffAt ℝ ω g (s,t) := by
    have d : ContDiffAt ℝ ω (fun q => m q.2) (s,t) :=
      (turn_cd_apply n t).comp (s,t) contDiffAt_snd
    exact (contDiffAt_pi.mp d 0).mul
      (((h.ready (front hs (unit t))).ribbon.comp
        (f := fun q : ℝ × ℝ => (q.1,m q.2)) (s,t) (contDiffAt_fst.prodMk d)).dotProduct
        (J.contDiff.contDiffAt.comp (s,t) d))
  have cv := (cd_integral hb (fun t _ => cg 0 ⟨le_rfl,by norm_num⟩ t)).continuousAt
  refine (show Tendsto (fun s => s * ∫ t in (0:ℝ)..b, g (s,t)) (𝓝[>] 0) (𝓝 0) by
    simpa [ContinuousWithinAt] using (continuousAt_id.fun_mul cv).continuousWithinAt (s := Ioi 0)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with s hs
  have he : s ≠ 0 := hs.1.ne'
  have d t : HasDerivAt (fun u => A v (s⁻¹ • m u)) (-s * g (s,t)) t := by
    have dm : HasDerivAt (fun u => s⁻¹ • m u) (s⁻¹ • J (m t)) t :=
      (turn_has n t).const_smul s⁻¹
    convert path (h.script (reach hs (unit t))).nice_A.smoothNear.differentiableAt dm using 1
    unfold g
    rw [(h.gradient_more hs (unit t)).1,dotProduct_smul,smul_dotProduct]
    simp only [smul_eq_mul]
    field_simp
  have cc : Continuous (fun t => -s * g (s,t)) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
      (cg _ (Ioc_subset_Icc_self hs) t).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id))
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) (cc.intervalIntegrable 0 b)
  have zero : A v (s⁻¹ • m b) = 0 := by simp [A,m,e]
  rw [intervalIntegral.integral_const_mul,zero,show m 0 = n from turn_zero n,
    neg_mul,zero_sub] at r
  exact neg_inj.mp r

omit h in
private lemma radial_integral {f g : ℝ → ℝ} (hs : s ∈ Ioc 0 (1/3))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ t ∈ Ioc 0 (1/3), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 (1/3), ContinuousAt g t) :
    f s = s * ∫ t in (0:ℝ)..1, g (t*s) := by
  have hc : ContinuousOn g (Icc 0 s) :=
    fun t ht => (hg t ⟨ht.1,ht.2.trans hs.2⟩).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.1
    (fun t ht => hd t ⟨ht.1,ht.2.le.trans hs.2⟩) (hc.intervalIntegrable_of_Icc hs.1.le)
    h0 (hd s hs).continuousAt.continuousWithinAt
  rw [intervalIntegral.mul_integral_comp_mul_right, zero_mul,one_mul,e,sub_zero]

omit h in
private lemma cont_dot {g : Dial → P} (hg : ContinuousAt g (s,n)) :
    ContinuousAt (fun t => g (t,n) ⬝ᵥ n) s := by
  have d : Continuous (fun x : P => x ⬝ᵥ n) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (ContDiffAt.dotProduct (contDiffAt_id (n := ω)) contDiffAt_const).continuousAt
  exact d.continuousAt.comp (hg.comp (f := fun t => (t,n)) (continuousAt_id.prodMk_nhds continuousAt_const))

lemma A_eq (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) :
    A v (s⁻¹ • n) = s * (n 0 * bow v (s,n)) := by
  have e := radial_integral hs (h.A_zero hn) (fun _ ht => (h.radial ht hn).1)
    (fun _ ht => continuousAt_const.fun_mul
      (cont_dot (h.ready (front ht hn)).ribbon.continuousAt))
  rw [intervalIntegral.integral_const_mul] at e
  exact e

lemma k_eq (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) :
    k v (s⁻¹ • n) = s^2 * knot v (s,n) := by
  have e := radial_integral hs (h.k_zero hn) (fun _ ht => (h.radial ht hn).2)
    (fun _ ht => continuousAt_const.fun_mul
      (continuousAt_id.fun_mul (cont_dot (h.ready (front ht hn)).cord)))
  rw [intervalIntegral.integral_const_mul] at e
  rw [e,knot]
  have r (t a : ℝ) : t*s*a = s * (t*a) := by ring
  simp_rw [r]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma B_off (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) (hp : n 0 ≠ 0) :
    B v (s⁻¹ • n) = s^2 * bow v (s,n) := by
  have e := h.A_eq hs hn
  rw [A,Pi.smul_apply,smul_eq_mul] at e
  have eh := hs.1.ne'
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero eh) hp)
  rw [e]
  field_simp

lemma B_eq (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) :
    B v (s⁻¹ • n) = s^2 * bow v (s,n) := by
  have ne : n ≠ 0 := rad_pos_iff.mp (hn.symm ▸ one_pos)
  have e : dir n = n := by simp [dir,hn]
  have dn := (contDiffAt_dir (k := ω) ne).continuousAt
  have cb : ContinuousAt (B v) (s⁻¹ • dir n) :=
    e.symm ▸ (h.script (reach hs hn)).nice_B.smoothNear.continuousAt
  have cc : ContinuousAt (bow v) (s,dir n) :=
    (h.ready (to_front hs (rad_dir ne))).bow
  rw [← e]
  refine Pin.axle.through
    (cb.comp (f := fun z : P => s⁻¹ • dir z) (continuousAt_const.fun_smul dn))
    ((continuousAt_const (y := s^2)).fun_mul (cc.comp (f := fun z : P => (s,dir z))
      (continuousAt_const.prodMk_nhds dn))) ?_
  filter_upwards [eventually_ne_nhds ne] with z hz h0
  exact h.B_off hs (rad_dir hz) (mul_ne_zero (inv_ne_zero (rad_pos_iff.mpr hz).ne') h0)

lemma bow_zero (hn : rad n = 1) :
    bow v (0,n) = -2*spin v*n 0 := by
  have hd := h.dusk_zero (h.ready (front_zero hn)).twist
  simp [bow,ribbon,hd, flare_zero, J_eq, dotProduct, Fin.sum_univ_two]
  ring

lemma knot_zero (hn : rad n = 1) :
    knot v (0,n) = -(mass v)^2 / 2 * (n 0)^2 := by
  have hd := dawn_zero (h.ready (front_zero hn)).light
  have d : cord v (0,n) ⬝ᵥ n = -(mass v)^2 * n 0 := by
    have hu := rad_eq_one.mp hn
    simp [dotProduct,Fin.sum_univ_two] at hu
    simp [cord,flare_zero,hd,dotProduct,ink,Fin.sum_univ_two]
    linear_combination (-(mass v)^2 * n 0) * hu
  simp only [knot,mul_zero,d]
  rw [intervalIntegral.integral_mul_const,integral_id]
  ring

end Kit

def fresco (v : Dye) (q : Dial) : Hue :=
  (flare v q, q.1^2 * bow v q, q.1^2 * knot v q)

lemma Kit.fresco_ray (h : Kit v) (hs : s ∈ Ioc 0 (1/3)) (hn : rad n = 1) :
    fresco v (s,n) = v (s⁻¹ • n) :=
  (Prod.ext (h.read hs.1 hn (reach hs hn)).1
    (Prod.ext (h.B_eq hs hn) (h.k_eq hs hn))).symm

lemma Kit.fresco_compass (h : Kit v) (hx : 3 ≤ rad x) :
    fresco v (compass x) = v x := by
  have hp : 0 < rad x := by linarith
  rw [compass, h.fresco_ray ⟨inv_pos.mpr hp,
    (inv_le_inv₀ hp (by norm_num : (0:ℝ) < 3)).mpr hx |>.trans (one_div _).symm.le⟩
    (rad_dir (rad_pos_iff.mp hp)),inv_inv,rad_smul_dir]

end Sight

/-! ### Secant estimates -/

open Sight

variable {c : Warp}

lemma Front.first {q} (h : Front q) : |q.1| ≤ 1/3 := h.1
lemma Front.unit {q} (h : Front q) : rad q.2 = 1 := h.2

lemma compact_front : IsCompact {q | Front q} := by
  simp only [Front,abs_le]
  exact isCompact_Icc.prod (isCompact_rad_eq _)

lemma Weave.plain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : Prop}
    {a : E} (b : F) : Weave Q c (fun _ _ => b) a :=
  .const Blur.self.bounded

lemma Weave.pow {Q : Prop} {a : E} {f : Hy (Run → E → ℝ)} (hf : Weave Q c f a) (n : ℕ) :
    Weave Q c (fun i x => f i x ^ n) a :=
  hf.map _ (contDiff_id.pow n)

lemma Weave.inv {Q : Prop} {a : E} {f : Hy (Run → E → ℝ)} (hf : Weave Q c f a)
    {b} (hb : f 0 a ≈ₛ b) (hne : b ≠ 0) :
    Weave Q c (fun i x => (f i x)⁻¹) a :=
  hf.mapAt hb (contDiffAt_id.inv hne)

lemma Front.sky {q} (h : Front q) : 2.9 * rad (q.1 • q.2) < 1 := by
  rw [rad_smul,h.unit,mul_one]
  linarith [h.first]

lemma Front.wind {q} (h : Front q) {t} (ht : t ∈ Icc (0:ℝ) 1) :
    Front (t*q.1,q.2) := by
  refine ⟨?_,h.unit⟩
  dsimp
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h.first

namespace Prism

variable {v : Hy (Run → Dye)} (h : Prism c v)
include h

lemma k_zero (i) {n : Hy P} (hn : Ev (rad n = 1)) :
    Ev (Tendsto (fun s : ℝ => k (v i) (s⁻¹ • n)) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨a,ha,hna⟩ := Blur.compact (isCompact_rad_eq _) hn
  have fade : Fade 2.9 c (fun i => k (v i)) 0 :=
    fun _ _ ha => (h.fade _ _ ha).snd.snd
  obtain ⟨N,hN⟩ := uniformize (fun N (s : ℝ) => s ∈ Ioc 0 (1/3) →
      ‖(s^(0.8:ℝ))⁻¹ • (k (v i) (s⁻¹ • n) - 0)‖ ≤ N)
    (.of_forall (fun _ _ _ h hab hs => (hab hs).trans (by exact_mod_cast h)))
    (fun s => by
      by_cases hs : Ev (s ∈ Ioc 0 (1/3))
      · obtain ⟨t, ht, st⟩ := Blur.compact isCompact_Icc (hs.mono fun h => Ioc_subset_Icc_self h)
        let S : Scope := ⟨s,t,hs.mono fun h => h.1,st⟩
        have hz : S.zone 2.9 a := by
          change rad a = 1 at ha
          change 2.9*t < rad a
          linarith [ht.2]
        obtain ⟨C,hC⟩ := bound_one_iff.mp (((fade _ _ hz).leg i).bound hna)
        obtain ⟨N,hN⟩ := exists_nat_gt C
        exact ⟨N,hC.mono fun h _ => (le_abs_self _).trans (h.trans hN.le)⟩
      · exact ⟨0,ev_imp.mpr (fun h => (hs h).elim)⟩)
  refine hN.mono fun hh => squeeze_zero_norm' (a := fun s => s^(0.8:ℝ) * N) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with s hs
    have h := hh s hs
    have hp := Real.rpow_pos_of_pos hs.1 (0.8:ℝ)
    rw [sub_zero,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp] at h
    exact h
  · have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by norm_num : (0.8:ℝ) ≠ 0)] using
      (hi.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 0.8))).mul_const (N:ℝ)

variable [EE.Theory] [RegTheory]

lemma weave_bead {a : P} (ha : 2.9 * rad a < 1) : Weave True c (fun i => bead (v i)) a := by
  have w : ContDiffAt ℝ ω wire a := by
    rw [contDiffAt_pi]
    intro i; fin_cases i
    · exact contDiffAt_pi.mp contDiffAt_id 0
    · exact contDiffAt_const
    · exact contDiffAt_pi.mp contDiffAt_id 1
  have hs : Sky (wire a) := by rwa [Sky,rad_wire]
  exact (h.gem_weave hs).comp (.analytic w) .self

lemma center_bead : Weave True c (fun i => bead (v i)) 0 :=
  h.weave_bead (by simp)

lemma digest (i) : Ev (Digest (v i)) := by
  have s : Ev (∀ x, 2.95 < rad x → Script (v i) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      h.script i ⟨2.95,by norm_num, hx.mono fun p => p.le⟩
  have z : Ev (∀ n, rad n = 1 →
      Tendsto (fun s : ℝ => k (v i) (s⁻¹ • n)) (𝓝[>] 0) (𝓝 0)) :=
    ev_forall.mpr fun _ => ev_imp.mpr (h.k_zero i)
  filter_upwards [s,z,(h.center_bead.leg i).diff .self] with _ s z d
  exact ⟨fun {_} => s _,d, fun {_} => z _⟩

lemma weave_mass {a : E} : Weave True c (fun i _ => mass (v i)) a :=
  (h.center_bead.comp (.plain 0) .self).map _ Complex.reCLM.contDiff

lemma weave_spin {a : E} : Weave True c (fun i _ => spin (v i)) a :=
  ((h.center_bead.fderiv.comp (.plain 0) .self).app
    (.plain (Pi.single 1 1))).map _ Complex.imCLM.contDiff

variable {q : Dial}

lemma weave_ray (hq : Front q) : Weave True c (fun i => ray (v i)) q :=
  (h.weave_bead hq.sky).comp (.analytic (contDiffAt_fst.smul contDiffAt_snd)) .self

lemma weave_glaze (hq : Front q) : Weave True c (fun i => glaze (v i)) q :=
  Weave.id.fst.smul (h.weave_ray hq)

omit [RegTheory] in
lemma glaze_disk (hq : Front q) : ∃ z, ‖z‖ < 1 ∧ glaze (v 0) q ≈ₛ z := by
  have ha : Sky (wire (q.1 • q.2)) := by rw [Sky,rad_wire]; exact hq.sky
  obtain ⟨z,hz,zb⟩ := h.gem_disk 0 ha .self
  simp only [rad_wire,rad_smul,hq.unit,mul_one] at zb
  rcases le_total 0 q.1 with hs | hs
  · simp only [abs_of_nonneg hs] at zb
    exact ⟨z,hz,zb⟩
  · have zn := zb.map continuous_neg.continuousAt
    simp only [abs_of_nonpos hs,neg_smul, neg_neg] at zn
    exact ⟨-z, (norm_neg _).trans_lt hz, zn⟩

lemma weave_tone (hq : Front q) : Weave True c (fun i => tone (v i)) q := by
  obtain ⟨z,hz,zb⟩ := h.glaze_disk hq
  unfold tone
  simp only [div_eq_mul_inv]
  exact (h.weave_ray hq).mul ((h.weave_glaze hq).mapAt zb
    ((contDiffAt_const.add contDiffAt_id).inv (ne_of_disk hz)))

lemma weave_tremor (hq : Front q) : Weave True c (fun i => tremor (v i)) q :=
  ((h.weave_tone hq).sub (h.center_bead.comp (.plain 0) .self)).div_pin
    fun i _ _ => .of_forall fun he => sub_eq_zero.mpr (tone_zero (v i) he)

lemma weave_light (hq : Front q) : Weave True c (fun i => light (v i)) q :=
  (Weave.plain _).mul ((h.weave_tone hq).map _ Complex.reCLM.contDiff)

lemma weave_twist (hq : Front q) : Weave True c (fun i => Sight.twist (v i)) q :=
  (Weave.plain _).mul ((h.weave_tremor hq).map _ Complex.imCLM.contDiff)

lemma weave_flare (hq : Front q) : Weave True c (fun i => flare (v i)) q :=
  (Weave.plain _).add (Weave.id.fst.mul (h.weave_light hq))

omit [RegTheory] in
lemma flare_blur (hq : Front q) : ∃ t, 0 < t ∧ flare (v 0) q ≈ₛ t := by
  obtain ⟨z,hz,zb⟩ := h.glaze_disk hq
  have d := ne_of_disk hz
  exact ⟨_,right_of_disk hz, ((zb.map (mob_cd d).continuousAt).map
    Complex.continuous_re.continuousAt).congr
      (((Blur.self.add zb).ne d).mono fun hd => (flare_mob hd).symm)⟩

lemma weave_dawn (hq : Front q) : Weave True c (fun i => dawn (v i)) q :=
  weave_readout (h.weave_light hq) _

lemma weave_dusk (hq : Front q) : Weave True c (fun i => dusk (v i)) q :=
  weave_readout (h.weave_twist hq) _

lemma weave_ribbon (hq : Front q) : Weave True c (fun i => ribbon (v i)) q :=
  let ⟨_,hp,hb⟩ := h.flare_blur hq
  (((h.weave_flare hq).inv hb hp.ne').pow 2).smul ((h.weave_dusk hq).map _ J.contDiff)

lemma weave_cord (hq : Front q) : Weave True c (fun i => cord (v i)) q := by
  obtain ⟨_,hp,hb⟩ := h.flare_blur hq
  have hi := cd_ink.of_le (show sheen True ≤ ω from le_top)
  exact ((Weave.plain _).mul (((h.weave_flare hq).inv hb hp.ne').pow 2)).smul
    (((h.weave_dawn hq).map _ hi).add
      ((Weave.id.fst.pow 2).smul ((h.weave_dusk hq).map _ hi)))

omit h [EE.Theory] [RegTheory] in
private lemma scope_dot {g : Hy (Run → Dial → P)} {t}
    (hg : Weave True c g (t*q.1,q.2)) :
    Weave True c (fun i (p : Dial × ℝ) => g i (p.2*p.1.1,p.1.2) ⬝ᵥ p.1.2) (q,t) :=
  (hg.comp (f := fun _ (p : Dial × ℝ) => (p.2*p.1.1,p.1.2))
    (.analytic ((contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd)) .self).dot
      Weave.id.fst.snd

lemma weave_bow (hq : Front q) : Weave True c (fun i => bow (v i)) q :=
  Weave.integral (f := fun i (p : Dial × ℝ) =>
    ribbon (v i) (p.2*p.1.1,p.1.2) ⬝ᵥ p.1.2) zero_le_one fun _ ht =>
      scope_dot (h.weave_ribbon (hq.wind ht))

lemma weave_knot (hq : Front q) : Weave True c (fun i => knot (v i)) q :=
  (Weave.id.snd.apply 0).mul (Weave.integral (f := fun i (p : Dial × ℝ) =>
    p.2 * (cord (v i) (p.2*p.1.1,p.1.2) ⬝ᵥ p.1.2)) zero_le_one fun _ ht =>
      Weave.id.snd.mul (scope_dot (h.weave_cord (hq.wind ht))))

lemma weave_fresco (hq : Front q) : Weave True c (fun i => fresco (v i)) q :=
  (h.weave_flare hq).pair (((Weave.id.fst.pow 2).mul (h.weave_bow hq)).pair
    ((Weave.id.fst.pow 2).mul (h.weave_knot hq)))

lemma kit (i) : Ev (Kit (v i)) := by
  have e : Ev (∀ q, Front q → Ready (v i) q) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨q,hq,b⟩ := Blur.compact compact_front hx
    obtain ⟨_,hp,hb⟩ := h.flare_blur hq
    filter_upwards [((h.weave_flare hq).blur hb i b).ev (lt_mem_nhds hp),
      ((h.weave_light hq).leg i).diff b, ((h.weave_twist hq).leg i).diff b,
      ((h.weave_ribbon hq).leg i).cd b, ((h.weave_cord hq).leg i).cd b,
      ((h.weave_tremor hq).leg i).cd b, ((h.weave_bow hq).leg i).cd b,
      ((h.weave_knot hq).leg i).cd b] with _ p l t r c m w k
    rw [sheen_of trivial] at r
    exact ⟨p,l,t,r,c.continuousAt,m.continuousAt,w.continuousAt,k.continuousAt⟩
  filter_upwards [h.digest i,e] with _ d a
  exact ⟨d, fun {_} => a _⟩

end Prism

/-! ### Changing chart

Suppose q = (s,n), x = n/s, and w = s y is the dimensionless
output of a coordinate map to the Weyl chart (y). Then its scaled
jet (`Stem`) consists of w, the factor applied to unit
azimuth w₀/n₀ and the physical meridian Jacobian. Thus
`look` computes the metric for this chart, in this file
applied to read off the parameters in the reference examples.
-/

open Orbit Egg Pap
open scoped Matrix

def Dome (q : Dial) : Prop := |q.1| ≤ 0.239 ∧ rad q.2 = 1

abbrev Stem := P × ℝ × Block

namespace Scopeglass

def sight (s : ℝ) (w : P) : Dial := (s / rad w,dir w)

def glass (z : Stem) := double (angular z.2.1) z.2.2

def look (v : Dye) (b : ℝ × Stem) :=
  EE.pull (glass b.2) (cloak (fresco v (sight b.1 b.2.1)))

structure Clear (s : ℝ) (z : Stem) : Prop where
  range : 3 * |s| < rad z.1
  width : 0 < z.2.1
  det : 0 < z.2.2.det

def shaped (u d : ℝ) (n : P) : Stem :=
  (Egg.cast u d n,l u d,Egg.jac u d n)

def pureOb (M D : ℝ) (q : Dial) : Stem :=
  shaped (M*q.1) (D*q.1^2) q.2

def bare (m : Mantle) (q : Dial) : Stem :=
  let x := q.1⁻¹ • q.2
  (q.1 • coordinates m x, area (m x), jacmat (coordinates m) x)

variable {s : ℝ} {z : Stem}

lemma Clear.pos (h : Clear s z) : 0 < rad z.1 := lt_of_le_of_lt (by positivity) h.range
lemma Clear.ne (h : Clear s z) : z.1 ≠ 0 := rad_pos_iff.mp h.pos

lemma Clear.front (h : Clear s z) : Front (sight s z.1) :=
  ⟨by
    change |s / rad z.1| ≤ _
    rw [abs_div,abs_of_pos h.pos, div_le_iff₀ h.pos]
    linarith [h.range], rad_dir h.ne⟩

lemma Clear.open (h : Clear s z) : ∀ᶠ q in 𝓝 (s,z), Clear q.1 q.2 := by
  filter_upwards [ContinuousAt.eventually_lt
    (continuousAt_const.mul continuousAt_fst.abs)
    ((continuous_rad.comp (continuous_fst.comp continuous_snd)).continuousAt) h.range,
    (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).eventually
      (lt_mem_nhds h.width), ((continuous_snd.comp
        (continuous_snd.comp continuous_snd)).matrix_det.continuousAt.eventually
          (lt_mem_nhds h.det))] with q hr hw hd
  exact ⟨hr,hw,hd⟩

lemma look_real {v} (h : Kit v) (hs : 0 < s) (hr : 3 ≤ rad (s⁻¹ • z.1)) :
    look v (s,z) = EE.pull (glass z) (cloak (v (s⁻¹ • z.1))) := by
  rw [← h.fresco_compass hr,compass,rad_smul,abs_of_pos (inv_pos.mpr hs),
    dir_smul (inv_pos.mpr hs), mul_inv, inv_inv]
  simp only [look,sight,div_eq_mul_inv]

section cd

variable {U D : E → ℝ} {N : E → P} {a : E} {k : ℕ∞ω}

lemma cd_sight (hu : ContDiffAt ℝ k U a) (hn : ContDiffAt ℝ k N a) (hp : N a ≠ 0) :
    ContDiffAt ℝ k (fun x => sight (U x) (N x)) a :=
  (hu.div ((contDiffAt_rad hp).comp a hn) (rad_pos_iff.mpr hp).ne').prodMk
    ((contDiffAt_dir hp).comp a hn)

lemma cd_angular (hu : ContDiffAt ℝ k U a) :
    ContDiffAt ℝ k (fun x => angular (U x)) a := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  fin_cases i <;> fin_cases j
  exacts [contDiffAt_const,contDiffAt_const,contDiffAt_const,hu]

lemma cd_glass : ContDiff ℝ k glass :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cd_double (cd_angular contDiffAt_snd.fst) contDiffAt_snd.snd

lemma cd_cloak {p : Hue} (hp : p.1 ≠ 0) : ContDiffAt ℝ k cloak p := by
  have hi := (contDiffAt_fst (𝕜 := ℝ) (n := k) (p := p)).inv hp
  exact cd_double (cd_two contDiffAt_fst.neg (contDiffAt_fst.mul contDiffAt_snd.fst)
    (contDiffAt_fst.mul contDiffAt_snd.fst)
    (hi.sub (contDiffAt_fst.mul (contDiffAt_snd.fst.pow 2))))
      ((hi.mul (contDiffAt_const.mul contDiffAt_snd.snd).exp).smul contDiffAt_const)

lemma cd_frame (hn : ContDiffAt ℝ k N a) :
    ContDiffAt ℝ k (fun x => Egg.frame (N x)) a :=
  let h := contDiffAt_pi.mp hn
  cd_two (h 0) (h 1).neg (h 1) (h 0)

lemma cd_shaped (hu : ContDiffAt ℝ k U a) (hd : ContDiffAt ℝ k D a)
    (hn : ContDiffAt ℝ k N a) (hg : Good (U a) (D a)) :
    ContDiffAt ℝ k (fun x => shaped (U x) (D x) (N x)) a := by
  have hl := cd_l hu hd hg
  have ha : ContDiffAt ℝ k (fun x => arrow (U x) (D x) (N x)) a :=
    cd_pair ((contDiffAt_const.sub hu).mul (contDiffAt_pi.mp hn 0))
      (hl.mul (contDiffAt_pi.mp hn 1))
  have hb : ContDiffAt ℝ k (fun x => bar (l (U x) (D x))⁻¹) a :=
    cd_two (hl.inv hg.l_pos.ne') contDiffAt_const contDiffAt_const contDiffAt_const
  exact (cd_cast hu hd hn hg).prodMk (hl.prodMk
    (((cd_frame ha).matrix_mul hb).matrix_mul (cd_frame hn).matrix_transpose))

end cd

end Scopeglass

open Scopeglass

lemma Weave.pull {Q : Prop} {a : E} {f g : Hy (Run → E → Quad)}
    (hf : Weave Q c f a) (hg : Weave Q c g a) :
    Weave Q c (fun i x => EE.pull (f i x) (g i x)) a :=
  (hf.pair hg).map (fun p => EE.pull p.1 p.2)
    ((contDiff_fst.matrix_transpose.matrix_mul contDiff_snd).matrix_mul contDiff_fst)

namespace Prism

variable [EE.Theory] [RegTheory] {v : Hy (Run → Dye)} (h : Prism c v)
include h

lemma weave_cloak {q} (hq : Front q) :
    Weave True c (fun i y => cloak (fresco (v i) y)) q := by
  obtain ⟨_,hp,hb⟩ := h.flare_blur hq
  obtain ⟨p,hc⟩ := (h.weave_fresco hq).exists_blur
  have : p.1 ≠ 0 := (hc.fst.unique hb).trans_ne hp.ne'
  exact (h.weave_fresco hq).mapAt hc (cd_cloak this)

lemma weave_look {s z} (hz : Clear s z) :
    Weave True c (fun i => look (v i)) (s,z) :=
  (Weave.id.snd.map glass cd_glass).pull
    ((h.weave_cloak hz.front).comp (f := fun _ (p : ℝ × Stem) => sight p.1 p.2.1)
      (.analytic (cd_sight contDiffAt_fst contDiffAt_snd.fst hz.ne)) .self)

end Prism

namespace Dome

variable {q : Dial} (hq : Dome q)
include hq

lemma small : 2*q.1 < 1 := by linarith [(abs_le.mp hq.1).2]

lemma good : Good (1*q.1) (0*q.1^2) := by
  rw [one_mul,zero_mul]; exact ⟨by simpa [delta] using hq.small, by linarith [hq.small]⟩

lemma clear : Clear q.1 (pureOb 1 0 q) where
  range := by
    change _ < rad (Egg.cast _ _ _)
    have hg := hq.good
    rw [zero_mul] at hg ⊢
    apply lt_of_pow_lt_pow_left₀ 2 (rad_nonneg _)
    rw [rad_cast_sq hg, hq.2,one_pow,mul_one,delta]
    apply lt_add_of_lt_of_nonneg _ (by positivity)
    nlinarith [(abs_le.mp hq.1).2, pow_le_pow_left₀ (abs_nonneg _) hq.1 2]
  width := hq.good.l_pos
  det := hq.good.det_pos hq.2

lemma rad_lower (hs : 0 < q.1) : 4.184 ≤ rad (q.1⁻¹ • q.2) := by
  rw [rad_ray hs hq.2, le_inv_comm₀ (by norm_num) hs]
  exact (abs_le.mp hq.1).2.trans (by norm_num)

end Dome

namespace Scopeglass

/-- Metric match in the two reference cases, to identify
parameters and control the normalized Kerr sheet sharply. -/
def Fit (v : Dye) (a : ℝ) : Prop :=
  ∀ q, Dome q → 0 < q.1 →
    look v (q.1,pureOb 1 (a^2) q) = Yolk.seed q.1 (a*q.1) q.2

variable {a : ℝ} {q : Dial} {m : Mantle}

lemma bare_eq (hq : Dome q) (hs : 0 < q.1)
    (hm : m (q.1⁻¹ • q.2) = Yolk.raw 1 a (q.1⁻¹ • q.2))
    (he : coordinates m =ᶠ[𝓝 (q.1⁻¹ • q.2)] ob 1 (a^2)) :
    bare m q = pureOb 1 (a^2) q := by
  have hr := hq.rad_lower hs
  have hp : 0 < rad (q.1⁻¹ • q.2) := by linarith
  have hx : 2*1 < rad (q.1⁻¹ • q.2) := by linarith
  have hsafe : Safe 1 (a^2) (q.1⁻¹ • q.2) := ⟨hp, good_of (sq_nonneg _) hp hx⟩
  simp only [bare,pureOb,shaped]
  rw [hm, he.eq_of_nhds, he.jacmat_eq, Yolk.area_raw hp hx, hsafe.jac_eq,
    ob, rad_ray hs hq.2, inv_inv, cast_smul, smul_inv_smul₀ hs.ne',
    dir_smul (inv_pos.mpr hs), dir, hq.2, inv_one, one_smul]

lemma angular_fiber (r f b : ℝ) :
    EE.pull (angular r) (Pap.fiber f b) =
      !![-f, r*f*b; r*f*b, r^2 * (f⁻¹-f*b^2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [EE.pull,angular,Pap.fiber] <;> ring

lemma look_fiber (v s z) :
    Orbit.gram (look v (s,z)) =
      let q := sight s z.1
      EE.pull (angular z.2.1) (Pap.fiber (flare v q) (q.1^2 * bow v q)) := by
  simp only [look,glass,cloak,stone,double_gram,gram_double,fresco]

lemma pureOb_zero (M D : ℝ) {n} (hn : rad n = 1) :
    pureOb M D (0,n) = (n,1,1) := by
  have e : l 0 0 = 1 := by simp [l,delta]
  have a : arrow 0 0 n = n := vec_ext (by simp [arrow]) (by simp [arrow,e])
  have b : bar 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [bar]
  have x : Egg.cast 0 0 n = n := vec_ext (by simp [Egg.cast,e]) (by simp [Egg.cast])
  simp [pureOb,shaped,e,x,Egg.jac,a,b,mul_eq_one_comm.mp (frame_orth hn)]

lemma sight_unit (s) {n} (hn : rad n = 1) : sight s n = (s,n) := by simp [sight,dir,hn]

lemma cd_pureOb (M D : ℝ) (hg : Good (M*q.1) (D*q.1^2)) :
    ContDiffAt ℝ ω (pureOb M D) q :=
  cd_shaped (contDiffAt_const.mul contDiffAt_fst)
    (contDiffAt_const.mul (contDiffAt_fst.pow 2)) contDiffAt_snd hg

lemma pureOb_limit (M D : ℝ) {n} (hn : rad n = 1) :
    Tendsto (fun s => pureOb M D (s,n)) (𝓝 0) (𝓝 (n,1,1)) := by
  rw [← pureOb_zero M D hn]
  have h := cd_pureOb (q := (0,n)) M D (by constructor <;> simp [delta])
  exact h.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

lemma Fit.identify {v} (hf : Fit v a) (h : Kit v) : mass v = 1 ∧ spin v = a := by
  let n : P := Pi.single 0 1
  have un : rad n = 1 := unit 0
  let z (s : ℝ) := pureOb 1 (a^2) (s,n)
  let y (s : ℝ) := sight s (z s).1
  have e : ∀ᶠ s in 𝓝[>] 0,
      (rad (z s).1)⁻¹ * light v (y s) = -2 ∧
      (z s).2.1 * flare v (y s) * ((rad (z s).1)⁻¹^2 * bow v (y s)) = -2*a := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 0.239)] with s hs
    have hd : Dome (s,n) := ⟨(abs_of_pos hs.1).trans_le hs.2,un⟩
    have he : look v (s,z s) = Yolk.seed s (a*s) n := hf _ hd hs.1
    have hf := congrArg Orbit.gram he
    rw [look_fiber,Yolk.gram_seed] at hf
    change EE.pull (angular _) (Pap.fiber (flare v (y s)) ((y s).1^2 * bow v (y s))) = _ at hf
    rw [angular_fiber,Yolk.shell, show Yolk.sig (a*s) n = 1 by simp [Yolk.sig,n]] at hf
    have F : -flare v (y s) = -1 + 2*s := by
      simpa using congrArg (fun m => m 0 0) hf
    have G : (z s).2.1 * flare v (y s) * ((y s).1^2 * bow v (y s)) = -(2*s)*(a*s) := by
      simpa [n] using congrArg (fun m => m 0 1) hf
    have eq : (y s).1 = s * (rad (z s).1)⁻¹ := div_eq_mul_inv ..
    rw [flare,eq] at F
    rw [eq] at G
    constructor
    · apply mul_left_cancel₀ hs.1.ne'
      linear_combination -F
    · apply mul_left_cancel₀ (pow_ne_zero 2 hs.1.ne')
      linear_combination G
  have zt : Tendsto z (𝓝[>] 0) (𝓝 (n,1,1)) :=
    (pureOb_limit _ _ un).mono_left nhdsWithin_le_nhds
  have zw : Tendsto (fun s => (z s).1) (𝓝[>] 0) (𝓝 n) :=
    (continuous_fst.tendsto _).comp zt
  have zl : Tendsto (fun s => (z s).2.1) (𝓝[>] 0) (𝓝 1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp zt
  have rt : Tendsto (fun s => rad (z s).1) (𝓝[>] 0) (𝓝 1) := by
    simpa [un,Function.comp_def] using (continuous_rad.tendsto n).comp zw
  have yt : Tendsto y (𝓝[>] 0) (𝓝 (0,n)) := by
    rw [← sight_unit 0 un]
    have d : ContDiffAt ℝ ω (fun p => sight p.1 p.2) (0,n) :=
      cd_sight contDiffAt_fst contDiffAt_snd (rad_pos_iff.mp (un.symm ▸ one_pos))
    exact d.continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds zw)
  have r := h.ready (front_zero un)
  have cf : ContinuousAt (flare v) (0,n) :=
    continuousAt_const.fun_add (continuousAt_fst.fun_mul r.light.continuousAt)
  have rt := rt.inv₀ one_ne_zero
  have ht := tendsto_nhds_unique_of_eventuallyEq
    (rt.mul (r.light.continuousAt.tendsto.comp yt)) tendsto_const_nhds (eventually_and.mp e).1
  have ha := tendsto_nhds_unique_of_eventuallyEq
    ((zl.mul (cf.tendsto.comp yt)).mul ((rt.pow 2).mul (r.bow.tendsto.comp yt)))
    tendsto_const_nhds (eventually_and.mp e).2
  rw [flare_zero,h.bow_zero un] at ha
  simp [n] at ha
  rw [light_zero] at ht
  constructor <;> linarith

structure Record (m : Mantle) : Prop where
  kit : Kit (dye m)
  bare_look {q : Dial} : Dome q → 0 < q.1 →
    look (dye m) (q.1,bare m q) = m (q.1⁻¹ • q.2)

structure Stock (m : Mantle) (a : ℝ) : Prop extends Record m where
  raw {x : P} : 3.9 ≤ rad x → m x = Yolk.raw 1 a x
  coords {x : P} : 3.9 ≤ rad x → coordinates m x = ob 1 (a^2) x

namespace Stock

variable (h : Stock m a)
include h

lemma bare_pure (hq : Dome q) (hs : 0 < q.1) :
    bare m q = pureOb 1 (a^2) q := by
  have hx := lt_of_lt_of_le (by norm_num : (3.9:ℝ) < _) (hq.rad_lower hs)
  exact bare_eq hq hs (h.raw hx.le)
    ((continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ h' => h.coords h'.le)

lemma fit : Fit (dye m) a := by
  intro q hq hs
  rw [← h.bare_pure hq hs,h.bare_look hq hs,h.raw ((hq.rad_lower hs).trans' (by norm_num)),
    Yolk.raw, rad_ray hs hq.2, inv_inv,dir_smul (inv_pos.mpr hs),dir,hq.2,inv_one,one_smul,one_mul]

lemma mass : Sight.mass (dye m) = 1 := (h.fit.identify h.kit).1
lemma spin : Sight.spin (dye m) = a := (h.fit.identify h.kit).2

end Stock

end Scopeglass

namespace Season

variable [EE.Theory] [RegTheory] {m : Hy (Run → Mantle)} (h : Season c m)
include h

lemma record (i) : Ev (Record (m i)) := by
  have kit := h.prism.kit i
  have e : Ev (∀ q, Dome q → 0 < q.1 →
      look (dye (m i)) (q.1,bare (m i) q) = m i (q.1⁻¹ • q.2)) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ev_imp.mpr fun hs => ?_
    let x : Hy P := q.1⁻¹ • q.2
    have hx : Ev (4.184 ≤ rad x) := by
      filter_upwards [hq,hs] with _ hq hs
      exact hq.rad_lower hs
    obtain ⟨r,hr,hy⟩ := h.image i ⟨_,by norm_num,hx⟩
    filter_upwards [kit,hs,hy,h.painting i (hx.mono fun h => h.trans' (by norm_num))]
      with _ hk hp hr' he
    have eq : q.1⁻¹ • (bare (m i) q).1 = coordinates (m i) x := inv_smul_smul₀ hp.ne' _
    rw [look_real hk hp (by rw [eq]; exact hr.le.trans hr'),eq]
    exact he
  filter_upwards [kit,e] with _ hk e
  exact ⟨hk, fun {_} => e _⟩

private lemma stock {i : Run} {a : Hy ℝ}
    (hm : ∀ x : Hy P, Far 3.8 x → Ev (m i x = Yolk.raw 1 a x))
    (hw : ∀ x : Hy P, Far 3.8 x → Ev (coordinates (m i) x = ob 1 (a^2) x)) :
    Ev (Stock (m i) a) := by
  have e : Ev (∀ x, 3.9 ≤ rad x → m i x = Yolk.raw 1 a x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => hm x ⟨_,by norm_num,hx⟩
  have w : Ev (∀ x, 3.9 ≤ rad x → coordinates (m i) x = ob 1 (a^2) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => hw x ⟨_,by norm_num,hx⟩
  filter_upwards [h.record i,e,w] with _ r e w
  exact ⟨r,fun {_} => e _,fun {_} => w _⟩

lemma stock_zero : Ev (Stock (m 0) 0) :=
  h.stock (fun _ => h.zero) fun _ hx => by
    simpa [reference] using h.ref_zero hx

lemma stock_one : Ev (Stock (m 1) (c.ε 0)) :=
  h.stock (fun _ => h.one) (fun _ => h.ref_one)

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

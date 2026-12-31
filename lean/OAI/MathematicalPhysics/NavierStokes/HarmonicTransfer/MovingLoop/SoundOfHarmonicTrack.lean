module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZJet
import OAI.Analysis.AsymptoticField.VectorIdentities

/-!
# Sound of a harmonic track

* `Kernel`: joint jet bounds on unit balls at three levels (ordinary,
  polylog, and sharp norm), for functions like polynomials with limited
  coefficients.
* Instantaneous maps of zonal commands to physical velocity and potential.
* The resulting playback fields, including axial strain.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open StandardScale OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField Set Meridian
open scoped FastNormed FastCol FastAv

variable [Scale]

section
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]
variable {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [Model Z (fun _ => Z₀)] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [ModelNorm Z (fun _ => Z₀)]

structure Kernel (f : X → Y) : Prop where
  reg : Regular f
  jet {x} : ‖x‖ ≤ 1 → JetBound {d | ‖d‖ ≤ 1} f x 1
  vjet {v : VScale} {x} : v.le (cmag x) 1 → StandardScale.VJet v (v.ball 1) f x 1

namespace Kernel

variable {f : X → Y}

theorem id : Kernel (fun x : X => x) where
  reg := .id
  jet h := .id h (fun _ a => a)
  vjet h := .id h (Subset.refl _)

section

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem const {y : Y} (h : Limited y) : Kernel (fun _ : X => y) where
  reg := .const _
  jet _ := (JetBound.const _).mono h.norm
  vjet _ := .const (VScale.of_arch _ h)

theorem comp {g : Y → Z} (hg : Kernel g) (hf : Kernel f) :
    Kernel (fun x => g (f x)) where
  reg := hg.reg.after hf.reg
  jet h := (hg.jet (hf.jet h).norm).comp_ball (hf.jet h)
  vjet h := (hg.vjet (hf.vjet h).eval).comp_ball (hf.vjet h)

theorem prod {g : X → Z} (hf : Kernel f) (hg : Kernel g) :
    Kernel (fun x => (f x, g x)) where
  reg := hf.reg.prod hg.reg
  jet h := ((hf.jet h).prod (hg.jet h)).mono (by simp)
  vjet h := (hf.vjet h).prod (hg.vjet h)

end

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem cd {d} (hf : Kernel f) (hd : Limited d) : Kernel (dirDerivWithin univ d f) where
  reg := hf.reg.cd uniqueDiffOn_univ d
  jet h := (hf.jet h).cd hd.norm
  vjet h := (hf.vjet h).cd (VScale.of_arch _ hd)

section

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem fst {g : X → Y × Z} (hg : Kernel g) : Kernel (fun x => (g x).1) where
  reg := hg.reg.fst
  jet h := (hg.jet h).fst
  vjet h := (hg.vjet h).fst

theorem snd {g : X → Y × Z} (hg : Kernel g) : Kernel (fun x => (g x).2) where
  reg := hg.reg.snd
  jet h := (hg.jet h).snd
  vjet h := (hg.vjet h).snd

theorem neg {g : X → Y} (hg : Kernel g) : Kernel (fun x => -g x) where
  reg := hg.reg.neg
  jet h := (hg.jet h).neg
  vjet h := (hg.vjet h).neg

theorem add {g : X → Y} (hf : Kernel f) (hg : Kernel g) :
    Kernel (fun x => f x + g x) where
  reg := hf.reg.add hg.reg
  jet h := ((hf.jet h).add (hg.jet h)).mono (by simp)
  vjet h := (hf.vjet h).add (hg.vjet h)

theorem sum {ι : Type} {g : ι → X → Y} (s : Finset ι) (hg : ∀ i, Kernel (g i)) :
    Kernel (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; exact const limited_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]; exact (hg i).add ih

theorem smul {g : X → 𝓡} (hg : Kernel g) (hf : Kernel f) :
    Kernel (fun x => g x • f x) where
  reg := hg.reg.smul hf.reg
  jet h := ((hg.jet h).smul (hf.jet h)).mono (by simp)
  vjet h := by simpa only [mul_one] using (hg.vjet h).smul (hf.vjet h)

theorem mul {p q : X → 𝓡} (hp : Kernel p) (hq : Kernel q) :
    Kernel (fun x => p x * q x) := hp.smul hq

theorem pow {p : X → 𝓡} (hp : Kernel p) (n : ℕ) :
    Kernel (fun x => p x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const limited_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hp

end

variable {ι : Type} [Fintype ι] {g : X → ι → Y}

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem apply (hg : Kernel g) (i : ι) : Kernel (fun x => g x i) where
  reg := hg.reg.apply i
  jet h := (hg.jet h).apply i
  vjet h := (hg.vjet h).apply i

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem pi (hg : ∀ i, Kernel (fun x => g x i)) : Kernel g where
  reg := .pi (fun i => (hg i).reg)
  jet h := .pi zero_le_one (fun i => (hg i).jet h)
  vjet h := .pi (fun i => (hg i).vjet h)

theorem stamp {f : 𝓡 → X} {g : X × Y → Z} {t y}
    (j : Kernel g) (hf : JetBound {v | ‖v‖ ≤ 1} f t 1) (hy : ‖y‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} (fun p => g (f p.1, p.2)) (t, y) 1 := by
  let S : Set (𝓡 × Y) := {v | ‖v‖ ≤ 1}
  have i : PositiveOrderJetBound S (fun p => p) (t, y)
      ({v | ‖v‖ ≤ 1} ×ˢ {v | ‖v‖ ≤ 1}) :=
    .id (by simp) (by simp [S, Prod.norm_def, subset_def])
  have k := (hf.comp i.fst).prod (i.snd.cjet hy)
  have h := k.mono (max_le le_rfl le_rfl)
  exact JetBound.comp_ball (f := fun p : 𝓡 × Y => (f p.1, p.2)) (j.jet h.norm) h

end Kernel
end

namespace Chord

/-! ## Instantaneous fields

For the meridian velocity we take derivatives of the divided stream,
evaluating then at `a = r²/2`.
-/

abbrev Notes (b : ℕ) := Fin (b + 1) → 𝓡

theorem half_lim : Limited ((2 : 𝓡)⁻¹) := by
  simpa only [fixed_inv, fixed_ofNat] using limited_fixed ((2 : ℝ)⁻¹)

theorem kbin {k} {p : Bin k 𝓡} (hp : Limited p) :
    Kernel p.eval :=
  .sum _ (fun i =>
    ((Kernel.const (hp.apply i)).mul (Kernel.id.fst.pow _)).mul (Kernel.id.snd.pow _))

/-- Conversion from meridian coordinates (r,z) to (a,z). -/
def belt (v : Plane) : Plane := (v.1 ^ 2 / 2, v.2)

theorem kbelt : Kernel belt := by
  unfold belt
  simp only [div_eq_mul_inv]
  exact ((Kernel.id.fst.pow _).mul (.const half_lim)).prod Kernel.id.snd

theorem kcyl : Kernel cyl := by
  unfold cyl
  simp only [div_eq_mul_inv]
  exact ((((Kernel.id.apply 0).pow _).add ((Kernel.id.apply 1).pow _)).mul
    (.const half_lim)).prod (Kernel.id.apply _)

variable {b : ℕ}
local notation "D" => Notes b × Plane

/-- Harmonic potential. -/
def phi (q : Notes b × AsymptoticVector3) : 𝓡 :=
  ∑ i, q.1 i * (zpot 𝓡 i.val).eval (cyl q.2)

theorem kphi : Kernel (phi (b := b)) :=
  .sum _ (fun i => (Kernel.id.fst.apply i).mul
    ((kbin (limited_zpot _)).comp (kcyl.comp Kernel.id.snd)))

/-- Stream divided by `a`. Joint derivatives help apply `Kernel`. -/
def base (p : D) := (Avg.fieldPoly p.1).eval p.2
/-- Radial velocity divided by the radius. -/
def radial (p : D) := -dirDerivWithin univ (0, (0, 1)) base p / 2
def vertical (p : D) := base p + p.2.1 * dirDerivWithin univ (0, (1, 0)) base p

theorem kbase : Kernel (base (b := b)) := by
  unfold base
  simp_rw [fieldPoly_eval]
  exact .sum _ (fun i =>
    (Kernel.id.fst.apply i).mul ((kbin (limited_zon _)).comp Kernel.id.snd))

theorem kradial : Kernel (radial (b := b)) := by
  unfold radial
  simp_rw [div_eq_mul_inv]
  exact (kbase.cd (by simp)).neg.mul (.const half_lim)

theorem kvertical : Kernel (vertical (b := b)) :=
  kbase.add (Kernel.id.snd.fst.mul (kbase.cd (by simp)))

theorem dirDerivWithin_base (c : Notes b) (x v) :
    dirDerivWithin univ (0, v) base (c, x) = fderiv 𝓡 (Avg.fieldPoly c).eval x v := by
  rw [← kbase.reg.atPoint.dirDerivWithin_right, dirDerivWithin_univ]
  rfl

/-- Meridian velocity on (a,z). -/
def push (p : D) := ham (Avg.fieldPoly p.1).stream p.2

theorem push_pair (c : Notes b) (x) :
    push (c, x) = (2 * x.1 * radial (c, x), vertical (c, x)) := by
  unfold push ham PolyB.stream radial vertical
  rw [fderiv_fun_mul differentiableAt_fst ((Avg.fieldPoly c).diff _)]
  simp [dirDerivWithin_base, fderiv_fst]
  unfold base
  constructor <;> ring

/-- Meridian velocity on (r,z). -/
def wind (p : D) : Plane :=
  (p.2.1 * radial (p.1, belt p.2), vertical (p.1, belt p.2))

theorem kwind : Kernel (wind (b := b)) :=
  let i : Kernel (fun p : D => (p.1, belt p.2)) := Kernel.id.fst.prod (kbelt.comp Kernel.id.snd)
  (Kernel.id.snd.fst.mul (kradial.comp i)).prod (kvertical.comp i)

theorem push_belt (c : Notes b) (v) :
    push (c, belt v) = (v.1 * (wind (c, v)).1, (wind (c, v)).2) := by
  rw [push_pair, wind]
  simp [belt]; ring

theorem wind_smul (a : 𝓡) (c : Notes b) (v) :
    wind (a • c, v) = a • wind (c, v) := by
  simp only [wind, radial, vertical, dirDerivWithin_base]
  simp [base, fieldPoly_eval_smul, fderiv_const_mul ((Avg.fieldPoly c).diff (belt v))]
  constructor <;> ring

theorem cd_belt (v w : Plane) : HasRegularDerivAlongAt v w belt (v.1 * w.1, w.2) := by
  unfold belt
  jets
  simp; ring

theorem wind_div (c : Notes b) (v) :
    (wind (c, v)).1 + v.1 * ((dirDerivWithin univ (1, 0) (fun y => wind (c, y)) v).1 +
      (dirDerivWithin univ (0, 1) (fun y => wind (c, y)) v).2) = 0 := by
  have reg : Regular (Avg.fieldPoly c).stream := RegularOn.id.fst.mul (regular_right kbase.reg c)
  let U (x) := push (c, x)
  let W (v) := wind (c, v)
  have h : div2 U (belt v) = 0 := div2_ham reg.atPoint
  rw [div2, ← dirDerivWithin_univ, ← dirDerivWithin_univ] at h
  have e (w) :
      (w.1 * (W v).1 + v.1 * (dirDerivWithin univ w W v).1, (dirDerivWithin univ w W v).2) =
      dirDerivWithin univ (v.1 * w.1, w.2) U (belt v) := by
    have d := ((regular_right kwind.reg c).atPoint (x := v)).cdat w
    have k := ((cd_belt v w).after U (regularAt_ham reg.atPoint)).eqn
    unfold U at k
    simp_rw [push_belt] at k
    exact ((HasRegularDerivAlongAt.id.fst.mul d.fst).prod d.snd).eqn.symm.trans k
  have r := congrArg Prod.fst (e (1, 0))
  have z := congrArg Prod.snd (e (0, 1))
  simp only [one_mul, mul_one, mul_zero] at r z
  rw [show (v.1, (0 : 𝓡)) = v.1 • ((1, 0) : Plane) by simp, dirDerivWithin_smul_dir, Prod.smul_fst,
    smul_eq_mul] at r
  rw [mul_add, ← add_assoc, r, z, ← mul_add, h, mul_zero]

theorem phi_zero (x) : phi ((0 : Notes b), x) = 0 := by simp [phi]

theorem wind_zero (v) : wind ((0 : Notes b), v) = 0 := by
  simpa using wind_smul 0 (0 : Notes b) v

theorem cyl_rev (θ v) : cyl (rev θ v) = belt v := by
  simp [rev, cyl, belt]
  linear_combination v.1 ^ 2 * csin_sq_add_ccos_sq θ

section
variable [HarmTheory]
section
variable [HarmCol]

theorem eval_h (c : Notes b) (x) {i} (hi : i ≠ 2) :
    VJet.ceval (zjet c) x i = radial (c, cyl x) * x i := by
  rw [ceval_zjet_horizontal c hi, radial, dirDerivWithin_base]

theorem eval_v (c : Notes b) (x) :
    VJet.ceval (zjet c) x 2 = vertical (c, cyl x) := by
  rw [ceval_zjet_vertical]
  exact congrArg Prod.snd (push_pair _ _)

theorem eval_rev (c : Notes b) (θ v) :
    VJet.ceval (zjet c) (rev θ v) = rev θ (wind (c, v)) := by
  ext i; fin_cases i
  · rw [eval_h _ _ (by decide), cyl_rev]
    simp [rev, wind]; ring
  · rw [eval_h _ _ (by decide), cyl_rev]
    simp [rev, wind]; ring
  · exact (eval_v ..).trans (by rw [cyl_rev]; rfl)

end

variable [HarmColAlgebra]

theorem grad (c : Notes b) :
    cgrad univ (fun x => phi (c, x)) = VJet.ceval (zjet c) := by
  have e : VJet.cpotential (zjet c) = (fun x => phi (c, x)) := funext (cpotential_zjet c)
  rw [← e, VJet.cgrad_cpotential]

theorem lap [HarmCol] (c : Notes b) (x) :
    clap univ (fun y => phi (c, y)) x = 0 := by
  rw [← ((regular_right kphi.reg c).atPoint (x := x)).cdiv_cgrad, grad, VJet.cdiv_ceval]

end

/-! ## In a horizontally contracting pipe -/

def shift (s : 𝓡) (c : Notes b) (x : AsymptoticVector3) :=
  (c, cyl (tube s x))

/-- 3D velocity in anisotropic units (axial strain divided out in horizontal component). -/
def pipe (p : (𝓡 × Notes b) × AsymptoticVector3) : AsymptoticVector3 :=
  let q := shift p.1.1 p.1.2 p.2
  ![radial q * p.2 0, radial q * p.2 1, vertical q]

theorem kpipe : Kernel (pipe (b := b)) := by
  let X := (𝓡 × Notes b) × AsymptoticVector3
  have k := Kernel.id (X := X)
  have t : Kernel (fun p : X => tube p.1.1 p.2) := by
    apply Kernel.pi
    intro i; fin_cases i
    · exact k.fst.fst.mul (k.snd.apply 0)
    · exact k.fst.fst.mul (k.snd.apply 1)
    · exact k.snd.apply 2
  have g := k.fst.snd.prod (kcyl.comp t)
  have f := kradial.comp g
  apply Kernel.pi
  intro i; fin_cases i
  · exact f.mul (k.snd.apply 0)
  · exact f.mul (k.snd.apply 1)
  · exact kvertical.comp g

theorem shift_zero (s) (c : Notes b) : shift s c 0 = (c, 0) := by
  simp [shift, cyl, tube]

theorem dshift (s) (c : Notes b) (x) :
    HasRegularDerivAlongAt 0 x (shift s c) (0, (0, x 2)) := by
  unfold shift cyl
  simp [tube]
  jets
  simp

theorem pipe_zero (s) {c : Notes b} (hc : c 0 = 0) : pipe ((s, c), 0) = 0 := by
  ext i; fin_cases i <;>
    simp [pipe, shift_zero, vertical, base, PolyB.eval_origin]
  simp [Avg.fieldPoly, hc]

theorem radial_origin (hb : 0 < b) (c : Notes b) :
    radial (c, 0) = -c ⟨1, by omega⟩ / 2 := by
  rw [radial, dirDerivWithin_base, PolyB.axial_origin _ hb]
  simp [Avg.fieldPoly, zon, zonCoeff]

theorem vertical_origin (c : Notes b) z :
    dirDerivWithin univ (0, (0, z)) vertical (c, 0) = radial (c, 0) * -(2 * z) := by
  rw [show ((0 : Notes b), (0, z)) = z •
    ((0 : Notes b), ((0, 1) : Plane)) by simp, dirDerivWithin_smul_dir]
  have j := kbase.reg.atPoint (x := (c, 0))
  have e := ((j.cdat (0, (0, 1))).add
    (HasRegularDerivAlongAt.id.snd.fst.mul ((j.cd (0, (1, 0))).cdat _))).eqn
  rw [radial]
  unfold vertical
  rw [e]
  simp
  ring

theorem pipe_dirDerivWithin (s) (c : Notes b) (x) :
    dirDerivWithin univ x (fun y => pipe ((s, c), y)) 0 =
      radial (c, 0) • ![x 0, x 1, -(2 * x 2)] := by
  have d := dshift s c x
  have h (j) : HasRegularDerivAlongAt 0 x
    (fun y => radial (shift s c y) * y j) (radial (c, 0) * x j) := by
    simpa only [Pi.zero_apply, mul_zero, zero_add, shift_zero] using
      (d.after radial kradial.reg.atPoint).mul (HasRegularDerivAlongAt.id.apply j)
  apply HasRegularDerivAlongAt.eqn
  apply HasRegularDerivAlongAt.pi
  intro i; fin_cases i
  · exact h 0
  · exact h 1
  · have e := d.after vertical kvertical.reg.atPoint
    rw [shift_zero, vertical_origin] at e
    exact e

theorem pipe_linear {s} {c : Notes b} {x} (hz : c 0 = 0)
    (hs : ‖s‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖pipe ((s, c), x) - radial (c, 0) • ![x 0, x 1, -(2 * x 2)]‖ ≤ ‖x‖ ^ 2 := by
  suffices ‖pipe ((s, c), 0 + x) - pipe ((s, c), 0) -
      dirDerivWithin univ x (fun y => pipe ((s, c), y)) 0‖ ≤ ‖x‖ ^ 2 by
    simpa only [pipe_zero s hz, pipe_dirDerivWithin, zero_add, sub_zero]
  refine (regular_right kpipe.reg (s, c)).linearize_le uniqueDiffOn_univ (fun _ _ => mem_univ _) ?_
  intro t ht
  have b : ‖((s, c), 0 + t • x)‖ ≤ 1 := by
    simp [Prod.norm_def, hs, hc, norm_smul]
    exact ProductBound.le_one (by simpa using norm_mono ht.1 ht.2) (norm_nonneg _) hx
  have j := JetBound.right (Q := Metric.closedBall 0 1)
    (kpipe.jet b) (by simp [MapsTo, Prod.norm_def])
  simpa [sq] using ((j.dirDerivWithin_ball zero_lt_one x).dirDerivWithin_ball zero_lt_one x).norm

theorem eval_pipe [HarmTheory] [HarmCol] {s} (hs : s ≠ 0) (c : Notes b) (x) :
    tube s⁻¹ (VJet.ceval (zjet c) (tube s x)) = pipe ((s, c), x) := by
  rw [tube, eval_v, eval_h _ _ (by decide : (0 : Fin 3) ≠ 2),
    eval_h _ _ (by decide : (1 : Fin 3) ≠ 2)]
  have h (u v : 𝓡) : s⁻¹ * (u * (s * v)) = u * v := by field_simp
  simp [pipe, tube, shift, h]

end Chord

/-! ## Playback fields -/

variable [Score] [Track]
open Chord

/-- Time-dependent meridian velocity under playback. -/
def air (p : 𝓡 × Plane) := wind (tone p.1, p.2)
/-- Time-dependent 3D potential. -/
def music (p : 𝓡 × AsymptoticVector3) := phi (tone p.1, p.2)

@[implicit_reducible] def setWind (n : Plane → Plane) : Wind where
  nu := n
  u := air
  potential := music

theorem regular_air : Regular air :=
  kwind.reg.after ((regular_tone.after RegularOn.id.fst).prod RegularOn.id.snd)

theorem regular_music : Regular music :=
  kphi.reg.after ((regular_tone.after RegularOn.id.fst).prod RegularOn.id.snd)

theorem jet_air (t) {v} (h : ‖v‖ ≤ 1) :
    JetBound {d | ‖d‖ ≤ 1} air (t, v) 1 :=
  kwind.stamp (jet_tone t) h

theorem jet_music (t) {z} (h : ‖z‖ ≤ 1) :
    JetBound {d | ‖d‖ ≤ 1} music (t, z) 1 :=
  kphi.stamp (jet_tone t) h

theorem div_air (t v) :
    (air (t, v)).1 + v.1 * ((dirDerivWithin univ (0, (1, 0)) air (t, v)).1 +
      (dirDerivWithin univ (0, (0, 1)) air (t, v)).2) = 0 := by
  rw [← (regular_air.atPoint (x := (t, v))).dirDerivWithin_right, ← (regular_air.atPoint
    (x := (t, v))).dirDerivWithin_right]
  exact wind_div _ _

section
variable [HarmTheory] [HarmColAlgebra]

theorem track_setWind (n) : letI := setWind n; TrackMatches := by
  let := setWind n
  exact { eval_tone t := (Chord.grad (tone t)).symm }

variable [HarmCol]

theorem grad_music (t θ v) :
    cgrad univ (fun z => music (t, z)) (rev θ v) = rev θ (air (t, v)) :=
  (congrFun (Chord.grad (tone t)) _).trans (eval_rev (tone t) θ v)

theorem lap_music (t z) : clap univ (fun y => music (t, y)) z = 0 := Chord.lap (tone t) z

end

variable [Params] [Contraction]

theorem strain_ok [HarmTheory] [HarmCol] [MovingLoop]
    (quiet : ∀ t, tone t 0 = 0) (match_strain : ∀ t, radial (tone t, 0) = strainRate t)
    (h : ∀ p, ‖shrink p.1‖ ≤ ‖r p‖) : Strain := by
  have e : thinWind = fun p => pipe ((shrink p.1, tone p.1), p.2) :=
    funext (fun p => eval_pipe (Contraction.pos _).ne' _ _)
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [e]
    exact (kpipe (b := voice)).reg.after
      (((Contraction.reg.prod regular_tone).after RegularOn.id.fst).prod RegularOn.id.snd)
  · intro t x hx
    rw [e]
    exact kpipe.stamp (f := fun t => (shrink t, tone t))
      (((Contraction.jet t).prod (jet_tone t)).mono (max_le (shrink_upper t) le_rfl)) hx
  · intro t x hx
    rw [e, ← match_strain]
    exact pipe_linear (quiet t) (shrink_upper t) (jet_tone t).norm hx

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes

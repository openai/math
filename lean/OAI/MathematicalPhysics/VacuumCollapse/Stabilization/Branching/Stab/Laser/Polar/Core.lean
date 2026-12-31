module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.PolarReefCove
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserPolarGeometry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar

/-!
# Local expansion at a focus: fields and equations

For Hl (see also [V] K).
A `State` here consists of three absolute-size fields of **increments**,
so that it is zero at the exact base solution. The coordinates are
local node coordinates, but the equations use chamber components and
chamber (Eulerian) derivatives.

A story is a family of states in the signed expansion parameter b;
b⁴ is the wavelength. We restrict to a diamond in spacetime. We
examine the residuals in two ways, the outer and inner limits (see
`Polar.Foundation`). Ultimately we evaluate at b=a.

Crucially, we use *one* state, defined globally on such a diamond,
including through the core. In particular we use **one phase** to
modulate the fast variable throughout, blended from two phases,
and delete the eikonal term only in suitable angular caps.

See the definitions below, including for internal (ultrapower) stories.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Shop

/-- A pair, one per half-cone. -/
abbrev Phases := Half → PhaseFn

/-- Local mean change, phases change and wave. The wave itself contributes
after multiplication by b⁴ and composition in its last argument. -/
abbrev State := MeanFn × Phases × WaveFn
abbrev Story := ℝ → State

/-! ### Cutoffs and blending -/

/-- Suppress near-axis: one at p≤.7, zero at p≥.8. -/
def fringe (p : ℝ) := Real.smoothTransition (8 - 10 * p)

/-- Angle relative to ± the aiming direction. -/
def aim (h : Half) (v : V 3) := h.sign * dir v 2

def cap (h : Half) (v : V 3) := Real.smoothTransition (8 * aim h v - 1)

/-- The coefficient blending phase h into the absolute phase. -/
def mix (h : Half) (p : ℝ) (v : V 3) := fringe p * cap h v

def blend (p : ℝ) (v : V 3) (f : Half → ℝ) :=
  mix .out p v * f .out + mix .back p v * f .back

/-- Phase of the leading inner waves.
Homogeneous outside a ball, with value ∓r in the ± caps there. -/
def innerPhase (X : V 3) : ℝ :=
  let p := (kap 1 (tx 0 X))⁻¹
  blend p X (fun h => fringe p * (-h.sign * rad X))

/-- Fraction of the eikonal term deleted.
On its support, one half's mix coefficient is one and the other's zero. -/
def mask (p : ℝ) (v : V 3) :=
  Real.smoothTransition (4 - 12 * p) *
  Real.smoothTransition (12 * (dir v 2)^2 - 2)

/-- Guard for inner eikonal accuracy; increases with diamond size
so we can also shrink in this variable. -/
def guard (d : ℝ) := 1/2 + d

/-- Eikonal and wave residuals. -/
abbrev Res := Phases × WaveFn

end Shop

open Shop

namespace Reef.Cove

/-! ### Fields

The following are functions of Eulerian position. -/

variable (c : Cove)

def media (u : State) : MeanFn := fun x => c.base x + u.1 (c.toChart x)

def wave (u : State) : WaveFn := fun z => u.2.2 (c.toChart z.1, z.2)

/-- The branch phase increment over *coordinate time*. -/
def offset (b : ℝ) (u : State) (h : Half) (x : V 4) : ℝ :=
  let z := c.toChart x
  fringe (frac b z) * (c.φ h x - z 0) + u.2.1 h z

def branch (b : ℝ) (u : State) : Phases := fun h x =>
  c.toChart x 0 + c.offset b u h x

def phase (b : ℝ) (u : State) : PhaseFn := fun x =>
  let z := c.toChart x
  z 0 + blend (frac b z) (sp z) (fun h => c.offset b u h x)

/-- Physical field at wavelength b⁴. -/
def phys (b : ℝ) (u : State) : MeanFn := fun x =>
  c.media u x + b^4 • c.wave u (x, c.phase b u x / b^4)

/-- Its variation in a second state. -/
def vary (b : ℝ) (u v : State) : MeanFn :=
  fun x => deriv (fun t : ℝ => c.phys b (u + t • v) x) 0

/-- Eikonal, as a function of local z. -/
def eik (b : ℝ) (u : State) : Phases := fun h z =>
  let x := c.chart z
  symb (Reduced.psym (c.media u x)) (grad (c.branch b u h) x)

/-- Wave equation with partial deletion, as a function of local z
and periodic variable θ. -/
def defect (b : ℝ) (u : State) : WaveFn := fun (z, θ) =>
  let x := c.chart z
  let ξ := jCov (c.phase b u) x
  let v := jFast (c.wave u) (x, θ)
  Reduced.form.resid (c.param x, beatFull (b^4) (j2 (c.media u) x) ξ v) +
    (mask (frac b z) (sp z) * (b^4)⁻¹ *
      symb (Reduced.psym (c.media u x)) ξ.1) • v.2.2

def error (b : ℝ) (u : State) : Res :=
  (c.eik b u, c.defect b u)

/-- First variation, optionally with forcing at wavelength order.
Here `f` is in **Eulerian** coordinates. -/
def dError (f : MeanFn) (b : ℝ) (u v : State) : Res :=
  (fun h z => deriv (fun t : ℝ => c.eik b (u + t • v) h z) 0,
   fun z => deriv (fun t : ℝ => c.defect b (u + t • v) z) 0 - b^4 • f (c.chart z.1))

def residual (H : Story) : ℝ → Res := fun b => c.error b (H b)

def dResidual (f : MeanFn) (H D : Story) : ℝ → Res :=
  fun b => c.dError f b (H b) (D b)

variable {c}

/-! ### Increment fields in chamber coordinates -/

def slow (c : Cove) : State →ₗ[ℝ] MeanFn where
  toFun u := u.1 ∘ c.toChart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fork (c : Cove) (h : Half) : State →ₗ[ℝ] PhaseFn where
  toFun u := u.2.1 h ∘ c.toChart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bend (c : Cove) (b : ℝ) : State →ₗ[ℝ] PhaseFn where
  toFun u x := blend (frac b (c.toChart x)) (sp (c.toChart x)) (fun h => u.2.1 h (c.toChart x))
  map_add' := by intros; ext; simp [blend]; ring
  map_smul' := by intros; ext; simp [blend]; ring

lemma media_eq (u) : c.media u = c.base + c.slow u := rfl

lemma branch_eq (b u h) : c.branch b u h = c.branch b 0 h + c.fork h u := by
  ext x
  simp [branch, offset, fork, add_assoc]

lemma split_phase (b u) : c.phase b u = c.phase b 0 + c.bend b u := by
  ext x
  simp [phase, offset, bend, blend]
  ring

end Reef.Cove

variable {h : Half} {s p b : ℝ} {v : V 3} {z : V 4}

namespace Shop
open SmoothBranching.Extensions

/-- Where eikonal accuracy is required at the inner face. -/
def fringeZone (d : ℝ) (z : V 4) : Prop :=
  slab d z ∧ (kap 1 z)⁻¹ < guard d

/-! ### Regularity -/

def Symmetric (a d : ℝ) (H : Story) : Prop :=
  ∀ b, bOK a b → ∀ z, diamond d z →
    (H (-b)).1 z = (H b).1 z ∧
    (∀ h, (H (-b)).2.1 h z = (H b).2.1 h z) ∧
    ∀ θ, (H (-b)).2.2 (z, θ) = (H b).2.2 (z, θ + Real.pi)

/-- Two-faced story regularity with natural radial weights.
We typically apply this to a story after normalization by powers of b.
Fast fields are (standard) finite trigonometric polynomials. -/
structure Faces (β : Budget) (a : Hy ℝ) (d : ℝ) (H : Hy Story) : Prop where
  mean : B β a d (fun b => (H b).1)
  phase (h : Half) : B β a d (fun b z => (H b).2.1 h z / rho b z)
  wave (θ : Hy ℝ) : B β a d (fun b z => rho b z • (H b).2.2 (z, θ))
  trig : ∃ m : ℕ, Ev (∀ b, bOK a b → ∀ z, diamond d z →
    Trig m (fun θ => (H b).2.2 (z, θ)) ∧ circleMean (fun θ => (H b).2.2 (z, θ)) = 0)

def lower (n : ℕ) (H : Story) : Story := fun b => (b^n)⁻¹ • H b

/-- Standard normalizations: mean at order two, phase at order
j (two in a background, possibly zero for variations), wave at one. -/
def trim (j : ℕ) (H : Story) : Story :=
  fun b => ((lower 2 H b).1, (lower j H b).2.1, (lower 1 H b).2.2)

/-!
## Local phases in scaled coordinates

On space = s q, wavelength = s p we give explicit smooth models
for all cutoffs and base phase slopes, up to both faces. On the
inner face the blended slope gives `innerPhase`. We record where
the phase for one half or the other holds exactly, notably at points
of partial deletion.
-/

lemma fringe_eq_one (hp : p ≤ 7/10) : fringe p = 1 :=
  Real.smoothTransition.one_of_one_le (by rarith [hp])

lemma fringe_eq_zero (hp : 4/5 ≤ p) : fringe p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rarith [hp])

lemma fringe_cd : ContDiff ℝ ∞ fringe :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma aim_smul (hs : 0 < s) (h) (v) : aim h (s • v) = aim h v := by
  rw [aim, aim, dir_smul hs]

lemma aim_out (v) : aim .out v = dir v 2 := one_mul _
lemma aim_back (v) : aim .back v = -dir v 2 := neg_one_mul _

lemma aim_cd (h) (hv : v ≠ 0) : ContDiffAt ℝ ∞ (aim h) v :=
  contDiffAt_const.mul ((contDiff_apply ℝ ℝ 2).contDiffAt.comp v (contDiffAt_dir hv))

lemma mix_smul (hs : 0 < s) (h) (p v) : mix h p (s • v) = mix h p v := by
  simp only [mix, cap, aim_smul hs]

lemma mix_eq_one (hp : p ≤ 7/10) (hc : 1/4 ≤ aim h v) : mix h p v = 1 := by
  rw [mix, fringe_eq_one hp, one_mul, cap]
  exact Real.smoothTransition.one_of_one_le (by rarith [hc])

lemma mix_eq_zero (hc : aim h v ≤ 1/8) (p) : mix h p v = 0 := by
  rw [mix, cap, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rarith [hc]

lemma blend_smul (hs : 0 < s) (p v f) : blend p (s • v) f = blend p v f := by
  simp only [blend, mix_smul hs]

lemma blend_eq (hp : p ≤ 7/10) (hc : 1/4 ≤ aim h v) (f) :
    blend p v f = f h := by
  have hneg : aim .out v + aim .back v = 0 := by rw [aim_out, aim_back, add_neg_cancel]
  cases h
  · rw [blend, mix_eq_one hp hc, mix_eq_zero (by rarith [hc, hneg]), one_mul, zero_mul, add_zero]
  · rw [blend, mix_eq_one hp hc, mix_eq_zero (by rarith [hc, hneg]), one_mul, zero_mul, zero_add]

lemma mask_smul (hs : 0 < s) (p v) : mask p (s • v) = mask p v := by
  rw [mask, mask, dir_smul hs]

lemma mask_eq_one (hp : p ≤ 1/4) (hc : 1/2 ≤ aim h v) : mask p v = 1 := by
  rw [mask, Real.smoothTransition.one_of_one_le (by rarith [hp]), one_mul]
  have eqn : aim h v ^ 2 = dir v 2 ^ 2 := by cases h <;> simp [aim_out, aim_back]
  apply Real.smoothTransition.one_of_one_le
  rarith [eqn, pow_le_pow_left₀ (by norm_num) hc 2]

lemma mask_eq_zero (hp : 1/3 ≤ p) (v) : mask p v = 0 := by
  rw [mask, Real.smoothTransition.zero_of_nonpos (by rarith [hp]), zero_mul]

lemma of_mask (hμ : mask p v ≠ 0) : p < 1/3 ∧ ∃ h, 1/4 < aim h v := by
  refine ⟨not_le.mp fun h => hμ (mask_eq_zero h v), ?_⟩
  by_contra! hf
  have hp := hf .out
  have hm := hf .back
  rw [aim_out] at hp
  rw [aim_back] at hm
  have : 12 * (dir v 2)^2 - 2 ≤ 0 := by rarith [hp * hm]
  exact hμ (by rw [mask, Real.smoothTransition.zero_of_nonpos this, mul_zero])

lemma aim_dir_ne (hc : 1/4 ≤ aim h v) : v ≠ 0 := by
  rintro rfl
  norm_num [aim] at hc

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : E}
variable {P : E → ℝ} {V' : E → V 3}

lemma cd_mix (h) (hp : ContDiffAt ℝ ∞ P t) (hv : ContDiffAt ℝ ∞ V' t)
    (h0 : V' t = 0 → P t = 1) :
    ContDiffAt ℝ ∞ (fun x => mix h (P x) (V' x)) t := by
  by_cases he : V' t = 0
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    have : 4/5 < P t := h0 he ▸ by norm_num
    filter_upwards [hp.continuousAt.eventually (lt_mem_nhds this)] with x hx
    rw [mix, fringe_eq_zero hx.le, zero_mul]
  exact (fringe_cd.contDiffAt.comp _ hp).mul
    (Real.smoothTransition.contDiff.contDiffAt.comp _ <|
      (contDiffAt_const.mul ((aim_cd h he).comp _ hv)).sub contDiffAt_const)

lemma cd_mask (hp : ContDiffAt ℝ ∞ P t) (hv : ContDiffAt ℝ ∞ V' t)
    (h0 : V' t = 0 → P t = 1) :
    ContDiffAt ℝ ∞ (fun x => mask (P x) (V' x)) t := by
  by_cases he : V' t = 0
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    have : 1/3 < P t := by rw [h0 he]; norm_num
    filter_upwards [hp.continuousAt.eventually (lt_mem_nhds this)] with x hx using mask_eq_zero hx.le _
  have hdir := (contDiff_apply ℝ ℝ 2).contDiffAt.comp _ ((contDiffAt_dir he).comp _ hv)
  exact (Real.smoothTransition.contDiff.contDiffAt.comp _ <|
    contDiffAt_const.sub (contDiffAt_const.mul hp)).mul
    (Real.smoothTransition.contDiff.contDiffAt.comp _ <|
      (contDiffAt_const.mul (hdir.pow 2)).sub contDiffAt_const)

lemma cd_blend {f : E → Half → ℝ} (hp : ContDiffAt ℝ ∞ P t)
    (hv : ContDiffAt ℝ ∞ V' t) (h0 : V' t = 0 → P t = 1)
    (hf : ∀ h, ContDiffAt ℝ ∞ (fun x => f x h) t) :
    ContDiffAt ℝ ∞ (fun x => blend (P x) (V' x) (f x)) t :=
  ((cd_mix _ hp hv h0).mul (hf .out)).add ((cd_mix _ hp hv h0).mul (hf .back))

end

/-! ### Inner phase -/

lemma innerPhase_eq (hp : (kap 1 z)⁻¹ ≤ 7/10) (hc : 1/4 ≤ aim h (sp z)) :
    innerPhase (sp z) = -h.sign * rz z := by
  unfold innerPhase
  rw [show kap 1 (tx 0 (sp z)) = kap 1 z from by simp [kap, rz]]
  dsimp
  rw [blend_eq hp hc, fringe_eq_one hp, one_mul]
  rfl

lemma innerPhase_cd : ContDiff ℝ ∞ innerPhase := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let P (x : V 3) := (kap 1 (tx 0 x))⁻¹
  have hj : ContDiffAt ℝ ∞ (fun y => ((1 : ℝ), tx (0 : ℝ) y)) x :=
    contDiffAt_const.prodMk (contDiffAt_const.tx contDiffAt_id)
  have hp : ContDiffAt ℝ ∞ P x :=
    ((contDiffAt_kap (kap_one_pos _)).fun_comp x hj).inv (kap_one_pos _).ne'
  have peq : x = 0 → P x = 1 := by rintro rfl; simp [P, kap]
  refine cd_blend (f := fun x h => fringe (P x) * (-h.sign * rad x))
    hp contDiffAt_id peq fun h => ?_
  by_cases hx : x = 0
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    have : 4/5 < P x := peq hx ▸ by norm_num
    filter_upwards [hp.continuousAt.eventually (lt_mem_nhds this)] with x hx
    rw [fringe_eq_zero hx.le, zero_mul]
  exact (fringe_cd.contDiffAt.comp x hp).mul (contDiffAt_const.mul (contDiffAt_rad hx))

lemma innerPhase_far : ∃ R : ℝ, 0 < R ∧
    (∀ d, rad d = 1 → ∀ r ≥ R, innerPhase (r • d) = (r / R) * innerPhase (R • d)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ d, rad d = 1 →
      (1 - δ < d 2 → innerPhase (R • d) = -R) ∧
      (d 2 < -1 + δ → innerPhase (R • d) = R) := by
  have eqn (d : V 3) (hd : rad d = 1) (r : ℝ) (hr : 2 ≤ r) :
      innerPhase (r • d) = r * blend 0 d (fun h => -h.sign) := by
    unfold innerPhase
    dsimp
    have hr' : 0 < r := two_pos.trans_le hr
    have rr : rad (r • d) = r := by rw [rad_smul, abs_of_pos hr', hd, mul_one]
    have hp : (kap 1 (tx 0 (r • d)))⁻¹ ≤ 7/10 := by
      refine (inv_le_inv₀ (kap_one_pos _) two_pos |>.mpr ?_).trans (by norm_num)
      exact le_trans (by simpa only [rz_tx, rr] using hr) (rz_le_kap _ _)
    rw [blend_smul hr', rr]
    simp only [blend, mix, fringe_eq_one hp, fringe_eq_one (show (0 : ℝ) ≤ 7/10 by norm_num)]
    rarith
  refine ⟨2, two_pos, fun d hd r hr => ?_, 1/2, one_half_pos, fun d hd => ?_⟩
  · rw [eqn d hd r hr, eqn d hd 2 le_rfl]; rarith
  · rw [eqn d hd 2 le_rfl]
    have ha : dir d = d := by simp [dir, hd]
    constructor <;> intro h
    · have h' : 1/4 ≤ aim .out d := by rw [aim_out, ha]; rarith [h]
      rw [blend_eq (by norm_num) h']
      norm_num [Half.sign]
    · have h' : 1/4 ≤ aim .back d := by rw [aim_back, ha]; rarith [h]
      rw [blend_eq (by norm_num) h']
      norm_num [Half.sign]

end Shop

namespace Reef.Cove

/-! ### Basic consequences of the background assumptions -/

/-- Axis normalization: principal coefficient in node coordinates
at (t,0) is this multiple of η. -/
def factor (c : Cove) (t : ℝ) := c.psScale (c.chart (tx t 0))

namespace Core

variable {c : Cove} (g : c.Core)

include g

lemma positive : 0 < c.maxT := mul_pos (by norm_num) g.L_pos

variable (hz : Polar.diamond c.maxT z)
include hz

lemma loc_cd : ContDiffAt ℝ ∞ c.toChart (c.chart z) :=
  g.toChart_cd ⟨z, hz, rfl⟩

lemma left_germ : c.toChart ∘ c.chart =ᶠ[𝓝 z] id :=
  hz.eventually.mono fun _ hw => g.left_inv hw

lemma right_germ : c.chart ∘ c.toChart =ᶠ[𝓝 (c.chart z)] id := by
  have ho := g.diamond_open le_rfl
  exact Filter.eventually_of_mem (ho.mem_nhds ⟨z,hz,rfl⟩) fun _ hx => g.right_inv hx

end Core

/-! ### Phase face model -/

def point (h : Half) (s : ℝ) (z : V 4) : Pnt :=
  (z 0, s * (h.sign * rz z), h.sign • dir (sp z))

def rem (c : Cove) (h : Half) (s : ℝ) (z : V 4) : ℝ :=
  (h.sign * rz z)^2 * c.cone.phaseRem (point h s z)

def ratio (p : ℝ) (z : V 4) := p / kap p z

def slope (c : Cove) (h : Half) (s p : ℝ) (z : V 4) : ℝ :=
  fringe (ratio p z) * (-h.sign * rz z + s * c.rem h s z)

def blended (c : Cove) (s p : ℝ) (z : V 4) : ℝ :=
  blend (ratio p z) (sp z) (fun h => c.slope h s p z)

lemma point_cd (h : Half) (hz : 0 < rz z) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => point h q.1 q.2) (s,z) := by
  have ht := (contDiff_apply ℝ ℝ 0).comp (contDiff_snd (n := ∞) (E := ℝ) (F := V 4))
  exact ht.contDiffAt.prodMk
    ((contDiffAt_fst.mul (contDiffAt_const.mul
      ((contDiffAt_rz hz).fun_comp (s,z) contDiffAt_snd))).prodMk
    (contDiffAt_const.fun_smul ((contDiffAt_dir (rz_pos_iff.mp hz)).fun_comp (s,z)
      (contDiff_sp.comp contDiff_snd).contDiffAt)))

lemma point_mem {d : ℝ} (h : Half) (hz : 0 < rz z) (hd : Polar.diamond d (sh s z)) :
    point h s z ∈ Fleet.polar d := by
  refine ⟨?_, rad_pos_iff.mp ?_⟩
  · simpa only [point, Pnt.r, Pnt.t, Polar.diamond, sh_time, rz_sh_abs, abs_mul,
      Half.abs_sign, abs_of_pos hz, one_mul] using hd
  · change 0 < rad (h.sign • dir (sp z))
    rw [rad_smul, Half.abs_sign, rad_dir (rz_pos_iff.mp hz), one_mul]
    exact one_pos

lemma point_eq (h : Half) (hs : 0 < s) (z) : signed h (sh s z) = point h s z := by
  simp only [signed, point, sh_time]
  change (_, h.sign * rz (sh s z), _) = _
  rw [rz_sh hs.le, mul_left_comm h.sign, sp_sh, dir_smul hs]

lemma ratio_cd (hk : 0 < kap p z) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => ratio q.1 q.2) (p,z) :=
  contDiffAt_fst.div (contDiffAt_kap hk) hk.ne'

lemma ratio_eq (hp : 0 ≤ p) (hk : 0 < kap p z) (h : sp z = 0) : ratio p z = 1 :=
  (div_eq_one_iff_eq hk.ne').mpr (by simp [kap, rz, h, Real.sqrt_sq hp])

namespace Core

variable {c : Cove} (g : c.Core) (hd : Polar.diamond c.maxT (sh s z))
include g hd

lemma rem_cd (h : Half) (hz : 0 < rz z) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => c.rem h q.1 q.2) (s,z) := by
  have hr := (contDiffAt_rz (n := ∞) hz).fun_comp (s,z) contDiffAt_snd
  exact ((contDiffAt_const.mul hr).pow 2).mul
    ((g.star.phaseRem_cd (point_mem h hz hd)).comp (s,z) (point_cd h hz))

lemma fan_eq (h : Half) (hs : 0 < s) (hz : 0 < rz z) :
    c.φ h (c.chart (sh s z)) =
      z 0 + s * (-h.sign * rz z + s * c.rem h s z) := by
  unfold φ
  change (c.cone.launch (signed h (c.toChart (c.chart (sh s z))))).t = _
  rw [g.left_inv hd, point_eq h hs, g.star.phase_expansion (point_mem h hz hd)]
  unfold rem
  simp only [point, Pnt.t, Pnt.r]
  rarith

lemma slope_cd (h : Half) (hp : 0 ≤ p) (hk : 0 < kap p z) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × V 4 => c.slope h q.1 q.2.1 q.2.2) (s,p,z) := by
  have hr := (ratio_cd hk).fun_comp (s,p,z) contDiffAt_snd
  by_cases hv : sp z = 0
  · have : 4/5 < ratio p z := by rw [ratio_eq hp hk hv]; norm_num
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds this)] with q hq
    rw [slope, fringe_eq_zero hq.le, zero_mul]
  have hz := rz_pos_iff.mpr hv
  exact (fringe_cd.contDiffAt.comp _ hr).mul
    ((contDiffAt_const.mul ((contDiffAt_rz hz).fun_comp (s,p,z) contDiffAt_snd.snd)).add
      (contDiffAt_fst.mul ((g.rem_cd hd h hz).fun_comp (s,p,z)
        (contDiffAt_fst.prodMk contDiffAt_snd.snd))))

lemma blended_cd (hp : 0 ≤ p) (hk : 0 < kap p z) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × V 4 => c.blended q.1 q.2.1 q.2.2) (s,p,z) :=
  cd_blend ((ratio_cd hk).fun_comp (s,p,z) contDiffAt_snd)
    (contDiff_sp.contDiffAt.comp _ contDiffAt_snd.snd)
    (ratio_eq hp hk) (fun h => g.slope_cd hd h hp hk)

lemma offset_eq (hs : 0 < s) (hp : 0 < p) (hb : s*p = b^4) (h : Half) (u : State) :
    c.offset b u h (c.chart (sh s z)) =
    s * c.slope h s p z + u.2.1 h (sh s z) := by
  unfold offset
  rw [g.left_inv hd]
  dsimp only
  rw [sh_time, frac_sh hs hb, slope]
  change fringe (ratio p z) * _ + _ = _
  by_cases hv : sp z = 0
  · rw [ratio_eq hp.le (hp.trans_le (le_kap ..)) hv, fringe_eq_zero (by norm_num)]
    simp
  rw [g.fan_eq hd h hs (rz_pos_iff.mpr hv)]
  rarith

lemma phase_eq (hs : 0 < s) (hp : 0 < p) (hb : s*p = b^4) (u : State) :
    c.phase b u (c.chart (sh s z)) =
    z 0 + s * c.blended s p z + blend (ratio p z) (sp z) (fun h => u.2.1 h (sh s z)) := by
  unfold phase
  rw [g.left_inv hd]
  dsimp only
  rw [sh_time, frac_sh hs hb, sp_sh, blend_smul hs]
  change z 0 + blend (ratio p z) _ _ = _
  simp only [blended, blend, g.offset_eq hd hs hp hb]
  rarith

end Core

lemma blended_inner (c : Cove) (z : V 4) :
    c.blended 0 1 z = innerPhase (sp z) := by
  simp only [blended, slope, zero_mul, add_zero, ratio, one_div, rz, innerPhase, kap, sp_tx]

lemma frac_cd (hb : b ≠ 0) (z) : ContDiffAt ℝ ∞ (frac b) z :=
  (ratio_cd (p := b^4) (z := z) (rho_pos hb z)).fun_comp z
    (contDiffAt_const.prodMk contDiffAt_id)

/-! ### Agreement on caps -/

namespace Core

variable {c : Cove} (g : c.Core) (hd : Polar.diamond c.maxT z)
include g hd

lemma lim : Tendsto c.toChart (𝓝 (c.chart z)) (𝓝 z) := by
  simpa only [ContinuousAt, g.left_inv hd] using (g.loc_cd hd).continuousAt

lemma phase_branch (hb : b ≠ 0) (hp : frac b z < 7/10) (hc : 1/4 < aim h (sp z))
    (u : State) :
    c.phase b u =ᶠ[𝓝 (c.chart z)] c.branch b u h := by
  have hm := g.lim hd
  have hv := (aim_cd h (aim_dir_ne hc.le)).continuousAt.comp
    (contDiff_sp (m := ∞)).continuous.continuousAt
  filter_upwards [hm.eventually ((frac_cd hb z).continuousAt.eventually (gt_mem_nhds hp)),
    hm.eventually (hv.eventually (lt_mem_nhds hc))]
    with y p q
  change frac b (c.toChart y) < _ at p
  change _ < aim h (sp (c.toChart y)) at q
  unfold phase branch
  dsimp only
  rw [blend_eq p.le q.le]

lemma active_mask (hb : b ≠ 0) (hμ : mask (frac b z) (sp z) ≠ 0) :
    ∃ h, ∀ u : State,
      symb (Reduced.psym (c.media u (c.chart z))) (grad (c.phase b u) (c.chart z)) =
      c.eik b u h z := by
  obtain ⟨hp, h, hc⟩ := of_mask hμ
  refine ⟨h, fun u => ?_⟩
  rw [grad_congr (g.phase_branch hd hb (hp.trans (by norm_num)) hc u)]
  rfl

lemma branch_germ (hb : b ≠ 0) (hp : frac b z < 7/10) (u : State) (h : Half) :
    c.branch b u h =ᶠ[𝓝 (c.chart z)]
      (fun y => c.φ h y + u.2.1 h (c.toChart y)) := by
  filter_upwards [(g.lim hd).eventually ((frac_cd hb z).continuousAt.eventually
    (gt_mem_nhds hp))] with y hy
  change frac b (c.toChart y) < _ at hy
  unfold branch offset
  dsimp only
  rw [fringe_eq_one hy.le]
  rarith

end Core

/-! ### Standing hypotheses -/

structure Shell (c : Cove) (d : ℝ) : Prop where
  core : c.Core
  range : c.Range d

namespace Shell

variable {c : Cove} {d : ℝ} (g : c.Shell d)

include g

lemma top : d < c.maxT := g.range.top
lemma pos : 0 < d := g.range.pos

lemma small : d < 1/8 := g.top.trans g.core.small

lemma dia (hz : Polar.diamond d z) : Polar.diamond c.maxT z :=
  hz.mono g.top.le

lemma zone (hz : Polar.diamond d z) : c.chart z ∈ c.diamond c.maxT :=
  ⟨z,g.dia hz,rfl⟩

lemma left (hz : Polar.diamond d z) : c.toChart (c.chart z) = z :=
  g.core.left_inv (g.dia hz)

end Shell
end Reef.Cove

namespace Reef

/-- Away from the focusing halo. -/
abbrev Away {X : Type*} [TopologicalSpace X] [Zero X] (x : Hy X) := ¬ Near (𝓝 0) x

namespace Pier

abbrev a (p : Pier) : Hy ℝ := p.ω.a
abbrev cost (p : Pier) : Budget := p.ω.sub

def Cold (p : Pier) (z : Hy (V 4)) : Prop :=
  Ev (0 < rz z) → ∀ h, ¬ p.Active h z

/-- Standing hypotheses on the geometry family. -/
structure Hall (p : Pier) (d : ℝ) : Prop where
  core : p.Core
  range : p.Range d

namespace Hall

variable {p : Pier} {d : ℝ} (g : p.Hall d)

include g

lemma pos : 0 < d := g.range.pos
lemma small : d < 1/8 := g.range.top.trans g.core.small

lemma shell : Ev (p.c.Shell d) :=
  (g.core.core.and (g.core.range g.range)).mono (fun a => ⟨a.1,a.2⟩)

variable {z : Hy (V 4)}

lemma margin (hz : Ev (diamond d z)) : Ev (diamond (15 * p.L) z) :=
  hz.mono fun a => a.mono g.range.2.le

lemma chart (hz : Ev (diamond d z)) : Ev (p.c.chart z ∈ p.c.diamond (15 * p.L)) :=
  (g.margin hz).mono fun a => ⟨_,a,rfl⟩

lemma chart_jet (hz : Ev (diamond d z)) : TameAt .base p.c.chart z :=
  g.core.chart (g.margin hz)

lemma loc_jet (hz : Ev (diamond d z)) : TameAt .base p.c.toChart (p.c.chart z) :=
  g.core.toChart (g.chart hz)

end Hall
/-- Evaluated accuracy. -/
structure Focus (c : Pier) (d : ℝ) (n : ℕ) (r : Hy Res) : Prop where
  eik (h : Half) (z : Hy (V 4)) : Ev (diamond d z) → Ev (frac c.a z ≤ 1/2) →
    r.1 h z ≲[c.cost] c.a^n
  wave (z : Hy (V 4)) (θ : Hy ℝ) : Ev (diamond d z) →
    ‖rho c.a z ^ 2 • r.2 (z,θ)‖ ≲[c.cost] c.a^n

end Pier
end Reef

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar

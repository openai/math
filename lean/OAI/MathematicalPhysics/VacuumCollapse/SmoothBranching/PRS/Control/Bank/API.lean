module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polarization
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI

/-!
# Acceleration laws

The exterior acceleration agrees with the reduced equation, invariantly.
See `Data` for the choice of variables and switching normalization.
Sources here use the Cartesian convention already incorporated in the
gauge constraint and residual: the command β is **added** to the
constraint, τ is **subtracted** from the stress residual.

* `Mint.Here`, `HereLaws`: work in either chamber. Nonlinear and
  linear laws.
* `MergeLaws`: exact transfer, also after WKB deletion. Thus e.g.
  residuals of WKB histories can be computed in **either** chamber.
* `wave_fastQuad`, `wave_cross`: stresses.

Requires `[API]`; access records as `h.laws` (given e.g. `h : m.Here b y`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix WJ EAlg House
open Render (VField)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

open Render (grav gravLin rj1)
open Stab.Laser
open Cyl
open scoped Real Topology

/-! ## Location and hypotheses -/

structure Mint.Here (m : Mint) (b : Bool) (y : X) : Prop where
  domain : m.Domain
  radius : rad (sp y) ≤ 0.139

local notation "Cd" => ContDiffAt ℝ ∞
local notation "PhaseFn" => (X → ℝ)
local notation "Wave" => (X × ℝ → G)

/-- WKB fields, at a Cartesian point. Stress has no regularity requirement. -/
structure Regular (u : Fabric) (φ : PhaseFn) (v : Wave) (β : VField)
    (x : X) (θ : ℝ) : Prop where
  u_cd : Cd u x
  φ_cd : Cd φ x
  v_cd : Cd v (x,θ)
  β_cd : Cd β x

/-- Sound at both WKB amplitudes. -/
def Mint.Open (m : Mint) (b : Bool) (p : ℝ) (u : Fabric) (v : Wave)
    (y : X) (θ : ℝ) : Prop :=
  Sound (m.par b y) (u (putAt b y)) ∧
    Sound (m.par b y) (u (putAt b y) + p • v (putAt b y, θ))

/-- Variation error in the gauge correction to stress. Bilinear in
the metric variation and the constraint jet. -/
def bend (ξ d : X) (g h : G) (c : Jet1 X) : G :=
  fderiv ℝ (fun g' => cutFiber ξ d g' c) g h

/-! ## Chamber -/

section

variable (m : Mint) (b : Bool) (y : V 4)

local notation "e" => putAt b
local notation "x" => putAt b y
local notation "P" => m.par b y
local notation "T₀" => m.T b y
local notation "v₀" => m.base b y

/-- Laws at one chamber point. -/
structure HereLaws : Prop where
  frame_cd : Cd (m.frame b) y
  base_cd : Cd (m.base b) y
  par_cd : Cd (m.par b) y
  T_cd : Cd (m.T b) y
  via_cd : Cd (m.via b) y
  D_cd : Cd (m.D b) y
  lc_cd : Cd (m.lc b) y
  localOp_cd : Cd (m.localOp b) y

  sound : Sound P 0
  good : Reduced.Good v₀
  T_det : (T₀).det ≠ 0
  via_det : (m.via b y).det ≠ 0
  back_det {u : Fabric} (s : Sound P (u x)) : (m.back u x).det ≠ 0

  via_eq : m.via b y = m.D b y • (T₀)⁻¹
  D_pos : 0 < m.D b y
  link_zero : link (m.frame b y) 0 = T₀
  encode_zero : encode (m.frame b y) 0 = v₀
  back_via {u : Fabric} (s : Sound P (u x)) :
    outM b (m.metric u) y * m.back u x = (via P (u x))⁻¹
  coat {u : Fabric} (s : Sound P (u x)) (h : Fabric) :
    outL b (m.metric u) y *ᵥ m.dMetric u h x = link (m.frame b y) (u x) *ᵥ h x

  encode_core (hy : rad (sp y) ≤ 0.121) (u : G) :
    encode (m.frame b y) u = v₀ + T₀ *ᵥ u
  link_core (hy : rad (sp y) ≤ 0.121) (u : G) :
    link (m.frame b y) u = T₀
  ratio_core (hy : rad (sp y) ≤ 0.121) {u} (s : Sound P u) : ratio P u = 1

  raw_resid : form.resid (P, 0) = 0
  /-- Restored Cartesian stress. -/
  resid {u : Fabric} {β : VField} (hu : Cd u x) (hβ : Cd β x) (τ : Fabric)
      (s : Sound P (u x)) :
    m.back u x *ᵥ form.resid (m.param b β τ y, j2 (u ∘ e) y) =
      res m.d (m.calib + β) (m.metric u) x - m.baseStress x - τ x
  dresid {u h : Fabric} {β γ : VField} (hu : Cd u x) (hh : Cd h x)
      (hβ : Cd β x) (hγ : Cd γ x) (τ r : Fabric) (s : Sound P (u x)) :
    let g := m.metric u
    let k := m.dMetric u h
    let z := (m.param b β τ y, j2 (u ∘ e) y)
    m.back u x *ᵥ (fderiv ℝ form.resid z (dp b γ r y, j2 (h ∘ e) y)) +
      (fderiv ℝ (backing (m.cell x) (charge x)) (u x) (h x)) *ᵥ form.resid z =
        gravLin g k x + cut m.d g (lin m.d g k + γ) x - r x +
          bend (dir x) (m.d x) (g x) (k x)
            (rj1 (gau m.d g + (m.calib + β)) x)

  baseLin {u : Fabric} {β : VField} (hu : Cd u x) (hβ : Cd β x) (τ : Fabric) :
    fderiv ℝ form.resid (P, 0) (dp b β τ y, j2 (u ∘ e) y) = m.baseLin u β τ x
  baseLin_zero {u : Fabric} (hu : Cd u x) :
    m.baseLin u 0 0 x = (m.localOp b y).resid (j2 (u ∘ e) y)

  /-- Chamber increments → canonical LC. -/
  lc {u : Fabric} (hu : Cd u y) :
    (m.localOp b y).resid (j2 u y) =
      m.via b y *ᵥ (m.lc b y).resid (j2 (fun z => m.T b z *ᵥ u z) y)
  transport {φ : PhaseFn} (hφ : Cd φ y) {u : Fabric} (hu : Cd u y) :
    (m.localOp b y).transport (jCov φ y) (j1 u y) =
      m.via b y *ᵥ (m.lc b y).transport (jCov φ y) (j1 (fun z => m.T b z *ᵥ u z) y)

  a : qform.a (P, 0) = m.D b y • Reduced.psym v₀
  drift {ξ} (hp : symb (Reduced.psym v₀) ξ = 0) (k : G) :
    symb (fderiv ℝ qform.a (P, 0) (0, k)) ξ =
      m.D b y * symb (fderiv ℝ Reduced.psym v₀ (T₀ *ᵥ k)) ξ

  lorenz_cart {φ : PhaseFn} (hφ : Cd φ x) (h : G) :
    lorenz (m.g x) (rj1 φ x).2 *ᵥ h = 0 ↔
      Reduced.sC v₀ (grad (φ ∘ e) y) *ᵥ (T₀ *ᵥ h) = 0

variable (c : Bool) (z : V 4)

local notation "e'" => putAt c
local notation "Q" => m.par c z
local notation "T₁" => m.T c z
local notation "v₁" => m.base c z

/-- Laws on the overlap. -/
structure MergeLaws : Prop where
  transport {φ : PhaseFn} (hφ : Cd φ x) {u : Fabric} (hu : Cd u x) :
    (m.localOp b y).transport (jCov (φ ∘ e) y) (j1 (u ∘ e) y) =
      (m.localOp c z).transport (jCov (φ ∘ e') z) (j1 (u ∘ e') z)
  bil {φ ψ : PhaseFn} (hφ : Cd φ x) (hψ : Cd ψ x) :
    bil (qform.a (P, 0)) (grad (φ ∘ e) y) (grad (ψ ∘ e) y) =
      bil (qform.a (Q, 0)) (grad (φ ∘ e') z) (grad (ψ ∘ e') z)
  drift {φ : PhaseFn} (hφ : Cd φ x) (k : G) :
    symb (fderiv ℝ qform.a (P, 0) (0, k)) (grad (φ ∘ e) y) =
      symb (fderiv ℝ qform.a (Q, 0) (0, k)) (grad (φ ∘ e') z)

  pairTT (A B) : pairTT v₀ (cmul T₀ A) (cmul T₀ B) = pairTT v₁ (cmul T₁ A) (cmul T₁ B)
  lorOK {φ : PhaseFn} (hφ : Cd φ x) (A) :
    lorOK v₀ (grad (φ ∘ e) y) (cmul T₀ A) ↔
      lorOK v₁ (grad (φ ∘ e') z) (cmul T₁ A)

  modulated {p u φ v β θ} (h : Regular u φ v β x θ)
      (s : m.Open b p u v y θ) (t : m.Open c p u v z θ) (τ : Fabric) :
    let j := m.args b p u φ v β τ (y,θ)
    let j' := m.args c p u φ v β τ (z,θ)
    qform.Del j = qform.Del j' ∧ Eik j = Eik j'
  dmodulated {p u φ v β θ} (h : Regular u φ v β x θ)
      (s : m.Open b p u v y θ) (t : m.Open c p u v z θ)
      {k ψ w γ} (g : Regular k ψ w γ x θ) (τ r : Fabric) :
    let j := m.args b p u φ v β τ (y,θ)
    let j' := m.args c p u φ v β τ (z,θ)
    let d := dargs b k ψ w γ r (y,θ)
    let d' := dargs c k ψ w γ r (z,θ)
    qform.dDel j d = qform.dDel j' d' ∧ dEik j d = dEik j' d'

  cross {θ} {φ : PhaseFn} (hφ : Cd φ x) {v w : Wave}
      (hv : Cd v (x,θ)) (hw : Cd w (x,θ)) :
    qform.cross (P, 0) (grad (φ ∘ e) y)
        (jFast (fun h => v (e h.1, h.2)) (y,θ))
        (jFast (fun h => w (e h.1, h.2)) (y,θ)) =
      qform.cross (Q, 0) (grad (φ ∘ e') z)
        (jFast (fun h => v (e' h.1, h.2)) (z,θ))
        (jFast (fun h => w (e' h.1, h.2)) (z,θ))

end

structure EchoLaws (m : Mint) (p : ℕ) : Prop where
  cell : Echo p m.cell
  frame (b y) : m.frame b (y + tx (shift p) 0) = m.frame b y
  par (b y) : m.par b (y + tx (shift p) 0) = m.par b y
  via (b y) : m.via b (y + tx (shift p) 0) = m.via b y

/-! ## Contract -/

class API : Prop where
  /- Model -/
  decode_zero (c) : decode c 0 = c.1
  gradDecode_zero (c) : gradDecode c 0 = 1
  decode_cd : ContDiff ℝ ∞ (Function.uncurry decode)
  gradDecode_cd : ContDiff ℝ ∞ (Function.uncurry gradDecode)

  isOpen_sound : IsOpen { z : Param × G | Sound z.1 z.2 }
  smooth {p u} (s : Sound p u) : qform.Smooth (p, u)
  ratio_pos {p u} (s : Sound p u) : 0 < ratio p u
  via_det {p u} (s : Sound p u) : (via p u).det ≠ 0

  encode_cd {f u} (s : Sliced (localMetric f u)) :
    Cd (Function.uncurry encode) (f, u)
  link_cd {f u} (s : Sliced (localMetric f u)) :
    Cd (Function.uncurry link) (f, u)
  via_cd {p u} (s : Sound p u) : Cd (Function.uncurry via) (p, u)
  backing_cd {c u} (s : Sliced (mat (decode c u))) (q) :
    Cd (fun z : Cell × Charge × G => backing z.1 z.2.1 z.2.2) (c, q, u)

  /- Chamber and overlap -/
  laws {m : Mint} {b y} : m.Here b y → HereLaws m b y
  merge {m : Mint} {b y c z} (h : m.Here b y) (k : m.Here c z)
    (e : putAt b y = putAt c z) : MergeLaws m b y c z
  echoes {m : Mint} {p} : m.Echo p → EchoLaws m p
  par_local {m n : Mint} {b y}
      (g : m.g =ᶠ[𝓝 (putAt b y)] n.g) (d : m.d =ᶠ[𝓝 (putAt b y)] n.d) :
    m.par b y = n.par b y

  /- Geometry and pulse -/
  cell_isCd {m : Mint} (h : m.Domain) : IsCd ∞ m.cell
  charge_isCd : IsCd ∞ charge
  charge_echo (p) : Echo p charge
  metric_zero {m : Mint} (h : m.Domain) : m.metric 0 = m.g

  dp_zero (b y) : dp b 0 0 y = 0
  dp_cd {b y β τ} (h : Cd β (putAt b y)) (g : Cd τ (putAt b y)) :
    Cd (dp b β τ) y
  dp_congr {b y β γ τ r} (h : β =ᶠ[𝓝 (putAt b y)] γ)
      (g : τ (putAt b y) = r (putAt b y)) :
    dp b β τ y = dp b γ r y
  dp_add {b y β γ} (h : Cd β (putAt b y)) (g : Cd γ (putAt b y)) (τ r) :
    dp b (β + γ) (τ + r) y = dp b β τ y + dp b γ r y
  dp_smul {b y β} (h : Cd β (putAt b y)) (τ) (a : ℝ) :
    dp b (a • β) (a • τ) y = a • dp b β τ y
  dp_shift (b β τ y) (k : ℤ) :
    dp b β τ (y + tx (shift k) 0) = dp b (β ∘ dy k) (τ ∘ dy k) y

  /- Radiation stress -/
  wave_fastQuad {m : Mint} {b y} (h : m.Here b y)
      {ξ} (hp : symb (Reduced.psym (m.base b y)) ξ = 0)
      {A} (ha : circular (m.base b y) ξ (cmul (m.T b y) A))
      {v : Wave} (he : ∀ θ, v (y,θ) = carrier 1 A θ)
      (θ : ℝ) (hv : ContDiffAt ℝ 2 v (y,θ)) :
    qform.fastQuad (m.par b y, 0) ξ (jFast v (y,θ)) =
      (-intensity (m.base b y) (cmul (m.T b y) A) (cmul (m.T b y) A) / 2) •
        (m.via b y *ᵥ Reduced.emit (m.base b y) ξ)

  wave_cross {m : Mint} {b y} (h : m.Here b y)
      {ξ} (hp : symb (Reduced.psym (m.base b y)) ξ = 0)
      {A} (ha : lorOK (m.base b y) ξ (cmul (m.T b y) A))
      {v : Wave} (he : ∀ θ, v (y,θ) = carrier 1 A θ)
      {w : Wave} (hb : lorOK (m.base b y) ξ
        (cmul (m.T b y) (harmon 1 (fun θ => w (y,θ)))))
      (hv : ∀ θ, ContDiffAt ℝ 2 v (y,θ)) (hw : ∀ θ, ContDiffAt ℝ 2 w (y,θ))
      (hper : Function.Periodic (fun θ => w (y,θ)) (2 * π)) :
    circleMean (fun θ =>
        qform.cross (m.par b y, 0) ξ (jFast v (y,θ)) (jFast w (y,θ))) =
      (-intensity (m.base b y) (cmul (m.T b y) A)
        (cmul (m.T b y) (harmon 1 (fun θ => w (y,θ))))) •
        (m.via b y *ᵥ Reduced.emit (m.base b y) ξ)

export API (decode_zero gradDecode_zero decode_cd gradDecode_cd
  isOpen_sound encode_cd link_cd backing_cd charge_isCd charge_echo
  par_local dp_zero dp_cd dp_congr dp_add dp_smul dp_shift)

namespace Sound
export API (smooth ratio_pos via_det via_cd)
end Sound
namespace Mint.Here
export API (laws merge wave_fastQuad wave_cross)
end Mint.Here
namespace Mint.Echo
export API (echoes)
end Mint.Echo
namespace Mint.Domain
export API (cell_isCd metric_zero)
end Mint.Domain

/-! ## Pulse conveniences -/

open PDE.Ein (target) in
theorem pulse_add (b b' t t') :
    pulse (b + b') (t + t') = pulse b t + pulse b' t' := by
  refine Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm ?_)
  change Reduced.pulse _ _ = Reduced.pulse _ _ + Reduced.pulse _ _
  have h (x y) : target (x + y) = target x + target y := by
    simp only [target, Prod.mk_add_mk, add_zero]
  exact Prod.ext (Prod.ext (h ..) (funext fun _ => h ..))
    (Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm))

theorem pulse_smul (a : ℝ) (b t) :
    pulse (a • b) (a • t) = a • pulse b t := by
  refine Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm ?_)
  exact (Reduced.pulse_smul ..).symm

theorem pulse_zero : pulse 0 0 = 0 := by
  simpa only [zero_smul] using pulse_smul 0 0 0

def pulseL : Jet1 X × G →L[ℝ] Param :=
  LinearMap.toContinuousLinearMap
    ⟨⟨Function.uncurry pulse, fun _ _ => pulse_add ..⟩, fun _ _ => pulse_smul ..⟩

theorem pulseL_apply (b t) : pulseL (b,t) = pulse b t := rfl

section

variable (p : Param) (b : Jet1 X) (t u : G)

theorem frame_pulse : (p + pulse b t).frame = p.frame := add_zero _
theorem cell_pulse : (p + pulse b t).cell = p.cell := add_zero _
theorem time_pulse : (p + pulse b t).time = p.time := add_zero _
theorem charge_pulse : (p + pulse b t).charge = p.charge := add_zero _

theorem ratio_pulse : ratio (p + pulse b t) u = ratio p u := by
  rw [ratio, time_pulse, cell_pulse, charge_pulse]; rfl

theorem via_pulse : via (p + pulse b t) u = via p u := by
  rw [via, ratio_pulse, frame_pulse]; rfl

theorem a_pulse : qform.a (p + pulse b t, u) = qform.a (p, u) := by
  simp only [qform, ratio_pulse, frame_pulse]

theorem sound_pulse : Sound (p + pulse b t) u ↔ Sound p u := by
  constructor <;> rintro ⟨a, b', c, d, e⟩ <;> constructor <;>
    simp only [frame_pulse, cell_pulse, time_pulse, charge_pulse] at * <;> assumption

end

namespace Mint

theorem sound_param (m : Mint) (b β τ y u) :
    Sound (m.param b β τ y) u ↔ Sound (m.par b y) u :=
  sound_pulse ..

theorem a_param (m : Mint) (b β τ y u) :
    qform.a (m.param b β τ y, u) = qform.a (m.par b y, u) :=
  a_pulse ..

theorem param_zero [API] (m : Mint) (b y) : m.param b 0 0 y = m.par b y := by
  rw [param, dp_zero, add_zero]

end Mint

/-! ## Eikonal conveniences -/

theorem Sound.good {p u} (h : Sound p u) :
    Reduced.Good (encode p.frame u) :=
  Reduced.good_encode h.sliced

theorem Sound.a_symm {p u} (h : Sound p u) : (qform.a (p, u)).IsSymm :=
  h.good.goodA.1.isSymm.smul _

local notation "J" => QForm.Args Param SymIx

theorem Eik_cd {j : J} (h : qform.Smooth (j.1.2.1, j.1.2.2.1.1)) : Cd Eik j :=
  cd_symb (h.1.fun_comp j (contDiffAt_id.fst.snd.fst.prodMk
    contDiffAt_id.fst.snd.snd.fst.fst)) contDiffAt_id.snd.fst.fst

private theorem symb_eq (a : M) (ξ : X) : symb a ξ = ξ ⬝ᵥ a *ᵥ ξ := by
  simp only [symb, boxJet, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  simp only [mul_left_comm]

theorem dEik_eq [API] {j : J} (h : Sound j.1.2.1 j.1.2.2.1.1) (d : J) :
    let z := (j.1.2.1, j.1.2.2.1.1)
    dEik j d = 2 * bil (qform.a z) j.2.1.1 d.2.1.1 +
      symb (fderiv ℝ qform.a z (d.1.2.1, d.1.2.2.1.1)) j.2.1.1 := by
  have l := Varies.line j d
  have va := (l.fst.snd.fst.prodMk l.fst.snd.snd.fst.fst).map
    (h.smooth.1.differentiableAt (by simp))
  have g := l.map ((Eik_cd h.smooth).differentiableAt (by simp))
  simp only [Eik, symb_eq] at g
  refine (g.unique (l.snd.fst.fst.dot (va.mv l.snd.fst.fst))).trans ?_
  rw [dotProduct_add, symb_eq, bil, dot_mv d.2.1.1, h.a_symm.eq,
    dotProduct_comm _ j.2.1.1]
  ring

theorem d_a_pulse [API] {p u} (h : Sound p u) (b t b' t' v) :
    fderiv ℝ qform.a (p + pulse b t, u) (pulse b' t', v) =
      fderiv ℝ qform.a (p, u) (0, v) := by
  have h' := (sound_pulse p b t u).mpr h
  have l := (Varies.line _ (pulse b' t', v)).map
    (h'.smooth.1.differentiableAt (by simp))
  have r := (Varies.line _ (0, v)).map
    (h.smooth.1.differentiableAt (by simp))
  refine l.unique (r.congr (Filter.Eventually.of_forall fun s => ?_))
  simp only [Prod.smul_mk, Prod.mk_add_mk, ← pulse_smul, a_pulse, smul_zero, add_zero]

theorem Mint.d_a_param [API] {m : Mint} {b y u} (h : Sound (m.par b y) u) (β τ γ r v) :
    fderiv ℝ qform.a (m.param b β τ y, u) (dp b γ r y, v) =
      fderiv ℝ qform.a (m.par b y, u) (0, v) :=
  d_a_pulse h ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank

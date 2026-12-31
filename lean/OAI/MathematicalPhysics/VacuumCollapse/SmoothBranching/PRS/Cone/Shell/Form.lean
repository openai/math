module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.FormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.VacuumPressShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub.Norms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Model

/-!
# Weighting the vacuum iteration

In proving that our contraction solve works with a weight, we
don't need to redo the full error analysis. We already have the unweighted
defect incorporation (`DefectAPI`). When we subtract that defect,

* the gas term of the linear response cancels exactly;
* there is a (first order) conjugation cost of the splitting;
* as to differences of nonlinear errors: pointwise, either the weight
  does nothing or we're in the quiet zone.

Thus we have to estimate what changes when weighting a *quiet* nonlinear
remainder. For this, the slow metric in the coefficients can be
treated pointwise as constant: terms which would require it to have
zero derivatives away from the quiet zone cancel. More precisely, we
define the quiet expression everywhere (using frozen metric values)
and estimate it with and without the weight, and prove an identity for the
change to the defect.

We estimate the quiet remainder in the nonlinear equation:
change of principal coefficient times a Hessian, and a quadratic
term in first derivatives. In scaled estimates, these cost two
large derivative factors; but we need to gain the roughness ratio
in the Sobolev part of the estimate as well.

For tails the gain is immediate. For the smooth piece we get it
dyadically, putting higher frequency in Sobolev. Then the
composition estimates for rough fields with smooth companions
apply. As usual in Picard iteration we do two points and a divided
difference at the same time. This completes the weighted variation
of the V.D defect estimate (core of PRS I.I.4).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Render.ModuleShortcut
open Cyl Set Filter

namespace Pale

open Alto
open scoped Topology ContDiff
open Stat.D.Defect
open Matrix EAlg Render.Gravity WJ

local notation "N" => Freq.N
local notation "G" => Ten ℝ
local notation "∇" => Fin 4 → Ten ℝ

section

/-! ## Conjugated derivatives -/

def tint (Ω : Weight) := puncture Ω.val

def drift (Ω : Weight) (j : Ix) (x : V 4) := Ω.omega x j

def curve (Ω : Weight) (i j : Ix) : V 4 → ℝ :=
  rpd i (drift Ω j) + ((drift Ω i) - fun x => dir x i) * drift Ω j

def rising (Ω : Weight) (u : Tensor) (x : V 4) : ∇ :=
  fun j => rpd j u x + drift Ω j x • u x

def bend (Ω : Weight) (u : Tensor) (x : V 4) : Hess G :=
  fun i j => drift Ω i x • rpd j u x + drift Ω j x • rpd i u x +
    curve Ω i j x • u x

section
variable {Ω : Weight} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tint_smul {u : V 4 → E} (hu : u 0 = 0) :
    tint Ω • u = Ω.val • u := by
  funext x; by_cases hx : x = 0
  · simp [hx, hu]
  · simp only [Pi.smul_apply', tint, puncture_eq _ hx]

theorem dyed_cd {k : ℕ∞ω} {u : V 4 → E} (h : Ω.Proper)
    (hu : IsCd k u) (hk : k ≤ ∞ := by decide) : IsCd k (Ω.val • u) where
  at_zero := by simp [hu.1]
  contDiffAt hx := ((h.smooth_val hx).of_le hk).smul (hu.contDiffAt hx)

variable {u : Tensor}

theorem first (h : Ω.Proper) (hu : IsCd 1 u) (j) :
    rpd j (Ω.val • u) = Ω.val • (rpd j u + drift Ω j • u) := by
  funext x; by_cases hx : x = 0
  · simp [hx, hu.1]
  simp only [Pi.smul_apply', Pi.add_apply]
  rw [smul_add, smul_smul, drift, ← h.rpd_val _ hx,
    rpd, pd_smul ((h.smooth_val hx).differentiableAt (by decide)) (hu.differentiableAt hx one_ne_zero),
    smul_add, smul_comm (rad x) (Ω x), add_comm, smul_smul (rad x)]
  rfl

theorem gradient (h : Ω.Proper) (hu : IsCd 1 u) (x) :
    rgrad (Ω.val • u) x = Ω x • rising Ω u x := by
  funext j
  exact congrFun (first h hu j) x

theorem hessian (h : Ω.Proper) (hu : IsCd 2 u) (x) :
    rhess (Ω.val • u) x = Ω x • (rhess u x + bend Ω u x) := by
  funext i j
  have hd : IsCd 1 (drift Ω j) :=
    isCd_pi.mp ⟨Ω.omega_zero, fun hx => (h.smooth_omega hx).of_le (by decide)⟩ j
  have hu' : IsCd 1 u := hu.of_le (by decide)
  have hr := hu.rpd (l := 1) j le_rfl
  rw [rhess, rhess, rj2_eq (dyed_cd h hu), rj2_eq hu]
  dsimp only [Pi.smul_apply, Pi.add_apply]
  rw [first h hu', first h (hr.add (hd.smul hu')), rpd_add _ hr (hd.smul hu'), rpd_smul _ hd hu']
  simp only [Pi.smul_apply', Pi.add_apply, bend, curve, Pi.mul_apply, Pi.sub_apply]
  module

/-! ## Differential part of the response -/

def duplex (d : Core) (u : Tensor) (a : VField) :=
  gravLin d.g u + gaugeZ d.block (gaugeC d.block u - a)

attribute [irreducible] duplex

variable {d : Core} {r : ℝ} {op : Op} {a : VField}

theorem duplex_sub (hb : IsCd 2 d.block) (hu : IsCd 2 u) (ha : IsCd 1 a)
    {v : Tensor} {b : VField} (hv : IsCd 2 v) (hb' : IsCd 1 b) :
    duplex d (u-v) (a-b) = duplex d u a - duplex d v b := by
  rw [duplex, duplex, duplex, (gravLin_linear _).sub hu hv,
    (gaugeC_linear _).sub (hu.of_le (by decide)) (hv.of_le (by decide)), sub_sub_sub_comm,
    (gaugeZ_linear _).sub ((gaugeC_isCd (k := 1) hb hu).sub ha)
      ((gaugeC_isCd (k := 1) hb hv).sub hb')]
  abel

def cloud (Ω : Weight) (d : Core) (z : Tensor) :=
  Ω.val⁻¹ • duplex d (Ω.val • z) 0 - duplex d z 0

attribute [irreducible] cloud

abbrev Eligible := RegularY (gasMode 2)

variable {y z : Y}

theorem field (hy : Eligible y) : IsCd 2 y.u := by
  obtain ⟨_,he⟩ := hy.1
  exact cd_of_mem ⟨_,he.1.1⟩ (by norm_num)

theorem command (hy : Eligible y) : IsCd 1 y.a := by
  obtain ⟨_,he⟩ := hy.1
  exact cd_of_mem ⟨_,he.2.2⟩ (by norm_num)

theorem cap (hy : Eligible y) : y.c = 0 := by
  obtain ⟨_,he⟩ := hy.1
  exact he.2.1.1.eq_zero_two he.2.1.2.1.1

theorem src (hy : Eligible y) : (Gas.srcG 1 8).mem y.ctrl.1 := by
  obtain ⟨_,he⟩ := hy.1
  exact ⟨_,he.1.1,he.1.2.2⟩

theorem op_eq (h : HatchOp d Ω r op) (hy : Eligible y) :
    op d y.ctrl =
      (Ω.val⁻¹ • duplex d (Ω.val • y.u) (Ω.val • y.a) - Gas.dStressSeed d.1 y.ctrl.1, 0) := by
  rw [duplex]; exact h.equation _ hy.1

theorem lin_eq (hd : d.stress = 0) (hy : Eligible y) :
    linOp d y.ctrl = (duplex d y.u y.a - Gas.dStressSeed d.1 y.ctrl.1, 0) := by
  rw [linOp, driver, stressLin, Y.ctrl_apply, cap hy]
  dsimp only
  unfold Core.stress at hd
  rw [sub_zero, sub_add_eq_add_sub, duplex, hd, (divert_linear _).zero, zero_add]
  congr 1
  funext x; simp [divertLin, puncture]

theorem model_sub (h : HatchOp d Ω r op) (law : LightLaw d.1) (hb : IsCd 2 d.block)
    (x v : Tensor) (hy : Eligible y) (hz : Eligible z) :
    modelWith op d x v (y-z) = modelWith op d x v y - modelWith op d x v z := by
  have he : Eligible (y-z) :=
    ⟨by rw [map_sub]; exact ctrlC_solid.valid.sub_mem hy.1 hz.1,
     by rw [map_sub]; exact hy.2.sub hz.2⟩
  have gas : Gas.dStressSeed d.1 (y-z).ctrl.1 =
      Gas.dStressSeed d.1 y.ctrl.1 - Gas.dStressSeed d.1 z.ctrl.1 := by
    have hm := congrArg Prod.snd (law.add (src he) (src hz))
    rw [show (y-z).ctrl.1 + z.ctrl.1 = y.ctrl.1 by rw [map_sub, Prod.fst_sub, sub_add_cancel],
      Gas.dOutput_one, Gas.dOutput_one, Gas.dOutput_one] at hm
    exact eq_sub_of_add_eq hm.symm
  have ho : op d (y-z).ctrl = op d y.ctrl - op d z.ctrl := by
    have hduplex := duplex_sub hb (dyed_cd h.proper (field hy)) (dyed_cd h.proper (command hy))
      (dyed_cd h.proper (field hz)) (dyed_cd h.proper (command hz))
    simp only [op_eq h he, op_eq h hy, op_eq h hz, gas,
      map_sub Y.u, map_sub Y.a, smul_sub, hduplex, Prod.mk_sub_mk, sub_zero]
    rw [sub_sub_sub_comm]
  unfold modelWith
  rw [ho, map_sub, deltaOp_sub hy.2 hz.2, add_sub_add_comm, add_right_inj, Prod.mk_sub_mk, sub_zero]

/-! ## Identity for the change to the defect -/

abbrev day := Weight.ofPerm 0

theorem vac_eq [StressAPI] (hd : d.stress = 0) (hy : Eligible y) (a : Tensor) :
    vacuum d a y = white day d a y := by
  have hc : newCap d a y = 0 := by
    rw [newCap, hd, cap hy, add_zero, zero_add, impost, hd]
    funext x
    simp [puncture, (StressAPI.stressJ_linear _).map_zero]
  simp [vacuum, hc, white, day]
  funext x; simp [shiftDiv, (divert_linear _).zero]

/-- The quiet remainder, using only the value (no derivatives) of
the macro metric. Two kinds of critical products: an increment
times a Hessian, and two gradients. -/
def quiet (Ω : Weight) (d : Core) (y : Y) : Tensor :=
  let g := d.g + Ω.val • y.u
  (fun x => (post Alto.top g - post Alto.top d.g) x
    ((rhess y.v + bend Ω y.u) x)) +
  (2 : ℝ)⁻¹ • (tint Ω • (fun x => post hum g x (rising Ω y.u x) (rising Ω y.u x)))

/-- Portion of the defect subject to change (apart from the splitting). -/
def accent (Ω : Weight) (d : Core) (a : Tensor) (y : Y) : Tensor :=
  (white Ω d a y).1 -
    Ω.val⁻¹ • duplex d (Ω.val • y.u) (Ω.val • y.a) -
    (gravPrin (d.g + (Ω.val • y.u + a)) y.w - gravPrin d.g y.w)

attribute [irreducible] quiet accent

variable {x : V 4}

theorem local_C {u v : Tensor} (b : BlockField) (h : u =ᶠ[𝓝 x] v) :
    gaugeC b u =ᶠ[𝓝 x] gaugeC b v :=
  h.eventuallyEq_nhds.mono fun _ h => gaugeC_congr .rfl h

theorem accent_congr {Ω' : Weight} (h : Ω.val =ᶠ[𝓝 x] Ω'.val)
    {f g : Tensor} (e : f =ᶠ[𝓝 x] g) (d : Core) (y : Y) :
    accent Ω d f y x = accent Ω' d g y x := by
  have hu : Ω.val • y.u =ᶠ[𝓝 x] Ω'.val • y.u := h.smul .rfl
  have ha : Ω.val • y.a =ᶠ[𝓝 x] Ω'.val • y.a := h.smul .rfl
  have hp : Ω.val • pert f y =ᶠ[𝓝 x] Ω'.val • pert g y :=
    h.smul (EventuallyEq.add .rfl e)
  simp only [accent, white, duplex, Pi.sub_apply, Pi.smul_apply', Pi.inv_apply, Pi.add_apply]
  rw [h.eq_of_nhds, grav_congr (EventuallyEq.add .rfl hp),
    gaugeZ_congr .rfl ((local_C _ hp).sub ha), gravLin_congr .rfl hu,
    gaugeZ_congr .rfl ((local_C _ hu).sub ha),
    gravPrin_congr (EventuallyEq.add .rfl (hu.add e)) .rfl]

theorem quiet_congr {Ω' : Weight} (h : Ω.val =ᶠ[𝓝 x] Ω'.val)
    (hp : Ω.Proper) (hp' : Ω'.Proper) (hx : x ≠ 0) (d : Core) (hy : Eligible y) :
    quiet Ω d y x = quiet Ω' d y x := by
  have hu : Ω.val • y.u =ᶠ[𝓝 x] Ω'.val • y.u := h.smul .rfl
  have e : rgrad (Ω.val • y.u) x = rgrad (Ω'.val • y.u) x :=
    congrArg Prod.snd (rj1_congr hu)
  have e' : rhess (Ω.val • y.u) x = rhess (Ω'.val • y.u) x :=
    congrArg Prod.snd (rj2_congr hu)
  have h₁ := (field hy).of_le (show 1 ≤ (2 : ℕ∞ω) by decide)
  rw [gradient hp h₁, gradient hp' h₁, h.eq_of_nhds] at e
  rw [hessian hp (field hy), hessian hp' (field hy), h.eq_of_nhds] at e'
  simp only [quiet, Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply, tint, post,
    puncture_eq _ hx]
  rw [smul_right_injective _ (Ω'.pos x).ne' e,
    add_left_cancel (smul_right_injective _ (Ω'.pos x).ne' e'), h.eq_of_nhds]

theorem flat_jet {v : G} (h : d.g =ᶠ[𝓝 x] fun _ => v) :
    rj2 d.g x = ((d.g x,0),0) := by
  rw [h.eq_of_nhds, rj2_congr h]
  simp [rj2, j2, j1, scaleJet2, scaleJet1]
  exact ⟨.inr (funext fun i => by simp [grad,pd]),
    .inr (funext fun i => funext fun j => by unfold hess pd; simp)⟩

theorem hess_split (hy : Eligible y) :
    rhess y.u x = rhess y.v x + rhess y.w x := by
  have hv := (field hy).sub hy.2
  rw [Y.u_apply, add_sub_cancel_right] at hv
  rw [Y.u_apply, rhess, rj2_linear.add hv hy.2]; rfl

theorem compose_jet (hd : rj2 d.g x = ((d.g x,0),0))
    (hc : IsCd 2 d.g) (hu : IsCd 2 u) :
    rj2 (d.g + u) x = (((d.g + u) x, rgrad u x), rhess u x) := by
  rw [rj2_linear.add hc hu, Pi.add_apply, hd]
  exact Prod.ext (Prod.ext rfl (zero_add _)) (zero_add _)

theorem accent_flat [Gravity.API] (hx : x ≠ 0)
    (hd : rj2 d.g x = ((d.g x,0),0)) (hc : IsCd 2 d.g)
    (hp : Ω.Proper) (hy : Eligible y)
    (hg : (mat (d.g x)).det ≠ 0)
    (hg' : (mat ((d.g + Ω.val • y.u) x)).det ≠ 0) :
    accent Ω d 0 y x = quiet Ω d y x := by
  -- When the oscillation is zero the constraint driver cancels.
  rw [accent, white, pert, add_zero, add_zero, duplex]
  dsimp only
  rw [← smul_sub, add_sub_add_right_eq_sub,
      grav, gravLin, gravPrin, gravPrin]
  simp only [Pi.sub_apply, Pi.smul_apply', Pi.inv_apply, puncture_eq _ hx]
  -- Split Einstein, using flatness; subtract its derivative;
  -- principal correction removes the rhess w contribution.
  rw [compose_jet hd hc (dyed_cd hp (field hy)), hd, ein_stanza hg', dFlat hg,
    ← top_apply hg', ← top_apply hg,
    ← rhess, ← rhess,
    hessian hp (field hy), hess_split hy,
    gradient hp ((field hy).of_le (by decide)),
    map_smul, map_smul, map_smul]
  rw [map_smul, smul_comm _ (Ω x), ← smul_add, ← smul_sub,
    inv_smul_smul₀ (Ω.pos x).ne', _root_.smul_apply]
  simp only [quiet, tint, post, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply', puncture_eq _ hx, _root_.sub_apply, map_add]
  abel

def Safe (Ω : Weight) (d : Core) (y : Y) :=
  ∀ x, x ≠ 0 → (mat ((d.g + Ω.val • y.u) x)).det ≠ 0

@[simp]
theorem accent_zero (Ω : Weight) (d : Core) (f : Tensor) (y : Y) :
    accent Ω d f y 0 = 0 := by
  simp [accent, white, duplex]

@[simp]
theorem quiet_zero (Ω : Weight) (d : Core) (y : Y) :
    quiet Ω d y 0 = 0 := by
  simp [quiet, post]

theorem day_proper : day.Proper := Weight.proper_ofPerm le_rfl

theorem difference [Gravity.API] (h : HatchOp d Ω r op)
    (hg : ∀ x, x ≠ 0 → (mat (d.g x)).det ≠ 0) (hc : IsCd 2 d.g)
    {f : Tensor} (hf : ∀ x, rad x ≤ 2*r → f x = 0)
    (hy : Eligible y) (hs : Safe Ω d y) (ht : Safe day d y) :
    accent Ω d f y - accent day d f y = quiet Ω d y - quiet day d y := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have hr : ContinuousAt rad x := continuous_rad.continuousAt
  rw [Pi.sub_apply, Pi.sub_apply]
  rcases lt_or_ge r (rad x) with hh|hh
  · have e : Ω.val =ᶠ[𝓝 x] day.val := by
      filter_upwards [hr.eventually (lt_mem_nhds hh)] with w hw
      simp [day, h.near w (le_of_lt hw)]
    rw [accent_congr e .rfl, quiet_congr e h.proper day_proper hx _ hy, sub_self, sub_self]
  · have i : ∀ᶠ w in 𝓝 x, rad w ≤ 2*r :=
      hr.eventually (ge_mem_nhds (by linarith only [hh,h.pos]))
    obtain ⟨v,hv⟩ := h.flat
    have hd := flat_jet ((i.and (eventually_ne_nhds hx)).mono fun w hw => hv w hw.2 hw.1)
    have e : f =ᶠ[𝓝 x] 0 := i.mono hf
    rw [accent_congr .rfl e, accent_congr (Ω := day) .rfl e,
      accent_flat hx hd hc h.proper hy (hg x hx) (hs x hx),
      accent_flat hx hd hc day_proper hy (hg x hx) (ht x hx)]

theorem cloud_shift (hb : IsCd 2 d.block) (hp : Ω.Proper)
    {v : Tensor} (hy : Eligible y) (hz : Eligible (y + Y.low v)) :
    cloud Ω d v =
      Ω.val⁻¹ • (duplex d (Ω.val • (y + Y.low v).u) (Ω.val • (y + Y.low v).a) -
        duplex d (Ω.val • y.u) (Ω.val • y.a)) -
      (duplex d (y + Y.low v).u (y + Y.low v).a - duplex d y.u y.a) := by
  rw [← duplex_sub hb (dyed_cd hp (field hz)) (dyed_cd hp (command hz))
      (dyed_cd hp (field hy)) (dyed_cd hp (command hy)),
    ← duplex_sub hb (field hz) (command hz) (field hy) (command hy),
    ← smul_sub, ← smul_sub, map_add, map_add, add_sub_cancel_left, add_sub_cancel_left,
    show (Y.low v).u = v from add_zero _, show (Y.low v).a = 0 from rfl, smul_zero, cloud]

theorem identity [Gravity.API] [StressAPI] {D : Page}
    (h : HatchOp D.d Ω r op)
    (hg : ∀ x, x ≠ 0 → (mat (D.d.g x)).det ≠ 0) (hc : IsCd 2 D.d.g)
    (hb : IsCd 2 D.d.block) (hd : D.d.stress = 0)
    (hf : ∀ x, rad x ≤ 2*r → D.X y x = 0)
    (hy : Eligible y) (hz : Eligible (y + Y.low (D.V y)))
    (hs : Safe Ω D.d y) (ht : Safe day D.d y) :
    (imprinting Ω op 0).defect D y = defect D.d D.X D.V y +
      (quiet Ω D.d y - quiet day D.d y - cloud Ω D.d (D.V y), 0) := by
  rw [Page.Form.defect, Page.Form.split, Page.Form.matrix]
  change white Ω D.d (D.X y) y -
    modelWith op D.d (D.X y) (Ω.val • y.u) (y + (Y.low (D.V y) - 0)) = _
  rw [sub_zero, defect, vac_eq hd hy, modelWith, model, modelWith,
    op_eq h hz, lin_eq hd hz]
  apply Prod.ext
  -- In the metric component, gas terms cancel *including on the split*.
  -- w doesn't see the split. And in the oscillatory correction,
  -- only the Hessian coefficient is subject to change.
  · rw [← difference h hg hc hf hy hs ht, cloud_shift hb h.proper hy hz, smul_sub]
    have e : (y + Y.low (D.V y)).w = y.w := add_zero _
    rw [e, deltaOp, deltaOp, accent, accent]
    simp only [day, Weight.val_ofPerm_zero, one_smul, inv_one, Prod.fst_add, Prod.fst_sub]
    abel
  · simp [white]

theorem small_weight (h : HatchOp d Ω r op) (x : V 4) : Ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hr : r ≤ rad x
  · exact (h.near _ hr).le
  have he : rad (r • dir x) = r := by
    rw [rad_smul, rad_dir hx, abs_of_pos h.pos, mul_one]
  rw [← h.near _ he.ge]
  exact h.proper.monotone_val hx ((not_le.mp hr).le.trans he.ge)

end

/-! ## Slow coefficients -/

/-- Weight (punctured) and logarithmic derivative are bounded,
including cylinder derivatives. No bound required on the inverse. -/
structure Soft (Ω : Hy Weight) : Prop where
  proper : Ev Ω.Proper
  dyed : CNice Stat.sharp 1 1 (tint Ω)
  drift (j) : CNice Stat.sharp 1 1 (drift Ω j)

variable {Ω : Hy Weight}

theorem soft (ho : Std 2 Ω) (hp : Ev Ω.Proper) (hs : Ev (∀ x, Ω x ≤ 1)) :
    Soft Ω := by
  have H (k : ℕ) : ∃ s : Hy ℝ, s ≲[Stat.sharp] 1 ∧ Ev (Ω.Control k s) := by
    obtain ⟨s,hs,hc⟩ := (ho.map (fun w => w.Control k)).ev_exists.mp
      (hp.mono fun hp => hp.control k)
    exact ⟨s, (Budget.bound_one _).mpr ⟨_,hs.map abs,.of_forall le_rfl⟩, hc⟩
  have hd : CNice Stat.sharp 1 1 Ω.omega := .of_cdGauge fun k =>
    let ⟨s,hc,h⟩ := H k
    ⟨s,h.mono (fun h => h.cd_omega),hc⟩
  refine ⟨hp, .of_cdGauge (fun k => ?_), fun j => hd.apply j⟩
  obtain ⟨s,hc,h⟩ := H k
  refine ⟨s,?_,hc⟩
  filter_upwards [h,hs] with _ h hs
  have h0 := zero_le_one.trans h.one_le
  refine ⟨isCd_puncture fun _ hx =>
    (h.proper.smooth_val hx).of_le (WithTop.coe_le_coe.mpr le_top), h0, ?_⟩
  intro x hx
  exact le_trans (cnorm_congr (puncture_ev _ hx)).le
    ((h.cnorm_val hx).trans (mul_le_of_le_one_right h0 (hs _)))

theorem day_soft : Soft day :=
  soft (.const _) (.of_forall day_proper) (.of_forall (by simp [day]))

theorem Soft.curved (h : Soft Ω) (i j) : CNice Stat.sharp 1 1 (curve Ω i j) := by
  simpa only [one_mul] using! ((h.drift j).rpd .rfl i).add
    (((h.drift i).sub (cnice_dir.apply i)).bilinear
      (ContinuousLinearMap.mul ℝ ℝ) (h.drift j))

/-! ## Splitting commutator

Only one derivative of the splitting term is needed. The resulting
cost transfers from the metric gauge to the force gauge.
-/

def toll (Ω : Weight) (u : Tensor) (x : V 4) : Jet2 G :=
  ((0,fun j => drift Ω j x • u x), bend Ω u x)

def assess : Jet2 G →L[ℝ] C1 →L[ℝ] G :=
  let L : Jets ℝ →ₗ[ℝ] C1 →L[ℝ] G := {
    toFun := contractL
    map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => act₁_add ..
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => act₁_smul ..
  }
  L.toContinuousLinearMap.comp Jets.wjEquiv.symm.toContinuousLinearMap

section
variable [Gravity.API] {o : Weight} {d : Core} {u : Tensor} {x : V 4}

theorem duplex_lhs (hx : x ≠ 0) (hg : (mat (d.g x)).det ≠ 0)
    (hb : IsCd 2 d.block) (hu : IsCd 2 u) :
    duplex d u 0 x =
      assess (rj2 u x) (d.linField x) + stressJ (d.g x) (d.stress x) *ᵥ u x := by
  rw [duplex, sub_zero, Pi.add_apply, ← jPhys_toWJ hx (hu.contDiffAt hx)]
  change _ = act₁ (d.linField x) (Jets.ofWJ _) + _
  rw [Jets.ofWJ_toWJ, ← lhs_field, lhs_eq hx hg (hb.contDiffAt hx) (hu.contDiffAt hx),
    sub_add_cancel]

omit [Gravity.API] in
theorem toll_eq (hp : o.Proper) (hu : IsCd 2 u) (x : V 4) :
    rj2 (o.val • u) x = o x • (rj2 u x + toll o u x) :=
  Prod.ext (Prod.ext (by simp [toll]) (gradient hp (hu.of_le (by decide)) x))
    (hessian hp hu x)

theorem cloud_eq (hp : o.Proper) (hg : ∀ x, x ≠ 0 → (mat (d.g x)).det ≠ 0)
    (hb : IsCd 2 d.block) (hu : IsCd 2 u) (x : V 4) :
    cloud o d u x = assess (toll o u x) (d.linField x) := by
  by_cases hx : x = 0
  · simp [hx, cloud, duplex, Core.linField]
  rw [cloud, Pi.sub_apply, Pi.smul_apply', Pi.inv_apply,
    duplex_lhs hx (hg x hx) hb (dyed_cd hp hu), duplex_lhs hx (hg x hx) hb hu,
    toll_eq hp hu, map_smul, _root_.smul_apply, Pi.smul_apply', mulVec_smul, ← smul_add,
    inv_smul_smul₀ (o.pos x).ne', map_add, _root_.add_apply]
  abel

omit [Gravity.API] in
theorem cloud_sub (hp : o.Proper) (hb : IsCd 2 d.block)
    {v : Tensor} (hu : IsCd 2 u) (hv : IsCd 2 v) :
    cloud o d (u-v) = cloud o d u - cloud o d v := by
  rw [cloud, cloud, cloud, smul_sub, ← sub_zero (0 : VField),
    duplex_sub hb (dyed_cd hp hu) .zero (dyed_cd hp hv) .zero, duplex_sub hb hu .zero hv .zero,
    smul_sub, sub_zero, sub_sub_sub_comm]

end

variable [Freq]

section
variable [Later] [DilationAPI] [Micro.TorBoxAPI]

variable {s : ℝ} {A : Hy ℝ}

private theorem tariff
    {E F Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}
    (hs : 0 ≤ s) (hf : f ≲g[subpow, hLoc s] A)
    (hg : CNice Stat.sharp 1 1 g) (L : E →L[ℝ] F →L[ℝ] Z) :
    (fun x => L (f x) (g x)) ≲g[subpow, hLoc s] A := by
  let j := ⌈s+3⌉₊
  have hj : s+3 ≤ j := Nat.le_ceil _
  have h : Micro.SobProd 4 s j s := Or.inl ⟨by positivity, le_rfl, by linarith, by push_cast; linarith⟩
  simpa only [mul_one] using hf.loc_bilin ((hg.mono_budget sharp_le).cdGauge j).cd_loc L h

private theorem toll_cost {u : Hy Tensor} (h : Soft Ω) (hs : 0 ≤ s)
    (hu : u ≲g[subpow, hLoc (s+1)] A) (hc : Ev (IsCd 1 u)) :
    toll Ω u ≲g[subpow, hLoc s] A := by
  have hr (i) : rpd i u ≲g[subpow, hLoc s] A := by
    simpa using hu.loc_rpd hc i
  have hu := hu.loc_of_le (show s ≤ s+1 by linarith)
  let L : G →L[ℝ] ℝ →L[ℝ] G := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  unfold toll bend
  refine GBound.loc_prod (GBound.loc_prod ((loc_evValid _).zero)
    (GBound.loc_pi fun j => tariff hs hu (h.drift j) L))
    (GBound.loc_pi fun i => GBound.loc_pi fun j => ?_)
  exact (loc_evValid _).add ((loc_evValid _).add (tariff hs (hr j) (h.drift i) L)
    (tariff hs (hr i) (h.drift j) L)) (tariff hs hu (h.curved i j) L)

variable {d : Hy Core}

omit [Freq] [Later] [DilationAPI] [Micro.TorBoxAPI] in
theorem determinant (h : Background d) :
    Ev (∀ x, x ≠ 0 → (mat (d.g x)).det ≠ 0) :=
  h.good.mono fun h _ hx => det_ne_of_good h hx

omit [Freq] [Later] [DilationAPI] [Micro.TorBoxAPI] in
theorem block (h : Background d) : Ev (IsCd 2 d.block) := by
  simpa using h.block.cd (.of_forall one_ne_zero) 2

private theorem cloud_level [Gravity.API] (h : Soft Ω) (hd : Background d)
    (hs : 0 ≤ s) {u : Hy Tensor}
    (hu : u ≲g[subpow, hLoc (s+1)] A) (hc : Ev (IsCd 2 u)) :
    cloud Ω d u ≲g[subpow, hLoc s] A := by
  refine (tariff hs (toll_cost h hs hu (hc.mono fun hc => hc.of_le (by decide)))
    hd.linField assess).congr ?_
  filter_upwards [h.proper, determinant hd, block hd, hc] with _ hp hg hb hu
  exact (funext (cloud_eq hp hg hb hu)).symm

theorem cloud_cost [Gravity.API] (h : Soft Ω) (hd : Background d)
    {i : ℕ} {u : Hy Tensor}
    (hu : u ≲g[subpow, metricG N i] A) (hc : Ev (IsCd 2 u)) :
    cloud Ω d u ≲g[subpow, plusG N i] A :=
  let ⟨h₁,h₂⟩ := (gbound_metricG Freq.huge.pos).mp hu
  (gbound_twoG Freq.huge.pos).mpr
    ⟨cloud_level h hd (by norm_num [sExp]) h₁ hc, cloud_level h hd (by positivity) h₂ hc⟩

end

/-! ## Reduction to the quiet product estimate -/

open Stat.D.Page

variable {l : Hy ℕ} {D : Hy Page} {r : Hy ℝ} {op : Hy Op}
    {i : ℕ} {t : Stat.D.Tune} {y z : Hy Y} {τ : Hy ℝ}

local notation "C₀" => Calendar.one l D.d
local notation "S" => stipend N t

def QuietBill (t : Stat.D.Tune) (l : Hy ℕ) (d : Hy Core) :=
  ∀ {w : Hy Weight} {i : ℕ} {τ : Hy ℝ} {y z : Hy Y}, Soft w → RunLevel t i →
    BudgetY (Calendar.one l d) t d i y → BudgetY (Calendar.one l d) t d i z → τ ≲ 1 →
    (quiet w d y ≲g[subpow, plusG N i] stipend N t) ∧
    (quiet w d (y + τ • z) - quiet w d y ≲g[subpow, plusG N i] (τ * stipend N t))

section

variable [Later] {u : Hy Tensor} {A : Hy ℝ}

theorem Soft.dye (h : Soft Ω) (hu : C i A u) :
    C i A (Ω.val • u) :=
  (((stay h.dyed).bi (ContinuousLinearMap.lsmul ℝ ℝ) hu).congr
    (hu.origin.mono tint_smul)).trans (.of_ev_eq (.of_forall (one_mul _)))

theorem Soft.sob [DilationAPI] (h : Soft Ω) (hu : H i A u) :
    H i A (Ω.val • u) :=
  (((stay h.dyed).mulH (ContinuousLinearMap.lsmul ℝ ℝ) hu).congr
    (hu.origin.mono tint_smul)).trans (.of_ev_eq (.of_forall (one_mul _)))

theorem Soft.cushion [DilationAPI] (h : Soft Ω) (hu : Cushioned t i u A) :
    Cushioned t i (Ω.val • u) A := by
  obtain ⟨v,hv,hc,he⟩ := hu
  refine ⟨_, h.dye hv, (h.dye hc).congr (.of_forall (smul_sub ..)), ?_⟩
  rw [← Nat.cast_add_one] at he ⊢
  exact (h.sob he).congr (.of_forall (smul_sub ..))

theorem Soft.safe (h : Soft Ω) (hd : Background D.d)
    (ht : t.Good) (hy : BudgetY C₀ t D.d i y) : Ev (Safe Ω D.d y) :=
  regular ((Alto.floor hd).at_ref.plus (h.dye (peak_of_y hy.soft)) (by dgrow [ht.powers]))

end

/-- Data available for justifying the weighted iteration. -/
structure Licensed (l : Hy ℕ) (t : Stat.D.Tune) (D : Hy Page)
    (Ω : Hy Weight) (r : Hy ℝ) (op : Hy Op) : Prop where
  cal : Calendar.Good (Calendar.one l D.d)
  tune : t.Good
  form : Ev (HatchOp D.d Ω r op)
  weight : Soft Ω
  ready : Ready (Calendar.one l D.d) t D.d D.X D.V
  quiet : Ev (∀ y x, rad x ≤ 2*r → D.X y x = 0)

namespace Licensed

omit [Freq] in
theorem mem : Ev (D.d ∈ (Calendar.one l D.d).K) := .of_forall rfl

variable (h : Licensed l t D Ω r op)
include h

theorem bg : Background D.d := h.cal.bg mem

variable [SpaceHAPI]

theorem eligible (hi : RunLevel t i) :
    Ev (∀ y, (yG N C₀ t.beta D.d i).mem y → Eligible y) :=
  RegularY.eventually h.cal (le_trans (by decide) hi.big) _ _

theorem model (hi : RunLevel t i) :
    Ev (∀ y z w, (yG N C₀ t.beta D.d i).mem z → (yG N C₀ t.beta D.d i).mem w →
      (imprinting Ω op 0).matrix D y (z-w) =
        (imprinting Ω op 0).matrix D y z - (imprinting Ω op 0).matrix D y w) := by
  filter_upwards [h.form, one_solo h.cal, block h.bg, h.eligible hi]
    with _ hf hs hb he y z w hz hw
  exact Pale.model_sub hf hs.law hb _ _ (he _ hz) (he _ hw)

omit [SpaceHAPI] in
theorem low (hi : RunLevel t i) (hy : BudgetY C₀ t D.d i y) :
    Ev ((yG N C₀ t.beta D.d i).mem (Y.low (D.V y))) :=
  (cost_low (C := C₀) (D := D) hi (h.ready.paid (hy.bot hi)).cost).mem

theorem v (hi : RunLevel t i) (hy : BudgetY C₀ t D.d i y) :
    Ev (IsCd 2 (D.V y)) :=
  ((h.eligible hi).and (h.low hi hy)).mono fun e => by
    rw [← show (Y.low (D.V y)).u = D.V y from add_zero _]
    exact field (e.1 _ e.2)

variable [Gravity.API] [Later]

theorem change_bill [StressAPI] (hi : RunLevel t i) (hy : BudgetY C₀ t D.d i y) :
    Ev ((imprinting Ω op 0).defect D y = defect D.d D.X D.V y +
      (Pale.quiet Ω D.d y - Pale.quiet day D.d y - cloud Ω D.d (D.V y), 0)) := by
  have hc : Ev (IsCd 2 D.d.g) := by simpa using h.bg.g.cd (.of_forall one_ne_zero) 2
  filter_upwards [h.form, one_solo h.cal, block h.bg, determinant h.bg, hc, h.quiet,
    h.eligible hi, hy.mem, h.low hi hy, h.weight.safe h.bg h.tune hy,
    day_soft.safe h.bg h.tune hy] with _ hf hs hb hg hc hq he hy hv h₁ h₂
  exact Pale.identity hf hg hc hb hs.stress (hq y) (he _ hy) (he _ (yG_valid.add_mem hy hv)) h₁ h₂

variable [DilationAPI] [Micro.TorBoxAPI]

omit [SpaceHAPI] in
theorem pay (hi : RunLevel t i) {u : Hy Tensor} (hc : Ev (IsCd 2 u))
    (hu : u ≲g[subpow, vG N t.beta D.d t.k] (τ * splitRate t)) :
    cloud Ω D.d u ≲g[subpow, plusG N i] (τ * S) := by
  refine cloud_cost h.weight h.bg ?_ hc
  refine (((gbound_vG Freq.huge.pos).mp hu).2.2.map
    (Freq.huge.pos.mono fun hp _ => twoG_mono hp
      (add_le_add_left (sExp_le hi.pos) _)
      (add_le_add_left (Nat.cast_le.mpr (hi.2.trans (Nat.le_add_left ..))) _))).trans ?_
  dgrow [h.tune.powers] unfolding [stipend, splitRate]

variable [StressAPI] [DefectAPI]

theorem start [YSpaceAPI] (q : QuietBill t l D.d)
    {p : Hy Proposal} {pipe : Hy Pipe} (hp : GoodProposalWith op C₀ t p pipe) :
    Page.Good C₀ t p pipe D (imprinting Ω op 0) t.k where
  cal := h.cal
  tune := h.tune
  prop := hp
  mem := mem
  ready := h.ready
  level := h.tune.top_run
  linear hi _ := h.model hi
  offset := yG_evValid.zero
  tint hi _ hy := h.weight.cushion
    ((YSpaceAPI.groomed h.cal h.tune mem hi hy).cushioned h.tune hi hy)
  small {i y} hi _ hy := by
    have hu := (h.ready.paid (hy.bot hi)).cost
    have hc : cloud Ω D.d (D.V y) ≲g[subpow, plusG N i] S := by
      simpa using h.pay (τ := 1) hi (h.v hi hy) (by simpa using hu)
    have hd := (DefectAPI.small h.cal h.tune mem h.ready hi hy).trans
      (defectRate_vs_stipend h.tune).bound
    exact (forceG_evValid.add hd (force (twoG_evValid.sub
      (twoG_evValid.sub (q h.weight hi hy hy .rfl).1 (q day_soft hi hy hy .rfl).1)
      hc))).congr ((h.change_bill hi hy).mono Eq.symm)
  lip {i y z τ} hi _ hy hz ht hb := by
    have hy' := hy.step hz hb
    have hcd := (h.v hi hy').and (h.v hi hy)
    have hc := h.pay hi (hcd.mono fun e => e.1.sub e.2)
      (h.ready.paid_diff (hy.bot hi) (hz.bot hi) hb)
    have hd := (DefectAPI.lip h.cal h.tune mem h.ready hi hy hz ht hb).trans
      (.mul .rfl (defectRate_vs_stipend h.tune).bound)
    refine (forceG_evValid.add hd (force (twoG_evValid.sub
      (twoG_evValid.sub (q h.weight hi hy hz hb).2 (q day_soft hi hy hz hb).2) hc))).congr ?_
    filter_upwards [h.change_bill hi hy', h.change_bill hi hy, h.weight.proper, block h.bg, hcd]
      with _ e e' hw hb hcd
    rw [e, e', cloud_sub hw hb hcd.1 hcd.2, add_sub_add_comm, add_right_inj,
      Prod.mk_sub_mk, sub_zero, sub_sub_sub_comm (Pale.quiet Ω _ _), sub_sub_sub_comm]

end Licensed
end

open scoped FastInstances.Normed

/-! ## Conjugated operators -/

def second (Ω : Weight) (u : Tensor) := rhess u + bend Ω u

theorem rise_lin (Ω : Weight) : Linear 2 (rising Ω) where
  add h k := by
    funext x i
    rw [rising, rpd_add i (h.of_le (by decide)) (k.of_le (by decide)),
      Pi.add_apply, Pi.add_apply, smul_add, add_add_add_comm]
    rfl
  smul c u := by
    funext x i
    rw [rising, rpd_const_smul, Pi.smul_apply, Pi.smul_apply, smul_comm _ c, ← smul_add]
    rfl

theorem second_lin (Ω : Weight) : Linear 2 (second Ω) where
  add h k := by
    funext x i j
    simp only [second, rhess, bend, rj2_linear.add h k,
      rpd_add _ (h.of_le (by decide)) (k.of_le (by decide)),
      Pi.add_apply, Prod.snd_add, smul_add]
    abel
  smul c u := by
    funext x i j
    simp only [second, rhess, bend, rj2_linear.smul, rpd_const_smul,
      Pi.add_apply, Pi.smul_apply, Prod.smul_snd, smul_comm _ c, smul_add]

theorem distribute {E : Type} [AddCommGroup E] [Module ℝ E] {L : Tensor → E}
    (h : Linear 2 L) {s : Finset ℕ} {f : ℕ → Tensor}
    (hc : ∀ i ∈ s, IsCd 2 (f i)) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  induction s using Finset.induction with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hc
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add hc.1 (.sum hc.2), ih hc.2]

/-! ## Dyadic estimate -/

variable [Freq] {k : ℕ} {Ω : Hy Weight} {q A : Hy ℝ} {f : Hy Tensor}

/-- One frequency q up to N, with its amplitude A and the
improved Sobolev bounds. -/
structure Low (q A : Hy ℝ) (f : Hy Tensor) : Prop where
  lower : Ev (1 ≤ q)
  upper : Ev (q ≤ N)
  nice : CNice subpow q A f
  sob (s : ℝ) : f ≲g[subpow, hLoc s] (q ^ (s - (sExp + 1)) * A)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "ε" => N ^ (-1 - sExp)

namespace Low

theorem ne (h : Low q A f) : Ev (q ≠ 0) :=
  h.lower.mono fun x => (zero_lt_one.trans_le x).ne'

theorem cd (h : Low q A f) : Ev (IsCd 2 f) := by
  simpa using h.nice.cd h.ne 2

theorem sup (h : Low q A f) : C k A f :=
  (h.nice.mono_freq h.ne (by fgrow [h.lower,h.upper])).scC wide k

theorem scaled (h : Low q A f) : H k (q ^ (-1 - sExp) * A) f :=
  H.both.mpr ⟨(h.sob _).trans (by dgrow [h.lower]),
    (h.sob _).trans (by
      have hh : Ev (q ^ (k : ℝ) ≤ N ^ (k : ℝ)) :=
        (h.lower.and h.upper).mono fun e => Real.rpow_le_rpow (zero_le_one.trans e.1) e.2 (by positivity)
      dgrow [h.lower, hh, freq_hints])⟩

variable [DilationAPI]

theorem deriv (h : Low q A f) (i : Ix) : Low q (A*q) (rpd i f) where
  lower := h.lower
  upper := h.upper
  nice := h.nice.rpd (by fgrow [h.lower]) i
  sob s := by
    have r := (h.sob (s+1)).loc_rpd (h.cd.mono fun e => e.of_le (by decide)) i
    rw [add_sub_cancel_right] at r
    exact r.trans (by fgrow [h.lower])

variable [Later]

local notation "σ" => ContinuousLinearMap.lsmul ℝ ℝ

theorem rise_sup (h : Low q A f) (hc : Soft Ω) :
    C k (A*q) (rising Ω f) :=
  .pi fun i => (h.deriv i).sup.add
    (((stay (hc.drift i)).bi σ h.sup).trans (by fgrow [h.lower]))

theorem rise_sob (h : Low q A f) (hc : Soft Ω) :
    H k (A * q ^ (-sExp)) (rising Ω f) :=
  .pi fun i => ((h.deriv i).scaled.trans (by fgrow [h.lower])).add
    (((stay (hc.drift i)).mulH σ h.scaled).trans (by fgrow [h.lower]))

theorem twice (h : Low q A f) (hc : Soft Ω) :
    H k (ε * (N^2 * A)) (second Ω f) := by
  suffices H k (q ^ (-1 - sExp) * (A*q*q)) (second Ω f) from
    this.trans (by dgrow [h.lower, h.upper, freq_hints])
  refine .pi fun i => .pi fun j => .add ?_ (.add (.add ?_ ?_) ?_)
  · refine (((h.deriv j).deriv i).scaled.sub
      (((turn i).mulH σ (h.deriv j).scaled).trans (by fgrow [h.lower]))).congr
      (h.cd.mono fun hd => funext fun x => ?_)
    rw [rhess, rj2_eq hd]; rfl
  · exact ((stay (hc.drift i)).mulH σ (h.deriv j).scaled).trans (by fgrow [h.lower])
  · exact ((stay (hc.drift j)).mulH σ (h.deriv i).scaled).trans (by fgrow [h.lower])
  · exact ((stay (hc.curved i j)).mulH σ h.scaled).trans (by fgrow [h.lower])

-- Gradient pairs gain in Sobolev by always choosing the
-- higher frequency factor for Sobolev. The growth q^(1-s)
-- or p^(1-s) is allowed.

theorem pair {p : Hy ℝ} {g : Hy Tensor}
    (h : Low q A f) (h' : Low p A g) (hc : Soft Ω)
    (L : ∇ →L[ℝ] ∇ →L[ℝ] E) :
    H k (ε * (N*A * (N*A))) (fun x => L (rising Ω f x) (rising Ω g x)) := by
  have : Ev (q ≤ p) ∨ Ev (p ≤ q) := ev_or.mp (.of_forall (le_total ..))
  rcases this with e|e
  · exact ((h.rise_sup hc).mulH L (h'.rise_sob hc)).trans
      (by dgrow [e, h.lower, h'.upper, h'.lower, freq_hints])
  · exact ((h.rise_sob hc).mulC L (h'.rise_sup hc)).trans
      (by dgrow [e, h'.lower, h.upper, h.lower, freq_hints])

end Low

/-! ## Smooth companion and its dyadic sum

Use the blocks through N as smoother term (among the blocks taken
as input by the statistical wave). -/

def pick (m : ℝ) (t : Stat.D.Tune) :=
  (Parts.through m m).comp (crop (cropFreq m t.beta))

def kept (m : ℝ) := (blocks m).filter (dyFreq · ≤ m)

def blockAt (m : ℝ) (t : Stat.D.Tune) (y : Y) :=
  (crop (cropFreq m t.beta) y).1

def fare (t : Stat.D.Tune) : Hy ℝ := N^(5*t.beta) * radius N t.δ

variable {t : Stat.D.Tune} {y z : Hy Y}

local notation "R" => fare t

structure Pocket (t : Stat.D.Tune) (y : Hy Y) : Prop where
  low {i : Hy ℕ} : Ev (i ∈ kept N) → Low (dyFreq i) (fare t) (blockAt N t y i)

namespace Pocket

theorem sum_lin {L : Hy (Tensor → V 4 → E)} (hl : Ev (Linear 2 L))
    (hy : Pocket t y) :
    Ev (∑ i ∈ kept N, L (blockAt N t y i) = L (pick N t y)) := by
  have hc : Ev (∀ i ∈ kept N, IsCd 2 (blockAt N t y i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (hy.low hi).cd
  filter_upwards [hc, hl] with _ hc hl
  rw [← distribute hl hc, pick, LinearMap.comp_apply, Parts.through_apply]; rfl

theorem sum {f : Hy (ℕ → V 4 → E)} (h : ∀ i : Hy ℕ, Ev (i ∈ kept N) → H k A (f i)) :
    H k A (∑ i ∈ kept N, f i) :=
  Dub.sum_few twoG_evValid (blocks_subset_card (.of_forall fun h => (Finset.mem_filter.mp h).1)) h

variable [Later] [DilationAPI]

theorem second_H (hy : Pocket t y) (hc : Soft Ω) :
    H k (ε * (N^2 * R)) (second Ω (pick N t y)) :=
  (sum (fun _ hi => (hy.low hi).twice hc)).congr
    (hy.sum_lin (.of_forall (second_lin _)))

theorem square_H (hy : Pocket t y) (hz : Pocket t z) (hc : Soft Ω)
    (L : ∇ →L[ℝ] ∇ →L[ℝ] E) :
    H k (ε * (N*R * (N*R))) (fun x => L (rising Ω (pick N t y) x) (rising Ω (pick N t z) x)) := by
  have hs : H k (ε * (N*R * (N*R))) (∑ i ∈ kept N, ∑ j ∈ kept N, fun x =>
      L (rising Ω (blockAt N t y i) x) (rising Ω (blockAt N t z j) x)) :=
    sum fun _ hi => sum fun _ hj => (hy.low hi).pair (hz.low hj) hc L
  refine hs.congr ?_
  filter_upwards [hy.sum_lin (.of_forall (rise_lin Ω)), hz.sum_lin (.of_forall (rise_lin Ω))]
    with _ e e'
  rw [← e, ← e']
  funext x
  simp only [Finset.sum_apply]
  rw [map_sum L, _root_.sum_apply]
  simp only [map_sum]

end Pocket

/-! ## Cost of tails -/

def seam (k : ℕ) := k/2 + 1

structure Packed (t : Stat.D.Tune) (k : ℕ) (y : Hy Y) : Prop where
  pocket : Pocket t y
  u : Wash (k+1) (seam k + 1) ε (fare t) y.u (pick N t y)
  v : Wash (k+2) (seam k + 2) ε (fare t) y.v (pick N t y)

section

variable {c : Hy Calendar} {d : Hy Core}
variable [DilationAPI]

-- Above N the high derivative part of metricG pays directly.

private theorem tail (ht : t.Good)
    (h : y.v ≲g[subpow, metricG N (4+k)] R) :
    H (k+2) (ε * R) (y.v - pick N t y) := by
  have hh := ((gbound_metricG Freq.huge.pos).mp h).2
  have hu : Ev (N ≤ N^3) := wide.mono fun x => le_self_pow₀ x (by decide)
  have he := ht.crop_cut.mono fun x => x.1
  refine H.both.mpr ⟨(Dub.high_through wide hu he hh (by positivity)).trans ?_,
    (Dub.high_through wide hu he hh (by push_cast; linarith)).trans ?_⟩ <;>
    fgrow [freq_hints]

theorem pack [Later] [PacketAPI] [Stat.BridgeAPI]
    (hc : Calendar.Good c) (ht : t.Good) (hy : BudgetY c t d k y) :
    Packed t k y := by
  obtain ⟨hv,-,hm⟩ := (gbound_vG Freq.huge.pos).mp (gbound_yG.mp hy.soft).1
  have ha := Dub.allowed_crop ht hc hy
  have hR : radius N t.δ ≲ₛ R := by dgrow [ht.powers] unfolding [fare]
  have hs (i) : C i R (pick N t y) := ((Dub.nice_through wide ha).mono hR).scC wide i
  have he := tail ht hm
  refine
    { pocket := ⟨?_⟩
      v := ⟨(C.lower hv (by unfold seam midLevel; omega)).trans hR, hs _, hs _, he⟩
      u := ⟨(C.lower (peak_of_y hy.soft) (by unfold seam midLevel; omega)).trans hR, hs _, hs _, ?_⟩ }
  · intro i hi
    have hj := hi.mono fun h => (Finset.mem_filter.mp h).1
    have hl := Dub.dy_lb i
    have hu := hi.mono fun h => (Finset.mem_filter.mp h).2
    refine ⟨hl, hu, (Dub.slot_nice (Dub.dy_scale hj) (ha.slot hj)).mono hR, fun s => ?_⟩
    refine (Dub.loc_band hl ((gbound_metricG Freq.huge.pos).mp hm).1 s).congr ?_
    filter_upwards [hu, ht.crop_cut] with _ hu hn
    simp [blockAt, crop_apply, clip, hu.trans hn.1]
  · have hw := ((gbound_wG Freq.huge.pos).mp (gbound_yG.mp hy.soft).2.1).2.2
    rw [← Nat.cast_add_one] at hw
    simp only [Y.u_apply, add_sub_right_comm]
    exact (he.lower (by omega)).add (hw.trans (.mul .rfl hR))

end

/-! ## Two-point product estimate -/

section
variable {a : Bath}

-- How to remove the companion: check the improved Sobolev bound
-- (the same as for the rough error) directly on the companion.

theorem stain {x m : Hy (Duo E)}
    (h : Dip a A x m)
    (hm : ∀ i, H a.k (a.e * A) (m i))
    (hg : H a.k (a.τ * (a.e * A)) (jump m)) :
    Tint a A x := by
  have hg := hg.trans (.of_ev_eq (.of_forall (mul_left_comm ..)))
  exact Dip.rough (fun i => ⟨(h.endpt i).actual,
      ((h.endpt i).err.add (hm i)).congr (.of_forall (sub_add_cancel ..))⟩)
    ⟨h.gap.actual, (h.gap.err.add hg).congr (.of_forall (sub_add_cancel ..))⟩

variable [Later] [DilationAPI] {u v : Hy (Duo G)}

theorem drift_dip {w : Hy (V 4 → ℝ)}
    (hw : CNice Stat.sharp 1 1 w) (h : Dip a A u v) :
    Dip a A (fun i => w • u i) (fun i => w • v i) :=
  (scaleDip (Dip.fixed a (stay hw)) h).trans (.of_ev_eq (.of_forall (one_mul _)))

theorem dye_dip (hc : Soft Ω) (h : Dip a A u v) :
    Dip a A (fun i => Ω.val • u i) (fun i => Ω.val • v i) :=
  (drift_dip hc.dyed h).congr (fun i => (h.endpt i).actual.origin.mono tint_smul)
    (fun i => (h.endpt i).base.origin.mono tint_smul)

theorem rise_dip (hc : Soft Ω) (h : Dip (deeper a) A u v) :
    Dip a (N*A) (fun i => rising Ω (u i)) (fun i => rising Ω (v i)) :=
  piDip fun j => (rpdDip h j).add ((drift_dip (hc.drift j) (shallower h)).trans (by fgrow [freq_hints]))

theorem bend_dip (hc : Soft Ω) (h : Dip (deeper a) A u v) :
    Dip a (N^2 * A) (fun i => bend Ω (u i)) (fun i => bend Ω (v i)) :=
  (piDip fun i => piDip fun j =>
    ((drift_dip (hc.drift i) (rpdDip h j)).add (drift_dip (hc.drift j) (rpdDip h i))).add
      ((drift_dip (hc.curved i j) (shallower h)).trans (by fgrow [freq_hints]))).trans
    (by fgrow [freq_hints])

end

theorem Packed.cd (hy : Packed t k y) : Ev (IsCd 2 (pick N t y)) := by
  simpa using (hy.v.smooth.lower (Nat.le_add_left 2 k)).isCd

/-- Costs needed for both the estimate and Lipschitz estimate:
single-input costs for each endpoint and for the step. -/
structure Sessions (t : Stat.D.Tune) (k : ℕ) (τ : Hy ℝ) (y z : Hy Y) : Prop where
  pos : 0 < k
  corner (i) : Packed t k (tap τ y z i)
  step : Packed t k z

variable {τ : Hy ℝ}

omit [Freq] in
theorem polarize {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : X →L[ℝ] X →L[ℝ] E)
    {s : ℝ} {v x y : X} (e : s • v = y - x) :
    s • (L v y + L x v) = L y y - L x x := by
  rw [smul_add, ← _root_.smul_apply,
    ← map_smul, ← map_smul, e, map_sub, map_sub, _root_.sub_apply, sub_add_sub_cancel]

namespace Sessions

variable (h : Sessions t k τ y z)
include h

local notation "a" => misted h.pos τ
local notation "w" => tap τ y z

theorem seam_shift {L : Hy (Tensor → V 4 → E)} (hl : Ev (Linear 2 L)) :
    Ev (τ • L (pick N t z) = L (pick N t (w true)) - L (pick N t (w false))) := by
  filter_upwards [hl, (h.corner true).cd, (h.corner false).cd] with _ hl ht hf
  rw [← hl.sub ht hf, ← map_sub, tap, tap, add_sub_cancel_left, map_smul, hl.smul]

theorem u : Dip (deeper a) R (fun i => (w i).u) (fun i => pick N t (w i)) where
  endpt i := (h.corner i).u
  gap := by
    simp only [jump, tap, map_add, map_smul, add_sub_cancel_left]
    exact h.step.u.smul _

theorem v : Dip (deeper (deeper a)) R (fun i => (w i).v) (fun i => pick N t (w i)) where
  endpt i := (h.corner i).v
  gap := by
    simp only [jump, tap, map_add, map_smul, add_sub_cancel_left]
    exact h.step.v.smul _

variable [Later] [DilationAPI] (hc : Soft Ω)
include hc

-- Principal correction accounts for w, so only v appears
-- with two derivatives here.

theorem two : Tint a (N^2 * R) (fun i => rhess (w i).v + bend Ω (w i).u) :=
  stain ((hessDip h.v).add (bend_dip hc h.u))
    (fun i => (h.corner i).pocket.second_H hc)
    (((h.step.pocket.second_H hc).smul τ).congr
      (h.seam_shift (.of_forall (second_lin _))))

theorem square (L : ∇ →L[ℝ] ∇ →L[ℝ] E) :
    Tint a (N*R * (N*R)) (fun i x => L (rising Ω (w i).u x) (rising Ω (w i).u x)) := by
  have hr := rise_dip hc h.u
  refine stain (hr.bi L hr) (fun i => (h.corner i).pocket.square_H (h.corner i).pocket hc L) ?_
  have h₁ := h.step.pocket.square_H (k := k) (h.corner true).pocket hc L
  have h₂ := (h.corner false).pocket.square_H (k := k) h.step.pocket hc L
  refine ((h₁.add h₂).smul τ).congr ?_
  exact (h.seam_shift (.of_forall (rise_lin Ω))).mono fun e =>
    funext fun x => polarize L (congrFun e x)

open ContinuousLinearMap in
def tensor {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : E →L[ℝ] X →L[ℝ] X →L[ℝ] Z) :
    X →L[ℝ] X →L[ℝ] E →L[ℝ] Z :=
  (flipₗᵢ ℝ E X Z).toContinuousLinearEquiv.toContinuousLinearMap.comp L.flip

-- Group gradients as a tensor to separate the coefficient.

theorem chorus [FiniteDimensional ℝ E] (L : E →L[ℝ] ∇ →L[ℝ] ∇ →L[ℝ] G)
    {s m : Hy (Duo E)} (hs : Dip a 1 s m) :
    Tint a (N*R * (N*R)) (fun i x => L (s i x) (rising Ω (w i).u x) (rising Ω (w i).u x)) :=
  ((h.square hc (tensor L)).app hs).trans (.of_ev_eq (.of_forall (mul_one _)))

theorem price {d : Hy Core} (hd : Background d) (ht : t.Good) :
    Tint a (N*R * (N*R)) (fun i => quiet Ω d (w i)) := by
  have hu := dye_dip hc (shallower h.u)
  have tiny : R ≺ₛ 1 := by dgrow [ht.powers] unfolding [fare]
  have hg := (Dip.fixed a (stay hd.g)).add (hu.trans tiny.bound)
  have h₁ := Tint.applied (update hd hu tiny) (h.two hc)
  have h₂ := (Tint.scale (Dip.fixed a (stay hc.dyed))
    (h.chorus hc (.id ℝ _) (voice hg ((Alto.base hd).plus hu tiny)))).smul ((2 : ℝ)⁻¹)
  unfold quiet
  exact (h₁.trans (by fgrow [])).add (h₂.trans (by fgrow []))

end Sessions

theorem paid [Later] [DilationAPI] [PacketAPI] [Stat.BridgeAPI]
    {l : Hy ℕ} {d : Hy Core}
    (hc : Calendar.Good (Calendar.one l d)) (hd : Background d) (ht : t.Good) :
    QuietBill t l d := by
  intro wt i s u v hw hi hu hv hs
  have h : Sessions t i s u v :=
    ⟨hi.pos, fun
      | false => pack hc ht hu
      | true => pack hc ht (hu.step hv hs), pack hc ht hv⟩
  exact (h.price hw hd ht).use (by dgrow [ht.powers] unfolding [fare, Page.stipend])

end Pale

open Pale Render.Gravity

public theorem provideForm [SpaceHAPI] [DilationAPI] [Gravity.API]
    [Micro.TorBoxAPI] [StressAPI] [DefectAPI] [YSpaceAPI]
    [PacketAPI] [Stat.BridgeAPI] : FormAPI where
  start {_ _ l t D Ω r op _ _} hc ht hx hw hp hr hq := by
    have hs := soft (hw.mono (by decide)) (hx.mono fun h => h.proper) (hx.mono small_weight)
    have h : Licensed l t D Ω r op := ⟨hc,ht,hx,hs,hr,hq⟩
    exact h.start (paid hc h.bg ht) hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Shell.provideForm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell

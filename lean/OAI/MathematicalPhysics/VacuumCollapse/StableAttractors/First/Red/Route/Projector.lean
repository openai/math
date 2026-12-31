module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.RaySizes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Travel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# From ray transport to normalized dynamics

[V] C1.4. Project the ray flow to the direction bundle at fixed radial
coordinate. Develop its transport law and gentle-flow estimates.

* `pilotRig`: lift of the ray flow to the packing space Y and cocycle given
  by the change of weight along the **unprojected** flow. `Drives`: coefficients
  representing the evolution on a wide neck Ω (extend as desired off Ω).
  `pilot_law` sets up for energy estimates; see `Rig` for the abstract setting.
* `Drives.tr`: packing intertwines the transport operators. Also `Drives.unpack`:
  recover an actual brightness field at fixed radius; used to recover the true
  solution after solving the packed equation.
* Outgoing decay pays not just for the multiplier but for Jacobian and
  high differentiation too (`pilot_decay`). We rely on `Transfer` of the gentle
  (first-order) dynamics.
* Pointwise launch-tracing and uniqueness by decay of multiplier.
* `recover_beam`: the packed solution really comes from a brightness field.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

set_option autoImplicit false
open scoped Accelerate FastCLM

open Filter Topology MeasureTheory
open Function
open RaySizes
open Gear hiding norm C

open Sheath hiding strip mom
local notation "η" => Sheath.mom

def weight (z : RayPt) := len z.1 ^ 2 * len z.2 ^ 4

variable {y : Y} {z : RayPt} {g : Met} {k : ℕ}

abbrev Pilot := Y × ℝ

/-- Transform an unprojected velocity into the pilot: normalized lifted
velocity and infinitesimal relative weight change. -/
def push (y : Y) : RayPt →L[ℝ] Pilot :=
  ((len y)⁻¹ • fderiv ℝ (lift (rad y)) (unfurl y)).prod
    ((weight (unfurl y))⁻¹ • fderiv ℝ weight (unfurl y))

theorem push_eq (y : Y) (v : RayPt) :
    push y v = ((len y)⁻¹ • fderiv ℝ (lift (rad y)) (unfurl y) v,
      fderiv ℝ weight (unfurl y) v / weight (unfurl y)) :=
  Prod.ext rfl (div_eq_inv_mul ..).symm

def Drives (g : Met) (B : Y → Pilot) : Prop :=
  ∀ y ∈ Ω, B y = push y (rayField g (unfurl y))

/-- Projected flow preserves `rad` (momentum length after unfurling). -/
def pilotRig (g : Met) (B : Y → Pilot) : Rig ℝ where
  v y := (B y).1
  F t y := lift (rad y) (rayFlow g t (unfurl y))
  A y := (B y).2 • .id ℝ ℝ
  M t y := (weight (rayFlow g t (unfurl y)) / weight (unfurl y)) • .id ℝ ℝ

def adv (B : Y → Pilot) (u : Y → ℝ) (y : Y) :=
  grad u y (B y).1 - (B y).2 * u y

theorem pilot_op (g : Met) (B : Y → Pilot) : (pilotRig g B).P = adv B := rfl

variable {B : Y → Pilot}

structure Live (y : Y) : Prop where
  x : spac y ≠ 0
  p : η y ≠ 0

theorem Live.ray (h : Live y) : unfurl y ∈ rays := ⟨h.x, h.p⟩
theorem Live.lift (h : Live y) : lift (rad y) (unfurl y) = y := lift_rad h.x h.p
theorem Live.ne (h : Live y) : y ≠ 0 := h.lift ▸ lift_ne h.x
theorem Live.pos (h : Live y) : 0 < rad y := len_pos.mpr h.p
theorem Live.reg (h : Live y) : CAt ⊤ unfurl y := unfurl_reg h.x

theorem living (p : 0 < rad y) : Live y :=
  let ⟨h, n⟩ := neck_of_rad p (Set.right_mem_Icc.mpr le_rfl)
  ⟨spac_of_neck h n, len_pos.mp p⟩

theorem alive (h : y ∈ Ω) : Live y := living (lt_trans (by norm_num) h.1)

theorem rad_lift' {r} (hr : 0 < r) (hz : z ∈ rays) : rad (lift r z) = r := rad_lift hr hz.1 hz.2

theorem weight_pos (hz : z ∈ rays) : 0 < weight z :=
  mul_pos (pow_pos (len_pos.mpr hz.1) _) (pow_pos (len_pos.mpr hz.2) _)

theorem weight_ratio (w z : RayPt) :
    (len w.1 / len z.1)^2 * (len w.2 / len z.2)^4 = weight w / weight z := by
  rw [div_pow, div_pow, div_mul_div_comm]
  rfl

theorem weight_reg (hz : z ∈ rays) : CAt ⊤ weight z := by
  have hx := (contDiffAt_len (n := ↑(⊤:ℕ∞)) hz.1).comp z contDiffAt_fst
  have hp := (contDiffAt_len (n := ↑(⊤:ℕ∞)) hz.2).comp z contDiffAt_snd
  exact (hx.pow 2).mul (hp.pow 4)

theorem reg_lift (hz : z ∈ rays) (r) : CAt ⊤ (uncurry (lift (d := 4))) (r, z) :=
  lift_joint hz.1 hz.2

theorem resize_weight (a b z) : weight (resize a b z) = (a^2*b^4) * weight z := by
  simp only [resize_eq, weight, len_smul, mul_pow, sq_abs,
    (show Even 4 from by decide).pow_abs]
  exact mul_mul_mul_comm ..

theorem resize_lift {a b} (ha : 0 < a) (hb : 0 < b) r z :
    lift r (resize a b z) = a • lift r z := by
  rw [resize_eq, lift_smul_left ha, lift_smul_right hb]

theorem unfurl_lift r (hz : z ∈ rays) :
    unfurl (lift r z) = resize 1 (r / len z.2) z := by
  obtain ⟨x, p⟩ := z; simp [unfurl, resize_eq, spac_lift, mom_lift hz.1]

theorem unfurl_smul {a} (ha : 0 < a) y : unfurl (a • y) = resize a 1 (unfurl y) := by
  have e : spac (a • y) = a • spac y := rfl
  simp [unfurl, e, resize_eq, mom_smul _ _ ha]

/-! ## The push map as a smooth profile -/

theorem push_reg (hy : Live y) : CAt ⊤ push y := by
  have d : CAt ⊤ (fun y : Y => fderiv ℝ (lift (rad y)) (unfurl y)) y :=
    ((reg_lift hy.ray _).fderiv_snd le_top).chain (f := fun y => (rad y, unfurl y))
      ((rad_reg hy.x hy.p).prodMk hy.reg)
  have w := weight_reg hy.ray
  have w' := weight_pos hy.ray
  have p := (((contDiffAt_len (n := ↑(⊤:ℕ∞)) hy.ne).inv (len_ne_zero.mpr hy.ne)).smul d).prodMk
    (((w.chain hy.reg).inv w'.ne').smul ((w.fderiv_c le_top).chain hy.reg))
  let L : ((RayPt →L[ℝ] Y) × (RayPt →L[ℝ] ℝ)) ≃L[ℝ] (RayPt →L[ℝ] Pilot) :=
    ContinuousLinearMap.prodL ..
  exact L.contDiff.contDiffAt.comp _ p

theorem push_horizontal (hy : Live y) v : len y • spac (push y v).1 = v.1 := by
  let P : Y →L[ℝ] X 4 := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (i.castAdd 3))
  have d := P.hasFDerivAt.comp (unfurl y)
    ((lift_reg (n := ⊤) (R := rad y) hy.x hy.p).diff le_top).hasFDerivAt
  have e : P ∘ lift (rad y) = Prod.fst := funext fun ⟨_, _⟩ => spac_lift
  rw [e] at d
  have c := DFunLike.congr_fun (d.unique hasFDerivAt_fst) v
  change len y • P ((len y)⁻¹ • _) = _
  rw [map_smul, smul_inv_smul₀ (len_ne_zero.mpr hy.ne)]
  exact c

private theorem dz {a : ℝ} (ha : 0 < a) (z : RayPt) v r :
    fderiv ℝ (lift r) (resize a 1 z) (resize a 1 v) = a • fderiv ℝ (lift r) z v ∧
    fderiv ℝ weight (resize a 1 z) (resize a 1 v) = a^2 * fderiv ℝ weight z v := by
  constructor
  · exact fderiv_rescale_prod ha.ne' one_ne_zero
      (Eventually.of_forall (resize_lift ha zero_lt_one r)) v
  · exact fderiv_rescale_prod ha.ne' one_ne_zero
      (Eventually.of_forall fun w => by
        change weight (resize _ _ w) = _
        rw [resize_weight, smul_eq_mul, one_pow, mul_one]) v

theorem push_resize {a : ℝ} (ha : 0 < a) v :
    push (a • y) (resize a 1 v) = push y v := by
  obtain ⟨f, w⟩ := dz ha (unfurl y) v (rad y)
  simp [push_eq, rad_smul _ _ ha, unfurl_smul ha, len_smul, abs_of_pos ha, f, w, resize_weight,
    mul_div_mul_left _ _ (pow_pos ha 2).ne', smul_smul, ha.ne']

/-! ## Pilot law -/

section flow

variable (B) (h : Wild g)
include h

theorem resize_flow {a b} (ha : 0 < a) (hb : 0 < b) (e : Gear.scale a g = g) (hz : z ∈ rays) t :
    rayFlow g t (resize a b z) = resize a b (rayFlow g t z) := by
  simp only [resize_eq, h.flow_scale ha hb hz, e]

theorem pilot_lift {r} (hr : 0 < r) (hz : z ∈ rays) t :
    (pilotRig g B).F t (lift r z) = lift r (rayFlow g t z) ∧
    (pilotRig g B).M t (lift r z) =
      (weight (rayFlow g t z)/weight z) • .id ℝ ℝ := by
  have p := div_pos hr (len_pos.mpr hz.2)
  simp only [pilotRig, rad_lift' hr hz, unfurl_lift r hz,
    resize_flow h zero_lt_one p (Gear.scale_one g) hz, resize_lift zero_lt_one p,
    resize_weight, one_smul]
  rw [mul_div_mul_left _ _ (by positivity)]
  exact ⟨trivial, rfl⟩

local notation "a" => pilotRig g B

theorem pilot_add (hy : Live y) s t :
    (a).F (s+t) y = (a).F s ((a).F t y) ∧
    (a).M (s+t) y = ((a).M s ((a).F t y)).comp ((a).M t y) := by
  have n := (h.flows hy.ray t).2
  obtain ⟨f, m⟩ := pilot_lift B h hy.pos n s
  change (a).F s ((a).F t y) = _ at f
  change (a).M s ((a).F t y) = _ at m
  rw [f, m, add_comm s]
  simp [pilotRig, h.add hy.ray, smul_smul, (weight_pos n).ne']

theorem pilot_rad (hy : Live y) t : rad ((a).F t y) = rad y :=
  rad_lift' hy.pos (h.flows hy.ray t).2

theorem pilot_periodic (hy : Live y) (p : DSS.Per k g) t :
    (a).F t (dil k • y) = dil k • (a).F t y ∧ (a).M t (dil k • y) = (a).M t y := by
  have d : 0 < dil k := by positivity
  simp only [pilotRig, unfurl_smul d, resize_flow h d zero_lt_one (funext p) hy.ray,
    rad_smul _ _ d, resize_lift d zero_lt_one, resize_weight]
  rw [mul_div_mul_left _ _ (by positivity)]
  simp

theorem pilot_reg (hy : Live y) t (q : COn ⊤ g {0}ᶜ) :
    Joint (a).F t y ∧ Joint (a).M t y := by
  have n := (h.flows hy.ray t).2
  have r := hy.reg.comp (f := Prod.snd) (t, y) contDiffAt_snd
  have f := (h.flow_reg hy.ray t (q := ⊤) (by simpa using q)).comp
    (f := fun z => (z.1, unfurl z.2)) (t, y) (contDiffAt_fst.prodMk r)
  have hr := (rad_reg hy.x hy.p).comp (f := Prod.snd) (t, y) contDiffAt_snd
  exact ⟨CAt.thenPost (hr.prodMk f) (reg_lift n _),
    ((CAt.thenPost f (weight_reg n)).div (CAt.thenPost r (weight_reg hy.ray))
      (weight_pos hy.ray).ne').smul contDiffAt_const⟩

theorem pilot_generator (d : Drives g B) (hy : y ∈ Ω) :
    HasDerivAt (fun s => (a).F s y) (len y • (a).v y) 0 ∧
    HasDerivAt (fun s => (a).M s y) ((a).A y) 0 := by
  have n := alive hy
  have e := h.zero n.ray
  have r := h.deriv n.ray 0
  rw [e] at r
  simp only [pilotRig, d y hy, push_eq, smul_inv_smul₀ (len_ne_zero.mpr n.ne)]
  have l := ((lift_reg (n := ⊤) (R := rad y) n.x n.p).diff le_top).hasFDerivAt
  have w := ((weight_reg n.ray).diff le_top).hasFDerivAt.comp_hasDerivAt_of_eq 0 r e.symm
  exact ⟨l.comp_hasDerivAt_of_eq 0 r e.symm,
    (w.div_const (weight (unfurl y))).smul_const (ContinuousLinearMap.id ℝ ℝ)⟩

theorem pilot_law (d : Drives g B) (q : Fine k g) (b : Fine k B)
    (c : ∀ y : Y, y ≠ 0 → (B y).1 0 ∈ Set.Icc 0.01 2) : Law k (pilotRig g B) := by
  have n {y} (hy : y ∈ Ω) t : (a).F t y ∈ Ω := by
    simpa [Ω, pilot_rad B h (alive hy)] using hy
  have l {y} (hy : y ∈ Ω) t := pilot_reg B h (alive hy) t q.reg
  refine {
    speed := b.clm (.fst ..)
    force := b.clm ((ContinuousLinearMap.snd ℝ Y ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))
    time := c
    inF := n
    stripF := fun hy t => by
      rw [strip, neck_iff_rad (alive hy).x, neck_iff_rad (alive (n hy t)).x,
        pilot_rad B h (alive hy)]
    zeroF := fun hy => ?_
    addF := fun hy s t => (pilot_add B h (alive hy) s t).1
    derivF := fun hy => (pilot_generator B h d hy).1
    jointF := fun hy t => (l hy t).1
    perF := fun hy t => (pilot_periodic B h (alive hy) q.per t).1
    zeroM := fun hy => ?_
    addM := fun hy s t => (pilot_add B h (alive hy) s t).2
    derivM := fun hy => (pilot_generator B h d hy).2
    jointM := fun hy t => (l hy t).2
    perM := fun hy t => (pilot_periodic B h (alive hy) q.per t).2 }
  · simp [pilotRig, h.zero (alive hy).ray, (alive hy).lift]
  · simp [pilotRig, h.zero (alive hy).ray, (weight_pos (alive hy).ray).ne']

end flow

/-! ## Intertwining -/

section Transport

def tone (b : Br) (z : RayPt) : ℝ := (len z.1)⁻¹ ^ 2 * b z.1 z.2

/-- Unnormalized directional transport written as a CLM in the base vector. -/
def breeze (b : Br) (z : RayPt) : RayPt →L[ℝ] ℝ :=
  len z.1 ^ 2 • fderiv ℝ (tone b) z

private theorem breeze_scale (b : Br) v :
    breeze b z (len z.1 • v) = len z.1 ^ 3 * fderiv ℝ (tone b) z v := by
  simp [breeze, pow_succ, ← mul_assoc]

theorem breeze_tr (hz : z ∈ rays) (b : Br) :
    tr g b z.1 z.2 = breeze b z (rayField g z) := by
  rw [tr, ite_eq_right hz.2, rayField, breeze_scale]
  rfl

theorem breeze_dtr {h : Met} (hz : z ∈ rays) (hg : TemporalAt 1 g z.1)
    (hh : CAt 1 h z.1) (b : Br) :
    dtr g h b z.1 z.2 = breeze b z (len z.1 • fderiv ℝ (fun j => gust j z.2) (air g z.1)
      (air h z.1)) := by
  rw [dtr_eq hg hh hz.2]
  exact (breeze_scale b _).symm

variable {u : Y → ℝ} {b : Br}

private theorem product_rule {u w f : RayPt → ℝ} {u' w' : RayPt →L[ℝ] ℝ} {c s : ℝ}
    (hu : HasFDerivAt u u' z) (hw : HasFDerivAt w w' z)
    (n : w z ≠ 0) (hs : w z = s*c) (he : f =ᶠ[𝓝 z] fun x => u x * (w x)⁻¹ * c) (v : RayPt) :
    s * fderiv ℝ f z v = u' v - (w' v / w z) * u z := by
  have a := hu.mul ((hasDerivAt_inv n).hasFDerivAt.comp z hw)
  rw [((a.mul_const c).congr_of_eventuallyEq he).fderiv]
  simp only [comp_apply, smul_add, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [← mul_add, ← mul_assoc, ← hs]
  field_simp
  ring

theorem breeze_unpack (hy : Live y) (du : DifferentiableAt ℝ u y) {v} (hv : B y = push y v) :
    breeze (unpackAt 4 (rad y) u) (unfurl y) v = adv B u y := by
  let r := rad y
  let z := unfurl y
  have up : HasFDerivAt u (fderiv ℝ u y) (lift r z) := by
    rw [show lift r z = y from hy.lift]
    exact du.hasFDerivAt
  have l : DifferentiableAt ℝ (lift r) z := (lift_reg (n := ⊤) hy.x hy.p).diff le_top
  have d := up.comp z l.hasFDerivAt
  have w := ((weight_reg hy.ray).diff le_top).hasFDerivAt
  have e : tone (unpackAt 4 r u)
      =ᶠ[𝓝 z] fun w => (u (lift r w) * (weight w)⁻¹) * r^4 := by
    have p : z ∈ rays := hy.ray
    filter_upwards [continuous_fst.continuousAt.eventually_ne p.1,
      continuous_snd.continuousAt.eventually_ne p.2] with w h h'
    rw [tone, unpackAt_eq h h']
    simp only [weight]
    ring
  refine (product_rule d w (weight_pos hy.ray).ne' rfl e v).trans ?_
  rw [adv, hv, push_eq]
  simp [grad, z, r, hy.lift, len_ne_zero.mpr hy.ne]

theorem breeze_smul (c : ℝ) : breeze (c • b) z = c • breeze b z := by
  have e : tone (c • b) = c • tone b := funext fun w => mul_left_comm _ _ _
  unfold breeze
  rw [e, fderiv_const_smul_field]
  simp [smul_smul, mul_comm]

theorem shellHere (h : y ∈ Sheath.strip) (hy : y ≠ 0) : y ∈ Ω :=
  ⟨lt_of_lt_of_le (by norm_num) (mom_shell h hy).1,
    lt_of_le_of_lt (mom_shell h hy).2 (by norm_num)⟩

theorem adv_pack (hb : RepGas 4 b) (du : ∀ y, y ≠ 0 → DifferentiableAt ℝ (pack b) y)
    (b' : Br) (h : ∀ y ∈ Ω, ∃ v, B y = push y v ∧ b' (spac y) (η y) = breeze b (unfurl y) v) :
    pack b' = adv B (pack b) := by
  ext y
  by_cases p : y ∈ Ω
  · obtain ⟨v, e, e'⟩ := h y p
    have hy := alive p
    rw [pack_eq, e', ← breeze_unpack hy (du y hy.ne) e, unpackAt_pack hb hy.pos, breeze_smul]
    rfl
  by_cases n : y = 0
  · simp [n, adv, pack_origin]
  have s : y ∉ Sheath.strip := fun q => p (shellHere q n)
  have e := off_strip b s
  simp [adv, grad, (off_strip b' s).self_of_nhds, e.self_of_nhds, e.fderiv_eq (𝕜 := ℝ)]

theorem Drives.tr (d : Drives g B) (hb : RepGas 4 b)
    (du : ∀ y, y ≠ 0 → DifferentiableAt ℝ (pack b) y) :
    pack (tr g b) = adv B (pack b) :=
  adv_pack hb du _ fun y p => ⟨_, d y p, breeze_tr (alive p).ray b⟩

theorem on_sphere {b' : Br} {r} (hr : 0 < r) (hb : RepGas 4 b) (hb' : RepGas 4 b')
    (e : ∀ y : Y, rad y = r → b (spac y) (η y) = b' (spac y) (η y)) : b = b' := by
  ext x p
  by_cases hx : x = 0
  · simp [hx, hb.zeroX, hb'.zeroX]
  by_cases hp : p = 0
  · simp [hp, hb.zeroP, hb'.zeroP]
  have s := e _ (rad_lift hr hx hp)
  have q := div_pos hr (len_pos.mpr hp)
  rw [spac_lift, mom_lift hx, hb.hom _ _ _ q, hb'.hom _ _ _ q] at s
  exact mul_left_cancel₀ (by positivity) s

theorem Drives.unpack (d : Drives g B) {r} (hr : r ∈ Set.Ioo (1/4) 4)
    (du : ∀ y, y ≠ 0 → DifferentiableAt ℝ u y) :
    Red.tr g (unpackAt 4 r u) = unpackAt 4 r (adv B u) := by
  refine on_sphere (lt_trans (by norm_num) hr.1) (unpackAt_rep _ _ _).tr
    (unpackAt_rep _ _ _) ?_
  rintro y rfl
  have hy := alive hr
  rw [unpackAt_rad hy.x hy.p]
  change Red.tr g _ (unfurl y).1 (unfurl y).2 = _
  rw [breeze_tr hy.ray, breeze_unpack hy (du _ hy.ne) (d y hr)]

end Transport

/-! ## Transferring differential bounds

The projected map F on Y is covered by a map f on rays:
`F ∘ lift r = lift r ∘ f`.
Transfer bounds on normalized differentials from f to F, via peel (ray
coordinates and momentum radius) and wrap (lift at given radius). Dilate
input and output separately so both ray points are on unit spheres.
There the peel/wrap derivatives are uniformly bounded by compactness,
and we can use ordinary jets.
-/

namespace Transfer

def both : Set RayPt := {x | len x = 1} ×ˢ {p | len p = 1}
def surf : Set (ℝ × RayPt) := Set.Icc (1/4) 4 ×ˢ both

def peel (y : Y) : ℝ × RayPt :=
  (rad y, (spac y, (rad y)⁻¹ • η y))

abbrev wrap : ℝ × RayPt → Y := uncurry (lift (d := 4))

theorem both_mem (h : z ∈ both) : z ∈ rays :=
  ⟨ne_zero_of_mem_shell h.1, ne_zero_of_mem_shell h.2⟩

theorem peel_wrap (hz : z ∈ both) {r} (hr : 0 < r) : peel (lift r z) = (r, z) := by
  obtain ⟨x, p⟩ := z
  rw [peel, spac_lift, rad_lift' hr (both_mem hz), mom_lift (both_mem hz).1]
  simp [show len p = 1 from hz.2, inv_smul_smul₀ hr.ne']

theorem wrap_peel (h : Live y) : wrap (peel y) = y :=
  (lift_smul_right (inv_pos.mpr h.pos)).trans h.lift

theorem peel_reg (h : Live y) : CAt ⊤ peel y :=
  let d := rad_reg h.x h.p
  d.prodMk (h.reg.fst.prodMk ((d.inv h.pos.ne').smul (mom_reg h.x)))

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Jet (f : E → F) (x : E) (y : F) (C : ℝ) : Prop :=
  f x = y ∧ DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C

variable {f : E → F} {x : E} {y' : F} {C : ℝ}

theorem Jet.congr (h : Jet f x y' C) {f'} (e : f' =ᶠ[𝓝 x] f) : Jet f' x y' C :=
  ⟨e.self_of_nhds.trans h.1, h.2.1.congr_of_eventuallyEq e, e.fderiv_eq (𝕜 := ℝ) ▸ h.2.2⟩

theorem Jet.comp {g : F → G} {w : G} {D} (h : Jet g y' w D) (p : Jet f x y' C) :
    Jet (g ∘ f) x w (D*C) := by
  rcases p with ⟨rfl, d, c⟩
  refine ⟨h.1, h.2.1.comp x d, ?_⟩
  rw [fderiv_comp x h.2.1 d]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul h.2.2 c (norm_nonneg _)
    ((_root_.norm_nonneg _).trans h.2.2))

theorem Jet.prod (h : Jet f x y' C) (hC : 1 ≤ C) (r : ℝ) :
    Jet (Prod.map id f) (r, x) (r, y') C := by
  have d := (hasFDerivAt_id r).prodMap (r, x) h.2.1.hasFDerivAt
  refine ⟨by simp [h.1], d.differentiableAt, ?_⟩
  rw [d.fderiv]
  have p := zero_le_one.trans hC
  refine ContinuousLinearMap.opNorm_le_bound _ p fun v => max_le ?_ ?_
  · exact (norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _) hC)
  exact ((fderiv ℝ f x).le_opNorm v.2).trans (mul_le_mul h.2.2 (norm_snd_le v) (norm_nonneg _) p)

end

structure Chart (C : ℝ) : Prop where
  big : 1 ≤ C
  inJet {w} : w ∈ surf → Jet peel (wrap w) w C
  outJet {w} : w ∈ surf → Jet wrap w (wrap w) C

theorem chart : ∃ C, Chart C := by
  have a (w) (h : w ∈ surf) : CAt ⊤ wrap w := reg_lift (both_mem h.2) _
  have pos (w) (h : w ∈ surf) : 0 < w.1 := lt_of_lt_of_le (by norm_num) h.1.1
  have b (w) (h : w ∈ surf) : CAt ⊤ peel (wrap w) :=
    peel_reg (living ((rad_lift' (pos w h) (both_mem h.2)).symm ▸ pos w h))
  have c : IsCompact surf := isCompact_Icc.prod ((isCompact_shell 4).prod (isCompact_shell 3))
  obtain ⟨L, e⟩ := c.exists_bound_of_continuousOn (f := fderiv ℝ wrap) fun w h =>
    ((a w h).fderiv_c (l := ⊤) le_top).continuousAt.continuousWithinAt
  obtain ⟨M, d⟩ := c.exists_bound_of_continuousOn (f := fderiv ℝ peel ∘ wrap) fun w h =>
    (((b w h).fderiv_c (l := ⊤) le_top).continuousAt.comp (a w h).continuousAt).continuousWithinAt
  refine ⟨max 1 (max L M), le_max_left .., fun {w} h => ⟨peel_wrap h.2 (pos w h),
    (b w h).diff le_top, (d w h).trans (le_max_of_le_right (le_max_right ..))⟩,
    fun {w} h => ⟨rfl, (a w h).diff le_top, (e w h).trans (le_max_of_le_right (le_max_left ..))⟩⟩

abbrev up (z : RayPt) := resize (len z.1) (len z.2)
abbrev dn (z : RayPt) := resize (len z.1)⁻¹ (len z.2)⁻¹
abbrev hat (z : RayPt) := dn z z

theorem hat_mem (hz : z ∈ rays) : hat z ∈ both :=
  ⟨ang_mem hz.1, ang_mem hz.2⟩

theorem unhat (z) : up z (hat z) = z :=
  Prod.ext (len_smul_ang _) (len_smul_ang _)

theorem hat_width (hz : z ∈ rays) v :
    width (hat z) v = max (len v.1) (len v.2) := by
  rw [width, len_of_mem_shell (hat_mem hz).1, len_of_mem_shell (hat_mem hz).2, div_one, div_one]

theorem dn_width (hz : z ∈ rays) v : ‖dn z v‖ ≤ width z v := by
  have x := inv_pos.mpr (len_pos.mpr hz.1)
  have p := inv_pos.mpr (len_pos.mpr hz.2)
  rw [← width_resize x p, hat_width hz]
  exact max_le_max (norm_le_len _) (norm_le_len _)

theorem up_width (hz : z ∈ rays) v : width z (up z v) ≤ 2 * ‖v‖ := by
  have e := width_resize (len_pos.mpr hz.1) (len_pos.mpr hz.2) (hat z) v
  rw [unhat] at e
  rw [e, hat_width hz]
  have h := max_le_max (len_le_double v.1) (len_le_double v.2)
  rwa [← mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)] at h

theorem ray_jet {w : RayPt} {C : ℝ} {f : RayPt → RayPt}
    (hz : z ∈ rays) (hw : w ∈ rays) (hc : 0 ≤ C)
    (e : f z = w) (d : DifferentiableAt ℝ f z)
    (p : ∀ v, width w (fderiv ℝ f z v) ≤ C * width z v) :
    Jet (dn w ∘ f ∘ up z) (hat z) (hat w) (C*2) := by
  have u : up z (hat z) = z := unhat z
  have d' : HasFDerivAt f (fderiv ℝ f z) (up z (hat z)) := by rw [u]; exact d.hasFDerivAt
  have h := (dn w).hasFDerivAt.comp (hat z) (d'.comp _ (up z).hasFDerivAt)
  refine ⟨by simp [u, e], h.differentiableAt, ?_⟩
  rw [h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (dn_width hw _).trans
    ((p _).trans ?_)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (up_width hz _) hc

theorem lift_len (hz : z ∈ rays) r : len (lift r z) = len z.1 * Real.sqrt (1+r^2) := by
  obtain ⟨x, p⟩ := z
  have hx := len_pos.mpr hz.1; have hp := len_pos.mpr hz.2
  change 0 < len x at hx
  change 0 < len p at hp
  dsimp only
  rw [← sq_eq_sq₀ (len_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    Sheath.len_sq, spac_lift, last_lift, len_smul, len_smul, abs_div, abs_of_pos hx, abs_of_pos hp,
    div_mul_cancel₀ _ hp.ne', mul_pow, sq_abs]
  ring

lemma tangent {F : Y → Y} {x : Y} {a b C : ℝ}
    (h : ‖fderiv ℝ (fun y => b⁻¹ • F (a • y)) x‖ ≤ C) :
    ‖(a / b) • fderiv ℝ F (a • x)‖ ≤ C := by
  change ‖fderiv ℝ (b⁻¹ • (fun y => F (a • y))) x‖ ≤ C at h
  rwa [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul,
    ← div_eq_inv_mul] at h

lemma formula {f : RayPt → RayPt} {F : Y → Y}
    (e : ∀ ⦃z r⦄, z ∈ rays → 0 < r → F (lift r z) = lift r (f z))
    {w} (hz : z ∈ rays) (hw : w ∈ rays) (hy : Live y) :
    (len w.1)⁻¹ • F (len z.1 • y) = wrap (Prod.map id (dn w ∘ f ∘ up z) (peel y)) := by
  have n : (peel y).2 ∈ rays := ⟨hy.x, smul_ne_zero (inv_pos.mpr hy.pos).ne' hy.p⟩
  have x := len_pos.mpr hz.1
  have p := len_pos.mpr hz.2
  nth_rw 1 [← wrap_peel hy]
  change _ • F (_ • lift (peel y).1 (peel y).2) = _
  rw [← resize_lift x p, e (r := (peel y).1) (resized x p n) hy.pos,
    ← resize_lift (inv_pos.mpr (len_pos.mpr hw.1)) (inv_pos.mpr (len_pos.mpr hw.2))]
  rfl

lemma Chart.project {L : ℝ} (h : Chart L) {f : RayPt → RayPt} {F : Y → Y}
    (e : ∀ ⦃z r⦄, z ∈ rays → 0 < r → F (lift r z) = lift r (f z))
    (hz : z ∈ rays) (hw : f z ∈ rays) {r} (hr : r ∈ Set.Ioo (1/4) 4)
    (dz : DifferentiableAt ℝ f z)
    {C : ℝ} (c : 1 ≤ C)
    (p : ∀ v, width (f z) (fderiv ℝ f z v) ≤ C * width z v) :
    ‖(len (lift r z) / len (F (lift r z))) • fderiv ℝ F (lift r z)‖ ≤ (2 * L^2) * C := by
  have jr := ray_jet hz hw (zero_le_one.trans c) rfl dz p
  have a : r ∈ Set.Icc (1/4) 4 := Set.Ioo_subset_Icc_self hr
  have out : (r, hat (f z)) ∈ surf := ⟨a, hat_mem hw⟩
  have ori : (r, hat z) ∈ surf := ⟨a, hat_mem hz⟩
  have j := (h.outJet out).comp ((jr.prod (by linarith only [c]) r).comp (h.inJet ori))
  let x := wrap (r, hat z)
  have rp : 0 < r := lt_trans (by norm_num) hr.1
  have o : x ∈ Ω := by
    change rad (lift r (hat z)) ∈ Set.Ioo _ _
    rwa [rad_lift' rp (both_mem (hat_mem hz))]
  have jp := j.congr (f' := fun y => (len (f z).1)⁻¹ • F (len z.1 • y))
    ((nhds_here o).mono fun _ hy => formula e hz hw (alive hy))
  have sx : len z.1 • x = lift r z := by
    change _ • lift r (hat z) = _
    rw [← resize_lift (len_pos.mpr hz.1) (len_pos.mpr hz.2),
      show resize _ _ (hat z) = z from unhat z]
  rw [e hz rp, lift_len hz, lift_len hw, mul_div_mul_right _ _ (by positivity), ← sx]
  convert! tangent jp.2.2 using 1
  ring

variable {t L C : ℝ}

local notation "a" => pilotRig g B

lemma ray_diff (h : Wild g) (hz : z ∈ rays) t : DifferentiableAt ℝ (rayFlow g t) z :=
  (h.flow_cAt_one hz t).diff1.comp (f := fun z => (t, z)) z (by fun_prop)

lemma Chart.forward (ch : Chart L) (h : Wild g)
    (hz : z ∈ rays) {r} (hr : r ∈ Set.Ioo (1/4) 4) (c : 1 ≤ C)
    (p : ∀ v, width (rayFlow g t z) (fderiv ℝ (rayFlow g t) z v) ≤ C * width z v) :
    ‖(a).T t (lift r z)‖ ≤ (2*L^2)*C := by
  exact ch.project (fun _ _ hz' hr' => (pilot_lift B h hr' hz' t).1) hz (h.flows hz t).2 hr
    (ray_diff h hz t) c p

lemma cancel (h : Wild g) (hz : z ∈ rays) t :
    rayFlow g (-t) (rayFlow g t z) = z := by rw [← h.add hz, add_neg_cancel, h.zero hz]

lemma cancel_d (h : Wild g) (hz : z ∈ rays) t v :
    fderiv ℝ (rayFlow g (-t)) (rayFlow g t z) (fderiv ℝ (rayFlow g t) z v) = v := by
  have e : rayFlow g (-t) ∘ rayFlow g t =ᶠ[𝓝 z] id := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hz.1,
      continuous_snd.continuousAt.eventually_ne hz.2] with w p q
    exact cancel h ⟨p, q⟩ t
  have d := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (ray_diff h (h.flows hz t).2 _) (ray_diff h hz _), fderiv_id] at d
  exact DFunLike.congr_fun d v

lemma Chart.reverse (ch : Chart L) (h : Wild g)
    (hz : z ∈ rays) {r} (hr : r ∈ Set.Ioo (1/4) 4) (c : 1 ≤ C)
    (p : ∀ v, width z v ≤ C * width (rayFlow g t z) (fderiv ℝ (rayFlow g t) z v)) :
    ‖(a).R t (lift r z)‖ ≤ (2*L^2)*C := by
  have n := (h.flows hz t).2
  rw [Rig.R, (pilot_lift B h (lt_trans (by norm_num) hr.1) hz t).1]
  refine ch.forward (B := B) h n hr c fun v => ?_
  have d := cancel_d h n (-t) v
  rw [neg_neg, cancel h hz] at d
  rw [cancel h hz]
  exact (p _).trans_eq (by rw [d])

end Transfer

/-! ## Decay -/
section decay

open Metric in
theorem jacobian_bound {T : Y →L[ℝ] Y} {r : ℝ} (h : ‖T‖ ≤ r) : |T.det| ≤ r^7 := by
  have n := (_root_.norm_nonneg _).trans h
  apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg n _)).mp
  apply (ENNReal.mul_le_mul_iff_left
    (measure_closedBall_pos volume (0:Y) zero_lt_one).ne' measure_closedBall_lt_top.ne).mp
  rw [← Measure.addHaar_image_continuousLinearMap,
    ← show Module.finrank ℝ Y = 7 by simp [Y, X], ← Measure.addHaar_closedBall' volume (0:Y) n]
  apply measure_mono
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_closedBall_zero_iff] at hy ⊢
  exact (T.le_opNorm y).trans ((mul_le_mul h hy (_root_.norm_nonneg _) n).trans_eq (mul_one _))

private lemma merge_decay {n : ℕ} {D H C t J M R : ℝ}
    (h : 1 ≤ H) (c : 1 ≤ C) (m : 0 ≤ M)
    (j : J ≤ (H*C)^7) (r : R ≤ H*C) (p : C^(n+4) * M ≤ D * Real.exp (-|t|)) :
    J * M^2 * (max 1 R)^(2*n) ≤ (H^(2*(n+4)) * D^2) * Real.exp (-2*|t|) := by
  have hc := one_le_mul_of_one_le_of_one_le h c
  have s := j.trans (pow_le_pow_right₀ hc (by decide : 7 ≤ 8))
  have q := max_le hc r
  calc
    _ ≤ (H*C)^8 * M^2 * (H*C)^(2*n) := by gcongr
    _ = H^(2*(n+4)) * (C^(n+4) * M)^2 := by ring
    _ ≤ H^(2*(n+4)) * (D * Real.exp (-|t|))^2 := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]; norm_num

theorem pilot_decay {n : ℕ} (hn : 20 ≤ n) (K : ℝ) :
    ∃ D > (0:ℝ), ∀ ⦃g B k⦄, Room n k g K → Decay n D (pilotRig g B) := by
  obtain ⟨L, ch⟩ := Transfer.chart
  obtain ⟨D, d, b⟩ := Room.decay_gentle hn K
  have m : 1 ≤ 2*L^2 := by nlinarith only [ch.big]
  refine ⟨(2 * L^2)^(2*(n+4)) * D^2, by positivity, ?_⟩
  intro g B k s y hy t face
  have h := s.toBase.wild (sixth hn)
  let z := unfurl y
  have p := alive hy
  obtain ⟨C, c, v, paid⟩ := b s z p.ray t face
  dsimp only at paid
  rw [weight_ratio] at paid
  have T := ch.forward (B := B) h p.ray hy c (fun w => (v.2.2 w).1)
  have Q := ch.reverse (B := B) h p.ray hy c (fun w => (v.2.2 w).2)
  rw [p.lift] at T Q
  refine merge_decay m c (_root_.norm_nonneg _) (jacobian_bound T) Q ?_
  simp only [pilotRig]
  rwa [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg
    (div_nonneg (weight_pos (h.flows p.ray t).2).le (weight_pos p.ray).le)]

end decay

/-! ## Uniqueness by outgoing decay and launch tracing -/
section trace

private lemma front {t A : ℝ} (p : 0 ≤ t) (a : 0 ≤ A) {f f' : ℝ → ℝ}
    (h : ∀ r ∈ Set.Icc 0 t, HasDerivAt f (f' r) r ∧ |f' r| ≤ A * Real.exp (-r)) :
    |f t - f 0| ≤ A := by
  have d (r) : HasDerivAt (fun x => A * (1 - Real.exp (-x))) (A * Real.exp (-r)) r := by
    simpa using (((hasDerivAt_id' r).neg.exp).const_sub 1).const_mul A
  refine le_trans (image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun x => f x - f 0) (f' := f')
    (fun r q => ((h r q).1.sub_const _).continuousAt.continuousWithinAt)
    (fun r q => ((h r (Set.Ico_subset_Icc_self q)).1.sub_const _).hasDerivWithinAt)
    (by simp) d (fun r q => (h r (Set.Ico_subset_Icc_self q)).2)
    (Set.right_mem_Icc.mpr p)) ?_
  nlinarith only [a, Real.exp_pos (-t)]

open Set in
/-- Listen on a half-line while `m ≥ 0`, under exponential bounds
for signal and derivative. -/
private lemma fade {A C : ℝ} (a : 0 ≤ A) {m f f' : ℝ → ℝ}
    (c : Continuous m) (h0 : 0 ≤ m 0)
    (h : ∀ t, 0 ≤ t → 0 ≤ m t → |f t| ≤ C * Real.exp (-t) ∧
      HasDerivAt f (f' t) t ∧ |f' t| ≤ A * Real.exp (-t)) :
    |f 0| ≤ A ∨ ∃ t, m t = 0 ∧ |f t - f 0| ≤ A := by
  have b t (p : 0 ≤ t) (e : Icc 0 t ⊆ {s | 0 ≤ m s}) : |f t - f 0| ≤ A :=
    front p a fun r q => (h r q.1 (e q)).2
  refine or_iff_not_imp_right.mpr fun n => ?_
  have cv : Tendsto (fun t => C * Real.exp (-t) + A) atTop (𝓝 A) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).add_const A
  apply ge_of_tendsto cv
  filter_upwards [eventually_ge_atTop 0] with t p
  have e : Icc 0 t ⊆ {s | 0 ≤ m s} := by
    -- stay on this side by continuous induction; a first zero would give the other disjunct
    have k : IsClosed {s | 0 ≤ m s} := isClosed_le continuous_const c
    apply (k.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0
    intro r q u
    have y : 0 ≤ m r := u (right_mem_Icc.mpr q.1)
    have z := y.lt_of_ne (fun j => n ⟨r, j.symm, b r q.1 u⟩)
    exact c.continuousWithinAt (Ici_mem_nhds z)
  rw [← sub_sub_cancel (f t) (f 0)]
  exact (abs_sub _ _).trans (add_le_add (h t p (e (right_mem_Icc.mpr p))).1 (b t p e))

def Drop (g : Met) (D : ℝ) : Prop :=
  ∀ z ∈ rays, ∀ t, 0 ≤ t * z.1 0 →
    let w := rayFlow g t z
    (len w.1 / len z.1)^2 * (len w.2 / len z.2)^4 ≤ D * Real.exp (-|t|)

theorem tone_eq (hz : z ∈ rays) (b : Br) :
    weight z * tone b z = len z.2 ^ 4 * b z.1 z.2 := by
  have := len_pos.mpr hz.1
  unfold weight tone
  field_simp

/-- Going back towards launch; equivalently, the reverse trip is outgoing. -/
structure Rewind (g : Met) (z : RayPt) (t : ℝ) : Prop where
  here : z ∈ rays
  there : rayFlow g t z ∈ rays
  outgoing : 0 ≤ -t * (rayFlow g t z).1 0

theorem attenuate {t D δ : ℝ} (h : Wild g) (d : Drop g D) (s : 0 ≤ D)
    (r : Rewind g z t) {b : Br}
    (p : let w := rayFlow g t z; len w.2 ^ 4 * |b w.1 w.2| ≤ δ) :
    |weight z * tone b (rayFlow g t z)| ≤ D*δ * Real.exp (-|t|) := by
  have a := d _ r.there _ r.outgoing
  dsimp only at a
  rw [Transfer.cancel h r.here, weight_ratio, abs_neg, div_le_iff₀ (weight_pos r.there)] at a
  rw [abs_mul, abs_of_pos (weight_pos r.here), mul_right_comm D]
  refine (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← abs_of_pos (weight_pos r.there), ← abs_mul, tone_eq r.there, abs_mul,
    abs_of_nonneg (pow_nonneg (len_nonneg _) _)]
  exact p

def Soft (b : Br) (δ : ℝ) : Prop := ∀ x p, len p = 1 → |b x p| ≤ δ

namespace Soft

variable {b c : Br} {δ ε : ℝ}

theorem nn (p : Soft b δ) : 0 ≤ δ :=
  (abs_nonneg _).trans (p 0 (Pi.single 0 1) (by simp))

theorem add (p : Soft b δ) (q : Soft c ε) : Soft (b+c) (δ+ε) :=
  fun _ _ e => (abs_add_le ..).trans (add_le_add (p _ _ e) (q _ _ e))

theorem mono (p : Soft b δ) (l : δ ≤ ε) : Soft b ε := fun _ _ e => (p _ _ e).trans l

theorem weight (p : Soft b δ) (r : RepGas 4 b) (x : X 4) (y : X 3) (hy : y ≠ 0) :
    len y^4 * |b x y| ≤ δ := by
  have s := len_pos.mpr hy
  have u := p x ((len y)⁻¹ • y) (ang_mem hy)
  rwa [r.hom _ _ _ (by positivity), inv_inv, abs_mul, abs_of_pos (by positivity)] at u

end Soft

abbrev Beam (b : Br) := Gas 4 b

namespace Beam

variable {b b' : Br}

theorem zero : Beam 0 :=
  ⟨fun _ => rfl, fun _ => rfl, by simp, fun _ _ _ _ => contDiffAt_const, 0, by simp⟩

theorem soft (h : Beam b) : ∃ C, Soft b C := h.bound

theorem add (h : Beam b) (h' : Beam b') : Beam (b + b') := by
  obtain ⟨C, a⟩ := h.soft
  obtain ⟨D, d⟩ := h'.soft
  have p := h.rep.add h'.rep
  exact ⟨p.zeroX, p.zeroP, p.hom, fun x y s t => (h.reg x y s t).add (h'.reg x y s t),
    C+D, a.add d⟩

theorem smul (h : Beam b) (s : ℝ) : Beam (s • b) := by
  obtain ⟨C, a⟩ := h.bound
  have p := h.rep.smul s
  exact ⟨p.zeroX, p.zeroP, p.hom, fun x y u v => (contDiffAt_const (c := s)).smul (h.reg x y u v),
    |s| * C, fun x y e => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (a x y e) (abs_nonneg _))⟩

theorem sub (h : Beam b) (h' : Beam b') : Beam (b - b') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem diff (h : Beam b) {x p} (hx : x ≠ 0) (hp : p ≠ 0) : DifferentiableAt ℝ (uncurry b) (x, p) :=
  (h.reg x p hx hp).diff1

theorem pack_diff (h : Beam b) (y : Y) (hy : y ≠ 0) : DifferentiableAt ℝ (pack b) y :=
  ((h.rep.glaze.mp h.reg).2 y hy).diff1

theorem tr_linear (h : Beam b) (h' : Beam b') (s t : ℝ) :
    tr g (s • b + t • b') = s • tr g b + t • tr g b' :=
  funext fun _ => funext fun _ => tr_lin s t h.diff h'.diff

theorem tr_smul (h : Beam b) (s : ℝ) : tr g (s • b) = s • tr g b := by
  simpa using tr_linear (g := g) h h s 0

theorem tr_zero (g : Met) : tr g 0 = 0 := by simpa using tr_smul (g := g) zero 0

theorem tr_sub (h : Beam b) (h' : Beam b') : tr g (b-b') = tr g b - tr g b' := by
  simpa [sub_eq_add_neg] using tr_linear (g := g) h h' 1 (-1)

end Beam

/-- Listen back toward launch. Either the signal is small, or a hit on
launch accounts for it up to small error. The residual need only be small
along rewinds.

More precisely, follow weighted brightness `weight z * tone b`
along this path (weight at the starting point z is frozen). As long as
we stay on that side, `attenuate` gives exponential decay (go forward
and use the `Drop` hypothesis): apply it to the signal (`Beam` bound)
and its derivative along the ray (`localError` bound). Then use
`fade`, which covers also the case the path never meets launch. -/
theorem listen_soft {D δ : ℝ} (h : Wild g) (d : Drop g D) (s : 0 ≤ D)
    {b : Br} (hb : Beam b) (p : 0 ≤ δ)
    (localError : ∀ t, Rewind g z t →
      let w := rayFlow g t z
      len w.2 ^ 4 * |tr g b w.1 w.2| ≤ δ) :
    len z.2 ^ 4 * |b z.1 z.2| ≤ D*δ ∨ ∃ t, let w := rayFlow g t z
      w.1 0 = 0 ∧ ∃ c ≥ 0, |c * initial b w.1.tail w.2 - len z.2 ^ 4 * b z.1 z.2| ≤ D*δ := by
  by_cases hz : z ∈ rays
  swap
  · have e : b z.1 z.2 = 0 := by
      by_cases q : z.1 = 0
      · rw [q, hb.zeroX]
      have : z.2 = 0 := by_contra fun n => hz ⟨q, n⟩
      rw [this, hb.zeroP]
    left; rw [e, abs_zero, mul_zero]; positivity
  obtain ⟨σ, sg, f0⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 ≤ σ * z.1 0 := by
    rcases le_total 0 (z.1 0) with q | q
    · exact ⟨1, by simp, by simpa⟩
    exact ⟨-1, by simp, by simpa⟩
  let w t := rayFlow g (-σ*t) z
  have e : w 0 = z := by simp [w, h.zero hz]
  have cw : Continuous w :=
    (continuous_iff_continuousAt.mpr fun t => (h.deriv hz t).continuousAt).comp
      (continuous_const.mul continuous_id)
  let m t := σ * (w t).1 0
  have cm : Continuous m :=
    continuous_const.mul ((continuous_apply 0).comp cw.fst)
  have m0 : 0 ≤ m 0 := by unfold m; rwa [e]
  obtain ⟨C, c⟩ := hb.soft
  let f t := weight z * tone b (w t)
  let f' t := weight z * (tone (tr g b) (w t) * -σ)
  have bounds t (ht : 0 ≤ t) (q : 0 ≤ m t) :
      |f t| ≤ D*C * Real.exp (-t) ∧ HasDerivAt f (f' t) t ∧ |f' t| ≤ D*δ * Real.exp (-t) := by
    have u := (h.flows hz (-σ*t)).2
    have r : Rewind g z (-σ*t) := ⟨hz, u, by
      rw [show -(-σ*t) = t*σ by ring, mul_assoc]
      exact mul_nonneg ht q⟩
    have ef : |-σ*t| = t := by rw [abs_mul, abs_neg, sg, abs_of_nonneg ht, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · exact (attenuate h d s r (c.weight hb.rep _ _ u.2)).trans_eq (by rw [ef])
    · have dr := (h.tr_flow hz _ (hb.diff u.1 u.2)).comp t ((hasDerivAt_id' t).const_mul (-σ))
      rw [mul_one] at dr
      exact dr.const_mul _
    · unfold f'
      rw [← mul_assoc, abs_mul, abs_neg, sg, mul_one]
      exact (attenuate h d s r (localError _ r)).trans_eq (by rw [ef])
  have fz : f 0 = len z.2 ^ 4 * b z.1 z.2 := by unfold f; rw [e, tone_eq hz]
  rcases fade (mul_nonneg s p) cm m0 bounds with small | ⟨t, u, v⟩
  · left
    rwa [fz, abs_mul, abs_of_pos (pow_pos (len_pos.mpr hz.2) _)] at small
  · right
    have nσ : σ ≠ 0 := by rintro rfl; simp at sg
    have a : (w t).1 0 = 0 := (mul_eq_zero.mp u).resolve_left nσ
    refine ⟨-σ*t, a, weight z * (len (w t).1)⁻¹ ^ 2,
      mul_nonneg (weight_pos hz).le (sq_nonneg _), ?_⟩
    have j : X.cons 0 (w t).1.tail = (w t).1 := by simpa [a] using X.cons_tail (w t).1
    rw [mul_assoc, initial, j, ← fz]
    exact v

theorem Soft.listen {b : Br} {δ D : ℝ}
    (p : Soft (tr g b) δ) (hb : Beam b) (l : initial b = 0)
    (h : Wild g) (d : Drop g D) (s : 0 ≤ D) : Soft b (D*δ) := by
  intro x y e
  have v := listen_soft (z := (x, y)) h d s hb p.nn
    (fun _ r => p.weight hb.rep.tr _ _ r.there.2)
  rw [l, e, one_pow, one_mul] at v
  rcases v with v | ⟨_, _, _, _, v⟩
  · exact v
  · simpa using v

end trace

variable {n : ℕ} {K : ℝ} {b b' : Br}

/-- In particular, if nonzero with residual zero on rewinds,
one must hit launch; there was no incoming signal from infinity. -/
theorem returning (hn : 20 ≤ n) (s : Room n k g K) (hb : Beam b)
    (ht : ∀ t, Rewind g z t → tr g b (rayFlow g t z).1 = 0)
    (nonzero : b z.1 z.2 ≠ 0) :
    ∃ t, let w := rayFlow g t z
      w.1 0 = 0 ∧ ∃ c ≥ 0, b z.1 z.2 = c * initial b w.1.tail w.2 := by
  obtain ⟨D, d, m⟩ := Room.decay_uniform hn K
  have n : 0 < len z.2 ^ 4 := pow_pos (len_pos.mpr fun e => nonzero (by rw [e, hb.zeroP])) _
  have v := listen_soft (s.toBase.wild (sixth hn)) (m s) d hb (le_refl 0) (z := z)
    (fun t r => by simp [ht t r])
  rw [mul_zero] at v
  obtain ⟨t, a, c, p, q⟩ := v.resolve_left (mul_pos n (abs_pos.mpr nonzero)).not_ge
  rw [abs_nonpos_iff, sub_eq_zero] at q
  exact ⟨t, a, (len z.2 ^ 4)⁻¹ * c, by positivity, by rw [mul_assoc, q, inv_mul_cancel_left₀ n.ne']⟩

theorem matchBack (hn : 20 ≤ n) (s : Room n k g K) (h : Beam b) (h' : Beam b')
    (i : initial b = initial b')
    (ht : ∀ t, Rewind g z t → tr g b (rayFlow g t z).1 = tr g b' (rayFlow g t z).1) :
    b z.1 z.2 = b' z.1 z.2 := by
  by_contra x
  have d : (b - b') z.1 z.2 ≠ 0 := sub_ne_zero.mpr x
  obtain ⟨t, _, c, _, v⟩ := returning hn s (h.sub h')
    (fun t r => by rw [h.tr_sub h', Pi.sub_apply, ht t r, sub_self]) d
  have e : initial (b-b') = 0 := sub_eq_zero.mpr i
  exact d (by rw [v, e, Pi.zero_apply, Pi.zero_apply, mul_zero])

theorem beam_inj (hn : 20 ≤ n) (s : Room n k g K) (h : Beam b) (h' : Beam b')
    (i : initial b = initial b') (t : tr g b = tr g b') : b = b' :=
  funext fun x => funext fun p => matchBack (z := (x, p)) hn s h h' i (fun _ _ => by rw [t])

theorem solve_zero (g : Met) : trSolve g 0 0 = 0 := by simp [trSolve]

theorem solve_unique (hn : 20 ≤ n) (s : Room n k g K) (h : Beam b) :
    trSolve g (initial b) (tr g b) = b := by
  unfold trSolve
  split
  next p => exact beam_inj hn s Beam.zero h p.1.symm ((Beam.tr_zero g).trans p.2.symm)
  have e : ∃ a : Br, Gas 4 a ∧ initial a = initial b ∧ tr g a = tr g b := ⟨b, h, rfl, rfl⟩
  obtain ⟨r, i, t⟩ := Classical.epsilon_spec e
  exact beam_inj hn s r h i t

/-! ## Recovery of homogeneous brightness from an exact packed solution -/

theorem cons_len {d : ℕ} (x : X d) : len (X.cons 0 x) = len x :=
  (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp (by simp [X.len_sq_cons])

theorem cons_spac (x : Z₀) : spac (d := 4) (X.cons 0 x) = X.cons 0 (spac x) := by
  ext i; cases i using Fin.cases
  · change X.cons 0 x 0 = _; simp
  next i =>
    change X.cons 0 x (i.castAdd 3).succ = _
    simp [spac]

theorem cons_last (x : Z₀) : last (d := 4) (X.cons 0 x) = last x := by
  ext i
  change X.cons 0 x (i.natAdd 4) = _
  rw [show i.natAdd 4 = (i.natAdd 3).succ by ext; simp; omega]
  simp [last]

theorem cons_neck (x : Z₀) : X.cons 0 x ∈ strip ↔ x ∈ neck (1/2) 3 := by
  simp [strip, neck, cons_spac, cons_last, cons_len]

theorem cons_lift (x p : X 3) (r) :
    lift r (X.cons 0 x, p) = X.cons 0 (lift r (x, p)) := by
  apply Sheath.ext
  · rw [cons_spac, spac_lift, spac_lift]
  · rw [cons_last, last_lift, last_lift, cons_len]

theorem initial_unpack (u : Y → ℝ) (r) :
    initial (unpackAt 4 r u) = unpackAt 4 r (launch u) := by
  ext x p
  have e : X.cons 0 x = 0 ↔ x = 0 := by rw [← len_eq_zero, cons_len, len_eq_zero]
  simp [initial, unpackAt, e, cons_lift, launch]

theorem recover_beam (hn : 20 ≤ n) (s : Room n k g K) (d : Drives g B)
    {l : GasDir} {src : Br} (hl : RepGas 4 l) (hs : RepGas 4 src)
    {u : Y → ℝ} (reg : Gear.C 1 u) {C : ℝ} (c : 0 ≤ C) (bd : ∀ y, y ≠ 0 → |u y| ≤ C)
    (off : ∀ y, y ∉ strip → u y = 0)
    (link : launch u = pack l) (eq : adv B u = pack src) :
    Beam (trSolve g l src) ∧ initial (trSolve g l src) = l ∧ tr g (trSolve g l src) = src ∧
      pack (trSolve g l src) = u := by
  let f r := unpackAt 4 r u
  have h r : Beam (f r) := unpackAt_gas reg.2 c bd
  have i r (p : 0 < r) : initial (f r) = window r • l := by
    unfold f
    rw [initial_unpack, link, unpackAt_pack hl p]
  have t r (hr : r ∈ Set.Ioo (1/4) 4) : tr g (f r) = window r • src := by
    unfold f
    rw [d.unpack hr (fun y n => (reg.2 y n).diff1), eq,
      unpackAt_pack hs (lt_trans (by norm_num) hr.1)]
  have rw r (h : window r ≠ 0) : r ∈ Set.Icc (1/2) 3 :=
    let a := window_spec.2.1 r h
    ⟨(show (1:ℝ)/2 ≤ 1 by norm_num).trans a.1.le, a.2.le.trans (by norm_num)⟩
  have sub : Set.Icc ((1:ℝ)/2) 3 ⊆ Set.Ioo (1/4) 4 :=
    Set.Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨R, p, w⟩ := exists_window
  let b := (window R)⁻¹ • f R
  have hb : Beam b := (h R).smul _
  have a : initial b = l := by
    change (window R)⁻¹ • initial (f R) = _
    rw [i R (zero_lt_one.trans p), inv_smul_smul₀ w]
  have e : tr g b = src := by
    rw [show b = (window R)⁻¹ • f R from rfl, (h R).tr_smul, t R (sub (rw R w)), inv_smul_smul₀ w]
  have j := solve_unique hn s hb
  rw [a, e] at j
  rw [j]
  refine ⟨hb, a, e, Eq.symm (Sheath.recover (w := 4) (φ := window) (c := 3) (a := 1/2)
    (by norm_num) (fun r => rw r) (fun y n => ⟨by_contra fun q => n (off y q),
      by rintro rfl; exact n reg.1⟩) ?_)⟩
  intro r hr
  exact beam_inj hn s (h r) (hb.smul _)
    (by rw [i r (lt_trans (by norm_num) (sub hr).1), ← a]; rfl)
    (by rw [t r (sub hr), hb.tr_smul, e])

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

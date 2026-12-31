module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Vacuum identities and polar fields on the common leg

Part of the unbending/common leg argument. Polar fields built on an arbitrary
good leg. At the regular vertex the scale gradient is, up to normalization, an
Euler sink. Its linearizing chart reaches along the entire face. The quadratic
form in the polar chart gives the scale, up to an integrating factor; thus the
leg is exactly conical near the tip in this chart.

We also set up vacuum identities and utilities for constructing such legs and
changing coordinates in subsequent files.

## The Euler sink

A regular vector field on an open set in a real vector space. A zero with
linearization Id is a sink for the **backwards** flow. Here is a regular
linearization chart on the whole backwards basin.

* `Sink.chart`: the vertex chart sending the field to the Euler field.
* A sweep-out lemma placing a compactum in this chart.
* Euler equations and linear transport with a regular singular point.

Both the linearization and the transport are proved by rescaling along
trajectory segments to nonsingular ODEs on [0,1].
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open scoped RealArith
section

open Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma ordNZ {ν : ℕ∞ω} (h : 1 ≤ ν) : ν ≠ 0 :=
  (zero_lt_one.trans_le h).ne'

public structure Sink (ν : ℕ∞ω) (v : E) (X : E → E) (D : Set E) : Prop where
  mem : v ∈ D
  isOpen : IsOpen D
  cd {x : E} : x ∈ D → ContDiffAt ℝ ν X x
  zero : X v = 0
  derivative : HasFDerivAt X (.id ℝ E) v
  low : 4 ≤ ν
  high : ν ≤ ∞

namespace Sink
variable {v x z : E} {X : E → E} {D : Set E} {L : E ≃L[ℝ] E}
variable {a s t : ℝ}

variable {ν : ℕ∞ω}

section
variable (k : Sink ν v X D)
include k

lemma lowZ : 1 ≤ ν - 2 := by
  calc
    _ ≤ 4 - 2 := by decide
    _ ≤ _ := tsub_le_tsub_right k.low _

lemma recover : ν - 2 + 1 + 1 = ν := by
  rw [add_assoc]
  exact tsub_add_cancel_of_le (le_trans (by decide) k.low)

lemma lowW : 1 ≤ ν - 3 :=
  show (4 : ℕ∞ω) - 3 ≤ ν - 3 from tsub_le_tsub_right k.low _

lemma recoverW : ν - 3 + 1 = ν - 2 := by
  change ν - (2 + 1) + 1 = ν - 2
  rw [← tsub_tsub, tsub_add_cancel_of_le k.lowZ]

lemma W_le : ν - 3 ≤ ν - 2 :=
  le_self_add.trans_eq k.recoverW

end

/-- Linearizing coordinates on the saturated basin. -/
public structure Chart (ν : ℕ∞ω) (v : E) (X : E → E) (D : Set E) (L : E ≃L[ℝ] E) where
  sink : Sink ν v X D
  B : Set E
  U : Set E
  Z : E → E
  Y : E → E
  sub : B ⊆ D
  mem : v ∈ B
  isOpen : IsOpen B
  open_U : IsOpen U
  cdZ {x : E} : x ∈ B → ContDiffAt ℝ (ν - 2) Z x
  cdY {z : E} : z ∈ U → ContDiffAt ℝ (ν - 2) Y z
  to_Z : MapsTo Z B U
  to_Y : MapsTo Y U B
  YZ {x : E} : x ∈ B → Y (Z x) = x
  ZY {z : E} : z ∈ U → Z (Y z) = z
  Z_v : Z v = 0
  jetY : fderiv ℝ Y 0 = L.symm
  euler {z : E} : z ∈ U → fderiv ℝ Y z z = X (Y z)
  star {z : E} {t : ℝ} : z ∈ U → t ∈ Icc 0 1 → t • z ∈ U
  saturated {I : Set ℝ} {γ : ℝ → E} {s t : ℝ}
    (hi : IsPreconnected I) (hp : I ⊆ Ioi 0)
    (hm : MapsTo γ I D) (hd : ∀ r ∈ I, HasDerivAt γ (r⁻¹ • X (γ r)) r)
    (hs : s ∈ I) (ht : t ∈ I) (h : γ s ∈ B) :
    γ t ∈ B ∧ s • Z (γ t) = t • Z (γ s)

lemma regular (p : ℝ × E) : fderiv ℝ Prod.fst p ≠ 0 := by
  rw [fderiv_fst]
  intro h
  exact one_ne_zero (DFunLike.congr_fun h (1,0))

lemma cdQuot [FiniteDimensional ℝ E] [CompleteSpace F]
    {m : ℕ∞ω} (hm : m ≤ ∞)
    {p : ℝ × E} {f : ℝ × E → F} (hf : ContDiffAt ℝ (m + 1) f p)
    (hz : ∀ᶠ q in 𝓝 p, q.1 = 0 → f q = 0) :
    ContDiffAt ℝ m (Division.quot Prod.fst f) p :=
  Division.contDiffAt_quot hm contDiffAt_fst hf (regular p) hz

omit [NormedSpace ℝ E] in
lemma by_ne_zero {f g : ℝ → E} (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (h : ∀ r, r ≠ 0 → f r = g r) :
    f t = g t := by
  by_cases h0 : t = 0
  · subst t
    exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
      (hg.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ {0}ᶜ) => h r hr)
  · exact h t h0

/-! ## Construction

Stretch the field equation `t γ'=Xγ` via `γ=v+tξ`.
The resulting field `H` for ξ is regular at t=0.
-/

section Lift
variable (k : Sink ν v X D)

def remainder (_k : Sink ν v X D) (p : ℝ × E) :=
  X (v + p.1 • p.2) - p.1 • p.2

def H := Division.quot Prod.fst (Division.quot Prod.fst k.remainder)

def dom (_k : Sink ν v X D) := {p : ℝ × E | v + p.1 • p.2 ∈ D}

def P := ode k.dom k.H

lemma dom_open : IsOpen k.dom :=
  k.isOpen.preimage (continuous_const.add (continuous_fst.smul continuous_snd))

lemma start (x : E) : (0, x) ∈ k.dom := by simpa [dom] using k.mem

lemma remainder_zero {p} (hp : p.1 = 0) : k.remainder p = 0 := by
  simp [remainder, hp, k.zero]

lemma first_zero {p} (hp : p.1 = 0) : Division.quot Prod.fst k.remainder p = 0 := by
  apply Division.quot_eq hp (regular p)
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := p) |>.smul hasFDerivAt_snd
  have he : HasFDerivAt X (.id ℝ E) (v + p.1 • p.2) := by simpa [hp] using k.derivative
  have h := (he.comp p (hd.const_add v)).sub hd
  change HasFDerivAt k.remainder _ p at h
  simp [h.fderiv]

lemma field (t : ℝ) (x : E) :
    t • t • k.H (t,x) = X (v + t • x) - t • x := by
  let p := (t,x)
  change p.1 • p.1 • k.H p = k.remainder p
  rw [H, Division.smul_quot k.first_zero, Division.smul_quot k.remainder_zero]

variable [FiniteDimensional ℝ E]

lemma cdH {p} (hp : p ∈ k.dom) : ContDiffAt ℝ (ν - 2) k.H p :=
  cdQuot (tsub_le_self.trans k.high) (cdQuot ((le_self_add.trans_eq k.recover).trans k.high)
    ((((k.cd hp).of_le k.recover.le).comp p (contDiffAt_const.add
      (contDiffAt_fst.smul contDiffAt_snd))).sub (contDiffAt_fst.smul contDiffAt_snd))
    (Eventually.of_forall fun _ => k.remainder_zero)) (Eventually.of_forall fun _ => k.first_zero)

lemma good : k.P.Good :=
  ode_good_of_contDiffOn k.dom_open fun _ hp =>
    ((k.cdH hp).of_le k.lowZ).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
lemma scaled_dom (h : (t*a,x) ∈ k.dom) : (t,a • x) ∈ k.dom := by
  simpa only [dom, mem_ofPred_eq, mul_smul] using h

lemma scaled_H (h : (t*a,x) ∈ k.dom) :
    k.H (t,a • x) = a • a • k.H (t*a,x) := by
  have h₁ : ContinuousAt (fun r => k.H (r,a • x)) t :=
    (k.cdH (k.scaled_dom h)).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have h₂ : ContinuousAt (fun r => k.H (r*a,x)) t :=
    (k.cdH h).continuousAt.tendsto.comp
      ((tendsto_id.mul tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
  refine by_ne_zero h₁ (continuousAt_const.smul (continuousAt_const.smul h₂)) ?_
  intro r hr
  change k.H (r,a • x) = a • a • k.H (r*a,x)
  apply smul_right_injective E hr
  apply smul_right_injective E hr
  dsimp only
  rw [k.field, ← mul_smul, ← k.field, mul_smul, mul_smul, smul_comm a r]

lemma derivative_flow (hl : k.P.Lives s x t) :
    HasDerivAt (k.P.flow s x) (k.H (t,k.P.flow s x t)) t :=
  Evolution.Good.hasDerivAt k.good hl

lemma scaled (hl : k.P.Lives (s*a) x (t*a)) :
    k.P.Lives s (a • x) t ∧ k.P.flow s (a • x) t = a • k.P.flow (s*a) x (t*a) := by
  let γ r := a • k.P.flow (s*a) x (r*a)
  have sol : k.P.Sol γ (uIcc s t) := by
    intro r hr
    have hl' : k.P.Lives (s*a) x (r*a) :=
      k.good.uIcc_life hl (by rw [← image_mul_const_uIcc]; exact ⟨_,hr,rfl⟩)
    have hm := k.good.finish hl'
    refine ⟨k.scaled_dom hm, HasDerivAt.hasDerivWithinAt ?_⟩
    have hd : HasDerivAt (fun q => q*a) a r := by
      simpa using (hasDerivAt_id' r).mul_const a
    dsimp only [γ]
    rw [k.scaled_H hm]
    exact ((k.derivative_flow hl').scomp r hd).const_smul a
  have hs : γ s = a • x := by dsimp [γ]; rw [k.P.flow_self]
  rw [← hs]
  exact ⟨⟨γ,sol,rfl⟩, k.good.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc⟩

variable (L)

def B := {x : E | k.P.Lives 1 (x-v) 0}
def Z (x : E) := L (k.P.flow 1 (x-v) 0)
def U := {z | k.P.Lives 0 (L.symm z) 1}
def Y (z : E) := v + k.P.flow 0 (L.symm z) 1

lemma cd_flow (hl : k.P.Lives s x t) :
    ContDiffAt ℝ (ν - 2) (fun x => k.P.flow s x t) x :=
  Evolution.Good.contDiffAt_states k.good hl k.lowZ
    ((tsub_le_self.trans k.high).trans_lt (by decide)).ne
    fun _ hr => k.cdH (k.good.finish (k.good.uIcc_life hl hr))

lemma cdY (hz : z ∈ k.U L) : ContDiffAt ℝ (ν - 2) (k.Y L) z :=
  contDiffAt_const.add ((k.cd_flow hz).comp z L.symm.contDiff.contDiffAt)

/-- Points along a ray; all times in the life interval are allowed. -/
lemma ray (hl : k.P.Lives 0 (L.symm z) t) :
    t • z ∈ k.U L ∧ k.Y L (t • z) = v + t • k.P.flow 0 (L.symm z) t := by
  have h := k.scaled (s := 0) (t := 1) (a := t) (x := L.symm z) (by simpa using hl)
  simpa only [U, mem_ofPred_eq, Y, map_smul, add_right_inj, zero_mul, one_mul] using h

lemma ray_deriv (hl : k.P.Lives 0 (L.symm z) t) :
    let ξ := k.P.flow 0 (L.symm z) t
    fderiv ℝ (k.Y L) (t • z) z = t • k.H (t,ξ) + ξ := by
  have hd : HasDerivAt (fun r => r • z) z t := by
    simpa using (hasDerivAt_id' t).smul_const z
  have h := (k.cdY L (k.ray L hl).1).differentiableAt (ordNZ k.lowZ)
  apply (h.hasFDerivAt.comp_hasDerivAt t hd).unique
  have hi := ((hasDerivAt_id' t).smul (k.derivative_flow hl)).const_add v
  rw [one_smul] at hi
  exact hi.congr_of_eventuallyEq (((k.good.isOpen_life _ _).eventually_mem hl).mono fun _ hr =>
    (k.ray L hr).2)

def lift (v : E) (t : ℝ) (x : E) := t⁻¹ • (x-v)

omit [FiniteDimensional ℝ E] in
lemma unlift (ht : t ≠ 0) : t • lift v t x = x-v := smul_inv_smul₀ ht _

lemma lift_start (hx : x ∈ k.B) (ht : t ≠ 0) : k.P.Lives t (lift v t x) 0 :=
  (k.scaled (s := t) (t := 0) (a := t⁻¹) (x := x-v)
    (by rw [zero_mul, mul_inv_cancel₀ ht]; exact hx)).1

lemma lift_end (ht : t ≠ 0) (hx : k.P.Lives t (lift v t x) 0) :
    x ∈ k.B ∧ k.Z L x = t • L (k.P.flow t (lift v t x) 0) := by
  have h := k.scaled (s := 1) (t := 0) (a := t) (x := lift v t x) (by simpa using hx)
  rw [unlift ht, one_mul, zero_mul] at h
  exact ⟨h.1, by rw [Z, h.2, map_smul]⟩

omit [FiniteDimensional ℝ E] in
lemma lift_deriv {γ : ℝ → E} (ht : t ≠ 0) (hd : HasDerivAt γ (t⁻¹ • X (γ t)) t) :
    HasDerivAt (fun r => lift v r (γ r)) (k.H (t,lift v t (γ t))) t := by
  have h := (hasDerivAt_inv ht).smul (hd.sub_const v)
  apply h.congr_deriv
  have he := k.field t (lift v t (γ t))
  rw [unlift ht, add_sub_cancel] at he
  rw [sq, mul_inv, neg_smul, ← sub_eq_add_neg, ← mul_smul, ← smul_sub, ← he,
    mul_smul, inv_smul_smul₀ ht, inv_smul_smul₀ ht]

lemma saturated {I : Set ℝ} {γ : ℝ → E}
    (hi : IsPreconnected I) (hp : I ⊆ Ioi 0)
    (hm : MapsTo γ I D) (hd : ∀ r ∈ I, HasDerivAt γ (r⁻¹ • X (γ r)) r)
    (hs : s ∈ I) (ht : t ∈ I) (h : γ s ∈ k.B) :
    γ t ∈ k.B ∧ s • k.Z L (γ t) = t • k.Z L (γ s) := by
  have ne {r} (hr : r ∈ I) : r ≠ 0 := (mem_Ioi.mp (hp hr)).ne'
  let ξ r := lift v r (γ r)
  have sol : k.P.Sol ξ I := fun r hr => by
    refine ⟨?_, (k.lift_deriv (ne hr) (hd _ hr)).hasDerivWithinAt⟩
    change v + r • lift v r (γ r) ∈ D
    rw [unlift (ne hr), add_sub_cancel]
    exact hm hr
  have hl := k.good.lives_of_sol hi sol hs ht
  have he := k.good.eq_of_sol hi sol hs ht
  have h₁ : k.P.Lives s (ξ s) 0 := k.lift_start h (ne hs)
  have h₂ : k.P.Lives t (ξ t) 0 := he ▸ (k.good.lives_flow hl).mpr h₁
  have e : k.P.flow t (ξ t) 0 = k.P.flow s (ξ s) 0 := he ▸ k.good.flow_flow hl h₁
  obtain ⟨-,e₁⟩ := k.lift_end L (ne hs) h₁
  obtain ⟨hg,e₂⟩ := k.lift_end L (ne ht) h₂
  exact ⟨hg, by rw [e₁, e₂, e, smul_comm]⟩

/-- The linearizing chart on the basin. -/
public theorem chart (k : Sink ν v X D) (L : E ≃L[ℝ] E) : Nonempty (Chart ν v X D L) := by
  have zero : 0 ∈ k.U L ∧ k.Y L 0 = v := by
    simpa using k.ray L (z := 0) (k.good.lives_refl (k.start _))
  have inv {z} (hz : z ∈ k.U L) : k.Y L z ∈ k.B ∧ k.Z L (k.Y L z) = z := by
    change k.P.Lives _ _ _ at hz
    simp only [B, Z, Y, mem_ofPred_eq, add_sub_cancel_left]
    exact ⟨hz.symm, by rw [k.good.flow_back hz, L.apply_symm_apply]⟩
  have inv' {x} (hx : x ∈ k.B) : k.Z L x ∈ k.U L ∧ k.Y L (k.Z L x) = x := by
    change k.P.Lives _ _ _ at hx
    simp only [U, Z, Y, mem_ofPred_eq, L.symm_apply_apply]
    exact ⟨hx.symm, by rw [k.good.flow_back hx, add_sub_cancel]⟩
  have tip : v ∈ k.B ∧ k.Z L v = 0 := by simpa only [zero.2] using inv zero.1
  exact ⟨{
    sink := k
    B := k.B
    U := k.U L
    Z := k.Z L
    Y := k.Y L
    sub := fun x hx => by
      have : v + (1 : ℝ) • (x-v) ∈ D := k.good.start hx
      simpa using this
    mem := tip.1
    isOpen := (k.good.isOpen_states _ _).preimage (continuous_id.sub continuous_const)
    open_U := (k.good.isOpen_states _ _).preimage L.symm.continuous
    cdZ := fun {x} hx => L.contDiff.contDiffAt.comp x
      ((k.cd_flow hx).comp x (contDiffAt_id.sub contDiffAt_const))
    cdY := k.cdY L
    to_Z := fun _ hx => (inv' hx).1
    to_Y := fun _ hz => (inv hz).1
    YZ := fun hx => (inv' hx).2
    ZY := fun hz => (inv hz).2
    Z_v := tip.2
    jetY := ContinuousLinearMap.ext fun z => by
      simpa [k.P.flow_self] using k.ray_deriv L (z := z) (k.good.lives_refl (k.start _))
    euler := fun {z} hz => by
      have hd := k.ray_deriv L hz
      simp only [one_smul] at hd
      have h := k.field 1 (k.P.flow 0 (L.symm z) 1)
      simp only [one_smul] at h
      rw [hd, h, sub_add_cancel, Y]
    star := fun hz ht =>
      (k.ray L (k.good.uIcc_life hz (by simpa using ht))).1
    saturated := k.saturated L
  }⟩

end Lift

public section
namespace Chart
variable (c : Chart ν v X D L)

/-! ## Chart calculus -/

lemma zero_mem : (0 : E) ∈ c.U := c.Z_v ▸ c.to_Z c.mem

lemma Y_zero : c.Y 0 = v := c.Z_v ▸ c.YZ c.mem

lemma inj : InjOn c.Z c.B := LeftInvOn.injOn (fun _ => c.YZ)

lemma Z_ne (hx : x ∈ c.B) (hne : x ≠ v) : c.Z x ≠ 0 :=
  fun h => hne (c.inj hx c.mem (h.trans c.Z_v.symm))

lemma dZ (hx : x ∈ c.B) : DifferentiableAt ℝ c.Z x :=
  (c.cdZ hx).differentiableAt (ordNZ c.sink.lowZ)

lemma dY (hz : z ∈ c.U) : DifferentiableAt ℝ c.Y z :=
  (c.cdY hz).differentiableAt (ordNZ c.sink.lowZ)

lemma jacZY (hz : z ∈ c.U) (w : E) :
    fderiv ℝ c.Z (c.Y z) (fderiv ℝ c.Y z w) = w := by
  have h : c.Z ∘ c.Y =ᶠ[𝓝 z] id := (c.open_U.eventually_mem hz).mono fun _ => c.ZY
  have e := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (c.dZ (c.to_Y hz)) (c.dY hz), fderiv_id] at e
  exact DFunLike.congr_fun e w

lemma jetZ : fderiv ℝ c.Z v = L := ContinuousLinearMap.ext fun w => by
  simpa [c.Y_zero, c.jetY] using c.jacZY c.zero_mem (L w)

/-- Intertwines the given and the Euler field. -/
lemma linear (hx : x ∈ c.B) : fderiv ℝ c.Z x (X x) = c.Z x := by
  simpa only [c.euler (c.to_Z hx), c.YZ hx] using c.jacZY (c.to_Z hx) (c.Z x)

/-- Inward trajectory. -/
@[expose] def ray (x : E) (t : ℝ) := c.Y (t • c.Z x)

@[simp] lemma ray_zero (x : E) : c.ray x 0 = v := by simp [ray, c.Y_zero]
@[simp] lemma ray_v (t : ℝ) : c.ray v t = v := by simp [ray, c.Z_v, c.Y_zero]
lemma ray_one (hx : x ∈ c.B) : c.ray x 1 = x := by simp [ray, c.YZ hx]

lemma ray_mem (hx : x ∈ c.B) (ht : t ∈ Icc 0 1) : c.ray x t ∈ c.B :=
  c.to_Y (c.star (c.to_Z hx) ht)

lemma Z_ray (hx : x ∈ c.B) (ht : t ∈ Icc 0 1) :
    c.Z (c.ray x t) = t • c.Z x :=
  c.ZY (c.star (c.to_Z hx) ht)

lemma ray_ne (hx : x ∈ c.B) (hne : x ≠ v) (ht : t ∈ Ioc 0 1) : c.ray x t ≠ v := by
  intro h
  have e := c.Z_ray hx (Ioc_subset_Icc_self ht)
  rw [h, c.Z_v] at e
  exact smul_ne_zero ht.1.ne' (c.Z_ne hx hne) e.symm

lemma ray_ray (hx : x ∈ c.B) (ht : t ∈ Icc 0 1) (s : ℝ) :
    c.ray (c.ray x t) s = c.ray x (s*t) := by
  rw [ray, c.Z_ray hx ht, ← mul_smul]; rfl

lemma cd_ray (hx : x ∈ c.B) (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ (ν - 2) (fun p : ℝ × E => c.ray p.2 p.1) (t,x) :=
  (c.cdY (c.star (c.to_Z hx) ht)).comp (t,x)
    (contDiffAt_fst.smul ((c.cdZ hx).comp (t,x) contDiffAt_snd))

lemma cd_ray' (hx : x ∈ c.B) (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ (ν - 2) (c.ray x) t :=
  (c.cdY (c.star (c.to_Z hx) ht)).comp t (contDiffAt_id.smul contDiffAt_const)

lemma hasDeriv_ray (h : t • c.Z x ∈ c.U) :
    HasDerivAt (c.ray x) (fderiv ℝ c.Y (t • c.Z x) (c.Z x)) t :=
  (c.dY h).hasFDerivAt.comp_hasDerivAt (f := fun r => r • c.Z x) t (by
    simpa using (hasDerivAt_id' t).smul_const (c.Z x))

lemma hasDeriv_ray' (h : t • c.Z x ∈ c.U) (ht : t ≠ 0) :
    HasDerivAt (c.ray x) (t⁻¹ • X (c.ray x t)) t := by
  apply (c.hasDeriv_ray h).congr_deriv
  rw [ray, ← c.euler h, map_smul, inv_smul_smul₀ ht]

lemma d_ray_zero (x : E) :
    HasDerivAt (c.ray x) (L.symm (c.Z x)) 0 := by
  simpa [c.jetY] using c.hasDeriv_ray (t := 0) (x := x) (by simp [c.zero_mem])

lemma d_ray (hx : x ∈ c.B) (ht : t ∈ Ioc 0 1) :
    HasDerivAt (c.ray x) (t⁻¹ • X (c.ray x t)) t :=
  c.hasDeriv_ray' (c.star (c.to_Z hx) (Ioc_subset_Icc_self ht)) ht.1.ne'

lemma d_ray_one (hx : x ∈ c.B) :
    HasDerivAt (c.ray x) (X x) 1 := by
  simpa [c.ray_one hx] using c.d_ray hx (right_mem_Ioc.mpr zero_lt_one)

lemma eventually_d_ray (hx : x ∈ c.B) (ht : t ∈ Ioc 0 1) :
    ∀ᶠ r in 𝓝 t, HasDerivAt (c.ray x) (r⁻¹ • X (c.ray x r)) r := by
  have h : ∀ᶠ r in 𝓝 t, r • c.Z x ∈ c.U :=
    (tendsto_id.smul tendsto_const_nhds).eventually
      (c.open_U.eventually_mem (c.star (c.to_Z hx) (Ioc_subset_Icc_self ht)))
  filter_upwards [h, eventually_ne_nhds ht.1.ne'] with _ hr hr0
  exact c.hasDeriv_ray' hr hr0

end Chart

/-! ## Sweep-out -/

/-- A short trajectory. -/
structure Track (X : E → E) (γ : ℝ → E) (t : ℝ) : Prop where
  pos : 0 < t
  eventually : ∀ᶠ r in 𝓝 t, HasDerivAt γ (r⁻¹ • X (γ r)) r

variable {γ : ℝ → E} {K : Set E}

lemma Track.deriv (h : Track X γ t) : HasDerivAt γ (t⁻¹ • X (γ t)) t :=
  h.eventually.self_of_nhds

lemma Track.cont (h : Track X γ t) : ContinuousAt γ t := h.deriv.continuousAt

lemma Track.near (h : Track X γ t) : ∀ᶠ r in 𝓝 t, Track X γ r := by
  filter_upwards [eventually_gt_nhds h.pos, h.eventually.eventually_nhds] with _ ha hb
  exact ⟨ha,hb⟩

lemma Track.diff (h : Track X γ t) {f : E → F} (hd : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (fun r => f (γ r)) (t⁻¹ • fderiv ℝ f (γ t) (X (γ t))) t :=
  (hd.hasFDerivAt.comp_hasDerivAt t h.deriv).congr_deriv (map_smul ..)

/-- Local backwards invariance, away from the tip. -/
@[expose] def Backward (v : E) (X : E → E) (K : Set E) : Prop :=
  ∀ ⦃γ t⦄, Track X γ t → γ t ∈ K → γ t ≠ v → ∀ᶠ r in 𝓝[<] t, γ r ∈ K

lemma left_lt {f : ℝ → ℝ} (hd : HasDerivAt f a t) (ha : 0 < a) :
    ∀ᶠ r in 𝓝[<] t, f r < f t := by
  have hm : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono _ fun _ h => (mem_Iio.mp h).ne
  filter_upwards [self_mem_nhdsWithin,
    hm (hd.tendsto_slope.eventually (eventually_gt_nhds ha))] with r hr hs
  change 0 < slope f t r at hs
  rwa [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hr), zero_mul, sub_neg] at hs

lemma Track.left_lt (h : Track X γ t) {f : E → ℝ} (hd : DifferentiableAt ℝ f (γ t))
    (hp : 0 < fderiv ℝ f (γ t) (X (γ t))) :
    ∀ᶠ r in 𝓝[<] t, f (γ r) < f (γ t) :=
  Sink.left_lt (h.diff hd) (mul_pos (inv_pos.mpr h.pos) hp)

lemma Chart.track_ray (c : Chart ν v X D L) (hx : x ∈ c.B) (ht : t ∈ Ioc 0 1) :
    Track X (c.ray x) t := ⟨ht.1, c.eventually_d_ray hx ht⟩

lemma track_exists [FiniteDimensional ℝ E] (k : Sink ν v X D) (hx : x ∈ D) :
    ∃ γ : ℝ → E, Track X γ 1 ∧ γ 1 = x := by
  let d := Ioi (0 : ℝ) ×ˢ D
  let p := ode d (fun q => q.1⁻¹ • X q.2)
  have h : p.Good := ode_good_of_contDiffOn (isOpen_Ioi.prod k.isOpen) fun q hq =>
    ((contDiffAt_fst.inv (mem_Ioi.mp hq.1).ne').smul
      (((k.cd hq.2).comp q contDiffAt_snd).of_le (k.lowZ.trans tsub_le_self))).contDiffWithinAt
  refine ⟨p.flow 1 x, ⟨zero_lt_one, ?_⟩, p.flow_self 1 x⟩
  have h₀ : 1 ∈ p.life 1 x := h.lives_refl ⟨mem_Ioi.mpr zero_lt_one,hx⟩
  exact ((h.isOpen_life _ _).eventually_mem h₀).mono fun _ hr =>
    Evolution.Good.hasDerivAt h hr

lemma Chart.local_sat (c : Chart ν v X D L) (h : Track X γ t) (hm : γ t ∈ D) :
    ∀ᶠ r in 𝓝 t, γ r ∈ c.B → γ t ∈ c.B := by
  obtain ⟨l,u,ht,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.near.and (h.cont.eventually (c.sink.isOpen.eventually_mem hm)))
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr hb
  exact (c.saturated isPreconnected_Ioo (fun _ hs => (H hs).1.pos)
    (fun _ hs => (H hs).2) (fun _ hs => (H hs).1.deriv) hr ht hb).1

/-- Criterion placing a compactum in the basin: local backwards invariance
and a time function increasing off the tip. -/
theorem Chart.sweep [FiniteDimensional ℝ E] (c : Chart ν v X D L)
    (hc : IsCompact K) (hK : K ⊆ D) (hb : Backward v X K)
    (T : E → ℝ) (hd : ∀ x ∈ K, DifferentiableAt ℝ T x)
    (hp : ∀ x ∈ K, x ≠ v → 0 < fderiv ℝ T x (X x)) :
    K ⊆ c.B := by
  intro y hy
  by_contra hout
  obtain ⟨x,hx,hmin⟩ := (hc.diff c.isOpen).exists_isMinOn
    ⟨y,hy,hout⟩ (f := T) fun _ hx => (hd _ hx.1).continuousAt.continuousWithinAt
  obtain ⟨γ,h,rfl⟩ := c.sink.track_exists (hK hx.1)
  have ne : γ 1 ≠ v := fun e => hx.2 (e.symm ▸ c.mem)
  obtain ⟨r,hr,hs,hlt⟩ := ((hb h hx.1 ne).and
    (((c.local_sat h (hK hx.1)).filter_mono nhdsWithin_le_nhds).and
      (h.left_lt (hd _ hx.1) (hp _ hx.1 ne)))).exists
  exact hlt.not_ge (hmin ⟨hr, fun hh => hx.2 (hs hh)⟩)

lemma Chart.backward_rel (c : Chart ν v X D L) (hc : IsClosed K)
    (hb : ∀ ⦃γ t⦄, Track X γ t → γ t ∈ D → γ t ∈ K → γ t ≠ v → ∀ᶠ r in 𝓝[<] t, γ r ∈ K)
    (hx : x ∈ c.B) (hk : x ∈ K) (ht : t ∈ Icc 0 1) :
    c.ray x t ∈ K := by
  by_cases ne : x = v
  · subst x; simpa using hk
  have h : IsClosed (c.ray x ⁻¹' K ∩ Icc 0 1) := by
    rw [inter_comm]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ hr => (c.cd_ray' hx hr).continuousAt.continuousWithinAt)
      isClosed_Icc hc
  refine h.Icc_subset_of_forall_exists_lt (by simpa [c.ray_one hx]) ?_ ht
  rintro r ⟨hk',hr⟩ y hy
  have hm := c.sub (c.ray_mem hx (Ioc_subset_Icc_self hr))
  exact ((hb (c.track_ray hx hr) hm hk' (c.ray_ne hx ne hr)).and
    (eventually_mem_set.mpr (Ico_mem_nhdsLT hy))).exists

lemma Chart.backward (c : Chart ν v X D L) (hc : IsClosed K)
    (hb : Backward v X K) (hx : x ∈ c.B) (hk : x ∈ K) (ht : t ∈ Icc 0 1) :
    c.ray x t ∈ K :=
  c.backward_rel hc (fun _ _ h _ => hb h) hx hk ht

/-- Local invariance of a zero under homogeneous transport. -/
lemma Track.zero (h : Track X γ t) {f p : E → ℝ}
    (he : ∀ᶠ x in 𝓝 (γ t), DifferentiableAt ℝ f x ∧ ContinuousAt p x ∧
      fderiv ℝ f x (X x) = p x * f x) (hz : f (γ t) = 0) :
    ∀ᶠ r in 𝓝 t, f (γ r) = 0 := by
  obtain ⟨l,u,ht,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.near.and (h.cont.eventually he))
  let A r := (r⁻¹ * p (γ r)) • ContinuousLinearMap.id ℝ ℝ
  have hc : ContinuousOn A (Ioo l u) := fun _ hr =>
    (((continuousAt_id.inv₀ (H hr).1.pos.ne').mul
      ((H hr).2.2.1.comp (H hr).1.cont)).smul continuousAt_const).continuousWithinAt
  have hm : EqOn (fun r => f (γ r)) (fun _ => 0) (Ioo l u) :=
    unique_homogeneous_ode isPreconnected_Ioo hc
      (fun r hr => (((H hr).1.diff (H hr).2.1).congr_deriv (by
        simp [A, (H hr).2.2.2, mul_assoc])).hasDerivWithinAt)
      (fun r _ => by simpa using (hasDerivWithinAt_const r (Ioo l u) (0 : ℝ))) ht hz
  exact (isOpen_Ioo.eventually_mem ht).mono fun _ hr => hm hr

/-- Local invariance of a regular level surface by tangency. -/
lemma Track.zero_regular [FiniteDimensional ℝ E] (h : Track X γ t) {f : E → ℝ}
    (hf : ContDiffAt ℝ 2 f (γ t)) (hx : ContDiffAt ℝ 1 X (γ t))
    (hn : fderiv ℝ f (γ t) ≠ 0)
    (he : ∀ᶠ x in 𝓝 (γ t), f x = 0 → fderiv ℝ f x (X x) = 0)
    (hz : f (γ t) = 0) :
    ∀ᶠ r in 𝓝 t, f (γ r) = 0 := by
  let g x := fderiv ℝ f x (X x)
  have hd := hf.fderiv_right (m := 1) (by decide)
  refine h.zero (p := Division.quot f g) ?_ hz
  filter_upwards [(hf.of_le (show 1 ≤ _ from by decide)).eventually (by decide),
    (hd.clm_apply hx).eventually (by decide),hd.continuousAt.eventually_ne hn,
    he.eventually_nhds] with x h1 h2 h3 h4
  exact ⟨h1.differentiableAt (by decide), Division.continuousAt_quot h1 h2 h3 h4,
    (Division.quot_mul (u := g) h4.self_of_nhds).symm⟩

/-! ## Homogeneous fields -/

variable {n : ℕ}

private lemma d_pow (n : ℕ) (ht : t ≠ 0) :
    HasDerivAt (fun r => r^n) (t⁻¹ * n * t^n) t := by
  apply (hasDerivAt_pow n t).congr_deriv
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    rarith [(inv_mul_cancel₀ ht) * ((↑(n+1) : ℝ) * t^n)]

lemma homogeneous {f : ℝ → F} (hc : ContinuousAt f 0)
    (hd : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt f ((r⁻¹ * n) • f r) r)
    (ht : t ∈ Icc 0 1) :
    f t = t^n • f 1 := by
  let A r := (r⁻¹ * (n : ℝ)) • ContinuousLinearMap.id ℝ F
  have ha : ContinuousOn A (Ioc 0 1) := fun r hr =>
    (((continuousAt_id.inv₀ hr.1.ne').mul continuousAt_const).smul
      continuousAt_const).continuousWithinAt
  have he : EqOn f (fun r => r^n • f 1) (Ioc 0 1) :=
    unique_homogeneous_ode isPreconnected_Ioc ha
      (fun r hr => (hd r hr).hasDerivWithinAt)
      (fun r hr => (((d_pow n hr.1.ne').smul_const (f 1)).congr_deriv
        (mul_smul ..)).hasDerivWithinAt)
      (right_mem_Ioc.mpr zero_lt_one) (by simp)
  rcases ht.1.eq_or_lt with h | h
  · subst t
    have h' : ContinuousAt (fun r => r^n • f 1) (0 : ℝ) :=
      (continuousAt_id.pow _).smul continuousAt_const
    exact tendsto_nhds_unique_of_eventuallyEq
      (hc.tendsto.mono_left nhdsWithin_le_nhds) (h'.tendsto.mono_left nhdsWithin_le_nhds)
      ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).mono fun _ hr => he hr)
  · exact he ⟨h,ht.2⟩

namespace Chart
variable (c : Chart ν v X D L) {f : E → F}

lemma homogeneous (hx : x ∈ c.B)
    (hd : ∀ y ∈ c.B, DifferentiableAt ℝ f y)
    (he : ∀ y ∈ c.B, fderiv ℝ f y (X y) = (n : ℝ) • f y)
    (ht : t ∈ Icc 0 1) :
    f (c.ray x t) = t^n • f x := by
  have hc : ContinuousAt (fun r => f (c.ray x r)) 0 :=
    (hd _ (by rw [c.ray_zero]; exact c.mem)).continuousAt.comp (c.d_ray_zero x).continuousAt
  have h := Sink.homogeneous (n := n) hc (fun r hr => by
    have hm := c.ray_mem hx (Ioc_subset_Icc_self hr)
    exact ((c.track_ray hx hr).diff (hd _ hm)).congr_deriv (by rw [he _ hm, mul_smul])) ht
  rwa [c.ray_one hx] at h

lemma constant (hx : x ∈ c.B)
    (hd : ∀ y ∈ c.B, DifferentiableAt ℝ f y)
    (he : ∀ y ∈ c.B, fderiv ℝ f y (X y) = 0) :
    f x = f v := by
  simpa using (c.homogeneous (n := 0) hx hd (by simpa) (left_mem_Icc.mpr zero_le_one)).symm

lemma linear_field (hx : x ∈ c.B)
    (hd : ∀ y ∈ c.B, DifferentiableAt ℝ f y)
    (he : ∀ y ∈ c.B, fderiv ℝ f y (X y) = f y) :
    f x = fderiv ℝ f v (L.symm (c.Z x)) := by
  have h : EqOn (f ∘ c.ray x) (fun r => r • f x) (Icc 0 1) := fun _ hr =>
    by simpa using c.homogeneous (n := 1) hx hd (by simpa) hr
  have hf := (hd (c.ray x 0) (by rw [c.ray_zero]; exact c.mem)).hasFDerivAt
  have h₁ := hf.comp_hasDerivAt 0 (c.d_ray_zero x)
  rw [c.ray_zero] at h₁
  have h₂ : HasDerivAt (fun r : ℝ => r • f x) (f x) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (f x)
  exact (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)).eq_deriv _
    (h₂.hasDerivWithinAt.congr_of_mem h (left_mem_Icc.mpr zero_le_one))
    h₁.hasDerivWithinAt

end Chart

end -- public

/-! ## Singular linear transport -/

variable [CompleteSpace F]

local notation "J" => Icc (0 : ℝ) 1
local notation "J'" => Ioc (0 : ℝ) 1

lemma endpoint_zero {A : ℝ → F →L[ℝ] F} (ha : ContinuousOn A J)
    {w : ℝ → F} (hc : ContinuousAt w 0) (hz : w 0 = 0)
    (hd : ∀ t ∈ J', HasDerivAt w (A t (w t)) t) :
    w 1 = 0 := by
  have h₀ : 0 ∈ J := ⟨le_rfl,zero_le_one⟩
  have h₁ : 1 ∈ J' := ⟨zero_lt_one,le_rfl⟩
  have sub : J' ⊆ J := Ioc_subset_Icc_self
  obtain ⟨γ,hγ,e⟩ := exists_homogeneous_ode isPreconnected_Icc ha (sub h₁) (w 1)
  have he : EqOn γ w J' :=
    unique_homogeneous_ode isPreconnected_Ioc (ha.mono sub)
      (fun t ht => (e _ (sub ht)).mono sub)
      (fun t ht => (hd _ ht).hasDerivWithinAt) h₁ hγ
  have : (𝓝[J'] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc zero_ne_one]; exact h₀)
  have hγ₀ : γ 0 = w 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((e _ h₀).continuousWithinAt.mono sub).tendsto
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ ht => he ht)
  have hh : EqOn γ (fun _ => 0) J :=
    unique_homogeneous_ode isPreconnected_Icc ha e
      (fun t _ => by simpa using hasDerivWithinAt_const t J (0 : F)) h₀ (hγ₀.trans hz)
  exact hγ.symm.trans (hh (sub h₁))

public lemma singular_zero {A : ℝ → F →L[ℝ] F}
    (ha : ∀ t ∈ J, ContDiffAt ℝ 1 A t) (ha₀ : A 0 = 0)
    {w : ℝ → F} (hc : ContinuousAt w 0) (hz : w 0 = 0)
    (hd : ∀ t ∈ J', HasDerivAt w (t⁻¹ • A t (w t)) t) :
    w 1 = 0 := by
  have hq : ContinuousOn (Division.quot id A) J := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    refine Division.continuousAt_quot contDiffAt_id (ha _ ht) ?_ ?_
    · rw [fderiv_id]; exact fun h => one_ne_zero (DFunLike.congr_fun h (1 : ℝ))
    · exact Eventually.of_forall fun _ h => (congrArg A h).trans ha₀
  apply endpoint_zero hq hc hz
  intro t ht
  simpa [Division.quot, ht.1.ne'] using hd t ht

public lemma singular_unique {A : ℝ → F →L[ℝ] F} {b : ℝ → F}
    (ha : ∀ t ∈ J, ContDiffAt ℝ 1 A t) (ha₀ : A 0 = 0)
    {w z : ℝ → F} (hc : ContinuousAt w 0) (hc' : ContinuousAt z 0) (he : w 0 = z 0)
    (hd : ∀ t ∈ J', HasDerivAt w (t⁻¹ • (A t (w t) + b t)) t)
    (hd' : ∀ t ∈ J', HasDerivAt z (t⁻¹ • (A t (z t) + b t)) t) :
    w 1 = z 1 :=
  sub_eq_zero.mp (singular_zero ha ha₀ (hc.sub hc') (sub_eq_zero.mpr he) (fun t ht =>
    ((hd t ht).sub (hd' t ht)).congr_deriv (by
      rw [← smul_sub, add_sub_add_right_eq_sub]
      simp)))

variable [FiniteDimensional ℝ E]
variable {m : ℕ∞ω}

/-- Linear ODE with parameters; regular terminal value. -/
lemma param {A : ℝ × E → F →L[ℝ] F} {b : ℝ × E → F}
    (low : 1 ≤ m) (high : m ≤ ∞)
    (ha : ∀ x ∈ D, ∀ t ∈ J, ContDiffAt ℝ m A (t,x))
    (hb : ∀ x ∈ D, ∀ t ∈ J, ContDiffAt ℝ m b (t,x)) :
    ∃ w : E → ℝ → F, ∀ x ∈ D,
      ContDiffAt ℝ m (fun y => w y 1) x ∧
      w x 0 = 0 ∧
      ∀ t ∈ J, HasDerivAt (w x) (A (t,x) (w x t) + b (t,x)) t := by
  let V (p : ℝ × E × F) := ((0 : E), A (p.1,p.2.1) p.2.2 + b (p.1,p.2.1))
  let φ := (odeC V).flow 0
  have good := odeC_good V
  refine ⟨fun x t => (φ (x,0) t).2, fun x hx => ?_⟩
  have ca : ContinuousOn (fun t => A (t,x)) J := fun t ht =>
    ((ha x hx t ht).comp t (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
  have cb : ContinuousOn (fun t => b (t,x)) J := fun t ht =>
    ((hb x hx t ht).comp t (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
  have h₀ : 0 ∈ J := ⟨le_rfl,zero_le_one⟩
  obtain ⟨γ,hγ,e⟩ := exists_linear_ode isPreconnected_Icc ca cb h₀ 0
  have cd {t} (ht : t ∈ J) : ContDiffAt ℝ m V (t,x,γ t) := by
    have ci : ContDiffAt ℝ m (fun p : ℝ × E × F => (p.1,p.2.1)) (t,x,γ t) :=
      contDiffAt_fst.prodMk contDiffAt_snd.fst
    exact contDiffAt_const.prodMk
      ((((ha x hx t ht).comp (t,x,γ t) ci).clm_apply contDiffAt_snd.snd).add
        ((hb x hx t ht).comp (t,x,γ t) ci))
  have sol : (odeC V).Sol (fun t => (x,γ t)) J := fun t ht =>
    ⟨(cd ht).of_le low, (hasDerivWithinAt_const t J x).prodMk (e _ ht)⟩
  have hl {t} (ht : t ∈ J) : (odeC V).Lives 0 (x,0) t := by
    rw [← hγ]; exact good.lives_of_sol isPreconnected_Icc sol h₀ ht
  have he {t} (ht : t ∈ J) : φ (x,0) t = (x,γ t) := by
    rw [← hγ]; exact good.eq_of_sol isPreconnected_Icc sol h₀ ht
  have cφ : ContDiffAt ℝ m (fun y => φ y 1) (x,0) := by
    refine Evolution.Good.contDiffAt_states good (hl ⟨zero_le_one,le_rfl⟩)
      low (high.trans_lt (by decide)).ne ?_
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change ContDiffAt ℝ m V (t,φ (x,0) t)
    rw [he ht]
    exact cd ht
  refine ⟨(cφ.comp x (contDiffAt_id.prodMk contDiffAt_const)).snd, by simp [he h₀, hγ],
    fun t ht => ?_⟩
  have hd : HasDerivAt (φ (x,0)) (V (t,φ (x,0) t)) t :=
    Evolution.Good.hasDerivAt good (hl ht)
  dsimp only
  rw [he ht] at hd ⊢
  exact hasFDerivAt_snd.comp_hasDerivAt t hd

lemma singular_param {A : ℝ × E → F →L[ℝ] F} {b : ℝ × E → F}
    (low : 1 ≤ m) (high : m ≤ ∞)
    (ha : ∀ x ∈ D, ∀ t ∈ J, ContDiffAt ℝ (m + 1) A (t,x))
    (hb : ∀ x ∈ D, ∀ t ∈ J, ContDiffAt ℝ (m + 1) b (t,x))
    (ha₀ : ∀ x, A (0,x) = 0) (hb₀ : ∀ x, b (0,x) = 0) :
    ∃ w : E → ℝ → F, ∀ x ∈ D,
      ContDiffAt ℝ m (fun y => w y 1) x ∧ w x 0 = 0 ∧ ContinuousAt (w x) 0 ∧
      ∀ t ∈ J', HasDerivAt (w x) (t⁻¹ • (A (t,x) (w x t) + b (t,x))) t := by
  obtain ⟨w,hw⟩ := param (D := D) low high
    (fun x hx t ht => cdQuot high (ha x hx t ht) (Eventually.of_forall (by
      rintro ⟨r,y⟩ (e : r = 0); rw [e, ha₀])))
    (fun x hx t ht => cdQuot high (hb x hx t ht) (Eventually.of_forall (by
      rintro ⟨r,y⟩ (e : r = 0); rw [e, hb₀])))
  refine ⟨w, fun x hx => ?_⟩
  obtain ⟨c,h,d⟩ := hw x hx
  exact ⟨c,h,(d _ (left_mem_Icc.mpr zero_le_one)).continuousAt, fun t ht => by
    simpa [Division.quot, ht.1.ne', smul_add] using d _ (Ioc_subset_Icc_self ht)⟩

namespace Chart

/-- Solve a linear PDE with sink field. `j` offsets the indicial part. -/
public theorem solve (c : Chart ν v X D L)
    (m : ℕ∞ω) (low : 1 ≤ m) (hi : m + 1 ≤ ν - 2) (j : ℕ)
    {A : E → F →L[ℝ] F} {b : E → F}
    (ha : ∀ x ∈ c.B, ContDiffAt ℝ (m + 1) A x)
    (hb : ∀ x ∈ c.B, ContDiffAt ℝ (m + 1) b x)
    (ha₀ : A v = 0) (hb₀ : j = 0 → b v = 0) :
    ∃ u : E → F, (∀ x ∈ c.B, ContDiffAt ℝ m u x) ∧
      (∀ x ∈ c.B, fderiv ℝ u x (X x) + (j : ℝ) • u x = A x (u x) + b x) ∧
      (j = 0 → u v = 0) := by
  -- w x t will be t^j • u (ray x t).
  obtain ⟨w,hw⟩ := singular_param (D := c.B)
    (A := fun p => A (c.ray p.2 p.1))
    (b := fun p => p.1^j • b (c.ray p.2 p.1))
    low ((le_self_add.trans hi).trans (tsub_le_self.trans c.sink.high))
    (fun x hx t ht => (ha _ (c.ray_mem hx ht)).comp (t,x) ((c.cd_ray hx ht).of_le hi))
    (fun x hx t ht => (contDiffAt_fst.pow j).smul
      ((hb _ (c.ray_mem hx ht)).comp (t,x) ((c.cd_ray hx ht).of_le hi)))
    (by simp [ha₀])
    (by by_cases h : j = 0; simp [hb₀ h]; simp [zero_pow h])
  dsimp only at hw
  let u x := w x 1
  have cu : ∀ x ∈ c.B, ContDiffAt ℝ m u x := fun x hx => (hw x hx).1
  have ca {y} (hy : y ∈ c.B) (t) (ht : t ∈ J) :
      ContDiffAt ℝ 1 (fun r => A (c.ray y r)) t :=
    ((ha _ (c.ray_mem hy ht)).comp t ((c.cd_ray' hy ht).of_le hi)).of_le
      (low.trans le_self_add)
  have rescale {x} (hx : x ∈ c.B) :
      EqOn (fun t => t^j • u (c.ray x t)) (w x) J' := by
    intro t ht
    have h := Ioc_subset_Icc_self ht
    have hy := c.ray_mem hx h
    obtain ⟨-,h₁,c₁,d₁⟩ := hw _ hx
    obtain ⟨-,h₂,c₂,d₂⟩ := hw _ hy
    have hc : ContinuousAt (fun r => w x (r*t)) 0 :=
      (show ContinuousAt (w x) (0*t) from by simpa).comp (f := fun r => r*t)
        (continuousAt_id.mul continuousAt_const)
    suffices e : t^j • w (c.ray x t) 1 = w x (1*t) by simpa [u] using e
    refine singular_unique (b := fun r => (r*t)^j • b (c.ray x (r*t)))
      (ca hy) (by simp [ha₀])
      (continuousAt_const.smul c₂) hc (by simp [h₁,h₂]) ?_ ?_
    · intro r hr
      apply ((d₂ _ hr).const_smul (t^j)).congr_deriv
      rw [smul_comm, smul_add, ← map_smul, c.ray_ray hx h, mul_pow, mul_smul, smul_comm (t^j)]
      rfl
    · intro r hr
      have hm : HasDerivAt (fun s => s*t) t r := by simpa using (hasDerivAt_id' r).mul_const t
      have hrt : r*t ∈ J' := ⟨mul_pos hr.1 ht.1, (mul_le_of_le_one_left h.1 hr.2).trans ht.2⟩
      apply ((d₁ _ hrt).scomp r hm).congr_deriv
      rw [mul_inv_rev, mul_smul, smul_inv_smul₀ ht.1.ne', c.ray_ray hx h]
  refine ⟨u,cu,fun x hx => ?_, fun hj => ?_⟩
  · -- Differentiate at time one.
    have h₁ : 1 ∈ J' := ⟨zero_lt_one,le_rfl⟩
    have du := (cu (c.ray x 1) (by rwa [c.ray_one hx])).differentiableAt (ordNZ low)
    have hd : HasDerivAt (fun t => t^j • u (c.ray x t))
        (fderiv ℝ u x (X x) + (j : ℝ) • u x) 1 := by
      simpa [Function.comp_def, c.ray_one hx] using! (d_pow j one_ne_zero).smul
        (du.hasFDerivAt.comp_hasDerivAt 1 (c.d_ray_one hx))
    have hd' : HasDerivAt (w x) (A x (u x) + b x) 1 := by
      simpa [c.ray_one hx] using (hw x hx).2.2.2 1 h₁
    exact (uniqueDiffOn_Ioc 0 1 _ h₁).eq_deriv _ hd.hasDerivWithinAt
      (hd'.hasDerivWithinAt.congr_of_mem (rescale hx) h₁)
  · obtain ⟨-,hz,hc,hd⟩ := hw _ c.mem
    exact singular_zero (ca c.mem) (by simp [ha₀]) hc hz
      (fun t ht => by simpa [hb₀ hj] using hd t ht)

end Chart
end Sink
end

/-! ## Application to the leg -/

public section
namespace NP
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {g : V 4 → Mat 4 4} {u : V 4 → ℝ} {p : V 4}

/-- Regular vacuum with nonzero physical scale dense. -/
structure RegVac (g : V 4 → Mat 4 4) (u : V 4 → ℝ) (p : V 4) (n : ℕ∞ω := ∞) : Prop where
  metric : IsMetricAt n g p
  lorentz : Lorentz (g p)
  cd : ContDiffAt ℝ n u p
  dense : p ∈ closure {x | u x ≠ 0}
  ricci : u p ≠ 0 → Coord.ricci (Cartan.phys g u) p = 0

section
variable {n : ℕ} {A : Mat n n}

def equivOfDet (ha : A.det ≠ 0) : V n ≃L[ℝ] V n :=
  let h := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)
  (Matrix.toLinearEquiv' A h.invertible).toContinuousLinearEquiv

lemma equivOfDet_apply (ha : A.det ≠ 0) (v : V n) : equivOfDet ha v = A *ᵥ v := by exact Eq.refl _

lemma map_nhds_of_det {f : V n → V n} {x} (h : ContDiffAt ℝ ∞ f x)
    (hd : (jacmat f x).det ≠ 0) : map f (𝓝 x) = 𝓝 (f x) := by
  have he : fderiv ℝ f x = equivOfDet hd :=
    ContinuousLinearMap.ext fun v => (jacmat_mulVec ..).symm
  have hf := h.hasStrictFDerivAt (by simp)
  rw [he] at hf
  exact hf.map_nhds_eq_of_equiv

end

/-! ## Regular vacuum utilities -/

section
variable {n : ℕ∞ω}

lemma metric_scale (hg : IsMetricAt n g p) (hu : ContDiffAt ℝ n u p) (hn : u p ≠ 0) :
    IsMetricAt n (fun x => u x • g x) p :=
  ⟨hu.smul hg.contDiffAt, hg.eventually_isSymm.mono fun _ h => h.smul _,
    by simpa [Matrix.det_smul, hn] using hg.det_ne⟩

lemma metric_phys (hg : IsMetricAt n g p) (hu : ContDiffAt ℝ n u p) (hn : u p ≠ 0) :
    IsMetricAt n (Cartan.phys g u) p :=
  metric_scale hg ((hu.inv hn).pow 2) (pow_ne_zero _ (inv_ne_zero hn))

lemma mul_phys (hn : u p ≠ 0) : u p ^ 2 • Cartan.phys g u p = g p := by
  rw [Cartan.phys, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hn)]

lemma phys_congr {g' : V 4 → Mat 4 4} {u' : V 4 → ℝ}
    (hg : g' =ᶠ[𝓝 p] g) (hu : u' =ᶠ[𝓝 p] u) :
    Cartan.phys g' u' =ᶠ[𝓝 p] Cartan.phys g u := by
  filter_upwards [hg,hu] with x ex ey
  rw [Cartan.phys, Cartan.phys, ex, ey]

lemma phys_scale (a : V 4 → ℝ) (hn : a p ≠ 0) :
    Cartan.phys (fun x => a x ^ 2 • g x) (fun x => a x * u x) p = Cartan.phys g u p := by
  simp only [Cartan.phys, mul_inv_rev, mul_pow, inv_pow, mul_smul,
    inv_smul_smul₀ (pow_ne_zero 2 hn)]

lemma phys_pull (f : V 4 → V 4) :
    Cartan.phys (pullback f g) (u ∘ f) = pullback f (Cartan.phys g u) := by
  funext x; simp only [Cartan.phys, pullback, Function.comp_apply, smul_pull]

namespace RegVac

lemma phys (h : RegVac g u p n) (hn : u p ≠ 0) :
    IsMetricAt n (Cartan.phys g u) p :=
  metric_phys h.metric h.cd hn

lemma frequently (h : RegVac g u p n) : ∃ᶠ x in 𝓝 p, u x ≠ 0 :=
  mem_closure_iff_frequently.mp h.dense

lemma congr (h : RegVac g u p n) {g' : V 4 → Mat 4 4} {u' : V 4 → ℝ}
    (hg : g' =ᶠ[𝓝 p] g) (hu : u' =ᶠ[𝓝 p] u) :
    RegVac g' u' p n where
  metric := h.metric.congr hg
  lorentz := by rw [hg.eq_of_nhds]; exact h.lorentz
  cd := h.cd.congr_of_eventuallyEq hu
  dense := mem_closure_iff_frequently.mpr
    ((h.frequently.and_eventually hu).mono fun _ hx => hx.2.trans_ne hx.1)
  ricci hn := (ricci_congr (phys_congr hg hu)).trans (h.ricci (hu.eq_of_nhds.symm.trans_ne hn))

lemma scale (h : RegVac g u p n) {a : V 4 → ℝ} (hc : ContDiffAt ℝ n a p) (hn : a p ≠ 0) :
    RegVac (fun x => a x ^ 2 • g x) (fun x => a x * u x) p n where
  metric := metric_scale h.metric (hc.pow 2) (pow_ne_zero _ hn)
  lorentz := h.lorentz.smul (sq_pos_of_ne_zero hn)
  cd := hc.mul h.cd
  dense := mem_closure_iff_frequently.mpr
    ((h.frequently.and_eventually (hc.continuousAt.eventually_ne hn)).mono fun _ hx =>
      mul_ne_zero hx.2 hx.1)
  ricci hu := by
    refine (ricci_congr ?_).trans (h.ricci (right_ne_zero_of_mul hu))
    exact (hc.continuousAt.eventually_ne hn).mono fun _ => phys_scale _

lemma pull [CurvatureAPI] {f : V 4 → V 4} (h : RegVac g u (f p))
    (hf : ContDiffAt ℝ ∞ f p) (hd : (jacmat f p).det ≠ 0) :
    RegVac (pullback f g) (u ∘ f) p where
  metric := h.metric.pullback hf hd
  lorentz := h.lorentz.pull hd
  cd := h.cd.comp _ hf
  dense := by
    have hfq := h.frequently
    rw [← map_nhds_of_det hf hd, frequently_map] at hfq
    exact mem_closure_iff_frequently.mpr hfq
  ricci hn := by
    rw [phys_pull, ((h.phys hn).of_le (by decide)).ricci_pullback (hf.of_le (by decide)) hd,
      pullback, h.ricci hn, zero_pull]

lemma ein (he : ∀ᶠ x in 𝓝 p, RegVac g u x) : p ∈ Cartan.einClosure g u 0 := by
  refine mem_closure_iff_frequently.mpr
    (((he.self_of_nhds.frequently.and_eventually he.eventually_nhds)).mono ?_)
  rintro x ⟨hx,h⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h,h.self_of_nhds.cd.continuousAt.eventually_ne hx] with y hy hn
  exact ⟨hn, by simp [hy.ricci hn]⟩

lemma cap {c : Cartan.Cap} (h : c.Vacuum n p) : RegVac c.g c.Ω p n :=
  ⟨⟨h.cd_g, h.sliced.mono fun _ hs => hs.1.1, h.sliced.self_of_nhds.1.det_ne⟩,
    h.sliced.self_of_nhds.1, h.cd_Ω, h.dense.self_of_nhds, h.ricci.self_of_nhds⟩

end RegVac

lemma Leg.Equations.reg {l : Leg} (h : l.Equations n p) : RegVac l.g l.Ω p n :=
  ⟨h.metric, h.sliced.1, h.cdΩ, h.dense, h.ricci⟩

/-! ## Vacuum identities

Recover the scalar s through the scale-zero set by the usual Hessian formula.
Only a single component (mixed 00) is needed in place of trace.
-/

@[expose] def scaleS (g : V 4 → Mat 4 4) (u : V 4 → ℝ) (p : V 4) : ℝ :=
  ((g p)⁻¹ * (hessian g u p + u p • schouten g p)) 0 0

lemma scaleS_eq (hg : IsMetricAt n g p) {s : ℝ}
    (he : hessian g u p + u p • schouten g p = s • g p) :
    scaleS g u p = s := by
  rw [scaleS, he, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_ne)]
  simp

lemma scaleS_apex (hg : IsMetricAt n g p) (hz : u p = 0)
    {s : ℝ} (he : hessian g u p = s • g p) :
    scaleS g u p = s :=
  scaleS_eq hg (by simp [he,hz])

lemma cd_scaleS (hg : IsMetricAt n g p) (hu : ContDiffAt ℝ n u p)
    {m : ℕ∞ω} (hm : m + 2 ≤ n) :
    ContDiffAt ℝ m (scaleS g u) p := by
  have h1 : m + 1 ≤ n := (add_le_add_right (by decide) m).trans hm
  have h0 : m ≤ n := le_self_add.trans h1
  exact contDiffAt_matrix.mp ((hg.inv_contDiffAt.of_le h0).matrix_mul
    (((hg.of_le h1).hessian_contDiffAt (hu.of_le hm)).add
      ((hu.of_le h0).smul (hg.schouten_contDiffAt hm)))) 0 0

section
variable [CurvatureAPI]

namespace RegVac

section
variable (h2 : 2 ≤ n)
include h2

lemma slot_hessian (h : RegVac g u p n) (hn : u p ≠ 0) :
    hessian g u p = scaleSlot g u 0 p • g p - u p • schouten g p :=
  ((h.metric.of_le h2).conformal_ricci_iff
    ((h.phys hn).of_le h2) (h.cd.of_le h2) hn
    ((h.cd.continuousAt.eventually_ne hn).mono fun _ hx => (mul_phys hx).symm) 0).mp
      (by rw [h.ricci hn, zero_smul])

lemma scaleS_slot (h : RegVac g u p n) (hn : u p ≠ 0) :
    scaleS g u p = scaleSlot g u 0 p :=
  scaleS_eq h.metric (by rw [h.slot_hessian h2 hn, sub_add_cancel])

lemma norm (h : RegVac g u p n) (hn : u p ≠ 0) :
    fderiv ℝ u p (gradUp g u p) = 2 * scaleS g u p * u p := by
  rw [fderiv_apply_eq_sum_pd, h.scaleS_slot h2 hn, mul_right_comm,
    scaleSlot_eq g hn, zero_div, zero_add]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma norm_of_freq (hg : IsMetricAt n g p) (hu : ContDiffAt ℝ n u p)
    (hfq : ∃ᶠ x in 𝓝 p, u x ≠ 0 ∧ RegVac g u x n) :
    fderiv ℝ u p (gradUp g u p) = 2 * scaleS g u p * u p := by
  have h1 : 1 ≤ n := le_trans (by decide) h2
  exact tendsto_nhds_unique_of_frequently_eq
    (((hu.fderiv_right (m := 0) h1).clm_apply ((hg.of_le bot_le).gradUp_contDiffAt
      (hu.of_le h1))).continuousAt.tendsto)
    ((tendsto_const_nhds.mul (cd_scaleS hg hu (m := 0) h2).continuousAt).mul hu.continuousAt)
    (hfq.mono fun _ hx => hx.2.norm h2 hx.1)

lemma hessian_eq (he : ∀ᶠ x in 𝓝 p, RegVac g u x n) :
    hessian g u p = scaleS g u p • g p - u p • schouten g p := by
  have h := he.self_of_nhds
  have h1 : 1 ≤ n := le_trans (by decide) h2
  refine tendsto_nhds_unique_of_frequently_eq
    ((h.metric.of_le h1).hessian_contDiffAt (r := 0) (h.cd.of_le h2)).continuousAt.tendsto
    ((((cd_scaleS h.metric h.cd (m := 0) h2).smul (h.metric.contDiffAt.of_le bot_le)).sub
      ((h.cd.of_le bot_le).smul (h.metric.schouten_contDiffAt h2))).continuousAt.tendsto) ?_
  apply (h.frequently.and_eventually he).mono
  rintro x ⟨hn,hx⟩
  rw [hx.slot_hessian h2 hn, ← hx.scaleS_slot h2 hn]
  rfl

end

variable (h3 : 3 ≤ n)
include h3

lemma einScale (he : ∀ᶠ x in 𝓝 p, RegVac g u x n) :
    EinsteinScaleAt g u (scaleS g u) p := by
  have h := he.self_of_nhds
  exact ⟨h.metric.of_le h3, h.cd.of_le h3, cd_scaleS h.metric h.cd h3,
    he.eventually_nhds.mono fun _ => hessian_eq (le_trans (by decide) h3)⟩

lemma ds [BianchiAPI] (he : ∀ᶠ x in 𝓝 p, RegVac g u x n) (w : V 4) :
    fderiv ℝ (scaleS g u) p w = -bil (schouten g p) w (gradUp g u p) := by
  have h := einScale h3 he
  rw [fderiv_apply_eq_sum_pd, bil]
  simp only [h.ds, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  change -(w ⬝ᵥ ((schouten g p)ᵀ *ᵥ gradUp g u p)) = _
  rw [((h.metric.of_le (by decide)).isSymm_schouten).eq]

lemma equations [BianchiAPI] {l : Leg} (hs : l.s = scaleS l.g l.Ω)
    (he : ∀ᶠ x in 𝓝 p, RegVac l.g l.Ω x n) (hsl : Sliced (l.g p))
    {m : ℕ∞ω} (hm : m + 2 ≤ n) :
    l.Equations m p := by
  have h := he.self_of_nhds
  have h2 : 2 ≤ n := le_trans (by decide) h3
  have h1 : m + 1 ≤ n := (add_le_add_right (by decide) m).trans hm
  have h0 : m ≤ n := le_self_add.trans h1
  exact ⟨h.metric.of_le h0, hsl, h.cd.of_le h0, h.dense, h.ricci,
    (h.metric.of_le h0).gradUp_contDiffAt (h.cd.of_le h1),
    hs.symm ▸ cd_scaleS h.metric h.cd hm,
    hs.symm ▸ norm_of_freq h2 h.metric h.cd (h.frequently.and_eventually he),
    hs.symm ▸ hessian_eq h2 he, hs.symm ▸ ds h3 he⟩

end RegVac

end

end

variable {ν : ℕ∞ω}

lemma bil_grad (hg : IsMetricAt ν g p) (u : V 4 → ℝ) (w : V 4) :
    bil (g p) w (gradUp g u p) = fderiv ℝ u p w := by
  rw [bil, gradUp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_ne),
    Matrix.one_mulVec, fderiv_apply_eq_sum_pd]
  rfl

lemma grad_crit (hz : fderiv ℝ u p = 0) : gradUp g u p = 0 := by
  have h : (fun j => pd j u p) = 0 := by ext; simp [pd,hz]
  rw [gradUp, h, Matrix.mulVec_zero]

lemma d_grad_crit [CurvatureAPI] (hg : IsMetricAt 1 g p) (hu : ContDiffAt ℝ 2 u p)
    (hz : fderiv ℝ u p = 0) {b : ℝ} (hb : hessian g u p = b • g p)
    (w : V 4) : fderiv ℝ (gradUp g u) p w = b • w := by
  have hj : jacmat (gradUp g u) p = (g p)⁻¹ * (hessian g u p)ᵀ := by
    ext i k
    rw [jacmat_apply, hg.pd_gradUp hu,
      grad_crit hz]
    simp [Matrix.mul_apply]
  rw [← jacmat_mulVec, hj, hb, Matrix.transpose_smul, hg.isSymm.eq,
    Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_ne),
    Matrix.smul_mulVec, Matrix.one_mulVec]

lemma d_grad_sink [CurvatureAPI] (hg : IsMetricAt 1 g p) (hu : ContDiffAt ℝ 2 u p)
    (hz : fderiv ℝ u p = 0) {b : ℝ} (hb : hessian g u p = b • g p) (hn : b ≠ 0) :
    HasFDerivAt (fun x => b⁻¹ • gradUp g u x) (.id ℝ (V 4)) p := by
  have hd := ((hg.gradUp_contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
  have e : b⁻¹ • fderiv ℝ (gradUp g u) p = .id ℝ (V 4) :=
    ContinuousLinearMap.ext fun w => by
      rw [smul_apply, d_grad_crit hg hu hz hb, inv_smul_smul₀ hn]; rfl
  exact e ▸ hd.const_smul b⁻¹

/-! ## The polar chart -/

namespace Leg

@[expose] def D (l : Leg) (ν : ℕ∞ω) := interior {p | l.Equations ν p}

/-- Normalized field at the tip. -/
@[expose] def X (l : Leg) (p : V 4) : V 4 := (l.s l.v)⁻¹ • l.N p

structure Axes (l : Leg) (L : V 4 ≃L[ℝ] V 4) : Prop where
  iso (v w) : bil (eta 4) (L v) (L w) = bil (l.g l.v) v w
  time (v) : L v 0 = -sliceLapse (l.g l.v) * v 0

abbrev PolarChart (l : Leg) (ν : ℕ∞ω) (L : V 4 ≃L[ℝ] V 4) :=
  Sink.Chart ν l.v l.X (l.D ν) L

variable {l : Leg} {L : V 4 ≃L[ℝ] V 4}

lemma D_eqs (hp : p ∈ l.D ν) : l.Equations ν p := interior_subset hp

lemma D_open : IsOpen (l.D ν) := isOpen_interior

lemma PolarChart.eqs (c : l.PolarChart ν L) (hp : p ∈ c.B) : l.Equations ν p :=
  D_eqs (c.sub hp)

lemma D_cdX (hp : p ∈ l.D ν) : ContDiffAt ℝ ν l.X p :=
  (contDiffAt_const (c := (l.s l.v)⁻¹)).smul (D_eqs hp).cdN

namespace Good
open Cone.Extensions
variable (hl : l.Good ν)
include hl

lemma sub_D : l.K ⊆ l.D ν := fun p hp => mem_interior_iff_mem_nhds.mpr (hl.equations p hp)

lemma tip : l.Equations ν l.v := hl.eqs hl.vertex.1

lemma N_tip : l.N l.v = 0 := grad_crit hl.crit

lemma N_eq (p : V 4) : l.N p = l.s l.v • l.X p :=
  (smul_inv_smul₀ hl.s_neg.ne _).symm

lemma hess_tip : hessian l.g l.Ω l.v = l.s l.v • l.g l.v := by
  rw [hl.tip.hess, show l.Ω l.v = 0 from hl.vertex.2, zero_smul, sub_zero]

lemma sink [CurvatureAPI] (low : 4 ≤ ν) (high : ν ≤ ∞) : Sink ν l.v l.X (l.D ν) where
  mem := hl.sub_D hl.vertex.1
  isOpen := D_open
  cd := D_cdX
  zero := by simp [X, hl.N_tip]
  derivative := d_grad_sink (hl.tip.metric.of_le (le_trans (by decide) low))
    (hl.tip.cdΩ.of_le (le_trans (by decide) low)) hl.crit hl.hess_tip hl.s_neg.ne
  low := low
  high := high

lemma axes : ∃ L, l.Axes L := by
  have h := hl.tip.sliced
  let A : Mat 4 4 := sliceCoframe (l.g l.v)
  have hd : (-A).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h.det_sliceCoframe_pos.ne'
  refine ⟨equivOfDet hd, fun v w => ?_, fun v => ?_⟩
  · rw [equivOfDet_apply, equivOfDet_apply, Matrix.neg_mulVec, Matrix.neg_mulVec,
      bil_neg_left, bil_neg_right, neg_neg, ← bil_pull, h.sliceCoframe_pull]
  · rw [equivOfDet_apply, Matrix.neg_mulVec, sliceCoframe_mulVec, neg_mul]; rfl

/-! ## Reaching the face -/

/-- Local invariance along the normalized field. -/
lemma face_track (hν : 1 ≤ ν) {γ : ℝ → V 4} {t} (h : Sink.Track l.X γ t)
    (hp : γ t ∈ l.face) (hne : γ t ≠ l.v) :
    ∀ᶠ r in 𝓝 t, γ r ∈ l.face := by
  have hz : ∀ᶠ r in 𝓝 t, l.Ω (γ r) = 0 := by
    refine h.zero (p := fun x => (l.s l.v)⁻¹ * (2*l.s x)) ?_ hp.2
    filter_upwards [hl.equations _ hp.1] with x hx
    refine ⟨hx.cdΩ.differentiableAt (ordNZ hν),
      continuousAt_const.mul (continuousAt_const.mul hx.cds.continuousAt), ?_⟩
    rw [X, map_smul, hx.norm, smul_eq_mul, ← mul_assoc]
  have hd := hl.cd_depth.continuous.continuousAt.eventually
    (eventually_gt_nhds (hl.face_depth_pos hp))
  filter_upwards [hz,h.cont.eventually hd,h.cont.eventually (hl.local_iff _ hp.1 hne)]
    with r hr hd hk
  exact ⟨hk.mpr ⟨hd.le,hr.ge⟩,hr⟩

lemma face_backward (hν : 1 ≤ ν) : Sink.Backward l.v l.X l.face :=
  fun _ _ h hp hne => (hl.face_track hν h hp hne).filter_mono nhdsWithin_le_nhds

section
variable [Static.API]

lemma zone (hp : p ∈ l.K) (hr : l.r < rad (sp p)) :
    Static.Zone l.m (l.bend p) := by
  have h := hl.outer hr
  have hy := (hl.K_tail p hr).mp hp
  exact ⟨by rwa [sp_bend], by rarith [hy.1], by rarith [hy.2,h.outerFacts.F_upper]⟩

lemma face_tail (hp : p ∈ l.face) (hr : l.r < rad (sp p)) :
    p 0 = l.R / rad (sp p) - 1/10 := by
  have hz : l.Ω p = 0 := hp.2
  rw [hl.Ω_tail p hr (hl.zone hp.1 hr), Far.y, bend_zero,
    mul_eq_zero_iff_left hl.R_pos.ne', mul_eq_zero_iff_left (Real.exp_ne_zero _)] at hz
  exact (sub_eq_zero.mp hz).symm.trans
    (Static.B_tail (hl.outer hr).rad_pos (by rarith [hr, hl.threshold, hl.R_pos]))

lemma face_basin (c : l.PolarChart ν L) : l.face ⊆ c.B := by
  intro p hp
  obtain ⟨r,hr,hpr⟩ : ∃ r, l.r < r ∧ rad (sp p) ≤ r := by
    obtain ⟨r,h⟩ := exists_gt (max l.r (rad (sp p)))
    exact ⟨_,(max_lt_iff.mp h).1,(max_lt_iff.mp h).2.le⟩
  let K := l.face ∩ (l.K ∩ {p | rad (sp p) ≤ r})
  let T (p : V 4) := -p 0
  have hd (q) : DifferentiableAt ℝ T q := (differentiableAt_apply 0 q).neg
  have ht (q) (hq : q ∈ K) (hne : q ≠ l.v) : 0 < fderiv ℝ T q (l.X q) := by
    rw [show T = -(fun p => p 0) from rfl, (hasFDerivAt_apply 0 q).neg.fderiv]
    change 0 < -((l.s l.v)⁻¹ * l.N q 0)
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (inv_neg''.mpr hl.s_neg) (hl.outflow q hq.1 hne))
  refine c.sweep ((hl.compact r).inter_left hl.closed_face)
    (fun _ h => hl.sub_D h.2.1) ?_ T (fun _ _ => hd _) ht ⟨hp,hp.1,hpr⟩
  intro γ t h hq hne
  have hc : ContinuousAt (fun s => rad (sp (γ s))) t :=
    (continuous_rad.comp continuous_sp).continuousAt.comp h.cont
  have hb := (hl.face_backward (c.sink.lowZ.trans tsub_le_self)) h hq.1 hne
  rcases (show rad (sp (γ t)) ≤ r from hq.2.2).lt_or_eq with hlt | he
  · filter_upwards [hb,(hc.eventually (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds]
      with _ hf hi
    exact ⟨hf,hf.1,hi.le⟩
  · have hi := he.symm ▸ hr
    filter_upwards [hb, h.left_lt (hd _) (ht _ hq hne),
      (hc.eventually (eventually_gt_nhds hi)).filter_mono nhdsWithin_le_nhds]
        with s hf hlt hs
    change -(γ s 0) < -(γ t 0) at hlt
    rw [neg_lt_neg_iff, hl.face_tail hq.1 hi, hl.face_tail hf hs,
      sub_lt_sub_iff_right, div_lt_div_iff_of_pos_left hl.R_pos
        (hl.outer hi).rad_pos (hl.outer hs).rad_pos] at hlt
    exact ⟨hf,hf.1,hlt.le.trans he.le⟩
end

variable (c : l.PolarChart ν L)

/-! ## Transport and the quadratic identity -/

private lemma solve (m : ℕ∞ω) (low : 1 ≤ m) (hi : m + 1 ≤ ν - 2)
    (j : ℕ) (f : V 4 → ℝ)
    (cd : ∀ p ∈ c.B, ContDiffAt ℝ (m + 1) f p) (h : j = 0 → f l.v = 0) :
    ∃ w : V 4 → ℝ, (∀ p ∈ c.B, ContDiffAt ℝ m w p) ∧
      (∀ p ∈ c.B, fderiv ℝ w p (l.N p) + j * l.s p * w p = f p) ∧
      (j = 0 → w l.v = 0) := by
  let a := (l.s l.v)⁻¹
  let A p := ((j : ℝ) * (1 - a * l.s p)) • ContinuousLinearMap.id ℝ ℝ
  have he : l.s l.v * a = 1 := mul_inv_cancel₀ hl.s_neg.ne
  obtain ⟨w,cw,dw,hw⟩ := c.solve m low hi j (A := A) (b := fun p => a * f p)
    (fun _ hp => (contDiffAt_const.mul (contDiffAt_const.sub
      (contDiffAt_const.mul ((c.eqs hp).cds.of_le (hi.trans tsub_le_self))))).smul contDiffAt_const)
    (fun _ hp => contDiffAt_const.mul (cd _ hp))
    (by simp [A, mul_comm a, he]) (fun hj => by rw [h hj, mul_zero])
  refine ⟨w,cw,fun p hp => ?_,hw⟩
  have hd : fderiv ℝ w p (l.X p) + j * w p =
      j * (1 - a * l.s p) * w p + a * f p := dw p hp
  rw [hl.N_eq p, map_smul, smul_eq_mul]
  rarith [hd * l.s l.v, he * (j * l.s p * w p - f p)]

/-- Integrating factor. -/
private structure Weight (w : V 4 → ℝ) : Prop where
  pos (p : V 4) : 0 < w p
  tip : w l.v = 1
  cd {p : V 4} : p ∈ c.B → ContDiffAt ℝ (ν - 3) w p
  d {p : V 4} : p ∈ c.B →
    fderiv ℝ w p (l.N p) = (l.s p - l.s l.v) * w p

private lemma weight_exists : ∃ w, Weight c w := by
  obtain ⟨u,cu,du,hu⟩ := hl.solve c _ c.sink.lowW c.sink.recoverW.le 0 (fun p => l.s p - l.s l.v)
    (fun p hp => ((c.eqs hp).cds.of_le (c.sink.recoverW.le.trans tsub_le_self)).sub contDiffAt_const)
    (by simp)
  refine ⟨fun p => Real.exp (u p), fun _ => Real.exp_pos _, by simp [hu rfl],
    fun hp => (cu _ hp).exp, fun {p} hp => ?_⟩
  have e : fderiv ℝ u p (l.N p) = l.s p - l.s l.v := by simpa using du p hp
  rw [((cu p hp).differentiableAt (ordNZ c.sink.lowW)).hasFDerivAt.exp.fderiv,
    smul_apply, e, smul_eq_mul, mul_comm]

private lemma quadratic (hL : l.Axes L) {w} (hw : Weight c w) (hp : p ∈ c.B) :
    2 * l.Ω p = l.s l.v * (w p)^2 * bil (eta 4) (c.Z p) (c.Z p) := by
  -- The renormalized scale has weight two.
  let f q := l.Ω q / (w q)^2
  have hf (q) : f q * (w q)^2 = l.Ω q :=
    div_mul_cancel₀ _ (pow_ne_zero _ (hw.pos q).ne')
  have dw {q} (hq : q ∈ c.B) := (hw.cd hq).differentiableAt (ordNZ c.sink.lowW)
  have df (q) (hq : q ∈ c.B) : DifferentiableAt ℝ f q :=
    (((c.eqs hq).cdΩ.of_le tsub_le_self).div ((hw.cd hq).pow 2)
      (pow_ne_zero _ (hw.pos q).ne')).differentiableAt (ordNZ c.sink.lowW)
  have d (q) (hq : q ∈ c.B) : fderiv ℝ f q (l.X q) = ((2 : ℕ) : ℝ) • f q := by
    have he : fderiv ℝ (fun y => f y * (w y * w y)) q (l.N q) =
        2 * l.s q * (f q * (w q)^2) := by simpa only [← sq, hf] using (c.eqs hq).norm
    rw [fderiv_fun_mul (df q hq) (show DifferentiableAt ℝ (fun y => w y * w y) q from
      (dw hq).mul (dw hq)), fderiv_fun_mul (dw hq) (dw hq)] at he
    simp only [add_apply, smul_apply, smul_eq_mul, hw.d hq] at he
    rw [hl.N_eq, map_smul, smul_eq_mul] at he
    rw [smul_eq_mul, Nat.cast_ofNat]
    apply mul_left_cancel₀ (mul_ne_zero hl.s_neg.ne (pow_ne_zero 2 (hw.pos q).ne'))
    rarith [he]
  -- Use the norm identity down to the tip, after cancelling t².
  let v (t : ℝ) := fderiv ℝ c.Y (t • c.Z p) (c.Z p)
  have key (t) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (l.s l.v)^2 * bil (l.g (c.ray p t)) (v t) (v t) =
      2 * l.s (c.ray p t) * (w (c.ray p t))^2 * f p := by
    have hi := Ioc_subset_Icc_self ht
    have hv : l.X (c.ray p t) = t • v t := by
      rw [Sink.Chart.ray, ← c.euler (c.star (c.to_Z hp) hi), map_smul]
    have h := c.eqs (c.ray_mem hp hi)
    have he : bil (l.g (c.ray p t)) (l.N (c.ray p t)) (l.N (c.ray p t)) =
        2 * l.s (c.ray p t) * l.Ω (c.ray p t) :=
      (bil_grad h.metric _ _).trans h.norm
    rw [hl.N_eq, hv, ← hf, c.homogeneous hp df d hi, smul_eq_mul] at he
    simp only [bil_smul_left, bil_smul_right] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 ht.1.ne')
    rarith [he]
  let w₀ := L.symm (c.Z p)
  have hv : Tendsto v (𝓝[>] 0) (𝓝 w₀) := by
    have hm : Tendsto (fun t : ℝ => t • c.Z p) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
        (s := Ioi 0))).smul (tendsto_const_nhds (x := c.Z p))
    have h : ContinuousAt (fun z => fderiv ℝ c.Y z (c.Z p)) 0 :=
      ((c.cdY c.zero_mem).fderiv_right (m := ν - 3) c.sink.recoverW.le).continuousAt.clm_apply
        continuousAt_const
    simpa only [c.jetY] using! h.tendsto.comp hm
  have hr : Tendsto (c.ray p) (𝓝[>] 0) (𝓝 l.v) := by
    simpa using ((c.d_ray_zero p).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  have he : (l.s l.v)^2 * bil (l.g l.v) w₀ w₀ =
      2 * l.s l.v * (w l.v)^2 * f p :=
    tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.mul
        ((hl.tip.metric.contDiffAt.continuousAt.tendsto.comp hr).bil hv hv))
      (((tendsto_const_nhds.mul (hl.tip.cds.continuousAt.tendsto.comp hr)).mul
        (((hw.cd c.mem).continuousAt.tendsto.comp hr).pow 2)).mul tendsto_const_nhds)
      ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).mono key)
  rw [← hL.iso, show L w₀ = c.Z p from L.apply_symm_apply _, hw.tip] at he
  rw [← hf]
  apply mul_left_cancel₀ hl.s_neg.ne
  rarith [he * (w p)^2]

/-! ## Sheet and signs -/

lemma temporal_Z (hL : l.Axes L) :
    ∀ᶠ p in 𝓝 l.v, (Cone.ofSlice (l.g p)).temporal (-(jacmat c.Z p 0)) := by
  have cd := contDiffAt_matrix.mp ((c.cdZ c.mem).jacmat (r := ν - 3) c.sink.recoverW.le)
  have ct : ContinuousAt (fun p => jacmat c.Z p 0) l.v :=
    (contDiffAt_pi.mpr (cd 0)).continuousAt
  have hg := hl.tip.metric
  have hs := hl.tip.sliced
  apply (hg.contDiffAt.continuousAt.tendsto.cone_ofSlice hs hg.eventually_isSymm)
    |>.eventually_temporal ct.neg.tendsto
  have e : -(jacmat c.Z l.v 0) = sliceLapse (l.g l.v) • Pi.single 0 1 := by
    ext i
    rw [Pi.neg_apply, jacmat_apply, pd, c.jetZ, ContinuousLinearEquiv.coe_coe, hL.time]
    by_cases h : i = 0 <;> simp [eq_comm, h]
  change (Cone.ofSlice (l.g l.v)).temporal (-(jacmat c.Z l.v 0))
  rw [e]
  exact hs.temporal.smul hs.lapse_pos

omit hl in
lemma cone_bil (z : V 4) :
    z ∈ cone ↔ bil (eta 4) z z ≤ 0 ∧ 0 ≤ z 0 := by
  rw [bil_eta (m := 3), ← rad_sq, neg_add_nonpos_iff, ← sq]
  exact ⟨fun h => ⟨pow_le_pow_left₀ (rad_nonneg _) h _, (rad_nonneg _).trans h⟩,
    fun h => (sq_le_sq₀ (rad_nonneg _) h.2).mp h.1⟩

lemma Ω_Z (hL : l.Axes L) (hp : p ∈ c.B) :
    ∃ a < 0, l.Ω p = a * bil (eta 4) (c.Z p) (c.Z p) := by
  obtain ⟨w,hw⟩ := hl.weight_exists c
  have hs := mul_neg_of_neg_of_pos hl.s_neg (sq_pos_of_pos (hw.pos p))
  exact ⟨_ / 2, div_neg_of_neg_of_pos hs (by norm_num), by
    rarith [hl.quadratic c hL hw hp]⟩

lemma cone_Z (hL : l.Axes L) :
    ∀ᶠ p in 𝓝 l.v, p ∈ l.K ↔ c.Z p ∈ cone := by
  have hs := hl.tip.cds.continuousAt.eventually (eventually_lt_nhds hl.s_neg)
  filter_upwards [c.isOpen.eventually_mem c.mem, hl.cone_iff, hl.temporal_Z c hL, hs]
    with p hp hk ht hsp
  obtain ⟨a,ha,he⟩ := hl.Ω_Z c hL hp
  have ho : 0 ≤ l.Ω p ↔ bil (eta 4) (c.Z p) (c.Z p) ≤ 0 := by
    rw [he, ← neg_mul_neg a, mul_nonneg_iff_of_pos_left (neg_pos.mpr ha), neg_nonneg]
  rw [hk, cone_bil, ← ho]
  apply and_congr_right
  intro hn
  have e := c.eqs hp
  have hca : bil (l.g p) (l.N p) (l.N p) ≤ 0 := by
    rw [show bil _ _ (l.N p) = _ from (bil_grad e.metric _ _).trans e.norm]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsp.le) hn
  refine (and_iff_right hca).symm.trans ?_
  rw [← e.sliced.causal_iff, e.sliced.good.causal_iff_temporal ht,
    Cone.ofSlice_g, and_iff_right hca, neg_dotProduct]
  change 0 ≤ -((jacmat c.Z p *ᵥ l.N p) 0) ↔ _
  rw [jacmat_mulVec, hl.N_eq, map_smul, c.linear hp, Pi.smul_apply, smul_eq_mul,
    ← neg_mul, mul_nonneg_iff_of_pos_left (neg_pos.mpr hl.s_neg)]

omit hl in
lemma cone_pos {z : V 4} (hz : z ∈ cone) (hne : z ≠ 0) : 0 < z 0 :=
  (sliced_eta 4).causal_pos ((sliced_eta 4).causal_iff.mpr ((cone_bil z).mp hz)) hne

variable [Static.API]

lemma sign_Z (hL : l.Axes L) (hp : p ∈ l.face) :
    ∀ᶠ q in 𝓝 p, q ∈ l.K → q ≠ l.v → 0 < c.Z q 0 := by
  by_cases he : p = l.v
  · subst p
    filter_upwards [hl.cone_Z c hL, c.isOpen.eventually_mem c.mem]
      with q h hq hk hn
    exact cone_pos (h.mp hk) (c.Z_ne hq hn)
  have hb := hl.face_basin c hp
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), c.ray p t ∈ l.K ↔ c.Z (c.ray p t) ∈ cone :=
    ((c.d_ray_zero p).continuousAt.eventually
      (by rw [c.ray_zero]; exact hl.cone_Z c hL)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (h.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  have hi := Ioc_subset_Icc_self ht'
  rw [c.Z_ray hb hi] at ht
  have hc := ht.mp (c.backward hl.closed_face
    (hl.face_backward (c.sink.lowZ.trans tsub_le_self)) hb hp hi).1
  have hp' := cone_pos hc (smul_ne_zero ht'.1.ne' (c.Z_ne hb he))
  rw [Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left ht'.1] at hp'
  exact ((contDiffAt_pi.mp (c.cdZ hb) 0).continuousAt.eventually
    (eventually_gt_nhds hp')).mono fun _ h _ _ => h

/-- Polar capability on any good leg. -/
theorem polar [CurvatureAPI] (low : 4 ≤ ν) (high : ν ≤ ∞) : ∃ B k, l.Polar ν B k := by
  obtain ⟨L,hL⟩ := hl.axes
  obtain ⟨c⟩ := (hl.sink low high).chart L
  let c' : l.PolarChart ν L := c
  obtain ⟨w,hw⟩ := hl.weight_exists c
  let k p := w p • c.Z p
  have dk (p) (hp : p ∈ c.B) (v) :
      fderiv ℝ k p v = w p • fderiv ℝ c.Z p v + fderiv ℝ w p v • c.Z p := by
    unfold k
    rw [fderiv_fun_smul ((hw.cd hp).differentiableAt (ordNZ c.sink.lowW)) (c.dZ hp)]
    rfl
  refine ⟨c.B, k, c.isOpen, hl.face_basin c, fun _ => c'.eqs,
    fun _ hp => (hw.cd hp).smul ((c.cdZ hp).of_le c.sink.W_le), by simp [k,c.Z_v], ?_, ?_, ?_, ?_,
    hl.solve c, ?_⟩
  · exact bil_ext fun v w => by
      rw [bil_pull, jacmat_mulVec, jacmat_mulVec, dk _ c.mem, dk _ c.mem, c.Z_v,
        hw.tip, c.jetZ]
      simpa using hL.iso v w
  · intro p hp
    rw [dk p hp, hw.d hp, hl.N_eq, map_smul, c.linear hp]
    unfold k
    rw [← mul_smul, ← add_smul, ← mul_smul]
    congr 1
    rarith
  · intro p hp
    unfold k
    rw [bil_smul_left, bil_smul_right, div_mul_eq_mul_div,
      hl.quadratic c hL hw hp, eq_div_iff hl.s_neg.ne]
    rarith
  · exact fun p hp => (hl.sign_Z c hL hp).mono fun q h hk hn =>
      mul_pos (hw.pos q) (h hk hn)
  · intro f hd he p hp
    refine c.constant hp hd (fun q hq => ?_)
    rw [X, map_smul, he q hq, smul_zero]

end Good
end Leg
end NP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

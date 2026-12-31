module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Waver
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Splitting the linearized operator

In a cone region, expanding in optical-time and tangential derivatives.
The linearized operator on Polar fields, including TT projection and
axial gain.

Working also for differences of operators (flat comparison), so some
of the computation uses a generic coefficient packet.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

local notation "D" => Mat 10 10

set_option genInjectivity false in
structure Recipe where
  a : Ix → Ix → X → D
  b : Ix → X → D
  c : X → D
  symm (i j : Ix) : a j i = a i j

def recipe (S : Co) : Recipe :=
  ⟨fun i j x => Pulse.principal (S x) i j, lowerOne S, lowerZero S, fun i j => funext fun _ =>
    principal_symm _ i j⟩

namespace Recipe
open SmoothBranching.Extensions

section

variable (P Q : Recipe)

protected def sub : Recipe :=
  ⟨P.a - Q.a, P.b - Q.b, P.c - Q.c, fun i j => congrArg₂ (· - ·) (P.symm i j) (Q.symm i j)⟩

def act (f : Fabric) : Fabric := fun x =>
  -(∑ i, ∑ j, P.a i j x *ᵥ pd i (pd j f) x) -
    (∑ i, P.b i x *ᵥ pd i f x) - P.c x *ᵥ f x

variable (h : Half)

def cap (x : X) : D :=
  ∑ i, ∑ j, (normal h i x * normal h j x) • P.a i j x

def cross (i : Ix) (x : X) : D :=
  (-2 : ℝ) • ∑ j, normal h j x • P.a i j x

def drift (x : X) : D :=
  -(∑ i, ∑ j, pd i (normal h j) x • P.a i j x) - (∑ i, normal h i x • P.b i x)

def transport (f : Fabric) : Fabric := fun x =>
  (∑ i, P.cross h i x *ᵥ pd i f x) + P.drift h x *ᵥ f x

def transverse (f : Fabric) : Fabric := fun x =>
  (∑ i, P.cross h i x *ᵥ tang h i f x) + P.drift h x *ᵥ f x

def light (f : Fabric) : Fabric := fun x =>
  -(∑ i, ∑ j, P.a i j x *ᵥ tang h i (tang h j f) x) -
    (∑ i, P.b i x *ᵥ tang h i f x) - P.c x *ᵥ f x

lemma act_sub (f : Fabric) : (P.sub Q).act f = P.act f - Q.act f := by
  funext x
  simp only [act, Recipe.sub, Pi.sub_apply, sub_mulVec, Finset.sum_sub_distrib]
  abel

lemma cap_sub (x : X) : (P.sub Q).cap h x = P.cap h x - Q.cap h x := by
  simp only [cap, Recipe.sub, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma cross_sub (i : Ix) (x : X) :
    (P.sub Q).cross h i x = P.cross h i x - Q.cross h i x := by
  simp only [cross, Recipe.sub, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma split {x : X} {f : Fabric} (hx : 0 < ρ x) (hf : ContDiffAt ℝ 2 f x) :
    P.act f x + P.cap h x *ᵥ pd 0 (pd 0 f) x =
      P.transverse h (pd 0 f) x + P.light h f x := by
  have es (g : Ix → H) :
      (∑ i, ∑ j, normal h i x • P.a i j x *ᵥ g j) =
        ∑ i, ∑ j, normal h j x • P.a i j x *ᵥ g i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [P.symm i j]
  have e (i : Ix) : pd i f x = tang h i f x + normal h i x • pd 0 f x :=
    (tang_add_pd ..).symm
  rw [act]
  conv_lhs =>
    lhs; lhs; lhs
    arg 1; arg 2; intro i; arg 2; intro j; rw [hessian_split hf hx h]
  conv_lhs =>
    lhs; lhs; rhs
    arg 2; intro i; rw [e i]
  simp only [transverse, cap, light, cross, drift, mulVec_add, mulVec_smul, Finset.sum_add_distrib,
    sub_mulVec, neg_mulVec, smul_mulVec, sum_mulVec]
  simp only [neg_smul, two_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [es (fun i => tang h i (pd 0 f) x)]
  abel

lemma cross_sum (x : X) :
    (∑ i, normal h i x • P.cross h i x) = (-2 : ℝ) • P.cap h x := by
  simp only [cross, cap, smul_comm _ (-2:ℝ), Finset.smul_sum, mul_smul]

lemma transverse_eq (f : Fabric) (x : X) :
    P.transverse h f x =
      P.transport h f x - ((-2 : ℝ) • P.cap h x) *ᵥ pd 0 f x := by
  rw [← cross_sum]
  simp only [transverse, transport, tang, normal, mulVec_sub, mulVec_smul,
    Finset.sum_sub_distrib, sum_mulVec, smul_mulVec]
  abel

end

/-! ## Restricting to TT -/

def shade (h : Half) (x : X) : D := tt (bearing h x)

structure Leaning (P : Recipe) (h : Half) (x : X) : Prop where
  cap_shade : P.cap h x * shade h x = 0
  shade_cap : shade h x * P.cap h x = 0
  cross_leans (i : Ix) : shade h x * P.cross h i x * shade h x =
    ray (bearing h x) i • (shade h x * P.cross h 0 x * shade h x)

namespace Leaning

variable {P Q : Recipe} {h : Half} {x : X} (hP : P.Leaning h x)
include hP

lemma sub (hQ : Q.Leaning h x) : (P.sub Q).Leaning h x := by
  constructor
  · rw [cap_sub, sub_mul, hP.cap_shade, hQ.cap_shade, sub_self]
  · rw [cap_sub, mul_sub, hP.shade_cap, hQ.shade_cap, sub_self]
  · intro i
    simp only [cross_sub, mul_sub, sub_mul, smul_sub]
    rw [hP.cross_leans i, hQ.cross_leans i]

lemma transverse_tt (f : Fabric) :
    illuminated h (P.transverse h f) x = illuminated h (P.transport h f) x := by
  change shade h x *ᵥ _ = shade h x *ᵥ _
  rw [transverse_eq, mulVec_sub, mulVec_mulVec, Matrix.mul_smul, hP.shade_cap, smul_zero,
    zero_mulVec, sub_zero]

lemma split_tt {f : Fabric} (hx : 0 < ρ x) (hf : ContDiffAt ℝ 2 f x) :
    illuminated h (P.act f) x =
      illuminated h (P.transverse h (pd 0 f)) x + illuminated h (P.light h f) x := by
  change shade h x *ᵥ _ = shade h x *ᵥ _ + shade h x *ᵥ _
  rw [← mulVec_add, ← split _ _ hx hf, mulVec_add, mulVec_mulVec, hP.shade_cap,
    zero_mulVec, add_zero]

lemma transport_tt {f : Fabric}
    (ht : DifferentiableAt ℝ (shade h) x) (hf : DifferentiableAt ℝ f x) :
    illuminated h (P.transport h (illuminated h f)) x =
      shade h x *ᵥ ((∑ i, P.cross h i x *ᵥ pd i (shade h) x *ᵥ f x)
        + P.drift h x *ᵥ shade h x *ᵥ f x)
      + (shade h x * P.cross h 0 x * shade h x) *ᵥ along (bearing h) f x := by
  change shade h x *ᵥ P.transport h (fun y => shade h y *ᵥ f y) x = _
  simp only [transport, pd_matrix_mulVec ht hf, mulVec_add, Finset.sum_add_distrib]
  rw [add_right_comm]
  congr 1
  rw [mulVec_sum, along, fderiv_apply_eq_sum_pd, mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_mulVec, mulVec_mulVec, hP.cross_leans i, smul_mulVec, mulVec_smul]

lemma pulse_tt {f : Fabric} (hx : 0 < ρ x) (hf : ContDiffAt ℝ 2 f x)
    (hd : DifferentiableAt ℝ (illuminated h (pd 0 f)) x) :
    illuminated h (P.act f) x -
      illuminated h (P.transport h (illuminated h (pd 0 f))) x =
      illuminated h (P.transverse h (offTT h f)) x + illuminated h (P.light h f) x := by
  rw [hP.split_tt hx hf, hP.transverse_tt, hP.transverse_tt, add_sub_right_comm]
  congr 1
  have e : offTT h f = pd 0 f - illuminated h (pd 0 f) := by
    funext x
    rw [offTT, sub_mulVec, one_mulVec]
    rfl
  have d := (hf.pd 0 (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [e]
  change shade h x *ᵥ _ - shade h x *ᵥ _ = shade h x *ᵥ _
  simp only [transport, pd_sub d hd, Pi.sub_apply, mulVec_sub, Finset.sum_sub_distrib,
    mulVec_add]
  abel

end Leaning

/-! ## Estimates -/

structure Tariff (β : Budget) (w τ : Hy ℝ) (P : Hy Recipe) (z : Hy X) : Prop where
  width : Ev (0 < w)
  principal (i j : Ix) : Pulse.Reg β w τ (P.a i j) z
  one (i : Ix) : Pulse.Reg β w (τ / R w z) (P.b i) z
  zero : Pulse.Reg β w (τ / R w z ^ 2) P.c z
  leans {h : Hy Half} : Ev (OnCone h w z) → Ev (∀ᶠ y in 𝓝 z, P.Leaning h y)

variable {β : Budget} {w τ α A B σ : Hy ℝ} {P : Hy Recipe} {z : Hy X}
  {h : Hy Half} {f : Hy Fabric} {q a : Prop}

lemma reg_shade (β : Budget) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) :
    Pulse.Reg β w 1 (shade h) z := reg_tt β hw hc

namespace Tariff

variable (hP : Tariff β w τ P z)
include hP

lemma reg_act (hf : Pulse.Reg β w A f z) :
    Pulse.Reg β w (A * τ / R w z ^ 2) (P.act f) z := by
  unfold Recipe.act
  refine .sub (.sub (.neg (.sum fun i _ => .sum fun j _ => ?_)) (.sum fun i _ => ?_)) ?_
  · pjet [hP.principal i j, (hf.pd hP.width j).pd hP.width i]
  · pjet [hP.one i, hf.pd hP.width i]
  · pjet [hP.zero, hf]

section

variable (hc : Ev (OnCone h w z))
include hc

lemma cap : Pulse.Reg β w τ (P.cap h) z := by
  refine .sum fun i _ => .sum fun j _ => ?_
  pjet [reg_normal β hP.width hc i, reg_normal β hP.width hc j, hP.principal i j]

lemma cross (i : Ix) : Pulse.Reg β w τ (P.cross h i) z := by
  unfold Recipe.cross
  simp only [Finset.smul_sum]
  refine .sum fun j _ => ?_
  pjet [reg_normal β hP.width hc j, hP.principal i j]

lemma drift : Pulse.Reg β w (τ / R w z) (P.drift h) z := by
  refine .sub (.neg (.sum fun i _ => .sum fun j _ => ?_)) (.sum fun i _ => ?_)
  · pjet [(reg_normal β hP.width hc j).pd hP.width i, hP.principal i j]
  · pjet [reg_normal β hP.width hc i, hP.one i]

lemma transverse (hf : Thin β w A f z) :
    Thin β w (A * τ / R w z) (P.transverse h f) z := by
  refine .add (.sum fun i _ => ?_) ?_
  · pjet [(hP.cross hc i).thin hP.width, hf.tang hP.width hc i]
  · pjet [(hP.drift hc).thin hP.width, hf]

lemma light (hf : Thin β w A f z) :
    Thin β w (A * τ / R w z ^ 2) (P.light h f) z := by
  refine .sub (.sub (.neg (.sum fun i _ => .sum fun j _ => ?_)) (.sum fun i _ => ?_)) ?_
  · pjet [(hP.principal i j).thin hP.width, (hf.tang hP.width hc j).tang hP.width hc i]
  · pjet [(hP.one i).thin hP.width, hf.tang hP.width hc i]
  · pjet [hP.zero.thin hP.width, hf]

lemma mild (hf : Thin β w A f z) :
    Thin β w (A * τ / R w z / d w z)
      (fun x => P.act f x + P.cap h x *ᵥ pd 0 (pd 0 f) x) z := by
  have hl := hP.light hc hf
  have ht := hP.transverse hc (hf.pd hP.width 0)
  refine ((ht.mono (by ugrow [])).add (hl.mono (by ugrow [sizes hP.width z]))).congr ?_
  filter_upwards [hc, hf.cd hP.width 2] with i c d
  exact (c.eventually.and (d.eventually (by simp))).mono fun y t => P.split h t.1.pos t.2

lemma pulse (hf : Polar β w A f z) :
    Thin β w (A * τ / R w z ^ 2)
      (illuminated h (P.act f) - illuminated h (P.transport h (illuminated h (pd 0 f)))) z := by
  have hl := (hP.light hc hf.thin).illuminate hP.width hc
  have ht := (hP.transverse hc (hf.off hc)).illuminate hP.width hc
  have hi := ((hf.thin.pd hP.width 0).illuminate hP.width hc).diff hP.width
  refine ((ht.mono (by ugrow [])).add hl).congr ?_
  filter_upwards [hc, hP.leans hc, hf.thin.cd hP.width 2, hi] with i c e d hi
  filter_upwards [c.eventually, e, d.eventually (by simp), hi] with _ cy ey dy hy
  exact ey.pulse_tt cy.pos dy hy

lemma transport_axis (ho : Opens β h w z σ)
    (hf : ThinAt β w σ A f z) :
    ThinAt β w σ (A * τ / R w z) (illuminated h (P.transport h (illuminated h f))) z := by
  have hw := hP.width
  have hs := reg_shade β hw hc
  have a := (hs.thin hw).narrow hw ho.upper
  have b (i) := ((hP.cross hc i).thin hw).narrow hw ho.upper
  have g : ThinAt β w σ (A * τ / R w z)
      (fun x => ∑ i, P.cross h i x *ᵥ pd i (shade h) x *ᵥ f x) z := by
    refine .sum fun i _ => ?_
    pjet [b i, ((hs.pd hw i).thin hw).narrow hw ho.upper, hf]
  have d := ((hP.drift hc).thin hw).narrow hw ho.upper
  have e : Ev (∀ᶠ x in 𝓝 z, P.Leaning h x ∧ DifferentiableAt ℝ (shade h) x ∧
      DifferentiableAt ℝ f x) := by
    filter_upwards [hP.leans hc, (hs.thin hw).diff hw, hf.cd hw ho.width 1] with i t g f
    filter_upwards [t,g,f.eventually (by simp)] with x t g f using ⟨t,g,f.differentiableAt (by simp)⟩
  refine Seen.congr ?_ (e.mono fun t => t.mono fun _ y => y.1.transport_tt y.2.1 y.2.2)
  pjet [a,b 0,d,g,hf,hf.along hw ho hc]

end

lemma thin_act (hf : Polar β w A f z) :
    Thin β w (A * τ / R w z / d w z) (P.act f) z := by
  have hw := hP.width
  rcases cone_cases w z with ⟨h,hc⟩ | ho
  · have v : Thin β w (A * τ / R w z / d w z)
        (fun x => P.cap h x *ᵥ (1 - tt (bearing h x)) *ᵥ pd 0 (pd 0 f) x) z := by
      pjet [(hP.cap hc).thin hw,hf.pd0_off hw hc]
    refine ((hP.mild hc hf.thin).sub v).congr ((hP.leans hc).mono fun t => t.mono fun _ hy => ?_)
    dsimp only
    rw [mulVec_mulVec, mul_sub, mul_one, ← shade, hy.cap_shade, sub_zero,
      add_sub_cancel_right]
  · have s := sizes hw z
    have hl := hf.thin.reg hw (by ugrow [s, off_sizes hw ho])
    exact ((hP.reg_act hl).thin hw).mono (by ugrow [s])

lemma drive (hf : Signal β w α z q a A f) (hk : (A / α) * τ ≲[β] B / α^3) :
    Drive β w α z q a B (P.act f) where
  thin := (hP.thin_act hf.polar).mono (by ugrow [hk])
  quiet s := (hP.reg_act (hf.quiet s)).mono (by ugrow [hk])
  axis s h σ hc ho := by
    have g := opens β ho
    have m := (hP.pulse hc hf.polar).narrow hP.width g.upper
    have n := hP.transport_axis hc g ((hf.ax s).axis hc ho)
    refine ((m.mono (by ugrow [hk,g.thick,sizes hP.width z])).add
      (n.mono (by ugrow [hk]))).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

end Tariff

/-! ## Frame formulas -/

section
variable {S : Co} {h : Half} {x : X}

lemma lin_eq [Gravity.API] (hs : Sound S x) {f : Fabric} (hf : ContDiffAt ℝ 2 f x) :
    Lin S f x = (recipe S).act f x := lin_expand hs hf

lemma cap_eq (hs : (S x).det ≠ 0) :
    (recipe S).cap h x = lead (S x) (wick (bearing h x)) := principal_sum hs _

lemma cross_eq (i : Ix) :
    (recipe S).cross h i x = flux (S x) (wick (bearing h x)) i := rfl

lemma transport_eq (hx : 0 < ρ x) (f : Fabric) :
    (recipe S).transport h f x = TOp S (s h) f x := by
  have e (i : Ix) : pd i (s h) =ᶠ[𝓝 x] normal h i :=
    (continuous_ρ.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy =>
      congrFun (covector_s h hy) i
  have g (i j : Ix) : pd i (pd j (s h)) x = pd i (normal h j) x :=
    ((e j).pd i).eq_of_nhds
  simp only [transport, TOp, sublead, drift, covector_s _ hx, cross_eq, g,
    show ∀ i, pd i (s h) x = normal h i x from fun i => (e i).eq_of_nhds]
  rfl

lemma leaning (hs : TracksRay (S x) (bearing h x)) :
    (recipe S).Leaning h x := by
  constructor
  · rw [cap_eq hs.det]; exact hs.lead_tt
  · rw [cap_eq hs.det]; exact hs.tt_lead
  · intro i
    simp only [shade, cross_eq, hs.flux_tt]
    rw [show ray (bearing h x) 0 = 1 from rfl, mul_one, mul_comm, mul_smul]

end

end Recipe

/-! ## The local medium -/

/-- A regular frame, adapted to the rays on cone regions. -/
structure Medium (β : Budget) (w α : Hy ℝ) (S : Hy Co) (z : Hy X) : Prop where
  width : Ev (0 < w)
  sturdy : Sturdy β (R w z) α (fun _ => S) (0:Hy ℝ) z
  ride {h : Hy Half} : Ev (OnCone h w z) → Ev ((fan h).Ride S z)

variable {β : Budget} {w α A B σ : Hy ℝ} {S : Hy Co} {z : Hy X}
  {h : Hy Half} {f : Hy Fabric} {q a : Prop}

lemma medium_one (β : Budget) (hw : Ev (0 < w)) (z : Hy X) :
    Medium β w 1 1 z :=
  ⟨hw, sturdy_one (positive_R hw z), fun c =>
    c.mono fun c => Front.ride_flat (fan_good _ c.pos)⟩

lemma Thin.dark (hf : Thin β w A f z) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) :
    Thin β w (A / d w z) (offTT h f) z := by
  unfold offTT
  pjet [(Pulse.reg_off β hw hc).thin hw, hf.pd hw 0]

lemma Thin.polar_of_gain (hf : Thin β w (A * d w z / R w z) f z) (hw : Ev (0 < w)) :
    Polar β w A f z :=
  ⟨hf.mono (by ugrow [sizes hw z]), fun {_} hc => (hf.dark hw hc).mono (by ugrow [])⟩

namespace Medium

variable (m : Medium β w α S z)
include m

lemma sound : Ev (Sound S z) := m.sturdy.sound
lemma size : Ev (0 < α) := m.sturdy.size

lemma frame : Pulse.Reg β w α S z := m.sturdy.cell.fix

lemma fan_cell (hc : Ev (OnCone h w z)) :
    RideCell β (R w z) α (R w z) (fun _ => fan h) (fun _ => S) (0:Hy ℝ) z :=
  ⟨m.sturdy,m.ride hc,
   Cell.second (reg_bearing _ m.width hc) _,
   Cell.second (reg_s _ m.width hc) _,
   Cell.second (reg_ρ _ m.width hc) _,
   show R w z ≲[β] ρ z from by ugrow [cone_sizes m.width hc]⟩

lemma near_ride (hc : Ev (OnCone h w z)) :
    Ev (∀ᶠ x in 𝓝 z, (fan h).Ride S x) := by
  filter_upwards [hc,m.ride hc] with i c d
  filter_upwards [c.eventually, d.sound.nhds, d.aligned.eventually_nhds] with y cy sy ay
  exact ⟨sy, fan_good _ cy.pos, ay⟩

lemma tracks (hc : Ev (OnCone h w z)) :
    Ev (TracksRay (S z) (bearing h z)) :=
  (m.ride hc).mono fun d => d.tracks

lemma leans (hc : Ev (OnCone h w z)) :
    Ev (∀ᶠ x in 𝓝 z, (recipe S).Leaning h x) :=
  (m.near_ride hc).mono fun d => d.mono fun _ p => Recipe.leaning p.tracks

lemma side [Calibrated] (hc : Ev (OnCone h w z)) :
    Pulse.Reg β w (α^2) (fun x => sidecar (S x) (bearing h x)) z :=
  (m.sturdy.rates.side (Cell.second (reg_bearing β m.width hc) _) (m.tracks hc)).fix

lemma tariff [Calibrated] : Recipe.Tariff β w (α^2)⁻¹ (recipe S) z where
  width := m.width
  principal i j := (m.sturdy.rates.principal' i j).fix
  one i := (m.sturdy.rates.one i).fix.mono (by ugrow [])
  zero := m.sturdy.rates.zero.fix.mono (by ugrow [])
  leans := m.leans

lemma expands [Gravity.API] (hf : Ev (ContDiffAt ℝ 2 f z)) :
    Ev (Lin S f =ᶠ[𝓝 z] (recipe S).act f) := by
  filter_upwards [m.sound, hf] with i s d
  filter_upwards [s.nhds,d.eventually (by simp)] with _ s d
  exact Recipe.lin_eq s d

variable [Gravity.API] [Calibrated]

lemma lin_reg (hf : Pulse.Reg β w A f z) :
    Pulse.Reg β w (A / (R w z * α)^2) (Lin S f) z :=
  ((m.tariff.reg_act hf).mono (by ugrow [])).congr (m.expands (hf.cd m.width 2))

lemma lin_thin (hf : Polar β w A f z) :
    Thin β w (A / (R w z * d w z * α^2)) (Lin S f) z :=
  ((m.tariff.thin_act hf).mono (by ugrow [])).congr (m.expands (hf.thin.cd m.width 2))

lemma lin_drive (hf : Signal β w α z q a B f) :
    Drive β w α z q a B (Lin S f) :=
  (m.tariff.drive hf (by ugrow [])).congr (m.expands (hf.cd m.width 2))

/-- In TT projection only the transport of the vertical derivative can
cost the thin derivative factor. -/
lemma lin_pulse (hc : Ev (OnCone h w z)) (hf : Polar β w A f z) :
    Thin β w (A / (R w z * α)^2)
      (illuminated h (Lin S f) - illuminated h (TOp S (s h) (illuminated h (pd 0 f)))) z := by
  refine ((m.tariff.pulse hc hf).mono (by ugrow [])).congr ?_
  filter_upwards [m.expands (hf.thin.cd m.width 2), hc] with i e c
  filter_upwards [e, c.eventually] with x ex cx
  simp only [Pi.sub_apply, illuminated, ex, Recipe.transport_eq cx.pos]

/-- After removing the double-vertical part, no need for polarization. -/
lemma lin_mild (hc : Ev (OnCone h w z)) (hf : Thin β w A f z) :
    Thin β w (A / (R w z * d w z * α^2))
      (fun x => Lin S f x + lead (S x) (wick (bearing h x)) *ᵥ pd 0 (pd 0 f) x) z := by
  refine ((m.tariff.mild hc hf).mono (by ugrow [])).congr ?_
  filter_upwards [m.expands (hf.cd m.width 2), m.sound] with i e s
  filter_upwards [e, s.nhds] with x ex sx
  rw [ex, Recipe.cap_eq sx.det]

/-- Towards polarization recovery: gain on the vertical derivative of
the non-TT part of the vertical derivative. -/
lemma vertical_gain (hc : Ev (OnCone h w z)) (hf : Thin β w A f z)
    (hl : Thin β w (A / (R w z * d w z * α^2)) (Lin S f) z) :
    Thin β w (A / (R w z * d w z)) (pd 0 (offTT h f)) z := by
  let pay : Hy Fabric :=
    fun x => (Lin S f x + lead (S x) (wick (bearing h x)) *ᵥ pd 0 (pd 0 f) x) - Lin S f x
  have p : Thin β w (A / (R w z * d w z * α^2)) pay z := (m.lin_mild hc hf).sub hl
  have u : Thin β w (A / (R w z * d w z))
      (fun x => sidecar (S x) (bearing h x) *ᵥ pay x) z := by
    pjet [(m.side hc).thin m.width, p]
  refine u.congr ?_
  filter_upwards [m.near_ride hc,(hf.pd m.width 0).diff m.width,(hf.dark m.width hc).diff m.width]
    with i c d e
  filter_upwards [c,d,e] with x cx dx ex
  have t : TracksRay (S x) (bearing h x) := cx.tracks
  simp only [pay, add_sub_cancel_left, mulVec_mulVec, t.sidecar_lead]
  exact pd_vertical_mulVec h (fun w => 1 - tt w) dx ex

/-- Comparison to flat. -/
lemma lin_waver [CovarianceAPI] {p : Hy ℝ}
    (hs : Waver β (R w z) p (fun _ => S) (0:Hy ℝ) z)
    (hf : Signal β w 1 z q a B f) :
    Drive β w 1 z q a (p * B) (Lin S f - Lin 1 f) := by
  have e := medium_one β m.width z
  have t : Recipe.Tariff β w p ((recipe S).sub (recipe 1)) z :=
    { width := m.width
      principal i j := (hs.principal i j).fix
      one i := (hs.one i).fix.congr (.of_forall (.of_forall fun _ => by
        change lowerOne S i _ - lowerOne 1 i _ = _
        rw [lowerOne_one, sub_zero]))
      zero := hs.zero.fix.congr (.of_forall (.of_forall fun _ => by
        change lowerZero S _ - lowerZero 1 _ = _
        rw [lowerZero_one, sub_zero]))
      leans c := ((m.leans c).and (e.leans c)).mono fun d =>
        (d.1.and d.2).mono fun _ k => k.1.sub k.2 }
  refine (t.drive hf (by ugrow [])).congr ?_
  have c := hf.cd m.width 2
  simp only [Recipe.act_sub]
  exact ((m.expands c).and (e.expands c)).mono fun d => d.1.sub d.2

end Medium

/-! ## Linear algebra in germs -/

namespace Lin

lemma neg (S : Co) (f : Fabric) : Lin S (-f) = -(Lin S f) := by
  simpa using lin_smul S (-1) f

lemma add {g : Hy Fabric} (hs : Ev (Sound S z)) (hf : Ev (ContDiffAt ℝ 2 f z))
    (hg : Ev (ContDiffAt ℝ 2 g z)) :
    Ev (Lin S (f + g) =ᶠ[𝓝 z] Lin S f + Lin S g) := by
  filter_upwards [hs,hf,hg] with i s d e
  filter_upwards [s.nhds, d.eventually (by simp), e.eventually (by simp)] with _ s d e
  exact lin_add s d e

lemma sub {g : Hy Fabric} (hs : Ev (Sound S z)) (hf : Ev (ContDiffAt ℝ 2 f z))
    (hg : Ev (ContDiffAt ℝ 2 g z)) :
    Ev (Lin S (f - g) =ᶠ[𝓝 z] Lin S f - Lin S g) := by
  simpa only [sub_eq_add_neg, neg] using add hs hf (g := -g) (hg.mono fun d => d.neg)

lemma congr {g : Hy Fabric} (S : Hy Co) (e : Ev (f =ᶠ[𝓝 z] g)) :
    Ev (Lin S f =ᶠ[𝓝 z] Lin S g) :=
  e.mono fun t => t.eventuallyEq_nhds.mono fun _ y => lin_congr .rfl y

lemma silent (S : Hy Co) (e : Ev (f =ᶠ[𝓝 z] 0)) :
    Ev (Lin S f =ᶠ[𝓝 z] 0) := by
  simpa only [lin_zero] using congr S e

lemma flat_blow [CovarianceAPI] {c : Hy ℝ} (hc : Ev (0 < c))
    (hf : Ev (ContDiffAt ℝ 2 f (c • z))) :
    Ev (Lin 1 (blow c f) =ᶠ[𝓝 z] c^2 • blow c (Lin 1 f)) := by
  filter_upwards [hc,hf] with i h d
  have t : ContinuousAt (fun x => c • x) z := (continuousAt_const (y := (c:ℝ))).smul continuousAt_id
  filter_upwards [t.eventually (d.eventually (by simp))] with y dy
  have e : (1:Co) =ᶠ[𝓝 y] (fun x => (1:ℝ) • (1:Co) (c • x)) :=
    .of_forall fun _ => (one_smul _ _).symm
  simpa only [div_one] using!
    lin_rescale (f := blow c f) one_ne_zero h.ne' e .rfl (sound_one _) dy

end Lin

section

variable [Calibrated] {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {t : Hy I}
  {s : Hy (I → Co)} {u : Hy (I → Fabric)}

lemma Arrives.linearize (hs : Arrives K s t z) (hf : Arrives K u t z)
    (ht : Ev (t ∈ K)) (hd : Ev ((s t z).det ≠ 0)) :
    Arrives K (fun i => Lin (s i) (u i)) t z :=
  (((Both.second hs (0:Hy ℝ)).sails ht hd).lin (Both.second hf _)).fix

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

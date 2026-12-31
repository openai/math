module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysTravel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# A shear for first variations

ERays.6 pointwise calculation. First-order ray comparison near horizon generators.
A simple shear at the linearized level handles the rapidly oscillating terms.
Rather than differentiating the momentum correction twice or passing between
transverse sections, work with the full covector and use the variation constraint.

On the carrier, crossings are transverse; use notation:
* Velocity V, full force F+U where F is slow and U comes from dh.
* k phase covector, s = k·V.
* Z = variation of spacetime position, P = variation of full momentum.

Thus V·P = (F+U)·Z. Set a = k·Z/s, b = U·(Z−aV)/s, and
    Y = P − a U − b k.
Then V·Y = F·Z. Also b is small, because Z−aV tangent. Thus
Y corresponds up to a power to the variation of the corrected momentum.
Assume here Z and the spatial part of Y are bounded.

Show the along-ray derivative of Y costs at most the bill:
* Its test against V is controlled by differentiating V·Y = F·Z.
* Against a tangent w differentiate Y directly. This avoids estimating
  b'; and in P'−a U' both inputs of the carrier Hessian are tangent.

Thus for the shear (Z, spatial Y) the rate is controlled.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Dominance EvRW Price VDom

open Cyl Filter Topology

/-! ## Shearing the variation -/

structure Linearized (g : GField) (z f : Route) (t : ℝ) : Prop where
  ok : RayOK g (z t)
  base : HasDerivAt z (vec g (z t)) t
  var : HasDerivAt f (𝒟 (vec g) (z t) (f t)) t

lemma Linearized.smul {g : GField} {z f : Route} {t : ℝ} (h : Linearized g z f t) (r : ℝ) :
    Linearized g z (r • f) t :=
  ⟨h.ok, h.base, by rw [Pi.smul_apply, map_smul]; exact h.var.const_smul _⟩

namespace Atmosphere
open StableAttractors.Extensions Scan.Extensions

variable (A : Atmosphere) (g : GField)

def soft := g - A.h

def pace (x : Node) : ℝ := A.k x.pt ⬝ᵥ V g x

def a (x : Node) (w : X 4) : ℝ := (A.k x.pt ⬝ᵥ w) / A.pace g x

def tan (x : Node) (w : X 4) := w - A.a g x w • V g x

def b (x : Node) (w : X 4) : ℝ := (force g A.h x ⬝ᵥ A.tan g x w) / A.pace g x

def Y (x u : Node) :=
  𝒟 (ξ g) x u - A.a g x u.pt • force g A.h x - A.b g x u.pt • A.k x.pt

def shear (x u : Node) : Node := (u.t, u.x, X.tail (A.Y g x u))

def slide (z f : Route) : Route := fun t => A.shear g (z t) (f t)

lemma shear_smul (x u : Node) (r : ℝ) : A.shear g x (r • u) = r • A.shear g x u := by
  have e : (r • u).pt = r • u.pt := map_smul Node.ptL _ _
  have m : A.a g x (r • u.pt) = r * A.a g x u.pt := by
    rw [a, a, dotProduct_smul, smul_eq_mul, mul_div_assoc]
  have n : A.tan g x (r • u.pt) = r • A.tan g x u.pt := by rw [tan, tan, m, mul_smul, smul_sub]
  have p : A.b g x (r • u.pt) = r * A.b g x u.pt := by
    rw [b, b, n, dotProduct_smul, smul_eq_mul, mul_div_assoc]
  have t : A.Y g x (r • u) = r • A.Y g x u := by
    rw [Y, Y, e, m, p, map_smul, mul_smul, mul_smul, smul_sub, smul_sub]
  rw [shear, t]
  rfl

lemma slide_smul (z f : Route) (r : ℝ) :
    A.slide g z (r • f) = r • A.slide g z f :=
  funext fun _ => A.shear_smul _ _ _ _

variable {A g} {x : Node}

lemma tan_dot (p : A.pace g x ≠ 0) (w : X 4) : A.k x.pt ⬝ᵥ A.tan g x w = 0 := by
  rw [tan, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← pace, a, div_mul_cancel₀ _ p, sub_self]

lemma loads (o : RayOK g x) (ch : CAt 2 A.h x.pt) :
    force g g x = force g (A.soft g) x + force g A.h x := by
  have d : 𝒟 g x.pt = 𝒟 (A.soft g) x.pt + 𝒟 A.h x.pt := by
    rw [soft, fderiv_sub (x := x.pt) (o.metric.smooth.diff (by norm_num)) (ch.diff (by norm_num))]
    abel
  unfold force
  rw [d]
  funext
  simp

lemma Y_off (off : A.h =ᶠ[𝓝 x.pt] 0) (u : Node) : A.Y g x u = 𝒟 (ξ g) x u := by
  simp [Y, b, force_off off]

lemma shear_off (off : A.h =ᶠ[𝓝 x.pt] 0) (o : RayOK g x) (u : Node) : A.shear g x u = u := by
  rw [shear, Y_off off, o.tail_Dξ]

lemma slide_off {z f : Route} {t : ℝ} (l : Linearized g z f t) (off : A.h =ᶠ[𝓝 (z t).pt] 0) :
    A.slide g z f =ᶠ[𝓝 t] f :=
  ((l.base.node_pt.continuousAt.eventually off.eventuallyEq_nhds).and
    (l.base.continuousAt.eventually l.ok.eventually)).mono fun _ ⟨e, o⟩ => shear_off e o _

structure Ready (A : Atmosphere) (g : GField) (x : Node) : Prop where
  ok : RayOK g x
  ch : CAt 2 A.h x.pt
  branch : A.h =ᶠ[𝓝 x.pt] 0 ∨ CAt 1 A.k x.pt ∧ A.pace g x ≠ 0

namespace Ready
variable (r : Ready A g x)
include r

lemma softC : CAt 2 (A.soft g) x.pt := r.ok.metric.smooth.sub r.ch

lemma eventually : ∀ᶠ y in 𝓝 x, Ready A g y := by
  have c : ContinuousAt Node.pt x := Node.ptL.continuous.continuousAt
  have h := c.eventually (r.ch.eventually (by simp))
  rcases r.branch with off | ⟨ck, p⟩
  · filter_upwards [r.ok.eventually, h, c.eventually off.eventuallyEq_nhds]
    exact fun _ o ch e => ⟨o, ch, .inl e⟩
  have d : CAt 1 (A.pace g) x :=
    contDiff_dot.contDiffAt.comp x
      ((ck.comp x Node.ptL.contDiff.contDiffAt).prodMk (r.ok.V_reg.lower (by decide)))
  filter_upwards [r.ok.eventually, h, c.eventually (ck.eventually (by simp)),
    d.continuousAt.eventually_ne p]
  exact fun _ o ch ck p => ⟨o, ch, .inr ⟨ck, p⟩⟩

lemma project (u : Node) :
    A.Y g x u ⬝ᵥ V g x = force g (A.soft g) x ⬝ᵥ u.pt := by
  rcases r.branch with off | ⟨_, p⟩
  · rw [Y_off off, r.ok.constraint, loads r.ok r.ch, force_off off, add_zero]
  rw [Y, sub_dotProduct, sub_dotProduct, r.ok.constraint, loads r.ok r.ch, add_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← pace, b, div_mul_cancel₀ _ p,
    tan, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

lemma Dloads (u : Node) : 𝒟 (force g g) x u =
    𝒟 (force g (A.soft g)) x u + 𝒟 (force g A.h) x u := by
  have e : force g g =ᶠ[𝓝 x] force g (A.soft g) + force g A.h :=
    r.eventually.mono fun _ r => loads r.ok r.ch
  rw [e.fderiv_eq, fderiv_add (r.ok.force_reg r.softC).diff1 (r.ok.force_reg r.ch).diff1]
  rfl

end Ready

/-- Along-ray derivative of `a` on carrier. -/
def accel (A : Atmosphere) (g : GField) (x u : Node) : ℝ :=
  let k := A.k x.pt
  let dk := 𝒟 A.k x.pt (V g x)
  let s := A.pace g x
  let ds := dk ⬝ᵥ V g x + k ⬝ᵥ 𝒟 (V g) x (vec g x)
  ((dk ⬝ᵥ u.pt + k ⬝ᵥ 𝒟 (V g) x u) * s - (k ⬝ᵥ u.pt) * ds) / s ^ 2

variable {z f : Route} {t : ℝ} (l : Linearized g z f t) (r : Ready A g (z t))
local notation "X₀" => (z t)
local notation "u" => (f t)
local notation "v" => (V g X₀)
local notation "k" => (A.k (Node.pt X₀))
local notation "pathY" => ((fun t => A.Y g (z t) (f t)))
local notation "Y'" => (deriv pathY t)

include l

lemma span_pt : HasDerivAt (fun t => (f t).pt) (𝒟 (V g) X₀ u) t := by
  rw [← (l.ok.Dvec u).1]
  exact l.var.node_pt

lemma momentum : HasDerivAt (fun t => 𝒟 (ξ g) (z t) (f t)) (𝒟 (force g g) X₀ u) t := by
  rw [← l.ok.mixed]
  have c : CAt 1 (𝒟 (ξ g)) X₀ := l.ok.ξ_reg.fderiv_right (by norm_num)
  exact (c.arc l.base rfl).clm_apply l.var

lemma velocity : HasDerivAt (fun t => V g (z t)) (𝒟 (V g) X₀ (vec g X₀)) t :=
  (l.ok.V_reg.lower (by norm_num)).arc l.base rfl

include r

lemma rate_on (ck : CAt 1 A.k (X₀).pt) (p : A.pace g X₀ ≠ 0) :
    ∃ db : ℝ, HasDerivAt pathY (
      𝒟 (force g g) X₀ u -
      (A.a g X₀ (u).pt • 𝒟 (force g A.h) X₀ (vec g X₀) +
        A.accel g X₀ u • force g A.h X₀) -
      (A.b g X₀ (u).pt • 𝒟 A.k (X₀).pt v + db • k)) t := by
  have dk := ck.arc l.base.node_pt rfl
  rw [l.ok.vec_pt] at dk
  have dforce := (l.ok.force_reg r.ch).arc l.base rfl
  have s := dk.dotProd (velocity l)
  have da : HasDerivAt (fun t => A.a g (z t) (f t).pt) (A.accel g X₀ u) t :=
    (dk.dotProd (span_pt l)).div s p
  have dt := (span_pt l).sub (da.smul (velocity l))
  have db := (dforce.dotProd dt).div s p
  exact ⟨_, ((momentum l).sub (da.smul dforce)).sub (db.smul dk)⟩

lemma rate_off (off : A.h =ᶠ[𝓝 (X₀).pt] 0) :
    HasDerivAt pathY (𝒟 (force g (A.soft g)) X₀ u) t := by
  have e : force g g =ᶠ[𝓝 X₀] force g (A.soft g) := by
    have c : ContinuousAt Node.pt X₀ := Node.ptL.continuous.continuousAt
    filter_upwards [r.eventually, c.eventually off.eventuallyEq_nhds] with y r off
    rw [loads r.ok r.ch, force_off off, add_zero]
  rw [← e.fderiv_eq]
  exact (momentum l).congr_of_eventuallyEq
    ((l.base.node_pt.continuousAt.eventually off.eventuallyEq_nhds).mono fun _ o => Y_off o _)

lemma derivY : HasDerivAt pathY Y' t := by
  rcases r.branch with off | ⟨ck, p⟩
  · exact (rate_off l r off).differentiableAt.hasDerivAt
  obtain ⟨_, d⟩ := rate_on l r ck p
  exact d.differentiableAt.hasDerivAt

lemma dot_v : Y' ⬝ᵥ v =
    𝒟 (force g (A.soft g)) X₀ (vec g X₀) ⬝ᵥ (u).pt +
      force g (A.soft g) X₀ ⬝ᵥ 𝒟 (V g) X₀ u -
      A.Y g X₀ u ⬝ᵥ 𝒟 (V g) X₀ (vec g X₀) := by
  rw [eq_sub_iff_add_eq]
  exact ((derivY l r).dotProd (velocity l)).unique <|
    (((r.ok.force_reg r.softC).arc l.base rfl).dotProd (span_pt l)).congr_of_eventuallyEq
      ((l.base.continuousAt.eventually r.eventually).mono fun _ c => c.project _)

lemma dot_tan (ck : CAt 1 A.k (X₀).pt) (p : A.pace g X₀ ≠ 0)
    (w : X 4) (tw : k ⬝ᵥ w = 0) :
    Y' ⬝ᵥ w =
      𝒟 (force g (A.soft g)) X₀ u ⬝ᵥ w +
      𝒟 (force g A.h) X₀ (u - A.a g X₀ (u).pt • vec g X₀) ⬝ᵥ w -
      A.accel g X₀ u * (force g A.h X₀ ⬝ᵥ w) -
      A.b g X₀ (u).pt * (𝒟 A.k (X₀).pt v ⬝ᵥ w) := by
  obtain ⟨db, d⟩ := rate_on l r ck p
  rw [d.deriv, r.Dloads u, map_sub, map_smul]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, tw, smul_eq_mul]
  ring

lemma slide_deriv :
    DifferentiableAt ℝ (A.slide g z f) t ∧
    (deriv (A.slide g z f) t).pt = 𝒟 (V g) X₀ u ∧
    (deriv (A.slide g z f) t).p = X.tail Y' := by
  let d := 𝒟 (vec g) X₀ u
  have hd : HasDerivAt (A.slide g z f) (d.t, d.x, X.tail Y') t :=
    l.var.fst_val.prodMk (l.var.snd_val.fst_val.prodMk (derivY l r).xtail)
  rw [hd.deriv]
  exact ⟨hd.differentiableAt, (l.ok.Dvec u).1, rfl⟩

end Atmosphere

/-! ## Bounds at encounters -/

open Ep Atmosphere

lemma Lit.force_deriv {g b : ℋ GField} {x : ℋ Node} (l : Lit g x) (cb : Ev (CAt 2 b x.pt))
    (u : ℋ Node) (w : ℋ (X 4)) :
    ordinary.Dom (𝒟 (force g b) x u ⬝ᵥ w)
      (‖𝒟 (E g) x u‖ * ‖𝒟 b x.pt w‖ + ‖𝒟 (𝒟 b) x.pt u.pt w‖) := by
  evrw [(l.ok.and cb).mono fun ⟨o, c⟩ => o.Dforce c u w]
  dominance +defeq only [op (𝒟 (E g) x u) (𝒟 b x.pt w),
    op (E g x) (𝒟 (𝒟 b) x.pt u.pt w), l.E_bd]

variable [Epoch]

local notation "u1" => (1 : ℋ ℝ)
local notation "Xr" => (Region.exterior)

/-- Point near exterior horizon, velocity near generator. -/
structure Encounter (A : ℋ Atmosphere) (g : ℋ GField) (x : ℋ Node) : Prop
    extends Medium A .exterior g x.pt where
  tape_accuracy : H.Bd (-200) (tape 2 g x.pt - tape 2 Region.exterior.sun x.pt)
  trim : Trim x
  cross : Crossing .exterior x.pt
  gen : Cv (V g x - exteriorGen x.pt) 0

/-- Seeing a tape at such a point. -/
structure Cloud (A : ℋ Atmosphere) (g : ℋ GField) (x : ℋ Node) : Prop
    extends Encounter A g x where
  seen : Ev (A.width x.pt ≠ 1)

variable {A : ℋ Atmosphere} {g : ℋ GField} {x : ℋ Node}
local notation "S" => (Region.exterior.scene.g)
local notation "G" => (Region.exterior.sun)
local notation "q" => (A.charge Xr)
local notation "m" => (A.soft g)
local notation "Ω" => (A.bill x.pt)

namespace Encounter
variable (e : Encounter A g x)
include e

lemma light : Lit g x := e.toMedium.lit e.trim
lemma frame : Frame A .exterior x := ⟨e.good, e.trim⟩
lemma cost : Cost A x.pt Xr := e.good.cross e.cross
lemma off : ¬ Ev (A.burst x.pt) := by
  intro h
  obtain ⟨_, b⟩ := e.good.loud h
  cases b.inner

lemma ch : Ev (CAt 2 A.h x.pt) := e.good.smooth 2 le_top

lemma softC : Ev (CAt 2 m x.pt) := (e.temp.and e.ch).mono fun ⟨t, c⟩ => t.smooth.sub c

lemma slope_eq : Ev (𝒟 m x.pt = 𝒟 g x.pt - 𝒟 A.h x.pt) := by
  evt [e.temp, e.ch] with t c
  exact fderiv_sub (t.smooth.diff (by norm_num)) (c.diff (by norm_num))

lemma width_pos : Ev (0 < A.width x.pt) :=
  e.cost.width.mono fun w => lt_of_lt_of_le (inv_pos.mpr H.pos) w.1

variable [Stage]

lemma soft_bd : ordinary.Dom (𝒟 m x.pt) 1 := by
  have := Stage.ladder'
  vdom! [e.slope_eq, e.good.split, e.first, e.good.quiet e.off, Stage.ds Xr x.pt]

lemma soft_error : K.g.Sym 2 (m - S) x.pt (fun _ => 1) Ω := by
  have eq [Cur] : m - S = fun p => (g - G) p + q p := by
    change _ = (g - G) + q
    rw [soft, charge]
    abel
  simp only [eq]
  apply Gauge.Sym.add _ e.cost.charge_sym

  have g₂ := UCAt.of_ev (e.temp.mono fun t => t.smooth)
  have G₂ := UCAt.of_ev (e.good.sun.mono fun t => t.smooth.lower (show 2 ≤ _ from le_top))
  have := Stage.ladder'
  have lo : H.Lo (-1) Ω := by dominance only [Ev.and_iff.mp e.cost.width, e.width_pos]
  change K.g.Sym _ (fun p => g p - G p) _ _ _
  refine .of_one_cost ?_ fun w hw _ => ?_
  · exact fun n hn => ((g₂ n hn).and (G₂ n hn)).mono fun ⟨u, v⟩ => u.sub v
  have bd : H.Bd (-200) (pds w g x.pt - pds w G x.pt) :=
    e.tape_accuracy.coord ⟨w, by exact_mod_cast hw⟩
  evrw [((g₂ _ hw).and (G₂ _ hw)).mono fun ⟨g', G'⟩ => pds_sub w g' G']
  dominance +defeq only [bd, lo]

lemma clear {s₀ : GField} {p₀ : X 4} (j : CvJet 2 S x.pt s₀ p₀)
    (hc : Ev (A.width x.pt = 1)) :
    CvJet 2 g x.pt s₀ p₀ := by
  have dm := e.soft_error
  have dg : K.g.Sym 2 (g - S) x.pt (fun _ => 1) Ω :=
    dm.congr ((e.cost.clear hc).mono fun off => off.mono fun _ h => by
      simp only [soft, Pi.sub_apply, h, Pi.zero_apply, sub_zero])
  have u := UCAt.of_ev (e.temp.mono fun t => t.smooth)
  refine ⟨u, j.reg, fun w hw => ?_⟩
  have d : Cv (pds w g x.pt - pds w S x.pt) 0 := by
    have := Stage.ladder'
    rw [cv_zero_iff]
    evrw [← ((u _ hw).and (j.uc _ hw)).mono fun ⟨g', s⟩ => pds_sub w g' s]
    dominance +defeq only [dg.bound_one w hw, hc]
  simpa only [sub_add_cancel, zero_add] using! d.add (j.cv w hw)

end Encounter

/-! ### Sizes on tape, comparison of shear with variation of `bend` -/

namespace Cloud
variable (c : Cloud A g x)
include c
local notation "σ" => (A.pace g x)
local notation "k" => (A.k x.pt)
local notation "v" => (V g x)
local notation "U" => (force g A.h x)
local notation "F" => (force g m x)

lemma high : K.Lo 0 Ω := (c.cost.cloudy c.seen).1
lemma normal : ordinary.Dom k 1 := (c.cost.cloudy c.seen).2.2
lemma lo : ordinary.Dom u1 σ := by
  have d := dot_bd ordinary k (v - exteriorGen x.pt)
  simp only [dotProduct_sub] at d
  unfold pace
  dominance +defeq only [cv_zero_iff.mp c.gen, c.normal, (c.cost.cloudy c.seen).2.1, d]
lemma nz : Ev (σ ≠ 0) := by vdom [c.lo]

lemma ready : Ev (A.Ready g x) := by
  by_cases o : Ev (A.h =ᶠ[𝓝 x.pt] 0)
  · evt [c.light.ok, c.ch, o] with h ch o
    exact ⟨h, ch, .inl o⟩
  · evt [c.light.ok, c.ch, (c.good.kder o).1 1 le_top, c.nz] with h ch ck p
    exact ⟨h, ch, .inr ⟨ck, p⟩⟩

lemma v_bd : ordinary.Dom v 1 := c.light.V_bd

lemma σ_bd : ordinary.Dom σ 1 := by
  unfold pace
  vdom [c.v_bd, c.normal, dot_bd ordinary k v]

variable {w : ℋ (X 4)}
lemma a_bd (bw : K.Bd 0 w) : K.Bd 0 (A.a g x w) := by
  unfold Atmosphere.a
  dominance +defeq only [c.normal, c.lo, bw, dot_bd ordinary k w]

lemma tan_bd (bw : K.Bd 0 w) : K.Bd 0 (A.tan g x w) := by
  unfold tan
  vdom [bw, c.a_bd bw, c.v_bd]

lemma tangent (w : ℋ (X 4)) : Ev (k ⬝ᵥ A.tan g x w = 0) :=
  c.nz.mono fun p => tan_dot p w

lemma U_bd : H.Bd 0.5 U ∧ K.g.Dom U Ω := by
  constructor
  · dominance +defeq only [c.light.force_bd A.h, c.good.deriv]
  · dominance +defeq only [c.light.force_bd A.h, c.cost.dh]

lemma tangent_dot (bw : K.Bd 0 w) (tw : Ev (k ⬝ᵥ w = 0)) : H.Bd (-0.38) (U ⬝ᵥ w) := by
  dominance +defeq only [c.light.load_dot A.h w, c.good.tang w tw, bw]

lemma b_bd (bw : K.Bd 0 w) : H.Bd (-0.38) (A.b g x w) := by
  unfold Atmosphere.b
  dominance +defeq only [c.lo, c.tangent_dot (c.tan_bd bw) (c.tangent w)]

local notation "τ" => (A.speed Xr x)
local notation "Uₛ" => (force G A.h x)

lemma speed_gap : H.Bd (-200) (τ - σ) := by
  have d : H.Bd (-200) (v - V G x) := by vdom [c.light.V_lip c.frame.lit, c.seed_near]
  have t := dot_bd ordinary k (v - V G x)
  simp only [dotProduct_sub] at t
  unfold speed pace
  vdom! [c.normal, d, t]

lemma U_gap : H.Bd (-199) (U - Uₛ) := by
  have d := c.light.force_lip c.frame.lit A.h A.h
  simp only [sub_self, norm_zero, zero_add] at d
  dominance +defeq only [d, c.seed_near, c.good.deriv]

lemma gear_gap : H.Bd (-0.55) (1 - gear τ * σ) := by
  have l : ordinary.Dom u1 τ := by vdom [c.speed_gap, c.lo]
  have r : H.Bd (-0.55) (1 - gear τ * τ) := by dominance only [gear_err τ, l]
  have d : H.Bd (-200) (gear τ * (τ - σ)) := by dominance only [(gear_cost τ).1, l, c.speed_gap]
  simp only [mul_sub] at d
  simpa only [sub_add_sub_cancel] using r.add (d.mono (by norm_num))

lemma shear_gap (bw : K.Bd 0 w) :
    H.Bd (-0.05) (A.a g x w • U - (gear τ * (k ⬝ᵥ w)) • Uₛ) := by
  have r : H.Bd (-0.55) (A.a g x w - gear τ * (k ⬝ᵥ w)) := by
    have e : Ev (A.a g x w - gear τ * (k ⬝ᵥ w) =
        (1 - gear τ * σ) * A.a g x w) := by
      evt [c.nz] with p
      rw [sub_mul, one_mul, mul_assoc, Atmosphere.a, mul_div_cancel₀ _ p]
    dominance only [e, c.gear_gap, c.a_bd bw]
  have b : H.Bd 0 (gear τ * (k ⬝ᵥ w)) := by dominance only [r, c.a_bd bw]
  have d : H.Bd (-0.05)
      ((A.a g x w - gear τ * (k ⬝ᵥ w)) • U + (gear τ * (k ⬝ᵥ w)) • (U - Uₛ)) := by
    dominance only [r, c.U_bd.1, b, c.U_gap]
  simpa only [sub_smul, smul_sub, ← add_sub_assoc, sub_add_cancel] using d

variable {u : ℋ Node}
local notation "Z" => (u.pt)
local notation "j" => (A.shear g x u)
local notation "a₀" => (A.a g x Z)
local notation "b₀" => (A.b g x Z)
local notation "shift" => (a₀ • U + b₀ • k)

lemma p_eq : Ev (u.p = (j).p + X.tail shift) := by
  evt [c.light.ok] with o
  change _ = X.tail (A.Y g x u) + _
  rw [Y, ← X.tail_add, ← sub_add_eq_sub_sub, sub_add_cancel, o.tail_Dξ]

omit c [Epoch] in
lemma shear_pt (bd : K.Bd 0 j) : K.Bd 0 Z := by
  change K.Bd _ (j).pt
  vdom [bd, node j]

lemma bonus (bz : K.Bd 0 Z) : H.Bd (-0.38) (b₀ • k) := by
  dominance only [c.b_bd bz, c.normal]

lemma shear_p (bd : K.Bd 0 j) : H.Bd 0.5 u.p ∧ K.g.Dom u.p Ω := by
  have bz := shear_pt bd
  have jp : K.Bd 0 (j).p := by vdom [bd, node j]
  evrw [c.p_eq (u := u)]
  constructor
  · dominance only [jp, c.a_bd bz, c.U_bd.1, c.bonus bz, tail shift]
  · dominance only [jp, c.a_bd bz, c.U_bd.2, c.bonus bz, c.high, tail shift]

variable [Stage]

lemma bend (bd : K.Bd 0 j) :
    H.Bd (-0.05) (𝒟 (A.bend Xr) x u - j) := by
  let d : ℋ Node := 𝒟 (A.bend Xr) x u
  have bz := shear_pt bd
  have s := c.frame.shear (u := u) (by vdom [bz]) (c.shear_p bd).1
  have t : H.Bd (-0.05) (shift - 𝒟 (A.ψ Xr) x u) := by vdom [s, c.shear_gap bz, c.bonus bz]
  have e : Ev (‖d - j‖ ≤ ‖shift - 𝒟 (A.ψ Xr) x u‖) := by
    evt [c.frame.bend_jet u, node_sub d j, c.p_eq (u := u)] with m' n p
    unfold d at *
    rw [n, m'.1, show (j).pt = Z from rfl, sub_self, norm_zero, m'.2, p, add_sub_assoc,
      add_sub_cancel_left, ← X.tail_sub]
    exact max_le (norm_nonneg _) (X.norm_tail_le _)
  exact fun _ l => (e.and (t _ l)).mono fun h => h.1.trans h.2

/-! ### Rates on tape -/

lemma slope : K.g.Dom (𝒟 g x.pt) Ω := by
  vdom! [c.soft_bd, c.slope_eq, c.high, c.cost.dh]

lemma Hess_soft : K.g.Dom (𝒟 (𝒟 m) x.pt) Ω := by
  have d : K.g.Drift 2 m x.pt (fun _ => 1) Ω := by
    refine (c.soft_error.drift.add (Gauge.Drift.mono (Gauge.Drift.of_ordinary (Stage.drift Xr x.pt))
      (by dominance only [c.high]))).congr ?_
    exact .all (.of_forall (fun _ => (sub_add_cancel ..).symm))
  exact (d.fderiv_one le_rfl).drift.d1_one le_rfl

structure Paid (A : ℋ Atmosphere) (x u : ℋ Node) : Prop where
  pt : K.Bd 0 u.pt
  p : K.g.Dom u.p (A.bill x.pt)

omit [Stage] in
lemma paid (bd : K.Bd 0 j) : Paid A x u := ⟨shear_pt bd, (c.shear_p bd).2⟩

lemma vec_paid : Paid A x (vec g x) := by
  have d : K.g.Dom (vec g x) Ω := by dominance +defeq only [c.light.vec_bd, c.slope, c.high]
  constructor
  · vdom [c.light.vec_pt, c.v_bd]
  · vdom [d, node (vec g x)]

lemma pays (p : Paid A x u) : K.g.Dom (‖𝒟 g x.pt Z‖ + ‖u.p‖) Ω := by
  dominance +defeq only [p.pt, p.p, c.slope, op (𝒟 g x.pt) Z]

lemma DE (p : Paid A x u) : K.g.Dom (𝒟 (E g) x u) Ω := by
  dominance +defeq only [c.light.DE u, c.pays p]

lemma DV (p : Paid A x u) : K.g.Dom (𝒟 (V g) x u) Ω := by
  dominance +defeq only [c.light.DV u, c.pays p]

lemma slow : K.Bd 0 F := by
  dominance +defeq only [c.light.force_bd m, c.soft_bd]

lemma Dslow (p : Paid A x u) : K.g.Dom (𝒟 (force g m) x u) Ω := by
  apply dot_test
  intro w₀
  dominance +defeq only [c.light.force_deriv c.softC u w₀, c.DE p, p.pt, c.soft_bd, c.Hess_soft,
    op (𝒟 m x.pt) w₀, op (𝒟 (𝒟 m) x.pt) Z, op (𝒟 (𝒟 m) x.pt Z) w₀]

lemma Y_bd (bd : K.Bd 0 j) : K.Bd 0 (A.Y g x u) := by
  have jp : K.Bd 0 (j).p := by vdom [bd, node j]
  have s : K.Bd 0 (F ⬝ᵥ Z) := by dominance only [dot_bd ordinary F Z, c.slow, shear_pt bd]
  have e : Ev (A.Y g x u =
      X.cons (F ⬝ᵥ Z - (j).p ⬝ᵥ X.tail v) (j).p) := by
    evt [c.ready] with r
    change _ = X.cons (_ - X.tail (A.Y g x u) ⬝ᵥ _) (X.tail (A.Y g x u))
    rw [← r.project, X.dot_tail, r.ok.V_time, mul_one, add_sub_cancel_right, X.cons_tail]
  suffices h : K.Bd 0 ‖A.Y g x u‖ by vdom [h]
  evrw [e]
  simp only [X.norm_cons]
  dominance only [jp, s, dot_bd ordinary (j).p (X.tail v), c.v_bd, tail v]

lemma fast (p : Paid A x u) (tu : Ev (k ⬝ᵥ Z = 0)) (bw : K.Bd 0 w) (tw : Ev (k ⬝ᵥ w = 0)) :
    K.g.Dom (𝒟 (force g A.h) x u ⬝ᵥ w) Ω := by
  dominance +defeq only [c.light.force_deriv c.ch u w, c.DE p, c.good.tang w tw,
    c.cost.ddh Z w tu tw, p.pt, bw]

lemma fast_tan (p : Paid A x u) (bw : K.Bd 0 w) (tw : Ev (k ⬝ᵥ w = 0)) :
    K.g.Dom (𝒟 (force g A.h) x (u - a₀ • vec g x) ⬝ᵥ w) Ω := by
  have e : Ev ((u - a₀ • vec g x).pt = A.tan g x Z) := by
    evt [c.light.vec_pt] with d
    change Node.ptL _ = _
    rw [map_sub, map_smul, tan, ← d]
    rfl
  refine c.fast ⟨?_, ?_⟩ ?_ bw tw
  · vdom [e, c.tan_bd p.pt]
  · change K.g.Dom (u.p - a₀ • (vec g x).p) _
    dominance only [p.p, c.vec_paid.p, c.a_bd p.pt]
  · evrw [e]
    exact c.tangent Z

omit [Stage] in
lemma normal_der (on : ¬ Ev (A.h =ᶠ[𝓝 x.pt] 0)) :
    K.g.Dom (𝒟 A.k x.pt v) Ω := by
  dominance +defeq only [c.cost.dk on, c.v_bd, op (𝒟 A.k x.pt) v]

lemma accel_bd (p : Paid A x u) (on : ¬ Ev (A.h =ᶠ[𝓝 x.pt] 0)) :
    K.g.Dom (A.accel g x u) Ω := by
  let dk : ℋ (X 4) := 𝒟 A.k x.pt v
  have cost (d : ℋ Node) (hd : Paid A x d) (w : ℋ (X 4)) (bw : K.Bd 0 w) :
      K.g.Dom (dk ⬝ᵥ w + k ⬝ᵥ 𝒟 (V g) x d) Ω := by
    have s : K.g.Dom dk Ω := c.normal_der on
    dominance only [dot_bd ordinary dk w, dot_bd ordinary k (𝒟 (V g) x d),
      s, bw, c.normal, c.DV hd]
  have kz : K.Bd 0 (k ⬝ᵥ Z) := by dominance only [dot_bd ordinary k Z, c.normal, p.pt]
  unfold accel
  dsimp only
  dominance +defeq only [cost u p Z p.pt, cost _ c.vec_paid v (by vdom [c.v_bd]), c.lo, c.σ_bd, kz]

end Cloud

namespace Cloud
/-! Differentiating along the ray and estimating to the bill. -/

variable [Stage]
  {z f : ℋ Route} {t : ℋ ℝ}
  (c : Cloud A g (z t)) (l : Ev (Linearized g z f t)) (bd : K.Bd 0 (A.slide g z f t))
include c l bd

local notation "X₀" => (z t)
local notation "u₀" => (f t)
local notation "Y'" => (deriv (fun t => A.Y g (z t) (f t)) t)
local notation "ω" => (A.bill (Node.pt X₀))

lemma rate_v : K.g.Dom (Y' ⬝ᵥ V g X₀) ω := by
  evrw [(l.and c.ready).mono fun ⟨l, rdy⟩ => dot_v l rdy]
  have p := c.paid (u := f t) bd
  dominance only [dot_bd ordinary (𝒟 (force g m) X₀ (vec g X₀)) (u₀).pt,
    c.Dslow c.vec_paid, p.pt,
    dot_bd ordinary (force g m X₀) (𝒟 (V g) X₀ u₀), c.slow, c.DV p,
    dot_bd ordinary (A.Y g X₀ u₀) (𝒟 (V g) X₀ (vec g X₀)),
    c.Y_bd (u := u₀) bd, c.DV c.vec_paid]

lemma rate_tan {w : ℋ (X 4)} (bw : K.Bd 0 w) (tw : Ev (A.k (X₀).pt ⬝ᵥ w = 0)) :
    K.g.Dom (Y' ⬝ᵥ w) ω := by
  have p := c.paid (u := u₀) bd
  have s : K.g.Dom (𝒟 (force g m) X₀ u₀ ⬝ᵥ w) ω := by
    dominance only [dot_bd ordinary (𝒟 (force g m) X₀ u₀) w, c.Dslow p, bw]
  by_cases off : Ev (A.h =ᶠ[𝓝 (X₀).pt] 0)
  · evrw [(l.and (c.ready.and off)).mono fun ⟨l, rdy, o⟩ => (rate_off l rdy o).deriv]
    exact s
  have ck := (c.good.kder off).1 1 le_top
  evrw [(l.and (c.ready.and (ck.and (c.nz.and tw)))).mono fun ⟨l, rdy, ck, n, h⟩ =>
    dot_tan l rdy ck n w h]
  dominance only [s, c.fast_tan p bw tw, c.accel_bd p off, c.tangent_dot bw tw, c.b_bd p.pt,
    dot_bd ordinary (𝒟 A.k (X₀).pt (V g X₀)) w, c.normal_der off, bw]

lemma rate : K.g.Dom Y' ω := by
  apply dot_test
  intro w
  have bw : K.Bd 0 w := by dominance only
  have d := c.rate_tan l bd (c.tan_bd bw) (c.tangent w)
  simp only [tan, dotProduct_sub, dotProduct_smul, smul_eq_mul] at d
  dominance +defeq only [d, c.a_bd bw, c.rate_v l bd]

lemma billed : K.g.Dom (deriv (A.slide g z f) t) ω := by
  have d := (l.and c.ready).mono fun ⟨l, rdy⟩ => (slide_deriv l rdy).2
  vdom! [d, node (deriv (A.slide g z f) t), tail Y', c.rate l bd, c.DV (c.paid (u := u₀) bd)]

end Cloud

/-! ### Relative errors -/

namespace Encounter

lemma ready (e : Encounter A g x) : Ev (A.Ready g x) := by
  by_cases o : Ev (A.width x.pt = 1)
  · evt [e.light.ok, e.ch, e.cost.clear o] with h c o
    exact ⟨h, c, .inl o⟩
  exact Cloud.ready ⟨e, Ev.not_iff.mpr o⟩

variable [Stage]

lemma bend₁ (e : Encounter A g x) {u : ℋ Node} (bd : K.Bd 0 (A.shear g x u)) :
    H.Bd (-0.05) (𝒟 (A.bend Xr) x u - A.shear g x u) := by
  by_cases c : Ev (A.width x.pt = 1)
  · have h : Ev (𝒟 (A.bend Xr) x u - A.shear g x u = 0) := by
      evt [e.frame.bend_jet u, e.cost.clear c, e.light.ok] with j off o
      rw [shear_off off o, sub_eq_zero]
      rw [(A.ψ_off Xr off).fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply,
        X.tail_zero, sub_zero] at j
      exact Prod.ext (congrFun j.1 0) (Prod.ext (congrArg X.tail j.1) j.2)
    vdom [h]
  exact Cloud.bend ⟨e, Ev.not_iff.mpr c⟩ bd

lemma bend_error (e : Encounter A g x) (u : ℋ Node) :
    ¬ ordinary.Dom (1 + ‖A.shear g x u‖)
      ‖𝒟 (A.bend Xr) x u - A.shear g x u‖ := by
  let s : ℋ ℝ := (1 + ‖A.shear g x u‖)⁻¹
  have d := e.bend₁ (u := s • u) (by simp only [shear_smul]; unfold s; dominance only)
  simp only [map_smul, shear_smul, ← smul_sub, s] at d
  dominance only [d]

lemma bend_cv (e : Encounter A g x) {u : ℋ Node} {v : Node} :
    Cv (𝒟 (A.bend Xr) x u) v ↔ Cv (A.shear g x u) v := by
  have test (z : ℋ Node) : Cv z v ↔ ¬ ordinary.Dom u1 ‖‖z - v‖‖ :=
    tendsto_iff_norm_sub_tendsto_zero.trans cv_zero_iff
  rw [test, test]
  constructor <;> intro h <;> vdom [h, e.bend_error u]

end Encounter

@[price_unfold] def Atmosphere.tariff [Cur] (A : Atmosphere) (p : X 4) : ℝ :=
  1 + diffB ^ (0.02 : ℝ) * A.bill p

lemma Encounter.one_le (e : Encounter A g x) : Ev (1 ≤ A.tariff x.pt) := by
  evt [e.width_pos] with p
  unfold tariff bill
  exact le_add_of_nonneg_right (by unfold diffB; have := H.pos; positivity)

namespace Encounter

variable {z f : ℋ Route} {t : ℋ ℝ}
   (e : Encounter A g (z t)) (l : Ev (Linearized g z f t))
include e l

local notation "p₀" => (Node.pt (z t))
local notation "j" => (A.slide g z f)
local notation "size" => (1 + ‖j t‖)

lemma diff : Ev (DifferentiableAt ℝ j t) :=
  (l.and e.ready).mono fun ⟨l, rdy⟩ => (slide_deriv l rdy).1

variable [Stage]

lemma cloud (h : Ev (A.width p₀ ≠ 1)) :
    K.g.Dom (deriv j t) (A.bill p₀ * size) := by
  let s : ℋ ℝ := size⁻¹
  have c : Cloud A g (z t) := ⟨e, h⟩
  have ls : Ev (Linearized g z (s • f) t) := l.mono fun h => h.smul _
  have b := c.billed ls (by simp only [slide_smul, Pi.smul_apply, s]; dominance only)
  have d : Ev (deriv (A.slide g z (s • f)) t = s • deriv j t) := by
    evt [e.diff l] with m'
    rw [slide_smul]
    exact (m'.hasDerivAt.const_smul s).deriv
  evrw [d] at b
  unfold s at b
  dominance only [b]

/-- For comparison to a well-behaved linear system. Its matrix should
match the actual one to infinitesimal error off tapes. The residual
in its equation for the shear is then infinitesimal compared with
tariff times the (padded) size of the shear. -/
lemma residual (L : ℋ (Node →L[ℝ] Node)) (bound : ordinary.Dom L 1)
    (gap : Ev (A.width p₀ = 1) → Cv (𝒟 (vec g) (z t) - L) 0) :
    ¬ ordinary.Dom (A.tariff p₀ * size) ‖deriv j t - L (j t)‖ := by
  by_cases h : Ev (A.width p₀ = 1)
  · have d : Ev (deriv j t - L (j t) = (𝒟 (vec g) (z t) - L) (j t)) := by
      evt [l, e.cost.clear h] with l off
      rw [(slide_off l off).deriv_eq, (slide_off l off).self_of_nhds, l.var.deriv]
      rfl
    evrw [d]
    dominance +defeq only [op (𝒟 (vec g) (z t) - L) (j t), cv_zero_iff.mp (gap h), e.one_le]
  have h' := Ev.not_iff.mpr h
  have := Stage.ladder'
  dominance +defeq only [e.cloud l h', (e.cost.cloudy h').1, e.width_pos, op L (j t), bound]

end Encounter

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysItinerary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysAtmosphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Null ray equations in compact momentum annuli

Use the algebraic coefficients
`V` (base velocity), `E` (momentum force as a functional of the metric derivative),
and `ξ` (full covector). They are smooth functions of `seed` (metric and
spatial momentum) on the temporal set and away from zero momentum. Thus we
have ordinary bounds and difference estimates for them and all derivatives on
compact sets (`Trim` keeps momentum in a compact annulus).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

namespace Scan
open StableAttractors.Extensions
open scoped Dominance EvRW VDom

open _root_.Filter Topology Cyl

def Node.ptL : Node →L[ℝ] X 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := Node.pt
    map_add' a b := by exact X.cons_add ..
    map_smul' r a := by exact X.cons_smul ..
  }

def Node.pL : Node →L[ℝ] X 3 :=
  (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)

abbrev Seed := Mat 4 × X 3
abbrev Meter := Mat 4 →L[ℝ] ℝ

/-! ## Algebra -/

namespace Seed

open Ray

def V (a : Seed) := clock a.1 0 a.2 • vel a.1 0 a.2

def square (v : X 4) : Meter :=
  LinearMap.toContinuousLinearMap {
    toFun b := b.bil v v
    map_add' := fun _ _ => Mat.add_bil ..
    map_smul' := fun _ _ => Mat.smul_bil ..
  }
def E (a : Seed) : Meter :=
  ((clock a.1 0 a.2)⁻¹ / 2) • square a.V

def ξ (a : Seed) := cov a.1 0 a.2

lemma E_apply (a : Seed) (b : Mat 4) :
    a.E b = (clock a.1 0 a.2)⁻¹ / 2 * b.bil a.V a.V := rfl

def Good (a : Seed) := Temporal a.1 ∧ a.2 ≠ 0

lemma square_reg : ContDiff ℝ (↑(⊤ : ℕ∞)) square := by
  rw [contDiff_clm_apply_iff]
  intro b
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact CAt.bil contDiffAt_const contDiffAt_id contDiffAt_id

variable {a : Seed}

lemma Good.rad (h : Good a) : 0 < radicand a.1 0 a.2 := (radicand_zero_pos h.1).mpr h.2

lemma clock_reg (h : Good a) : CAt ⊤ (fun x : Seed => clock x.1 0 x.2) a :=
  (Ray.clock_reg h.1 h.rad).comp a
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
lemma inv_clock_reg (h : Good a) : CAt ⊤ (fun x : Seed => (clock x.1 0 x.2)⁻¹) a :=
  (clock_reg h).inv (clock_pos h.1 h.rad).ne'

lemma V_reg (h : Good a) : CAt ⊤ V a :=
  (clock_reg h).smul <| (Ray.vel_reg h.1 h.rad).comp a
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma ξ_reg (h : Good a) : CAt ⊤ ξ a :=
  (Ray.cov_reg h.1 h.rad).comp a (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma E_reg (h : Good a) : CAt ⊤ E a :=
  ((inv_clock_reg h).div_const _).smul (square_reg.contDiffAt.comp a (V_reg h))

lemma Good.delta (h : Good a) (b : Mat 4) :
    delta a.1 0 a.2 b 0 = -a.E b := by
  rw [Ray.delta, E_apply, V, Mat.bil_smul_left, Mat.bil_smul_right]
  have p := clock_pos h.1 h.rad
  simp only [smul_eq_mul]
  field_simp
  ring

end Seed

def seed (g : GField) (x : Node) : Seed := (g x.pt, x.p)
def V (g : GField) (x : Node) := (seed g x).V
def ξ (g : GField) (x : Node) := (seed g x).ξ
def E (g : GField) (x : Node) := (seed g x).E
def force (g h : GField) (x : Node) : X 4 := fun i => E g x (𝒟 h x.pt (axis _ i))
def vec (g : GField) (x : Node) : Node := (1, Ray.rhs g 0 x.t x.z)

lemma force_dot (g h : GField) (x : Node) (w : X 4) :
    force g h x ⬝ᵥ w = E g x (𝒟 h x.pt w) := by
  rw [dotProduct_comm]
  symm
  conv_lhs => rw [← Axes.expansion w]
  simp only [map_sum, map_smul]
  rfl

lemma force_off {g h : GField} {x : Node} (off : h =ᶠ[𝓝 x.pt] 0) : force g h x = 0 := by
  unfold force
  rw [off.fderiv_eq, fderiv_zero]
  exact funext fun _ => map_zero _

lemma seed_reg {g : GField} {x : Node} {k : ℕ∞} (h : CAt k g x.pt) : CAt k (seed g) x :=
  (h.comp x Node.ptL.contDiff.contDiffAt).prodMk Node.pL.contDiff.contDiffAt

abbrev RayOK (g : GField) (x : Node) := Ray.Good g 0 x.t x.z

namespace RayOK

open Ray
variable {g : GField} {x : Node} (h : RayOK g x)
include h

lemma seed_ok : Seed.Good (seed g x) :=
  ⟨h.metric.temporal, h.snd_ne⟩
lemma seed_reg : CAt 2 (seed g) x := Scan.seed_reg h.metric.smooth

lemma ξ_reg : CAt 2 (ξ g) x := h.reg_momentum
lemma V_reg : CAt 2 (V g) x := ((Seed.V_reg h.seed_ok).lower le_top).comp x h.seed_reg
lemma E_reg : CAt 2 (E g) x := ((Seed.E_reg h.seed_ok).lower le_top).comp x h.seed_reg

lemma vec_reg : CAt 1 (vec g) x := contDiffAt_const.prodMk h.reg_rhs
lemma vec_pt : (vec g x).pt = V g x := h.base
lemma V_speed : V g x = X.cons 1 (speed (g x.pt) 0 x.p) :=
  clock_vel h.seed_ok.1 h.seed_ok.2
lemma V_time : V g x 0 = 1 := by rw [h.V_speed]; rfl

lemma V_null : (g x.pt).bil (V g x) (V g x) = 0 := by
  rw [← h.vec_pt]
  exact h.lightlike.1

lemma vec_p : (vec g x).p = X.tail (force g g x) := by
  change (Ray.rhs ..).2 = _
  rw [h.rhs_eq]
  funext i
  simp only [rhsJet, Pi.zero_apply, fderiv_zero, zero_apply]
  exact neg_eq_iff_eq_neg.mpr (h.seed_ok.delta _)

lemma Dξ (u : Node) :
    𝒟 (ξ g) x u = X.cons (force g g x ⬝ᵥ u.pt - X.tail (V g x) ⬝ᵥ u.p) u.p := by
  have d := fderiv_H (h.metric.of_le (by decide)) (h.mass.lower (by decide)) h.rad u.t u.z
  simp only [Pi.zero_apply, fderiv_zero, zero_apply] at d
  change 𝒟 (Function.uncurry (H g 0)) x u = delta (seed g x).1 0 (seed g x).2 _ _ + _ at d
  rw [h.seed_ok.delta] at d
  change 𝒟 (fun y => X.cons ((-Function.uncurry (H g 0)) y) (Node.pL y)) x u = _
  have m : DifferentiableAt ℝ (-Function.uncurry (H g 0)) x :=
    h.reg_H.neg.differentiableAt (by decide)
  rw [X.fderiv_cons m Node.pL.differentiableAt,
    fderiv_neg, Node.pL.fderiv]
  congr 1
  rw [neg_apply, d, force_dot, h.V_speed, X.tail_cons]
  rw [neg_add', neg_neg, sub_eq_add_neg]
  rfl

lemma constraint (u : Node) : 𝒟 (ξ g) x u ⬝ᵥ V g x = force g g x ⬝ᵥ u.pt := by
  rw [X.dot_tail, h.Dξ, X.cons_zero, X.tail_cons, h.V_time, mul_one, dotProduct_comm u.p]
  ring

lemma momentum : 𝒟 (ξ g) x (vec g x) = force g g x := by
  rw [h.Dξ, h.vec_pt, h.vec_p, X.dot_tail, h.V_time, mul_one]
  rw [dotProduct_comm (X.tail (V g x)), add_sub_cancel_right, X.cons_tail]

end RayOK

/-! ### Directional calculus -/

section

variable {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : G}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.arc {f : G → F} (hf : CAt 1 f x)
    {p : ℝ → G} {v : G} {t : ℝ} (d : HasDerivAt p v t) (e : p t = x) :
    HasDerivAt (fun t => f (p t)) (𝒟 f x v) t :=
  (hf.diff le_rfl).along_path d e

lemma exists_arc (x v : G) :
    ∃ p : ℝ → G, p 0 = x ∧ HasDerivAt p v 0 :=
  ⟨fun t => x + t • v, by simp, hasDerivAt_affine ..⟩

end

lemma Extensions.HasDerivAt.node_pt {p : ℝ → Node} {t : ℝ} {u : Node} (d : HasDerivAt p u t) :
    HasDerivAt (fun t => (p t).pt) u.pt t :=
  Node.ptL.hasFDerivAt.comp_hasDerivAt t d

lemma Extensions.HasDerivAt.node_p {p : ℝ → Node} {t : ℝ} {u : Node} (d : HasDerivAt p u t) :
    HasDerivAt (fun t => (p t).p) u.p t :=
  Node.pL.hasFDerivAt.comp_hasDerivAt t d

lemma CAt_slope {g : GField} {x : X 4} (h : CAt 2 g x) :
    CAt 1 (𝒟 g) x :=
  h.fderiv_right (by decide)

open Scan.Extensions

namespace RayOK
variable {g b : GField} {x : Node} (h : RayOK g x)
include h

lemma Dseed (u : Node) :
    𝒟 (seed g) x u = (𝒟 g x.pt u.pt, u.p) := by
  obtain ⟨p, e, d⟩ := exists_arc x u
  subst x
  exact ((h.seed_reg.lower (by decide)).arc d rfl).unique
    (((h.metric.smooth.lower (by decide)).arc d.node_pt rfl).prodMk d.node_p)

lemma force_reg (hb : CAt 2 b x.pt) : CAt 1 (force g b) x :=
  contDiffAt_pi.mpr fun _ =>
    (h.E_reg.lower (by decide)).clm_apply
      (((CAt_slope hb).comp x Node.ptL.contDiff.contDiffAt).clm_apply contDiffAt_const)

lemma Dforce (hb : CAt 2 b x.pt) (u : Node) (w : X 4) :
    𝒟 (force g b) x u ⬝ᵥ w =
      𝒟 (E g) x u (𝒟 b x.pt w) + E g x (𝒟 (𝒟 b) x.pt u.pt w) := by
  obtain ⟨p, e, d⟩ := exists_arc x u
  have dp := ((h.force_reg hb).arc d e).dotProd (hasDerivAt_const _ w)
  have dq := ((h.E_reg.lower (by decide)).arc d e).clm_apply <|
    ((CAt_slope hb).arc d.node_pt (congrArg _ e)).clm_apply (hasDerivAt_const _ w)
  simp only [force_dot, dotProduct_zero, add_zero] at dp
  simp only [e, map_zero, add_zero] at dq
  exact dp.unique dq

lemma tail_Dξ (u : Node) : X.tail (𝒟 (ξ g) x u) = u.p := by rw [h.Dξ, X.tail_cons]

lemma Dvec (u : Node) :
    (𝒟 (vec g) x u).pt = 𝒟 (V g) x u ∧
    (𝒟 (vec g) x u).p = X.tail (𝒟 (force g g) x u) := by
  obtain ⟨p, e, d⟩ := exists_arc x u
  subst x
  have dp := h.vec_reg.arc d rfl
  have ev : ∀ᶠ t in 𝓝 0, RayOK g (p t) := d.continuousAt.eventually h.eventually
  constructor
  · exact dp.node_pt.unique <|
      ((h.V_reg.lower (by decide)).arc d rfl).congr_of_eventuallyEq (ev.mono fun _ h => h.vec_pt)
  · exact dp.node_p.unique <|
      ((h.force_reg h.metric.smooth).arc d rfl).xtail.congr_of_eventuallyEq
        (ev.mono fun _ h => h.vec_p)

lemma mixed (u : Node) :
    𝒟 (𝒟 (ξ g)) x (vec g x) u + 𝒟 (ξ g) x (𝒟 (vec g) x u) =
      𝒟 (force g g) x u := by
  rw [(h.ξ_reg.isSymmSndFDerivAt (by simp)).eq]
  obtain ⟨p, e, d⟩ := exists_arc x u
  subst x
  have r : CAt 1 (𝒟 (ξ g)) (p 0) := h.ξ_reg.fderiv_right (by decide)
  exact ((r.arc d rfl).clm_apply (h.vec_reg.arc d rfl)).unique <|
    ((h.force_reg h.metric.smooth).arc d rfl).congr_of_eventuallyEq
      ((d.continuousAt.eventually h.eventually).mono fun _ h => RayOK.momentum h)

end RayOK

/-! ## Compact frequency annulus -/

open Ep
local notation "u1" => (1 : ℋ ℝ)

/-- Frequency comparable to one, by ordinary constants. -/
structure Trim (x : ℋ Node) : Prop where
  hi : ordinary.Dom x.freq 1
  lo : ordinary.Dom u1 x.freq

lemma Trim.unit {x : ℋ Node} (h : Ev (x.freq = 1)) : Trim x := by constructor <;> vdom [h]

lemma pfreq (x : ℋ Node) :
    ordinary.Dom x.freq ‖x.p‖ ∧ ordinary.Dom x.p x.freq := len_cmp

namespace Trim
variable {x y : ℋ Node} (h : Trim x)
include h
lemma p : ordinary.Dom x.p 1 := by vdom [pfreq x, h.hi]
lemma p_lo : ordinary.Dom u1 ‖x.p‖ := by vdom [pfreq x, h.lo]

lemma ok : Ev x.ok := by
  simp only [Node.ok_iff]
  vdom [h.p_lo]

lemma cv : ∃ v, Cv x.p v ∧ v ≠ 0 := by
  obtain ⟨v, hv⟩ := h.p.exists_cv
  refine ⟨v, hv, ?_⟩
  rintro rfl
  exact (cv_zero_iff.mp hv) h.p_lo

lemma near (hy : Cv (y.p - x.p) 0) : Trim y := by
  constructor <;> vdom [pfreq y, h.p, h.p_lo, cv_zero_iff.mp hy]

end Trim

/-- Compact seed bounds, pointwise. -/
structure Lit (g : ℋ GField) (x : ℋ Node) : Prop where
  temp : Ev (TemporalAt 2 g x.pt)
  compact : ∃ a, Cv (g x.pt) a ∧ Temporal a
  trim : Trim x

section
variable {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma op (L : ℋ (G →L[ℝ] F)) (x : ℋ G) :
    Ev (‖L x‖ ≤ ‖L‖ * ‖x‖) := Ev.all (L.le_opNorm x)

omit [NormedSpace ℝ G] [NormedSpace ℝ F] in
lemma both (x : ℋ G) (y : ℋ F) : Ev (‖(x, y)‖ = max ‖x‖ ‖y‖) := Ev.all (Prod.norm_def _)

end

lemma dot_test {n : ℕ} {z : ℋ (X n)} {r : ℋ ℝ} {P : Gauge}
    (h : ∀ w : X n, P.Dom (z ⬝ᵥ w) r) : P.Dom z r :=
  .pi fun i => by simpa using h (Pi.single i 1)

lemma node (x : ℋ Node) : Ev (‖x‖ = max ‖x.pt‖ ‖x.p‖) := by
  evt []
  rw [Prod.norm_def, Prod.norm_def x.2, Node.pt, Ray.event, X.norm_cons, max_assoc]

lemma node_sub (x y : ℋ Node) : Ev (‖x - y‖ = max ‖x.pt - y.pt‖ ‖x.p - y.p‖) := by
  have h := node (x - y)
  evt [h]
  rw [h, show (x - y).pt = _ from map_sub Node.ptL x y]
  rfl

lemma seeds (g : ℋ GField) (x : ℋ Node) (g' : ℋ GField) (y : ℋ Node) :
    Ev (‖seed g x - seed g' y‖ = max ‖g x.pt - g' y.pt‖ ‖x.p - y.p‖) :=
  both _ _

lemma tail (x : ℋ (X 4)) : Ev (‖X.tail x‖ ≤ ‖x‖) := Ev.all (X.norm_tail_le _)

lemma tails (x y : ℋ (X 4)) : Ev (‖X.tail x - X.tail y‖ ≤ ‖x - y‖) := by
  simp only [← X.tail_sub]
  apply tail

namespace Lit
open scoped Price
variable {g g' : ℋ GField} {x y : ℋ Node}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (h : Lit g x)
include h

lemma ok : Ev (RayOK g x) :=
  (h.temp.and h.trim.ok).mono fun ⟨t, o⟩ => Ray.good_null.mpr ⟨t, Node.ok_iff.mp o⟩

lemma cv : ∃ a, Cv (seed g x) a ∧ a.Good := by
  obtain ⟨a, c, t⟩ := h.compact
  obtain ⟨v, d, n⟩ := h.trim.cv
  exact ⟨(a, v), c.prodMk_nhds d, t, n⟩

lemma eval {f : Seed → F} (r : ∀ {a : Seed}, a.Good → CAt ⊤ f (a : Seed)) :
    ordinary.Dom (f (seed g x)) 1 := by
  obtain ⟨a, c, t⟩ := h.cv
  exact (c.post (r t).continuousAt).dom

lemma deriv {f : Seed → F} (r : ∀ {a : Seed}, a.Good → CAt ⊤ f (a : Seed)) :
    ordinary.Dom (𝒟 f (seed g x)) 1 :=
  h.eval (fun t => (r t).fderiv_right (by simp))

lemma lip (j : Lit g' y) {f : Seed → F} (r : ∀ {a : Seed}, a.Good → CAt ⊤ f (a : Seed)) :
    ordinary.Dom (f (seed g x) - f (seed g' y)) ‖seed g x - seed g' y‖ := by
  obtain ⟨_, cx, t⟩ := h.cv
  obtain ⟨_, cy, u⟩ := j.cv
  exact Kit.post_lip cy cx ((r u).lower le_top) (r t).continuousAt

lemma diff_eq (u : ℋ Node) {f : Seed → F} (r : ∀ {a : Seed}, a.Good → CAt ⊤ f (a : Seed)) :
    Ev (𝒟 (f ∘ seed g) x u =
      𝒟 f (seed g x) (𝒟 g x.pt u.pt, u.p)) := by
  evt [h.ok] with o
  rw [← o.Dseed, fderiv_comp _ ((r o.seed_ok).diff le_top) (o.seed_reg.diff (by decide))]
  rfl

lemma d_bd (u : ℋ Node) {f : Seed → F} (r : ∀ {a : Seed}, a.Good → CAt ⊤ f a) :
    ordinary.Dom (𝒟 (f ∘ seed g) x u) (‖𝒟 g x.pt u.pt‖ + ‖u.p‖) := by
  evrw [h.diff_eq u r]
  dominance +defeq only [h.deriv r, op (𝒟 f (seed g x)) (𝒟 g x.pt u.pt, u.p),
    both (𝒟 g x.pt u.pt) u.p]

lemma ξ_bd : ordinary.Dom (ξ g x) 1 := h.eval Seed.ξ_reg
lemma ξ_lip (j : Lit g' y) : ordinary.Dom (ξ g x - ξ g' y) ‖seed g x - seed g' y‖ :=
  h.lip j Seed.ξ_reg
lemma Dξ (u : ℋ Node) :
    ordinary.Dom (𝒟 (ξ g) x u) (‖𝒟 g x.pt u.pt‖ + ‖u.p‖) :=
  h.d_bd u Seed.ξ_reg

lemma V_bd : ordinary.Dom (V g x) 1 := h.eval Seed.V_reg
lemma V_lip (j : Lit g' y) : ordinary.Dom (V g x - V g' y) ‖seed g x - seed g' y‖ :=
  h.lip j Seed.V_reg
lemma DV (u : ℋ Node) :
    ordinary.Dom (𝒟 (V g) x u) (‖𝒟 g x.pt u.pt‖ + ‖u.p‖) :=
  h.d_bd u Seed.V_reg

lemma E_bd : ordinary.Dom (E g x) 1 := h.eval Seed.E_reg
lemma E_lip (j : Lit g' y) : ordinary.Dom (E g x - E g' y) ‖seed g x - seed g' y‖ :=
  h.lip j Seed.E_reg
lemma DE (u : ℋ Node) :
    ordinary.Dom (𝒟 (E g) x u) (‖𝒟 g x.pt u.pt‖ + ‖u.p‖) :=
  h.d_bd u Seed.E_reg

lemma load_dot (b : ℋ GField) (w : ℋ (X 4)) :
    ordinary.Dom (force g b x ⬝ᵥ w) ‖𝒟 b x.pt w‖ := by
  simp only [force_dot]
  exact (h.E_bd.clm_apply Gauge.Dom.self_norm).congr_right (Ev.all (one_mul _))

lemma force_bd (b : ℋ GField) :
    ordinary.Dom (force g b x) ‖𝒟 b x.pt‖ := by
  apply dot_test
  intro w
  dominance +defeq only [h.load_dot b w, op (𝒟 b x.pt) w]

lemma force_lip (j : Lit g' y) (b b' : ℋ GField) :
    ordinary.Dom (force g b x - force g' b' y)
      (‖𝒟 b x.pt - 𝒟 b' y.pt‖ + ‖seed g x - seed g' y‖ * ‖𝒟 b' y.pt‖) := by
  apply dot_test
  intro w
  simp only [sub_dotProduct, force_dot]
  have side (L : ℋ (X 4 →L[ℝ] Mat 4)) : ordinary.Dom (L w) ‖L‖ :=
    (Gauge.Dom.self_norm.clm_apply (.const w)).congr_right (Ev.all (mul_one _))
  have d := h.E_bd.clm_apply (side (𝒟 b x.pt - 𝒟 b' y.pt))
  have e := (h.E_lip j).clm_apply (side (𝒟 b' y.pt))
  simp only [sub_apply, map_sub] at d e
  refine ((d.add_max e).congr (.all (sub_add_sub_cancel ..))).mono ?_
  evt []
  price! only

lemma vec_pt : Ev ((vec g x).pt = V g x) := h.ok.mono fun o => o.vec_pt
lemma vec_p : Ev ((vec g x).p = X.tail (force g g x)) := h.ok.mono fun o => o.vec_p

lemma vec_bd : ordinary.Dom (vec g x) (1 + ‖𝒟 g x.pt‖) := by
  vdom [node (vec g x), h.vec_pt, h.vec_p, tail (force g g x), h.force_bd g, h.V_bd]

lemma vec_lip (j : Lit g' y) :
    ordinary.Dom (vec g x - vec g' y)
      (‖𝒟 g x.pt - 𝒟 g' y.pt‖ + ‖seed g x - seed g' y‖ * (1 + ‖𝒟 g' y.pt‖)) := by
  have e := node_sub (vec g x) (vec g' y)
  evrw [h.vec_pt, j.vec_pt, h.vec_p, j.vec_p] at e
  dominance only [e, h.V_lip j, h.force_lip j g g', tails (force g g x) (force g' g' y)]

/-- Isotropic difference estimate for a single metric. -/
lemma vec_spread (j : Lit g y) {G : Gauge} {c : ℋ ℝ}
    (d : ∀ z : ℋ (X 4), G.Drift 2 g z (fun _ => c) 1) (hc : G.Dom u1 c) :
    G.Dom (vec g x - vec g y) (c ^ 2 * ‖x - y‖) := by
  have val := drift_diff x.pt y.pt d (by decide)
  have first := drift_diff x.pt y.pt (fun z => ((d z).fderiv_iso le_rfl).drift) le_rfl
  have s : G.Dom (seed g x - seed g y) (c * ‖x - y‖) := by
    dominance +defeq only [node_sub x y, seeds g x g y, val, hc]
  dominance +defeq only [h.vec_lip j, first, node_sub x y, s, hc, (d y.pt).d1 (by decide)]

end Lit

/-! ### Station comparison bounds -/

variable [Epoch]

namespace Stage
variable [Stage] (R : Region)
local notation "s" => R.scene.g

lemma temp (p : ℋ (X 4)) : Ev (TemporalAt 2 s p) :=
  (regular R).choose_spec.mono fun h => (h p).1
lemma lit {x : ℋ Node} (t : Trim x) : Lit s x :=
  ⟨temp R _, Kit.Reg.compact (regular R) _, t⟩
lemma ds (p : ℋ (X 4)) : ordinary.Dom (𝒟 s p) 1 :=
  (drift R p).d1_one (by decide)

lemma vec_lip {x y : ℋ Node} (tx : Trim x) (ty : Trim y) :
    ordinary.Dom (vec s x - vec s y) ‖x - y‖ := by
  simpa only [one_pow, one_mul] using
    (lit R tx).vec_spread (lit R ty) (drift R) Gauge.Dom.refl

end Stage

/-! ## The carrier impulse

To remove the carrier force along rays, correct the full covector by subtracting
`ψ`. This uses a regularized inverse `gear` of the phase speed.

The gain in contracting against a null velocity lets us do better.
In a compact frequency annulus, let `U` be the carrier force, `k`
the phase covector. To leading order, in *any* direction,
`Dψ = gear • U ⊗ k` up to a power small error, even on directions
with vertical part as big as H^0.5. In particular:
* The correction and its vertical differential are uniformly small.
* On the ray vector field it cancels U.
* Near horizon generators, where k is transverse, it acts as the
  expected shear (for first variations of rays).
-/

lemma grain_pos [Cur] : 0 < grain := Real.rpow_pos_of_pos H.pos _

namespace Atmosphere
section
variable [Cur]

def gear (s : ℝ) := s / (s ^ 2 + grain ^ 2)
def gear' (s : ℝ) := ((s ^ 2 + grain ^ 2) - s * (2 * s)) / (s ^ 2 + grain ^ 2) ^ 2
lemma den (s : ℝ) : s ^ 2 + grain ^ 2 ≠ 0 := by have := grain_pos; positivity
lemma gear_reg (s : ℝ) : CAt ⊤ gear s :=
  contDiffAt_id.div ((contDiffAt_id.pow 2).add contDiffAt_const) (den s)
lemma gear_has (s : ℝ) : HasDerivAt gear (gear' s) s := by
  simpa [gear'] using!
    (hasDerivAt_id' s).div (((hasDerivAt_id' s).pow 2).add_const _) (den s)

variable (A : Atmosphere) (R : Region)

def speed (x : Node) := A.k x.pt ⬝ᵥ V R.sun x
def chip (x : Node) := E R.sun x (A.h x.pt)

def ψ (x : Node) : X 4 :=
  (gear (A.speed R x) * A.chip R x) • A.k x.pt

/-- Corrected full covector. -/
def tip (x : Node) := ξ R.sun x - A.ψ R x

/-- Corrected node. -/
def bend (x : Node) : Node := (x.t, x.x, X.tail (A.tip R x))

lemma ψ_off {x : Node} (off : A.h =ᶠ[𝓝 x.pt] 0) :
    A.ψ R =ᶠ[𝓝 x] 0 := by
  filter_upwards [Node.ptL.continuous.continuousAt.eventually off] with y e
  change A.h y.pt = 0 at e
  simp [ψ, chip, e]

lemma ψ_reg {x : Node} {n : ℕ∞} (t : TemporalAt n R.sun x.pt) (o : x.ok)
    (ch : CAt n A.h x.pt) (ck : CAt n A.k x.pt) :
    CAt n (A.ψ R) x := by
  have good : Seed.Good (seed R.sun x) := ⟨t.temporal, Node.ok_iff.mp o⟩
  have c0 := seed_reg t.smooth
  have v : CAt n (V R.sun) x := ((Seed.V_reg good).lower le_top).comp x c0
  have e : CAt n (E R.sun) x := ((Seed.E_reg good).lower le_top).comp x c0
  have p : CAt n Node.pt x := Node.ptL.contDiff.contDiffAt
  have ck' : CAt n (fun y => A.k y.pt) x := ck.comp x p
  have s : CAt n (A.speed R) x := contDiff_dot.contDiffAt.comp x (ck'.prodMk v)
  exact ((((gear_reg _).lower le_top).comp x s).mul (e.clm_apply (ch.comp x p))).smul ck'

def twitch (x u : Node) : ℝ :=
  𝒟 A.k x.pt u.pt ⬝ᵥ V R.sun x + A.k x.pt ⬝ᵥ 𝒟 (V R.sun) x u
def chipLow (x u : Node) : ℝ :=
  𝒟 (E R.sun) x u (A.h x.pt)

lemma Dψ {x : Node} (h : RayOK R.sun x) (ch : CAt 1 A.h x.pt) (ck : CAt 1 A.k x.pt) (u : Node) :
    let G := gear (A.speed R x)
    𝒟 (A.ψ R) x u - (G * (force R.sun A.h x ⬝ᵥ u.pt)) • A.k x.pt =
      (G * A.chip R x) • 𝒟 A.k x.pt u.pt +
      (gear' (A.speed R x) * A.twitch R x u * A.chip R x + G * A.chipLow R x u) • A.k x.pt := by
  dsimp only
  rw [force_dot, sub_eq_iff_eq_add, add_assoc, ← add_smul, add_assoc, ← mul_add]
  obtain ⟨p, e, d⟩ := exists_arc x u
  subst x
  have k := ck.arc d.node_pt rfl
  have o : (p 0).ok := Node.ok_iff.mpr h.snd_ne
  apply ((A.ψ_reg R (h.metric.of_le (by decide)) o ch ck).arc d rfl).unique
  exact (((gear_has _).comp 0 (k.dotProd ((h.V_reg.lower (by decide)).arc d rfl))).mul
    (((h.E_reg.lower (by decide)).arc d rfl).clm_apply (ch.arc d.node_pt rfl))).smul k

omit [Epoch] [Cur] in
lemma V_dil {a : ℝ} (ha : 0 < a) (g : GField) (x : Node) : V g (x.dil a) = V g x :=
  dil_velocity (g x.pt) ha x.p

lemma ψ_dil {a : ℝ} (ha : 0 < a) (x : Node) : A.ψ R (x.dil a) = a • A.ψ R x := by
  have e : A.chip R (x.dil a) = a * A.chip R x := by
    let f := fun v => (A.h x.pt).bil v v
    change (Ray.clock (R.sun x.pt) 0 (a • x.p))⁻¹ / 2 * f (V R.sun (x.dil a)) =
      a * ((Ray.clock (R.sun x.pt) 0 x.p)⁻¹ / 2 * f (V R.sun x))
    rw [Ray.clock_dil_null _ ha.le, V_dil ha, mul_inv, inv_inv]
    ring
  unfold ψ speed
  rw [e, V_dil ha, mul_left_comm, smul_smul]
  rfl

lemma tip_dil {a : ℝ} (ha : 0 < a) (x : Node) : A.tip R (x.dil a) = a • A.tip R x := by
  rw [tip, tip, ψ_dil _ _ ha, smul_sub]
  exact congrArg (· - _) (Ray.cov_dil_null (R.sun x.pt) ha.le x.p)

lemma bend_dil {a : ℝ} (ha : 0 < a) (x : Node) :
    A.bend R (x.dil a) = (A.bend R x).dil a := by
  rw [bend, tip_dil _ _ ha]
  rfl

lemma bend_p (x : Node) :
    (A.bend R x).p = x.p - X.tail (A.ψ R x) := by
  change X.tail (X.cons _ x.p - _) = _
  rw [X.tail_sub, X.tail_cons]

lemma bend_reg {x : Node} {n : ℕ∞} (h : CAt n (A.ψ R) x) : CAt n (A.bend R) x := by
  have eq : A.bend R = fun x => (x.t, x.x, x.p - X.tail (A.ψ R x)) :=
    funext fun x => Prod.ext rfl (Prod.ext rfl (A.bend_p R x))
  rw [eq]
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.sub h.xtail))

lemma Dbend {x : Node} (h : CAt 1 (A.ψ R) x) (u : Node) :
    (𝒟 (A.bend R) x u).pt = u.pt ∧
    (𝒟 (A.bend R) x u).p = u.p - X.tail (𝒟 (A.ψ R) x u) := by
  obtain ⟨p, e, d⟩ := exists_arc x u
  have b := (A.bend_reg R h).arc d e
  refine ⟨b.node_pt.unique d.node_pt, ?_⟩
  exact b.node_p.unique ((d.node_p.sub (h.arc d e).xtail).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => A.bend_p R _))

end

lemma gear_cost (s : ℋ ℝ) :
    K.g.Dom (gear s) (|s| + grain)⁻¹ ∧
    K.g.Dom (gear' s) ((|s| + grain)⁻¹ * (|s| + grain)⁻¹) := by
  unfold gear gear'
  constructor <;> dominance only [Ev.all grain_pos]

lemma gear_err (s : ℋ ℝ) :
    K.g.Dom (1 - gear s * s) (grain / (|s| + grain)) := by
  have e : ∀ [Cur], 1 - gear s * s = grain ^ 2 / (s ^ 2 + grain ^ 2) := by
    intro
    have h := den s
    unfold gear
    field_simp
    ring
  simp_rw [e]
  dominance only [Ev.all grain_pos]

end Atmosphere

/-! ### Differential of the carrier impulse -/

structure Frame (A : ℋ Atmosphere) (R : Region) (x : ℋ Node) : Prop
    extends Atmosphere.Good A x.pt R where
  trim : Trim x

open Atmosphere

lemma Good_lit {A : ℋ Atmosphere} {R : Region} {x : ℋ Node}
    (h : Atmosphere.Good A x.pt R) (t : Trim x) : Lit R.sun x :=
  ⟨h.sun.mono fun s => s.of_le le_top, h.compact, t⟩

namespace Atmosphere.Good
variable [Stage] {A : ℋ Atmosphere} {R : Region} {x : ℋ (X 4)} (h : Good A x R)
include h

lemma split : Ev (𝒟 R.sun x = 𝒟 R.scene.g x + 𝒟 (A.charge R) x + 𝒟 A.h x) := by
  evt [h.sun, Stage.temp R x, h.smooth 1 le_top] with t s ch
  have dg := t.smooth.diff le_top
  have ds := s.smooth.diff (by decide)
  rw [charge, fderiv_sub (dg.sub ds) (ch.diff le_rfl), fderiv_sub dg ds]
  abel

lemma slope : H.Bd 0.5 (𝒟 R.sun x) := by
  evrw [h.split]
  have := Stage.ladder'
  dominance +defeq only [Stage.ds R x, h.dq, h.deriv]

end Atmosphere.Good
namespace Frame
variable {A : ℋ Atmosphere} {R : Region} {x : ℋ Node} (h : Frame A R x)
include h

local notation "g" => R.sun
local notation "s" => R.scene.g
local notation "q" => A.charge R
local notation "U" => force g A.h x
local notation "v" => V g x
local notation "σ" => A.speed R x
local notation "k" => A.k x.pt
local notation "ψ₀" => A.ψ R

lemma lit : Lit g x := Good_lit h.toGood h.trim
lemma ok : Ev (RayOK g x) := h.lit.ok
lemma Vgain : Gain A x.pt v := h.gain v (by vdom [h.lit.V_bd]) (h.ok.mono fun o => o.V_null)

lemma read (b : ℋ (Mat 4)) : ordinary.Dom (E g x b) (b.bil v v) := by
  change ordinary.Dom ((Ray.clock _ _ _)⁻¹ / 2 * b.bil v v) _
  dominance +defeq only [h.lit.eval Seed.inv_clock_reg]

lemma chip_bd : K.g.Dom (A.chip R x) (H.val ^ (-1.19 : ℝ) * (|σ| + grain)) := by
  unfold chip speed
  vdom [h.read (A.h x.pt), h.Vgain.value]

lemma U_bd : K.g.Dom U (H.val ^ (0.5 : ℝ) * (|σ| + grain)) := by
  apply dot_test
  intro w
  simp only [force_dot, speed]
  dominance only [h.read (𝒟 A.h x.pt w), h.Vgain.deriv w]

lemma tangent (z : ℋ (X 4)) (hz : Ev (k ⬝ᵥ z = 0)) :
    K.g.Dom (gear σ * (U ⬝ᵥ z)) (H.val ^ (-0.38 : ℝ) * ‖z‖) := by
  simp only [force_dot, speed]
  dominance only [h.read (𝒟 A.h x.pt z), h.Vgain.tang z hz,
    (gear_cost (k ⬝ᵥ v)).1]

lemma prefactor : H.Bd (-1.19) (gear σ * A.chip R x) := by
  dominance only [h.chip_bd, (gear_cost σ).1]

lemma valueψ : H.Bd (-1.19) (ψ₀ x) := by
  unfold ψ
  vdom [h.prefactor, h.kbd]

lemma smoothψ : UCAt ⊤ ψ₀ x := by
  intro n _
  by_cases o : Ev (A.h =ᶠ[𝓝 x.pt] 0)
  · evt [o]
    exact contDiffAt_const.congr_of_eventuallyEq (A.ψ_off R o)
  evt [h.sun, h.trim.ok, h.smooth n le_top, (h.kder o).1 n le_top] with t tr ch ck
  exact A.ψ_reg R (t.of_le le_top) tr ch ck

lemma swap {z : ℋ (X 4)} (hz : H.Bd 0 z) :
    H.Bd (-0.38) ((gear σ * (U ⬝ᵥ z)) • k - (gear σ * (k ⬝ᵥ z)) • U) := by
  rw [Scale.bd_iff_dom]
  apply dot_test
  intro w
  let a : ℋ (X 4) := (k ⬝ᵥ w) • z - (k ⬝ᵥ z) • w
  have ab : H.Bd 0 a := by
    unfold a
    dominance only [dot_bd ordinary k w, dot_bd ordinary k z, hz, h.kbd]
  have ta : Ev (k ⬝ᵥ a = 0) := by
    evt []
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  have e : ∀ [Cur],
      ((gear σ * (U ⬝ᵥ z)) • k - (gear σ * (k ⬝ᵥ z)) • U) ⬝ᵥ w = gear σ * (U ⬝ᵥ a) := by
    intro
    simp only [a, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  simp only [e]
  dominance only [ab, h.tangent a ta]

lemma bend_reg : UCAt ⊤ (A.bend R) x :=
  fun n hn => (h.smoothψ n hn).mono fun r => A.bend_reg R r

lemma tip_reg : Ev (CAt 1 (A.tip R) x) := by
  evt [h.ok, h.smoothψ 1 le_top] with o r
  exact (o.ξ_reg.lower (by decide)).sub r

lemma tip_eq (u : ℋ Node) : Ev (𝒟 (A.tip R) x u = 𝒟 (ξ g) x u - 𝒟 ψ₀ x u) := by
  evt [h.ok, h.smoothψ 1 le_top] with o r
  rw [show A.tip R = ξ g - ψ₀ from rfl,
    fderiv_sub (o.ξ_reg.diff (by decide)) (r.diff le_rfl)]
  rfl

lemma bend_close : H.Bd (-1.19) (A.bend R x - x) := by
  have e : Ev ((A.bend R x).pt = x.pt ∧ (A.bend R x).p = x.p - X.tail (ψ₀ x)) :=
    Ev.all ⟨rfl, A.bend_p R x⟩
  vdom [node_sub (A.bend R x) x, e, h.valueψ, tail (ψ₀ x)]

lemma bend_trim : Trim (A.bend R x) := by
  apply h.trim.near
  rw [cv_zero_iff]
  vdom [h.bend_close, node_sub (A.bend R x) x]

variable [Stage] {u : ℋ Node}

lemma shear (up : H.Bd 0 u.pt) (um : H.Bd 0.5 u.p) :
    H.Bd (-0.1) (𝒟 ψ₀ x u - (gear σ * (k ⬝ᵥ u.pt)) • U) := by
  by_cases off : Ev (A.h =ᶠ[𝓝 x.pt] 0)
  · have e : Ev (𝒟 ψ₀ x u = 0 ∧ U = 0) := by
      evt [off]
      rw [(A.ψ_off R off).fderiv_eq, fderiv_zero]
      exact ⟨rfl, force_off off⟩
    vdom [e]
  obtain ⟨ck, dk⟩ := h.kder off
  have dk' : H.Bd 0.01 (𝒟 A.k x.pt u.pt) := by
    dominance +defeq only [dk, up, op (𝒟 A.k x.pt) u.pt]
  have du : H.Bd 0.5 (‖𝒟 g x.pt u.pt‖ + ‖u.p‖) := by
    dominance +defeq only [up, um, h.toGood.slope, op (𝒟 g x.pt) u.pt]
  have tw : H.Bd 0.5 (A.twitch R x u) := by
    unfold twitch
    dominance only [dot_bd ordinary (𝒟 A.k x.pt u.pt) v,
      dot_bd ordinary k (𝒟 (V g) x u),
      h.kbd, dk', h.lit.V_bd, h.lit.DV u, du]
  have low : H.Bd (-0.69) (A.chipLow R x u) := by
    unfold chipLow
    dominance +defeq only [h.lit.DE u, du, h.value, op (𝒟 (E g) x u) (A.h x.pt)]
  have drop : H.Bd (-0.1) (gear' σ * A.twitch R x u * A.chip R x + gear σ * A.chipLow R x u) := by
    dominance only [tw, low, gear_cost σ, h.chip_bd]
  have err : H.Bd (-0.1) (𝒟 ψ₀ x u - (gear σ * (U ⬝ᵥ u.pt)) • k) := by
    have e := (h.ok.and ((h.smooth 1 le_top).and (ck 1 le_top))).mono
      fun ⟨o, ch, ck⟩ => A.Dψ R o ch ck u
    dsimp only at e
    evrw [e]
    dominance only [h.prefactor, dk', drop, h.kbd]
  vdom [err, h.swap up]

lemma vec_large : H.Bd 0.5 (vec g x) := by
  dominance +defeq only [h.lit.vec_bd, h.toGood.slope]

lemma nearly_vertical (up : H.Bd (-3) u.pt) (um : H.Bd 0.5 u.p) :
    H.Bd (-0.1) (𝒟 ψ₀ x u) := by
  have t : H.Bd (-0.1) ((gear σ * (k ⬝ᵥ u.pt)) • U) := by
    dominance only [h.kbd, dot_bd ordinary k u.pt, h.U_bd, up, (gear_cost σ).1]
  vdom [h.shear (by vdom [up]) um, t]

lemma cancel : H.Bd (-0.05) (𝒟 ψ₀ x (vec g x) - U) := by
  have t := h.shear (u := vec g x)
    (by vdom [h.lit.vec_pt, h.lit.V_bd]) (by vdom [h.vec_large, node (vec g x)])
  evrw [h.lit.vec_pt] at t
  change H.Bd (-0.1) (_ - (gear σ * σ) • U) at t
  have e : H.Bd (-0.05) ((1 - gear σ * σ) • U) := by
    dominance only [gear_err σ, h.U_bd]
  simp only [sub_smul, one_smul] at e
  vdom [e, t]

lemma tiny_tip (d : H.Bd (-3) u) : H.Bd (-0.1) (𝒟 (A.tip R) x u) := by
  have up : H.Bd (-3) u.pt := by vdom [node u, d]
  have um : H.Bd (-3) u.p := by vdom [node u, d]
  evrw [h.tip_eq u]
  dominance +defeq only [h.lit.Dξ u, op (𝒟 g x.pt) u.pt, h.toGood.slope, up, um,
    h.nearly_vertical up (by vdom [um])]

/-! ### Comparison with station metric after momentum correction -/

omit [Stage] in
lemma seed_near : H.Bd (-0.03) (seed g x - seed s x) := by
  vdom [h.near, seeds g x s x]

lemma speed_near : H.Bd (-0.03) (v - V s x) := by
  vdom [h.seed_near, h.lit.V_lip (Stage.lit R h.trim)]

lemma tip_near : H.Bd (-0.03) (A.tip R x - ξ s x) := by
  unfold tip
  vdom [h.valueψ, h.seed_near, h.lit.ξ_lip (Stage.lit R h.trim)]

/-- Along an approximate ray vector, the tip derivative is essentially
the station force plus the charge force. -/
lemma tip_ray (d : H.Bd (-3) (u - vec g x)) :
    H.Bd (-0.03) (𝒟 (A.tip R) x u - force s s x - force g q x) := by
  have f : H.Bd (-0.03) (force g s x - force s s x) := by
    have a := h.lit.force_lip (Stage.lit R h.trim) s s
    simp only [sub_self, norm_zero, zero_add] at a
    dominance +defeq only [h.seed_near, a, Stage.ds R x.pt]
  have e : Ev (𝒟 (A.tip R) x (vec g x) =
      force g s x + force g q x + U - 𝒟 ψ₀ x (vec g x)) := by
    evrw [h.tip_eq (vec g x)]
    evt [h.ok, h.toGood.split] with o sp
    rw [o.momentum]
    unfold force
    rw [sp]
    funext
    simp
  have t := h.tiny_tip d
  simp only [map_sub] at t
  vdom [t, e, f, h.cancel]

lemma base_ray (d : H.Bd (-3) (u - vec g x)) :
    H.Bd (-0.03) (u.pt - V s x) := by
  vdom [d, h.speed_near, node_sub u (vec g x), h.lit.vec_pt]

lemma bare_force : ordinary.Dom (force s s x) 1 := by
  dominance +defeq only [(Stage.lit R h.trim).force_bd s, Stage.ds R x.pt]

local notation "err" => (H.val ^ (-0.029 : ℝ) + ‖𝒟 q x.pt‖)

lemma tip_error (d : H.Bd (-3) (u - vec g x)) :
    ordinary.Dom (𝒟 (A.tip R) x u - force s s x) err := by
  vdom! [h.tip_ray d, h.lit.force_bd q]

lemma tip_crude (d : H.Bd (-3) (u - vec g x)) :
    K.g.Dom (𝒟 (A.tip R) x u) shutter⁻¹ := by
  have := Stage.ladder'
  have low : K.Lo 0 shutter⁻¹ := by dominance only
  vdom! [h.tip_error d, h.bare_force, h.dq, low]

lemma tip_quiet_bd (d : H.Bd (-3) (u - vec g x)) (off : ¬ Ev (A.burst x.pt)) :
    ordinary.Dom (𝒟 (A.tip R) x u) 1 := by
  have := Stage.ladder'
  vdom! [h.bare_force, h.tip_error d, h.quiet off]

lemma tip_along (d : H.Bd (-3) (u - vec g x)) (w : ℋ (X 4)) (bw : K.Bd 0 w)
    (along : K.Bd 0 (𝒟 q x.pt w)) :
    K.Bd 0 (𝒟 (A.tip R) x u ⬝ᵥ w) := by
  have b : K.Bd 0 (𝒟 (A.tip R) x u - force g q x) := by
    vdom [h.tip_ray d, h.bare_force]
  have p : K.Bd 0 ((𝒟 (A.tip R) x u - force g q x) ⬝ᵥ w) := by
    dominance only [b, bw, dot_bd ordinary (𝒟 (A.tip R) x u - force g q x) w]
  simp only [sub_dotProduct] at p
  vdom! [p, h.lit.load_dot q w, along]

omit [Stage] in
lemma bend_jet (u : ℋ Node) :
    Ev ((𝒟 (A.bend R) x u).pt = u.pt ∧
        (𝒟 (A.bend R) x u).p = u.p - X.tail (𝒟 ψ₀ x u)) :=
  (h.smoothψ 1 le_top).mono fun r => A.Dbend R r u

lemma bend_ray (d : H.Bd (-3) (u - vec g x)) :
    ordinary.Dom (𝒟 (A.bend R) x u - vec s x) err := by
  have e : Ev ((𝒟 (A.bend R) x u).p = X.tail (𝒟 (A.tip R) x u)) := by
    evt [h.ok, h.tip_eq u, h.bend_jet u] with o t b
    rw [b.2, t, X.tail_sub, o.tail_Dξ]
  have l := Stage.lit R h.trim
  have p : ordinary.Dom ((𝒟 (A.bend R) x u).p - (vec s x).p) err := by
    vdom [e, l.vec_p, h.tip_error d, tails (𝒟 (A.tip R) x u) (force s s x)]
  vdom [p, h.bend_jet u, l.vec_pt, h.base_ray d, node_sub (𝒟 (A.bend R) x u) (vec s x)]

end Frame
end Scan

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

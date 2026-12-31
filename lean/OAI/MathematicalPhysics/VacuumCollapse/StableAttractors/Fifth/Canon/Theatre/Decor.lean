module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre.Calibration
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

/-!
# Geometry of the lit solution

We change both the gauge of the base and the phases to first order.
Here the analytic hypotheses and estimates on World are lifted to
exact relations and prices over the scene algebra (plotted families)
and over its dual numbers. In particular we supply the geometry used
by the abstract Engine both globally and localized to beam-ray segments.
This allows a second application of lineup calibration and solves the
engine with everything in the scene ring: in particular, plots only
required on the inputs (not on any mixed-slot solution or response).

* Paired sheets and infinitesimal chart relations. The scale link at
  each point (`jump`) is the dual-number extension of the point's
  nominal `rung`. We already have gauge laws in physical jets by
  `Patch`. We use scale homogeneity and extensionality at all points
  to obtain these exact laws in LF units.
* Phase and ray geometry. We have physical phase variations for both
  carriers and modulations by `Spectrum`; lift these to the scene.
  We get exact eikonal and transport in the scene-algebra dual
  numbers with canonical metric. The current rig uses these phases.
  Phase variation can be integrated into our slot calculus, with
  or without further scalar reset.
* Sharp low-variation budgets. Outlook prices on rays, usable with
  locally improved discrepancy rate r.
* Solution: actual dual base, current phases. Complete/separating as
  before. The required rough estimates and equations of mixed-slot
  data are at each physical point from calibration of dirty lineups
  and their velocities. We get the force engine response; all
  publication and sharp estimates will use this *one* solution.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre

set_option autoImplicit false

open scoped Accelerate Reckon.DualCache
set_option synthInstance.maxSize 512

open ER DualNumber
open Ring (inverse)
open Ep (K)

open Scale

open scoped EvRW Price Reckon

variable {ι : Type} {a b : ℝ}

/-! ## Dual numbers -/

section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

lemma still_one : still (1 : R) = 1 := rfl

lemma still_neg (x : R) : still (-x) = -still x := TrivSqZeroExt.inl_neg ..

lemma still_mul (x y : R) : still (x*y) = still x * still y := TrivSqZeroExt.inl_mul ..

lemma still_pow (x : R) (n : ℕ) : still (x^n) = still x ^ n := (TrivSqZeroExt.inl_pow ..).symm

lemma dual_unit {x : R[ε]} (h : IsUnit x.fst) : IsUnit x :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h

lemma still_unit {x : R} (h : IsUnit x) : IsUnit (still x) := dual_unit h

lemma still_inverse {x : R} (h : IsUnit x) : inverse (still x) = still (inverse x) :=
  (map_inv_unit (TrivSqZeroExt.inlHom R R) h).symm

lemma snd_prod (x : R) (y : R[ε]) : (still x * y).snd = x * y.snd := by
  rw [DualNumber.snd_mul]
  exact (congrArg _ (zero_mul y.fst)).trans (add_zero _)

variable {D : Diff (Fin 4) R} {E : Diff (Fin 4) S}
lemma still_const {x : R} (h : ∀ i, D i x = 0) (i) : D.onDual i (still x) = 0 :=
  TrivSqZeroExt.ext (h i) (D.zero i)

/-- Dual tangent extension of a rung. -/
def Rung.dual (h : Rung D E) : Rung D.onDual E.onDual where
  map := Beat.dMap h.map
  L := still h.L
  unit := still_unit h.unit
  const := still_const h.const
  diff i x := TrivSqZeroExt.ext (h.diff i x.fst)
    (by rw [snd_prod]; exact h.diff i x.snd)

variable [Algebra ℚ R] [Algebra ℚ S]
variable {W V : Worth R} {U : Worth S}

lemma still_pay {x : R} (h : W.pay a x) : (W.dual b).pay a (still x) := ⟨h, W.zero'⟩

lemma dual_inv_pay {x : R[ε]} (u : IsUnit x.fst)
    (h : (W.dual a).pay 0 x) (k : W.pay 0 (inverse x.fst)) :
    (W.dual a).pay 0 (inverse x) := by
  let := u.invertible
  let := TrivSqZeroExt.invertibleOfInvertibleFst x
  rw [Ring.inverse_invertible] at k ⊢
  exact ⟨k, ((k.mul h.2).mul k).neg.mono (by price)⟩

lemma pair_pay {x y : ι → R} (h : W.vec b x) (k : W.vec (b+a) y) :
    (W.dual a).vec b (pairVar x y) :=
  fun i => ⟨h i, k i⟩

lemma Pays.dual {f : R →+* S} (h : Pays f W U) (a : ℝ) :
    Pays (Beat.dMap f) (W.dual a) (U.dual a) :=
  fun _ _ g => ⟨h g.1, h g.2⟩

/-- To import a bill on a scaled field, budget for a multiplier to
cancel the scale. -/
lemma pull_bill {x y z v : R} (e : y = z * x) (h : W.pay a y)
    (k : W.pay b v) (u : z * v = 1) {c : ℝ} (g : b+a ≤ c) : W.pay c x := by
  have m := k.mul h
  rw [e, ← mul_assoc, mul_comm v z, u, one_mul] at m
  exact m.mono g

lemma pull_bill_vec {x y : ι → R} {z v : R} (e : y = z • x) (h : W.vec a y)
    (k : W.pay b v) (u : z * v = 1) {c : ℝ} (g : b+a ≤ c) : W.vec c x :=
  fun i => pull_bill (congrFun e i) (h i) k u g

namespace Wider

lemma dual (h : Wider V W) (e : a ≤ b) : Wider (V.dual b) (W.dual a) :=
  fun _ _ g => ⟨h g.1, h (g.2.mono (by price))⟩

lemma pay {x : R} (h : Wider V W) (k : W.pay a x) : V.pay a x := h k

lemma vec {x : ι → R} (h : Wider V W) (k : W.vec a x) : V.vec a x := fun i => h (k i)

end Wider

namespace Rung
variable (h : Rung D E)
lemma negative {x : R} {y : S} (e : h.map x = h.L * y) :
    h.link.rel (-1) x y :=
  .inr ⟨-1, by simp, by rw [e, ← mul_assoc, factor_mul, one_mul]⟩

/-- If targets equal, sources have same image. -/
lemma reflect {x u : R} {y v : S} (hx : h.link.rel a x y) (hu : h.link.rel a u v)
    (e : y = v) : h.map x = h.map u := by
  have k := hx.sub hu
  rw [e, sub_self] at k
  rw [← sub_eq_zero, ← RingHom.map_sub]
  rcases k with ⟨f, _⟩ | ⟨n, _, f⟩
  · rw [f, RingHom.map_zero]
  exact (Units.isUnit (h.unit.unit ^ n)).mul_right_eq_zero.mp f.symm

lemma snd {x : R[ε]} {y : S[ε]} (k : h.dual.link.rel a x y) :
    h.link.rel a x.snd y.snd := by
  rcases k with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  let f := Units.map (TrivSqZeroExt.inlHom S S).toMonoidHom
  have e : h.dual.unit.unit = f h.unit.unit := Units.ext rfl
  have g : h.dual.factor n = still (h.factor n) := by
    rw [factor, e, ← MonoidHom.map_zpow]; rfl
  rw [g, snd_prod]
  exact .inr ⟨_, rfl, rfl⟩

lemma snd_zero {x : R[ε]} {y : S[ε]} (k : h.dual.link.rel a x y) (e : y.snd = 0) :
    h.map x.snd = h.map 0 :=
  h.reflect (h.snd k) h.link.zero' e

end Rung

end Algebra

variable [Epoch] [Ladder] {T : Theatre .lit}
namespace Point
variable (p : T.Point)
/-- Evaluation of dual scene elements in jets at a point. -/
def te : T.R[ε] →+* DGerm := Beat.dMap p.ev
def jump : Rung T.D.onDual dualDiff := p.rung.dual

lemma pays_dual (h : T.d ≤ a) (b : ℝ) :
    Pays p.te (T.W.dual b) ((K.jetWorth a).dual b) :=
  (p.pays h).dual b
end Point

variable {x y : T.R[ε]}
lemma dual_ext (h : ∀ p : T.Point, p.te x = p.te y) : x = y :=
  TrivSqZeroExt.ext
    (ext fun p => congrArg TrivSqZeroExt.fst (h p))
    (ext fun p => congrArg TrivSqZeroExt.snd (h p))

lemma dual_pay (h : ∀ p : T.Point, (T.Wjet.dual b).pay a (p.te x)) :
    (T.W.dual b).pay a x :=
  ⟨fun p _ => (h p).1, fun p _ => (h p).2⟩

/-! ## Actual and canonical paired sheets

The variation part also changes differentiation units. Gauge
relations lift homogeneously, with chart vector of grade -1.
-/

def varBase (k : Packet .lit) := k.v.b
def trimBase (k : Packet .lit) := k.w.chart.trim k.u.b k.v.b

/-- Canonical paired base in physical jets. `Point.ba` is its actual (untrimmed) counterpart. -/
def Point.bc (p : T.Point) : Sheet DGerm :=
  Base.paired p.k.u.b (trimBase p.k) p.x

lemma budget_here {s : Set T.Point} {x : Sheet T.R} {d : ℝ}
    (h : ∀ p ∈ s, Sheet.Budget T.Wjet d a (vecMap p.ev x)) :
    x.Budget (cost s) d a :=
  ⟨fun i p hp => (h p hp).metric i, fun i p hp => (h p hp).aux i,
    fun p hp => (h p hp).lam, fun i p hp => (h p hp).f i⟩

lemma Sample.clean (r : T.Sample) : Clean r.k.u.b r.k.v.b r.k.w.chart :=
  r.lit.window.clean

/-- On moves of the lit theatre both bases and the window and sights
are fixed. To test dependence only on these variables it suffices to
keep them and arbitrarily replace the rest. -/
lemma ConstantPath.frozen {E : Type} {f : ℋ (Packet .lit → E)}
    (h : ∀ [Cur] (k l : Packet .lit), f k = f
      ⟨{ l.p with eye := k.p.eye }, { l.u with b := k.u.b }, ({ l.v with b := k.v.b }, k.w)⟩) :
    T.ConstantPath f := by
  intro q t ht
  have u : Ev ((q.path t).u.b = (q.path 1).u.b) := q.fixed t ht
  evt [u, q.help.1.fixed t ht, q.help.2 t ht, q.polar.same t ht] with eu ev ew es
  rw [h (q.path t) (q.path 1), eu, ev, ew, es.1]
  rfl

omit [Epoch] [Ladder] in
lemma zoom_pair {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (w : S) (x y : Sheet R) :
    zoom (still w) (vecMap (Beat.dMap f) (pairVar x y)) =
      pairVar (zoom w (vecMap f x)) (zoom w (vecMap f y)) := by
  funext i
  simp only [zoom_apply, ← still_pow, pairVar]
  refine TrivSqZeroExt.ext rfl ?_
  rw [snd_prod]
  rfl

section
variable {f : Packet .lit → Base} (m : T.Mild a (fun k => table (f k)))

/-- Add a base variation and put the pair in LF units. -/
def Mild.pair : Sheet T.R[ε] := pairVar T.lowBase (zoom T.Li m.takeR)

lemma Mild.good : m.pair.Good := Sheet.good_dual.mpr T.low_funded.toGood

lemma Mild.budget {s : Set T.Point}
    (h : ∀ p ∈ s, Sheet.Budget T.Wjet T.d b (Base.germ (f p.k) p.x)) :
    m.pair.snd.Budget (cost s) (T.d-T.e) b :=
  zoom_budget (budget_here h) ((wider s).pay T.Li_pay)

lemma Mild.zoom_pairLow (p : T.Point) :
    zoom p.jump.L (vecMap p.te m.pair) = Base.paired p.k.u.b (f p.k) p.x :=
  (zoom_pair ..).trans (congrArg₂ pairVar p.zoom_low (zoom_cancel _ p.L_inv m.takeR))

end

section
variable (T)

lemma var_table : T.Mild 0.001 (fun k => table (varBase k)) :=
  .of_fixed (fun p => (table_symm p.clean.sized p.x p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

lemma trim_table : T.Mild 0.002 (fun k => table (trimBase k)) :=
  .of_fixed (fun p => (table_symm p.clean.trim_sized p.x p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

/-- Actual paired base, to which we apply the dual equations. -/
def act := T.var_table.pair

/-- After trimming by the chart. -/
def can := T.trim_table.pair

lemma act_fst : T.act.fst = T.lowBase := rfl
lemma can_fst : T.can.fst = T.lowBase := rfl

lemma good_act : T.act.Good := T.var_table.good
lemma good_can : T.can.Good := T.trim_table.good

lemma can_metric :
    RepR T.can.snd.g (fun k => k.w.chart.metric k.u.b k.v.b) :=
  fun i => T.trim_table.repR (.g i)

variable {T}

namespace Point
variable (p : T.Point)

lemma zoom_act : zoom p.jump.L (vecMap p.te T.act) = p.ba := T.var_table.zoom_pairLow p

lemma zoom_can : zoom p.jump.L (vecMap p.te T.can) = p.bc := T.trim_table.zoom_pairLow p

lemma fields_act : p.jump.link.Fields T.act p.ba := by
  rw [← p.zoom_act]
  exact p.jump.fields T.good_act

lemma fields_can : p.jump.link.Fields T.can p.bc := by
  rw [← p.zoom_can]
  exact p.jump.fields T.good_can

end Point

/-- Transfer sharp bounds for the canonical metric variation to the
full base variation in the scene algebra over the same point set. -/
lemma can_budget {s : Set T.Point}
    (h : ∀ p ∈ s, K.Sym T.d a (p.k.w.chart.metric p.k.u.b p.k.v.b) p.x) :
    T.can.snd.Budget (cost s) (T.d-T.e) a :=
  T.trim_table.budget fun p hp => p.clean.trim_budget p.hx T.z_le (h p hp)

variable (T)

lemma act_funded (e : 0.001 ≤ a) :
    T.act.Funded (T.W.dual a) (T.d-T.e) :=
  Sheet.funded_dual.mpr ⟨T.sized.base,
    (T.var_table.budget fun p _ => p.clean.sized.budget p.hx T.z_le).mono e⟩

lemma can_funded (e : 0.004 ≤ a) :
    T.can.Funded (T.W.dual a) (T.d-T.e) :=
  Sheet.funded_dual.mpr ⟨T.sized.base, (can_budget fun p _ => p.lit.metric_sym p.hx).mono e⟩

/-! ## Vacuum residuals

After trimming we have exact vanishing in the variation component
of lam, f and C. On the actual base we have smallness for both
components of these quantities and also of F.
Lift from physical points by dual jump homogeneity.
-/

lemma zero_snd_vec (x : ι → T.R[ε]) (y : T.Point → ι → DGerm)
    (k : ∀ p : T.Point, p.jump.link.vec a x (y p)) (e : ∀ p, sndV (y p) = 0) :
    sndV x = 0 :=
  funext fun i => ext fun p => p.rung.snd_zero (k p i) (congrFun (e p) i)

lemma canonical :
    T.can.lam.snd = 0 ∧ sndV T.can.f = 0 ∧ sndV (T.can.C T.D.onDual) = 0 :=
  ⟨ext fun p => p.rung.snd_zero p.fields_can.lam (p.clean.canonical p.hx).1,
   T.zero_snd_vec _ _ (fun p => p.fields_can.f) (fun p => (p.clean.canonical p.hx).2.1),
   T.zero_snd_vec _ _ (fun p => p.fields_can.C) (fun p => (p.clean.canonical p.hx).2.2)⟩

end

omit [Epoch] [Ladder] in
lemma jet_wider (h : a ≤ b) : Wider (K.jetWorth (ι := Fin 4) b) (K.jetWorth a) :=
  fun _ _ g => JBd.cost g h

abbrev purse (T : Theatre .lit) := T.W.dual variationGap

namespace Point
variable (p : T.Point)

def wi := still (p.ev T.Li)

lemma wi_mul : p.wi * p.jump.L = 1 :=
  (still_mul ..).symm.trans (congrArg still p.ev_Li_mul)

lemma wi_pay (d c : ℝ) : ((K.jetWorth d).dual c).pay (-T.e) p.wi :=
  still_pay (p.ev_Li_pay d)

/-- Removing powers of L. -/
lemma import_residual {y : DGerm} (k : p.jump.link.rel a x y)
    (cheap : (dCost Ep.l).pay (-1.975 * Ep.b) y) (n : ℕ) (g : a = n := by norm_num) :
    (T.Wjet.dual variationGap).pay Engine.tolIn (p.te x) := by
  have c := ((jet_wider T.speeds.slow).dual le_rfl).pay cheap
  subst a
  refine pull_bill (p.jump.nat.mp k) c
    (pow_pay ((p.wi_pay ..).mono (b := 0) (by price [T.prices])) n)
    (by rw [mul_comm, ← mul_pow, p.wi_mul, one_pow]) ?_
  rw [mul_zero]
  price

end Point

lemma import_residual_vec {x : ι → T.R[ε]} {y : T.Point → ι → DGerm}
    (k : ∀ p : T.Point, p.jump.link.vec a x (y p))
    (c : ∀ p, (dCost Ep.l).vec (-1.975 * Ep.b) (y p))
    (n : ℕ) (g : a = n := by norm_num) :
    T.purse.vec Engine.tolIn x :=
  fun i => dual_pay fun p => p.import_residual (k p i) (c p i) n g

lemma residual (T : Theatre .lit) :
    T.purse.pay Engine.tolIn T.act.lam ∧
    T.purse.vec Engine.tolIn T.act.f ∧
    T.purse.vec Engine.tolIn (T.act.C T.D.onDual) ∧
    T.purse.vec Engine.tolIn (T.act.F T.D.onDual) :=
  ⟨dual_pay fun p => p.import_residual p.fields_act.lam (p.clean.actual p.hx).1 2,
   import_residual_vec (fun p => p.fields_act.f) (fun p => (p.clean.actual p.hx).2.1) 2,
   import_residual_vec (fun p => p.fields_act.C) (fun p => (p.clean.actual p.hx).2.2.1) 1,
   import_residual_vec (fun p => p.fields_act.F) (fun p => (p.clean.actual p.hx).2.2.2) 2⟩

/-! ## Metric scale factor

This is the factor that converts the packed (rescaled) metric back to
the physical metric; separate from LF versus physical units for
*differentiation*. In canonical gauge there is no variation of this factor.
-/

lemma scaled {m : T.R[ε]} {x : Sheet T.R[ε]} {y : T.Point → Sheet DGerm}
    (u : IsUnit m)
    (f : ∀ p : T.Point, p.jump.link.Fields x (y p))
    (g : ∀ (p : T.Point) i, dualDiff i (p.te m) = 2 * (y p).z i * p.te m) :
    x.Scaled T.D.onDual m (inverse m) := by
  refine ⟨Ring.mul_inverse_cancel _ u, fun i => dual_ext fun p => ?_⟩
  have k : p.jump.link.rel 0 m (p.te m) := p.jump.zero.mpr rfl
  have h := (f p).z i
  exact p.jump.reflect (k.diff i) (by reckon only [k, h]) (g p i)

section
open scoped Dominance
variable (T)
lemma m_mild : T.Mild 0 (fun k => k.u.b.s) :=
  .of_fixed (fun p => (p.clean.regular.s p.x p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

def m := T.m_mild.ofReal.take

lemma m_rep : Rep T.m (fun k x => k.u.b.s x) := T.m_mild.ofReal.rep
lemma m_pay : T.W.pay 0 T.m := T.m_mild.ofReal.pay

lemma m_quiet : Quiet T.m := by
  refine ⟨T.m_pay, fun q x hx t ht => ?_⟩
  apply (val_fine_iff (T.m_rep.val _) (T.m_rep.val _)).mpr
  have k : Ev ((q.path t).u.b = (q.path 1).u.b) := q.fixed t ht
  exact Fine.zero.congr (k.mono fun h => by dsimp [Move.pt, Move.sample]; rw [h, sub_self])

lemma m_unit : IsUnit T.m ∧ Quiet (inverse T.m) :=
  T.m_quiet.unit fun p => (T.m_rep.val p).lo_iff.mpr (by dominance only [p.clean.regular.units p.x p.hx])

lemma mVar_mild : T.Mild 0.001 (fun k => k.v.b.s) :=
  .of_fixed (fun p => (p.clean.sized.s p.x p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

def mActual : T.R[ε] := ⟨T.m, T.mVar_mild.ofReal.take⟩

lemma scaled_act : T.act.Scaled T.D.onDual T.mActual (inverse T.mActual) := by
  refine scaled (dual_unit T.m_unit.1) Point.fields_act (fun p i => ?_)
  exact (p.clean.scaled p.hx (.inl rfl)).1.grad i

lemma scaled_can :
    T.can.Scaled T.D.onDual (still T.m) (still (inverse T.m)) := by
  rw [← still_inverse T.m_unit.1]
  refine scaled (still_unit T.m_unit.1) Point.fields_can (fun p i => ?_)
  have e : p.te (still T.m) = Base.duoScale p.k.u.b (trimBase p.k) p.x := by
    refine TrivSqZeroExt.ext rfl ?_
    change p.ev 0 = K.jet p.x (fun _ => Complex.ofReal 0)
    simp only [RingHom.map_zero, Complex.ofReal_zero]
    exact HasJet.zero.eq.symm
  rw [e]
  exact (p.clean.scaled p.hx (.inr rfl)).1.grad i

end

/-! ## Chart -/

section
variable (T)

lemma v_mild : T.Mild 0.001 (fun k => k.w.chart.v) :=
  .of_fixed (fun p => (p.clean.chart.v p.x p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

lemma boost_mild : T.Mild 0.001 (fun k => k.w.chart.boost k.u.b k.v.b) :=
  .of_fixed (fun p => (p.clean.boost p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

def v : Four T.R := T.v_mild.takeR
def boost : T.R := T.boost_mild.ofReal.take

/-- Chart vector in LF units. -/
def chart : Four T.R := T.L • T.v

lemma v_rep : RepR T.v (fun k => k.w.chart.v) := T.v_mild.repR

lemma boost_rep : Rep T.boost (fun k x => k.w.chart.boost k.u.b k.v.b x) :=
  T.boost_mild.ofReal.rep

lemma chart_pay : T.W.vec 0.005 T.chart := (T.v_mild.payR.smul T.L_pay).mono (by price [T.prices])

lemma boost_pay : T.W.pay 0.005 T.boost := T.boost_mild.ofReal.pay.mono (by price)

namespace Point
variable {T} (p : T.Point)

def vec := Jr p.x p.k.w.chart.v
def scalar := Js p.x (p.k.w.chart.boost p.k.u.b p.k.v.b)

lemma chart_eq (i) : p.ev (T.chart i) = p.ev T.L * p.vec i :=
  RingHom.map_mul ..

lemma chart_scale : p.rung.link.vec (-1) T.chart p.vec :=
  fun i => p.rung.negative (p.chart_eq i)

lemma boost_scale : p.rung.link.rel 0 T.boost p.scalar :=
  p.rung.zero.mpr rfl

lemma fields_nom : p.rung.link.Fields T.lowBase (Base.germ p.k.u.b p.x) := by
  have h : zoom p.rung.L (vecMap p.ev T.lowBase) = Base.germ p.k.u.b p.x := p.zoom_low
  rw [← h]
  exact p.rung.fields T.low_funded.toGood

lemma repositions : p.ba.Repositions del p.bc p.vec p.scalar :=
  p.clean.repositions p.hx

end Point

/-- Lift that the canonical gauge is reached from the actual one by
infinitesimal chart action. -/
lemma repositions : T.act.Repositions T.D T.can T.chart T.boost := by
  refine ⟨T.can_fst.trans T.act_fst.symm, funext fun i => ext fun p => ?_, fun i => ext fun p => ?_⟩
  · have f : p.rung.link.Fields T.act.fst p.ba.fst := p.fields_nom
    have h := f.act p.chart_scale (by simpa only [neg_add_cancel] using p.boost_scale) f.metric i
    simp only [add_zero, neg_add_cancel] at h
    exact p.rung.reflect
      (p.rung.snd (p.fields_can.metric i))
      ((p.rung.snd (p.fields_act.metric i)).add h)
      (congrFun p.repositions.metric i)
  · have q : p.rung.link.rel 0 half half := by reckon
    have h := q.mul (p.boost_scale.diff i)
    simp only [zero_add] at h
    exact p.rung.reflect
      (p.rung.snd (p.fields_can.z i))
      ((p.rung.snd (p.fields_act.z i)).sub h)
      (p.repositions.scale i)

end

/-! ## Current phases

Carrier and modulation variations must be lifted in the same plotted
ring. For carrier, this is immediate from its definition; for
modulation, recover the label-phase derivative from the plotted
spatial frequency via the inverse ray coordinate change.
-/

def dPhi [Cur] (j : Bool) (k : Packet .lit) := Spectrum.dPhi k.p k.u k.v k.w j
def dBeta [Cur] (j : Bool) (k : Packet .lit) := Spectrum.dBeta k.p k.u k.v k.w j
def label [Cur] (j : Bool) (k : Packet .lit) := (readObs k.p k.u k.v k.w j).δY

/-- Lift the label variation through the inverse ray Jacobian. -/
def jacVar [Cur] (j : Bool) (k : Packet .lit) (x : X 4) : X 4 :=
  let s := k.p.eye j
  fderiv ℝ s.back (s.forward x) (label j k x, 0)

section
omit [Epoch] [Ladder]

lemma push_label (Y : X 4 →L[ℝ] X 3) (B : (X 3 × ℝ) →L[ℝ] X 4)
    (h : ∀ v, B (Y v, v 1) = v) (w : X 3) :
    Y (B (w, 0)) = w := by
  have inj : Function.Injective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.toLinearMap)
      (by simp [Module.finrank_prod, X])).mpr fun v => ⟨_, h v⟩
  exact congrArg Prod.fst (inj (h (B (w, 0))))

end

/-- Hypothesis to localize the estimates to points along the rays to `p`. -/
def Bound (p : T.Point) (r : ℝ) : Prop :=
  DiscBound T.e T.d p.k.p p.k.u p.k.v p.k.w p.x r

def metric (k : Packet .lit) := k.w.chart.metric k.u.b k.v.b

lemma Point.four (p : T.Point) : Bound p 4 := p.lit.disc_four p.hx

/-- Pointwise budgets on the canonical metric and label variations for beam `j`. -/
structure Cheap (p : T.Point) (a : ℝ) (j : Bool) : Prop where
  label : K.Sym T.d a (label j p.k) p.x
  metric : K.Sym T.d a (metric p.k) p.x

lemma Bound.seg {p : T.Point} {r : ℝ} (h : Bound p r) {j : Bool} {y : ℋ (X 4)}
    (hy : Sight.Seg (p.k.p.eye j) p.x y) :
    Cheap (p.pt hy.1) (r-T.e) j := by
  have e := (p.eye j).seg_atV hy
  have l := hy.2.mono And.right
  constructor
  · change K.Sym _ _ _ y
    evrw [← e]
    exact h.label j _ l
  · change K.Sym _ _ _ y
    evrw [← e]
    exact h.metric j _ l

lemma Bound.cheap {p : T.Point} {r : ℝ} (h : Bound p r) (j : Bool) :
    Cheap p (r-T.e) j :=
  h.seg (Sight.Seg.refl _ p.hx)

lemma Point.jacVar_modt (p : T.Point) (j : Bool) :
    K.Modt (jacVar j p.k p.x) := by
  have b := ((p.eye j).back_wander p.hx le_rfl).kfderiv.kval
  exact (b.clm_apply ((p.four.cheap j).label.kval.prodMk .zero)).modt

lemma Point.dBeta_eq (p : T.Point) (j : Bool) :
    Ev (p.k.p.freq j p.x ⬝ᵥ jacVar j p.k p.x = dBeta j p.k p.x) := by
  evt [p.valid.polar.dot_freq p.hx j (jacVar j p.k p.x), (p.eye j).back_fderiv p.hx] with e b
  rw [dotProduct_comm, e]
  exact congrArg _ (push_label _ _ b _)

section
variable (T)

lemma phi_mild (j : Bool) : T.Mild 0.09 (dPhi j) :=
  .of_fixed (fun p => (p.lit.channel p.hx j).phi)
    (.frozen fun _ _ => rfl)

lemma jacVar_fixed (j : Bool) : T.ConstantPath (jacVar j) :=
  .frozen fun _ _ => rfl

lemma beta_mild (j : Bool) : T.Mild 0.11 (dBeta j) where
  regular p := (p.lit.channel p.hx j).beta
  plot q x hx := by
    have h : K.Plot q.m (fun t => jacVar j (q.path t) x) :=
      (Plot.const ((q.pt 1 .one hx).jacVar_modt j)).congr fun t ht =>
        (T.jacVar_fixed j q t ht).mono fun e => congrFun e.symm x
    have g := q.polar.plot j x hx
    have w : K.Plot q.m (fun t => (q.path t).p.freq j x ⬝ᵥ jacVar j (q.path t) x) :=
      Plot.sum _ (f := fun i t => (q.path t).p.freq j x i * jacVar j (q.path t) x i)
        (fun i _ => (g.eval i).mul (h.eval i))
    exact w.congr fun t ht => (q.pt t ht hx).dBeta_eq j

/-- Lift of carrier-phase variation (without its large scalar). -/
def adjustment (j : Bool) := (T.phi_mild j).ofReal.take
/-- Lift of modulation variation (without L). -/
def chirp (j : Bool) := (T.beta_mild j).ofReal.take

lemma adjustment_rep (j : Bool) :
    Rep (T.adjustment j) (fun k x => dPhi j k x) := (T.phi_mild j).ofReal.rep
lemma chirp_rep (j : Bool) :
    Rep (T.chirp j) (fun k x => dBeta j k x) := (T.beta_mild j).ofReal.rep

lemma adjustment_pay (j : Bool) :
    T.W.pay 0.09 (T.adjustment j) := (T.phi_mild j).ofReal.pay
lemma chirp_pay (j : Bool) :
    T.W.pay 0.11 (T.chirp j) := (T.beta_mild j).ofReal.pay

end

/-- Physical gradient (not LF units). -/
def dx (u : T.R) : Four T.R := fun i => T.d0 i u

/-- Current carrier covectors. `ra` is the analogue for modulations. -/
def rp (T : Theatre .lit) (j : Bool) := pairVar (T.P j) (dx (T.adjustment j))
def ra (T : Theatre .lit) (j : Bool) := pairVar (T.A j) (dx (T.chirp j))

lemma curl_pair {v : Four T.R} (h : T.D.CurlFree v) (x : T.R) :
    T.D.onDual.CurlFree (pairVar v (dx x)) :=
  fun i j => TrivSqZeroExt.ext (h i j) (congrArg (T.Li * ·) (T.d0.swap i j x))

lemma dx_pay {s : Set T.Point} {x : T.R} (h : (cost s).pay a x) :
    (cost s).vec (a+T.d) (dx x) := fun i => slope0 s h i

lemma Mild.dx {f : ℋ (Track .lit ℝ)} (h : T.Mild a f) :
    RepR (dx h.ofReal.take) (fun k => grad4 (f k)) :=
  fun i => (h.ofReal.rep.pd i).congr fun p =>
    ((h.regular p).uc.diff le_top).mono (fun g => pd_clm i Complex.ofRealCLM g)

section
variable (T)
lemma dp_rep (j : Bool) :
    RepR (sndV (T.rp j)) (fun k => grad4 (dPhi j k)) :=
  (T.phi_mild j).dx

lemma da_rep (j : Bool) :
    RepR (sndV (T.ra j)) (fun k => grad4 (dBeta j k)) :=
  (T.beta_mild j).dx

lemma dp_pay (j : Bool) : T.W.vec 0.10 (sndV (T.rp j)) :=
  (dx_pay (T.adjustment_pay j)).mono (by price [T.prices])

lemma da_pay (j : Bool) : T.W.vec 0.12 (sndV (T.ra j)) :=
  (dx_pay (T.chirp_pay j)).mono (by price [T.prices])
end

/-! ## Current eikonal equations

We need null/orthogonal identities with respect to the **canonical**
base. These follow from the nominal ones along with their variation
equations from `Spectrum`; we only need them pointwise in value,
thanks to scene value extensionality.
-/

section
omit [Epoch] [Ladder]
variable {R : Type} [CommRing R]

open ER.Raw
variable (g : Ten R[ε]) (v w : Four R[ε])

lemma fst_dot : (v ⬝ᵥ w).fst = fstV v ⬝ᵥ fstV w := by
  simp only [dotProduct, TrivSqZeroExt.fst_sum]
  rfl

lemma snd_dot : (v ⬝ᵥ w).snd = fstV v ⬝ᵥ sndV w + sndV v ⬝ᵥ fstV w := by
  simp only [dotProduct, TrivSqZeroExt.snd_sum, snd_mul, Finset.sum_add_distrib]
  rfl

lemma fst_mv : fstV (mv g v) = mv (fstV g) (fstV v) :=
  funext fun _ => fst_dot ..

lemma snd_mv : sndV (mv g v) =
    mv (fstV g) (sndV v) + mv (sndV g) (fstV v) :=
  funext fun _ => snd_dot ..

variable [Algebra ℚ R] {x : Sheet R[ε]}

lemma fst_raise (h : x.Good) : fstV (mv x.u v) = mv x.fst.u (fstV v) := by
  rw [fst_mv, h.dual_u]; rfl

lemma snd_raise (h : x.Good) :
    sndV (mv x.u v) = mv x.fst.u (sndV v - mv x.snd.g (fstV (mv x.u v))) := by
  have e := congrArg sndV (h.inv.mv_mv v)
  rw [snd_mv] at e
  rw [← e, show x.snd.g = sndV x.g from rfl, add_sub_cancel_right]
  exact ((Sheet.good_dual.mp h).inv.symm.mv_mv _).symm

end

section
variable {p : T.Point} {v w : ι → T.R} {v' w' : ℋ (ι → ℝ)}

lemma ValR.sub (hv : ValR p v v') (hw : ValR p w w') :
    ValR p (v-w) (v'-w') :=
  fun i => ((hv i).sub (hw i)).congr (.all (Complex.ofReal_sub ..).symm)

lemma ValR.smul (hv : ValR p v v') {z : ℋ ℝ} {c : T.R}
    (hz : Val p c (Complex.ofReal z)) : ValR p (c • v) (z • v') :=
  fun i => (hz.mul (hv i)).congr (.all (Complex.ofReal_mul ..).symm)

end

/-- Current ray vector. -/
def arrow (T : Theatre .lit) (j : Bool) : Four T.R[ε] := Raw.mv T.can.u (T.rp j)

lemma fst_arrow (T : Theatre .lit) (j : Bool) : fstV (T.arrow j) = T.V j := by
  rw [arrow, fst_raise _ T.good_can]
  rfl

lemma fst_pairing (T : Theatre .lit) (v w : Four T.R[ε]) :
    (Raw.bil T.can.u v w).fst = Raw.bil T.ref.u (fstV v) (fstV w) := by
  rw [← Raw.dot_mv, fst_dot, fst_raise _ T.good_can, Raw.dot_mv]; rfl

section
lemma ValR.congr {p : T.Point} {v : ι → T.R} {v' w' : ℋ (ι → ℝ)}
    (h : ValR p v v') (e : Ev (v' = w')) : ValR p v w' :=
  fun i => (h i).congr (e.mono fun k => congrArg _ (congrFun k i))

namespace Point
variable (p : T.Point)

lemma g_val :
    ValR p T.ref.g (p.k.u.b.g p.x) :=
  T.reference.g.val p

lemma u_val :
    ValR p T.ref.u (invTen (p.k.u.b.g p.x)) :=
  T.reference.u_val p

lemma arrow_val (j : Bool) :
    ValR p (fstV (T.arrow j)) ((p.k.p.eye j).vec p.k.u.b p.x) := by
  rw [fst_arrow]
  exact V_val p j

lemma d_arrow_val (j : Bool) :
    ValR p (sndV (T.arrow j))
      (Spectrum.dVec p.k.p p.k.u p.k.v p.k.w j p.x) := by
  rw [arrow, snd_raise _ T.good_can]
  exact p.u_val.mv (((T.dp_rep j).val p).sub
    ((T.can_metric.val p).mv (p.arrow_val j)))

lemma flat_pairing (j : Bool)
    {v : Four T.R[ε]} {u w : ℋ (X 4)}
    (h : ValR p (fstV v) u) (k : ValR p (sndV v) w)
    (eqn : K.Negl (Spectrum.dVec p.k.p p.k.u p.k.v p.k.w j p.x ⬝ᵥ u +
      (p.k.p.eye j).vec p.k.u.b p.x ⬝ᵥ w)) :
    p.read (Raw.bil T.can.u v (T.rp j)).snd = p.read 0 := by
  rw [← Raw.dot_mv, snd_dot, dotProduct_comm, dotProduct_comm (sndV v)]
  exact ((((p.d_arrow_val j).dot h).add ((p.arrow_val j).dot k)).congr
    (.all (Complex.ofReal_add ..).symm)).read_zero eqn

end Point

variable (T)

lemma null_dual (j : Bool) : Raw.quad T.can.u (T.rp j) = 0 :=
  TrivSqZeroExt.ext ((T.fst_pairing ..).trans (T.null j))
    (value_ext fun p => p.flat_pairing j ((T.p_rep j).val p) ((T.dp_rep j).val p)
      (p.lit.channel p.hx j).eikonal)

lemma transport_dual (j : Bool) : Raw.bil T.can.u (T.ra j) (T.rp j) = 0 :=
  TrivSqZeroExt.ext ((T.fst_pairing ..).trans (T.orthogonal j))
    (value_ext fun p => p.flat_pairing j ((T.a_rep j).val p) ((T.da_rep j).val p)
      (p.lit.channel p.hx j).transport)

end

/-! ## Paired rig -/

section
variable (T)

/-- No new denominators: a frequency pairing is a unit if its nominal
part is; also costs of its inverse follow (`resonance_pay`). -/
lemma resonance {v w : Four T.R[ε]}
    (h : IsUnit (Raw.bil T.ref.u (fstV v) (fstV w))) :
    IsUnit (Raw.bil T.can.u v w) :=
  dual_unit ((T.fst_pairing v w).symm ▸ h)

omit [Epoch] [Ladder] in
lemma sq_still {R : Type} [CommRing R] {z : R} (h : z*z = -1) :
    still z * still z = -1 := by
  rw [← still_mul, h, still_neg, still_one]

/-- Rig for the current phases, on the canonical base. -/
def current : Rig T.D.onDual where
  base := T.can
  P := T.rp
  a := T.ra
  h := still T.ratio
  i := still T.i
  I j := still (T.I j)
  P_closed j := curl_pair (T.rig.P_closed j) _
  a_closed j := curl_pair (T.rig.a_closed j) _
  const_h := still_const T.rig.const_h
  const_i := still_const T.rig.const_i
  const_I j := still_const (T.rig.const_I j)
  i_sq := sq_still T.rig.i_sq
  I_sq j := sq_still (T.rig.I_sq j)
  unit_h := still_unit T.rig.unit_h
  good := T.good_can
  cross j := T.resonance (T.cross_unit j).1
  self j := T.resonance (T.self_unit j).1
  across j := T.resonance (T.across_unit j).1

lemma inv_ratio : inverse T.current.h = still (inverse T.ratio) :=
  still_inverse T.ratio_unit

/- Rough budgets in current units allow an extra variation expense z. -/

variable {z : ℝ} (hz : 0.2 ≤ z)
include hz

lemma rp_pay (j : Bool) : (T.W.dual z).vec 0 (T.rp j) :=
  pair_pay (T.sized.P j) ((T.dp_pay j).mono (by price))
lemma ra_pay (j : Bool) : (T.W.dual z).vec 0 (T.ra j) :=
  pair_pay (T.sized.a j) ((T.da_pay j).mono (by price))

lemma resonance_pay {v w : Four T.R[ε]}
    (hv : (T.W.dual z).vec 0 v) (hw : (T.W.dual z).vec 0 w)
    (h : IsUnit (Raw.bil T.ref.u (fstV v) (fstV w)) ∧
      Quiet (inverse (Raw.bil T.ref.u (fstV v) (fstV w)))) :
    (T.W.dual z).pay 0 (inverse (Raw.bil T.can.u v w)) := by
  apply dual_inv_pay
  · rw [T.fst_pairing]; exact h.1
  · have hu : (T.W.dual z).vec 0 T.can.u := (T.can_funded (by price)).u
    reckon
  · rw [T.fst_pairing]; exact h.2.pay

lemma sized_current : T.current.Sized T.e T.d (T.W.dual z) where
  base := T.can_funded (by price)
  P := T.rp_pay hz
  a := T.ra_pay hz
  i := still_pay T.sized.i
  I j := still_pay (T.sized.I j)
  h := still_pay T.sized.h
  inv_h := by rw [T.inv_ratio]; exact still_pay T.sized.inv_h
  cross j := T.resonance_pay hz (T.rp_pay hz _) (T.rp_pay hz _) (T.cross_unit j)
  self j := T.resonance_pay hz (T.ra_pay hz _) (T.ra_pay hz _) (T.self_unit j)
  across j := T.resonance_pay hz (T.ra_pay hz _) (T.rp_pay hz _) (T.across_unit j)
  null j := pay_zero (T.null_dual j)
  ortho j := pay_zero (T.transport_dual j)

omit hz in
lemma stage_current : T.current.Stage (T.W.dual 4) T.e T.d T.act where
  nonneg := T.stage.nonneg
  lt := T.stage.lt
  hi := T.stage.hi
  slope := T.global.slope.dual 4
  sized := T.sized_current (by price)
  funded := T.act_funded (by price)
  close := by
    refine inv_gap (T.act_funded (by price)) (T.can_funded (by price)) ?_
    intro i
    have h := ((T.act_funded le_rfl).metric i).2
    have k := ((T.can_funded le_rfl).metric i).2
    refine ⟨?_, (h.mono (by price)).sub (k.mono (by price))⟩
    change T.W.pay _ (T.act.fst.g i - T.can.fst.g i)
    rw [act_fst, can_fst, sub_self]
    exact .zero

end

/-! ## Frame

The reference screen is for the nominal geometry; as with the
eikonal equation we lift its identities exactly. The same frame
serves both slots with the same beam; use the fast-slot representative.
-/

def frame (j : Bool) (k : Packet .lit) := (k.w.row (j, true)).frame

section
lemma Sample.pol (r : T.Sample) (j : Bool) :
    PolFrame.Ok (frame j r.k) r.k.u.b (r.k.p.eye j) :=
  (r.lit.window.row (j, true)).pol

variable (T)

lemma n_mild (j : Bool) : T.Mild 0 (fun k => (frame j k).n) :=
  .of_fixed (fun p => ((p.pol j).n_reg p.x p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

lemma axes_mild (j : Bool) : T.Mild 0 (fun k => (frame j k).e) :=
  .of_fixed (fun p => ((p.pol j).axes_reg p.x p.hx).kcost T.z_le)
    (.frozen fun _ _ => rfl)

def n (j : Bool) : Four T.R := (T.n_mild j).takeR
def axis (j : Bool) (u : Fin 2) : Four T.R := ((T.axes_mild j).apply u).takeR

lemma n_rep (j : Bool) : RepR (T.n j) (fun k => (frame j k).n) := (T.n_mild j).repR

lemma axis_rep (j : Bool) (i : Fin 2) :
    RepR (T.axis j i) (fun k x => (frame j k).e x i) := ((T.axes_mild j).apply i).repR

lemma axis_pay (j : Bool) (i : Fin 2) : T.W.vec 0 (T.axis j i) := ((T.axes_mild j).apply i).payR

lemma n_norm (j : Bool) : T.P j ⬝ᵥ T.n j = 1 :=
  value_ext fun p => Val.read_eq (((T.p_rep j).val p).dot ((T.n_rep j).val p))
    (Val.one.congr (.all (Complex.ofReal_one).symm))
    ((p.pol j).norm p.x p.hx)

lemma n_null (j : Bool) : Raw.quad T.ref.g (T.n j) = 0 :=
  value_ext fun p => (p.g_val.bil ((T.n_rep j).val p) ((T.n_rep j).val p)).read_zero
    ((p.pol j).null p.x p.hx)

lemma transverse (j : Bool) (i) : Raw.bil T.ref.g (T.axis j i) (T.n j) = 0 :=
  value_ext fun p => (p.g_val.bil ((T.axis_rep j i).val p) ((T.n_rep j).val p)).read_zero
    ((p.pol j).ortho' p.x p.hx i)

lemma screen (j : Bool) : Raw.Screen T.ref.g (T.P j) (T.axis j) where
  ker i := value_ext fun p =>
    (((T.p_rep j).val p).dot ((T.axis_rep j i).val p)).read_zero
      ((p.pol j).ortho p.x p.hx i)
  ortho i k := value_ext fun p => by
    refine Val.read_eq (p.g_val.bil ((T.axis_rep j i).val p) ((T.axis_rep j k).val p))
      ?_ ((p.pol j).frame p.x p.hx i k)
    split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
    · exact Val.one
    · exact Val.zero

end

/-! ## Ray costs and localized discrepancy

Improved bounds for label/metric variations are used via Outlooks
(geometry and pricing ledgers) for the *same* current Rig as before.
We lift such estimates to local ledgers, separately along each beam
to give closure under that beam's trace and transport. We supply
both a coarse global Outlook and local Outlooks at discrepancy rate r
(using estimates on segments ending at the observation point).
-/

/-- Variation of normalized carrier covector (see `N_tilt`). -/
def tilt (T : Theatre .lit) (j : Bool) : Four T.R :=
  sndV (T.rp j) - (sndV (T.rp j) ⬝ᵥ T.n j) • T.P j

def tiltField [Cur] (j : Bool) (k : Packet .lit) := Spectrum.dN k.p k.u k.v k.w j

lemma Cheap.direction {p : T.Point} {j : Bool} (h : Cheap p a j) :
    K.Sym T.d (a+T.d) (tiltField j p.k) p.x ∧ K.Sym T.d a (dBeta j p.k) p.x :=
  p.lit.direction p.hx j h.metric h.label

lemma tilt_rep (j : Bool) : RepR (T.tilt j) (tiltField j) := by
  intro i
  refine upgrade_rep (fun p => toC ((p.four.cheap j).direction.1.apply i)) (fun p => ?_)
  have h := (T.dp_rep j).val p
  exact h.sub (((T.p_rep j).val p).smul (h.dot ((T.n_rep j).val p))) i

/-- Ledger domains for the two beams (`some`); `none` plays the role
of the observation site. -/
abbrev Zones (T : Theatre .lit) := Option Bool → Set T.Point

structure Coverage (s : T.Zones) (r : ℝ) : Prop where
  floor : -0.65 ≤ r
  ceiling : r ≤ 4
  center (j) : s none ⊆ s (some j)
  rays (j) : RayClosed (s (some j)) j
  cheap (j) : ∀ p ∈ s (some j), Cheap p (r-T.e) j

lemma all (T : Theatre .lit) : Coverage (T := T) (fun _ => Set.univ) 4 where
  floor := by price
  ceiling := le_rfl
  center _ := fun _ _ => trivial
  rays _ := fun _ _ _ _ => trivial
  cheap j p _ := p.four.cheap j

/-- Local outlook zone sets: observation point only, or segment along one ray. -/
def localize (p : T.Point) : T.Zones
  | none => {p}
  | some j => {q | ∃ (y : ℋ (X 4)) (hy : Sight.Seg (p.k.p.eye j) p.x y), q = p.pt hy.1}

lemma Bound.coverage {p : T.Point} {r : ℝ} (h : Bound p r) (hr : r ≤ 4) :
    Coverage (localize p) r where
  floor := h.floor
  ceiling := hr
  center j _ e := ⟨_, Sight.Seg.refl _ p.hx, e⟩
  rays _ := by
    rintro _ ⟨y, hy, rfl⟩ z hz
    exact ⟨_, hy.trans hz, rfl⟩
  cheap _ := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.seg hy

section
omit [Epoch] [Ladder]
variable {R : Type} [CommRing R]

/-- Infinitesimal scalar rescaling, like a first-order exponential. -/
def bump (x : R) : R[ε] := ⟨1, x⟩

lemma bump_zero : bump (0 : R) = 1 := rfl

lemma bump_add (x y : R) : bump (x+y) = bump x * bump y :=
  TrivSqZeroExt.ext (one_mul _).symm (by
    rw [snd_mul]
    change x+y = 1*y + x*1
    rw [one_mul, mul_one, add_comm])

lemma bump_sum (s : Finset ι) (x : ι → R) :
    ∏ i ∈ s, bump (x i) = bump (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bump_zero]
  | @insert i s h ih => rw [Finset.prod_insert h, ih, Finset.sum_insert h, bump_add]

lemma bump_cancel (x : R) : bump x * bump (-x) = 1 := by
  rw [← bump_add, add_neg_cancel, bump_zero]

lemma bump_fst (x : R) (v : ι → R[ε]) :
    fstV (bump x • v) = fstV v := funext fun _ => one_mul _

lemma bump_inverse (x : R) : inverse (bump x) = bump (-x) :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (dual_unit isUnit_one)) (bump_cancel _)

lemma restore (x : R) (v : R[ε]) : (bump x * v).snd = v.snd + x*v.fst := by
  rw [snd_mul]
  exact congrArg (· + x*v.fst) (one_mul _)

lemma restore_vec (x : R) (v : ι → R[ε]) :
    sndV (bump x • v) = sndV v + x • fstV v := funext fun _ => restore _ _

variable [Algebra ℚ R] {W : Worth R}

lemma bump_pay {z : R} (h : W.pay b z) (ha : 0 ≤ a) {c : ℝ} (hb : b ≤ a + c) :
    (W.dual c).pay a (bump z) :=
  ⟨(show W.pay 0 1 from by reckon).mono ha, h.mono hb⟩
end

def bills (s : T.Zones) := fun loc => cost (s loc)

def view (s : T.Zones) (r : ℝ) : Outlook T.D :=
  ⟨T.current, T.n, r, bills s, T.trace⟩

section
variable (s : T.Zones) (r : ℝ)

lemma view_along : (view s r).along = T.travel := rfl

lemma view_k (j : Bool) :
    (view s r).k j = bump (sndV (T.rp j) ⬝ᵥ T.n j) := by
  change T.rp j ⬝ᵥ vecMap still (T.n j) = _
  refine TrivSqZeroExt.ext ((fst_dot ..).trans (T.n_norm j)) ?_
  rw [snd_dot, show sndV (vecMap still (T.n j)) = 0 from rfl, dotProduct_zero, zero_add]
  rfl

lemma N_tilt (j : Bool) : sndV ((view s r).N j) = T.tilt j := by
  rw [Outlook.N, view_k, bump_inverse, restore_vec, neg_smul, ← sub_eq_add_neg]
  rfl

namespace Coverage
variable {s r} (h : Coverage s r)
include h

lemma chirp (j) : (bills s (some j)).pay (r-T.e) (T.chirp j) :=
  fun p hp => ((T.chirp_rep j) p).jBd_iff.mpr (toC (h.cheap j p hp).direction.2)

lemma tilt (j) : (bills s (some j)).vec (r-T.e+T.d) (T.tilt j) :=
  (tilt_rep j).pay_local fun p hp => (h.cheap j p hp).direction.1

lemma base (loc) : T.can.snd.Budget (bills s loc) (T.d-T.e) (r-T.e) :=
  can_budget (fun p hp => by
    cases loc with
    | none => exact (h.cheap false p (h.center false hp)).metric
    | some j => exact (h.cheap j p hp).metric)

theorem ok : (view s r).Ok T.e T.d where
  floor := h.floor
  ceiling := h.ceiling
  budget _ := deluxe _
  localize j _ _ k p hp := k p (h.center j hp)
  trace j := trace_pay j (h.rays j)
  along j _ _ := by
    rw [view_along]
    exact return_pay j (h.rays j)
  k_fst j := by rw [view_k]; rfl
  null := T.null_dual
  ortho := T.transport_dual
  i_snd := rfl
  coarse loc := ((wider (s loc)).dual le_rfl).sized (T.sized_current (le_max_right ..))
  n loc j := (wider (s loc)).vec (T.n_mild j).payR
  base loc := (wider (s loc)).funded T.low_funded
  Dg _ i := T.reference.g.pay_z i fun p => p.ok.g p.x p.hx
  DP _ i j := (T.p_rep j).pay_z i fun p => (p.eye j).cov_sym p.hx
  Dn _ i j := (T.n_rep j).pay_z i fun p => (p.pol j).n_reg p.x p.hx
  dBase := h.base
  dN j := by rw [N_tilt]; exact h.tilt j
  da j := dx_pay (h.chirp j)

end Coverage

end

/-! ## Integrating the dual phase

There are two versions. For calibrating solutions we integrate the
phase variation, also restoring scalar reset per slot. For publication
we integrate without reset. “Phase variation” here includes i: it
is a variation of a log oscillation multiplier. Thus contributions
add, and in the top slot the carrier parts cancel leaving `wash`.
-/

section
omit [Epoch] [Ladder]
variable {R : Type} [CommRing R]

lemma still_pair (x : R) (v w : ι → R) :
    still x • pairVar v w = pairVar (x • v) (x • w) :=
  funext fun i => TrivSqZeroExt.ext rfl (snd_prod x (pairVar v w i))

lemma still_smul_snd (x : R) (v : ι → R[ε]) :
    sndV (still x • v) = x • sndV v := funext fun i => snd_prod x (v i)

lemma still_prod (s : Finset ι) (x : ι → R) :
    ∏ i ∈ s, still (x i) = still (∏ i ∈ s, x i) :=
  (map_prod (TrivSqZeroExt.inlHom R R) x s).symm

lemma phase_bump {D : Diff (Fin 4) R} {i : Fin 4} {y z : R} {w : R[ε]}
    (h : D i y = w.fst * y) (k : D i z = w.snd) :
    D.onDual i (still y * bump z) = w * (still y * bump z) := by
  have f : (still y * bump z).fst = y := mul_one _
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul]
    change D i (still y * bump z).fst = _
    rw [f, h]
  · rw [snd_mul]
    change D i (still y * bump z).snd = _
    rw [f, snd_prod, show (bump z).snd = z from rfl, D.mul, h, k]
    ring

end

/-- Modulation phase variation on a fast slot. -/
def rain (T : Theatre .lit) (a : Bool) := T.L * T.i * T.chirp a

def mist (T : Theatre .lit) (j : Slot) := if j.2 then T.rain j.1 else 0

/-- Complete phase variation of a slot. -/
def tint (T : Theatre .lit) (j : Slot) :=
  T.mist j + T.L * T.kappa j * T.adjustment j.1

lemma reset_mild (T : Theatre .lit) : T.Mild 1.06 (fun k _ => k.w.reset) :=
  .of_fixed (fun p => .kconst p.lit.window.reset)
    (.frozen fun _ _ => rfl)

def reset (T : Theatre .lit) := T.reset_mild.ofReal.take

/-- Reset included; total log multiplier variation of a slot. -/
def shade (T : Theatre .lit) (j : Slot) := T.tint j + T.reset

/-- Complete top phase variation (without scalar reset). -/
def wash (T : Theatre .lit) := ∑ a, T.rain a

section
variable (T)

lemma tint_sum : ∑ j, T.tint j = T.wash := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [tint, mist, kappa, Rig.imag]

lemma shade_sum : ∑ j, T.shade j = T.wash + 4 * T.reset := by
  simp [shade, Finset.sum_add_distrib, tint_sum]

lemma current_imag (j : Slot) : T.current.imag j = still (T.rig.imag j) := by
  unfold Rig.imag
  split
  · rfl
  · exact (still_neg (T.I j.1)).symm

lemma kappa_spec (j : Slot) :
    T.W.pay (1-T.e) (T.kappa j) ∧ IsUnit (T.kappa j) ∧ ∀ i, T.D i (T.kappa j) = 0 :=
  (T.stage.tones j).2

lemma current_k (j : Slot) :
    inverse T.current.h * T.current.imag j = still (T.kappa j) := by
  rw [inv_ratio, current_imag, kappa, still_mul]

lemma low_fst (j : Slot) (i) :
    (T.current.low.freq j i).fst = T.rig.low.freq j i := by
  rcases j with ⟨_, _|_⟩ <;> rfl

lemma high_current (j : Slot) (i) :
    T.current.high.freq j i = T.current.low.freq j i + still (T.kappa j) * T.rp j.1 i := by
  rw [← current_k]
  rfl

lemma high_fst (j : Slot) (i) :
    (T.current.high.freq j i).fst = T.rig.high.freq j i := by
  rw [high_current, TrivSqZeroExt.fst_add, low_fst]
  rfl

lemma D_product (i) {y : T.R} (hy : T.D i y = 0) (z : T.R) :
    T.D i (T.L * y * z) = y * dx z i := by
  rw [T.D.mul, T.D.mul, hy, T.L_rep.const_D, zero_mul, mul_zero, add_zero, zero_mul, zero_add,
    mul_comm T.L, mul_assoc]
  rw [← T.d0_eq]; rfl

lemma D_mist (j : Slot) (i) : T.D i (T.mist j) = (T.current.low.freq j i).snd := by
  rcases j with ⟨a, _|_⟩
  · exact T.D.zero i
  · change T.D i (T.rain a) = (still T.i * T.ra a i).snd
    rw [rain, snd_prod, T.D_product i (T.i_rep.const_D i)]
    rfl

/-- Condition on a slot log-multiplier variation: differentiating
recovers the twist variation. -/
def Prismatic (z : Slot → T.R) : Prop :=
  ∀ j i, T.D i (z j) = (T.current.high.freq j i).snd

lemma D_tint : T.Prismatic T.tint := by
  intro j i
  rw [tint, T.D.add, D_mist, T.D_product i ((T.kappa_spec j).2.2 i), high_current,
      TrivSqZeroExt.snd_add, snd_prod]
  rfl

lemma reset_rep : Rep T.reset (fun k _ => k.w.reset) := T.reset_mild.ofReal.rep

lemma D_shade : T.Prismatic T.shade := by
  intro j i
  rw [shade, T.D.add, T.reset_rep.const_D, add_zero]
  exact T.D_tint j i

lemma rain_pay (j : Bool) : T.W.pay 0.12 (T.rain j) :=
  ((T.L_pay.mul T.sized.i).mul (T.chirp_pay j)).mono (by price [T.prices])

lemma mist_pay (j : Slot) : T.W.pay 0.12 (T.mist j) := by
  unfold mist
  split
  · exact T.rain_pay _
  · exact .zero

lemma tint_pay (j : Slot) : T.W.pay 1.10 (T.tint j) :=
  ((T.mist_pay j).mono (by price)).add
    (((T.L_pay.mul (T.kappa_spec j).1).mul (T.adjustment_pay _)).mono (by price))

lemma shade_pay (j : Slot) : T.W.pay 1.10 (T.shade j) :=
  (T.tint_pay j).add (T.reset_mild.ofReal.pay.mono (by price))

lemma wash_pay : T.W.pay 0.12 T.wash := .sum _ (fun j _ => T.rain_pay j)

end

namespace Point
variable (p : T.Point) {z : Slot → T.R}

/-- The jump with slot multipliers added: nominal multipliers times
`1 + ε z`, to untwist the current phase. -/
def pass (h : T.Prismatic z) : Return T.current.high dualDiff where
  toRung := p.jump
  m j := still (p.multiplier j) * bump (p.ev (z j))
  unit_m j := (still_unit (p.unit_mul j)).mul (dual_unit isUnit_one)
  phase i j := by
    apply phase_bump
    · change del i (p.multiplier j) =
        (p.ev T.L * p.ev (T.current.high.freq j i).fst) * _
      rw [high_fst, p.diff_mul]
    · rw [show p.jump.L = still (p.ev T.L) from rfl, snd_prod]
      change del i (p.rung.map _) = _
      rw [p.rung.diff, h]
      rfl

lemma pass_M (h : T.Prismatic z) (s : Chord) :
    (p.pass h).M s = still (p.nominal.M s) * bump (p.ev (∑ j ∈ s, z j)) := by
  simp only [Return.M, pass, map_sum]
  rw [Finset.prod_mul_distrib, still_prod, bump_sum]
  rfl

lemma te_bump (x : T.R) : p.te (bump x) = bump (p.ev x) :=
  TrivSqZeroExt.ext (RingHom.map_one _) rfl
lemma te_still (x : T.R) : p.te (still x) = still (p.ev x) :=
  TrivSqZeroExt.ext rfl (RingHom.map_zero _)

end Point

/-! ## Simultaneous LF solution

Build once, by filling in all higher slots over the scene algebra
(in dual numbers). This gives the engine. To verify its input
conditions, match in jets at each physical point using calibration
with crude mixed-wave bounds. In particular, constraint smallness
at all points on **value** suffices for scene smallness.
-/

lemma rawV_mild (T : Theatre .lit) (j : Slot) : T.Mild 109 (fun k => k.v.stripped k.p {j}) :=
  ⟨fun p => p.v_single j, fun q => q.help.1.single j⟩

def rawV (T : Theatre .lit) (j : Slot) := (T.rawV_mild j).takeC

/-- Single amplitude at nominal phase. `pong` is from the varying burst, still at
nominal phase. -/
def ping (T : Theatre .lit) (j : Slot) := T.coin 1 • T.raw j
def pong (T : Theatre .lit) (j : Slot) := T.coin 1 • T.rawV j

/-- Dual single wave at current phase. -/
def sing (T : Theatre .lit) (j : Slot) : Ten T.R[ε] :=
  bump (-T.shade j) • pairVar (T.single j) (T.L • T.rawV j)

section
variable (T)

lemma ping_pay (j : Slot) : T.W.vec 0.006 (T.ping j) := by
  exact ((T.raw_mild j).payC.smul (T.coin_pay _)).mono (by simp only [Play.h]; price)

lemma rawV_rep (j : Slot) :
    RepC (T.rawV j) (fun k => k.v.stripped k.p {j}) :=
  (T.rawV_mild j).repC

lemma pong_pay (j : Slot) : T.W.vec 110 (T.pong j) :=
  ((T.rawV_mild j).payC.smul (T.coin_pay _)).mono (by price)

def sol : Sheet (Band T.R[ε]) :=
  (T.stage_current.extend_wave (T.complete.dual 4) (T.global.dual 4).priced T.sing).choose

lemma sol_spec : T.current.Higher T.act T.sol ∧ ∀ j, coeffV T.sol.g {j} = T.sing j :=
  (T.stage_current.extend_wave (T.complete.dual 4) (T.global.dual 4).priced T.sing).choose_spec

def engine : Engine T.D where
  rig := T.current
  n := T.n
  cost := T.W
  trace := T.trace
  primitive := primitive
  m := T.m
  mInv := inverse T.m
  chart := T.chart
  boost := T.boost
  actual := T.act
  sol := T.sol

/-- Thus current dual amplitude is the pair (`ping`, `pong`) rescaled
by the infinitesimal phase/reset adjustment. -/
lemma amp_eq (j : Slot) :
    T.engine.amp j = bump (-T.shade j) • pairVar (T.ping j) (T.pong j) := by
  show inverse T.current.h • coeffV T.sol.g {j} = _
  rw [inv_ratio, T.sol_spec.2, sing, smul_comm, still_pair, single,
      smul_smul, smul_smul, mul_comm _ T.L, ratio_scale]
  rfl

lemma amp_fst (j : Slot) : fstV (T.engine.amp j) = T.ping j := by
  rw [amp_eq, bump_fst]; rfl

lemma amp_snd (j : Slot) :
    sndV (T.engine.amp j) = T.pong j - T.shade j • T.ping j := by
  rw [amp_eq, restore_vec, neg_smul, ← sub_eq_add_neg]; rfl

lemma engine_along : T.engine.everywhere.along = T.travel :=
  view_along (T := T) (fun _ => Set.univ) 4

lemma scene : T.engine.Scene T.e T.d where
  speeds := T.speeds
  ok := T.all.ok
  complete := T.complete
  primitive j x := by rw [T.engine_along]; exact travel_primitive j x
  trace_primitive := trace_primitive
  trace_trace := trace_trace
  along_trace j x := by rw [T.engine_along]; exact travel_trace j x
  h_fixed := rfl
  I_fixed _ := rfl
  scaled := T.scaled_can
  factor := T.m_pay
  inv := T.m_unit.2.pay
  canonical := T.canonical
  repositions := T.repositions
  chart := T.chart_pay
  boost := T.boost_pay
  actual := T.act_funded (by price)
  actualScaled := ⟨_, _, T.scaled_act⟩

end

lemma Coverage.engine {s : T.Zones} {r : ℝ} (h : Coverage s r) :
    T.engine.Local T.e T.d (bills s) r where
  ok := h.ok
  inherit_cost _ _ _ k := restrict k _

namespace Point
variable (p : T.Point)

lemma te_pair (x y : ι → T.R) :
    vecMap p.te (pairVar x y) = pairVar (vecMap p.ev x) (vecMap p.ev y) := rfl

lemma plays {s} {u v : Ten Germ}
    (hu : Jc p.x (p.k.u.wave s) = p.nominal.M s • u)
    (hv : Jc p.x (p.k.v.wave s) = p.nominal.M s • v) :
    p.acted s = (p.pass T.D_shade).M s •
      (bump (-p.ev (∑ j ∈ s, T.shade j)) • pairVar u v) := by
  rw [pass_M, smul_smul, mul_assoc, bump_cancel, mul_one, still_pair, ← hu, ← hv]
  rfl

lemma plays_priced {s} (hs : mid s) :
    ∃ v, p.acted s = (p.pass T.D_shade).M s • v ∧ ∃ a, (T.Wjet.dual 4).vec a v := by
  obtain ⟨u, hu, a, fu⟩ := p.restore_priced (s := s) (p.u_wave hs).choose_spec
  obtain ⟨v, hv, b, fv⟩ := p.restore_priced (s := s) (p.v_wave hs).choose_spec
  have g : (T.Wjet.dual 4).vec (max a b) (pairVar u v) :=
    pair_pay (fu.mono (by price)) (fv.mono (by price))
  have k : T.W.pay 1.10 (∑ j ∈ s, T.shade j) := .sum _ (fun j _ => T.shade_pay j)
  exact ⟨_, p.plays hu hv, _, g.smul (bump_pay (at_pt k p).neg le_rfl (by price))⟩

/-- The current LF lineup gives exactly the physical dual jet waves,
force and constraint after scaling back (including phase and reset). -/
lemma calibrated :
    (p.pass T.D_shade).Calibrated T.sol p.ba p.acted p.source := by
  refine (p.pass T.D_shade).calibrate T.stage_current T.sol_spec.1
    (fun _ => (T.global.dual 4).vector _)
    (p.pays_dual le_rfl 4) ((jet_separates _).dual 4) le_rfl T.stage.lt
    (p.jump.slope_low ((K.jetSlope _).dual 4) (p.wi_pay ..) p.wi_mul)
    p.shell p.zoom_act ?_ (fun _ => p.plays_priced)
  intro j
  change _ = _ • vecMap p.te _
  have h := p.plays (p.restore_u j) (p.restore_single ((T.rawV_rep j).cj p))
  rw [Finset.sum_singleton] at h
  rw [T.sol_spec.2, sing, vec_smul, te_bump, RingHom.map_neg, te_pair]
  exact h

lemma single_factor (j : Slot) :
    (p.pass T.D_shade).L * (p.pass T.D_shade).M {j} =
      still (p.O {j}) * bump (p.ev (T.shade j)) := by
  have e : p.ev T.L * p.nominal.M {j} = p.O {j} := by
    rw [p.M, Finset.card_singleton, pow_one, mul_left_comm, p.L_inv, mul_one]
  rw [pass_M, Finset.sum_singleton, ← mul_assoc, ← e, still_mul]
  rfl

/-- Bring in constraint bill after calibration by cancelling O and
bump factors (`pull_bill_vec`). The extra variation budget absorbs
the cost of the shade. -/
lemma constraint_cheap (j : Slot) :
    (valueWorth.dual variationGap).vec Engine.tolIn
      (vecMap (p.pass T.D_shade).map (coeffV (T.sol.C T.current.high.diff) {j})) := by
  have e := p.calibrated.constraint {j}
  rw [single_factor] at e
  have g : valueWorth.pay 0 (p.J {j}) :=
    (value_wider 1).pay ((p.inv_jet {j}).jBd_iff.mpr (p.inv_sym {j}))
  have h : valueWorth.pay 1.10 (-(p.ev (T.shade j))) :=
    ((value_wider _).pay (at_pt (T.shade_pay j) p)).neg
  with_reducible_and_instances
    refine pull_bill_vec e (p.constraint_price j)
      ((still_pay g).mul (bump_pay h le_rfl (by price))) ?_ (by price)
  rw [mul_mul_mul_comm, bump_cancel, ← still_mul, p.oj, still_one, mul_one]

end Point

/- `pass` sees every point so we can reflect vanishing and
prices (prices even by value). Keep `pass` here to align the
definitional forms in `input`: for complex slot expressions we
match at low transparency to avoid expensive accidental reduction. -/

lemma of_pass_zero {v : ι → T.R[ε]} (h : ∀ p : T.Point, vecMap (p.pass T.D_shade).map v = 0) :
    v = 0 :=
  funext fun i => dual_ext fun p => (congrFun (h p) i).trans (RingHom.map_zero _).symm

lemma dual_val_upgrade_vec {v : ι → T.R[ε]}
    (h : ∀ p : T.Point, (valueWorth.dual b).vec a (vecMap (p.pass T.D_shade).map v)) :
    (T.W.dual b).vec a v :=
  fun i => ⟨pay_of_read fun p => (h p i).1, pay_of_read fun p => (h p i).2⟩

variable (T)

lemma input : T.engine.Input where
  lineup := T.sol_spec.1.toLineup
  mode _ hs := by
    dsimp only [engine]
    with_reducible_and_instances exact of_pass_zero (fun p => p.calibrated.mode _ hs)
  nominal j := by rw [amp_fst]; exact T.ping_pay j
  variation j := by
    rw [amp_snd]
    exact ((T.pong_pay j).mono (by price)).sub
      (((T.ping_pay j).smul (T.shade_pay j)).mono (by price))
  lam := T.residual.1
  f := T.residual.2.1
  C := T.residual.2.2.1
  F := T.residual.2.2.2
  constraint j := by
    dsimp only [Engine.budget, engine]
    with_reducible_and_instances exact dual_val_upgrade_vec (fun p => p.constraint_cheap j)

/-- Engine response in current LF units. All channels are top coefficients. -/
def response := (Engine.run T.scene T.input).choose

theorem correct : T.engine.Correct T.e T.d T.response :=
  (Engine.run T.scene T.input).choose_spec

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre

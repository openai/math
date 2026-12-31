module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendSlide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelObstacle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.GateAtlas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthPelMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Quartet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import Mathlib.Algebra.QuadraticDiscriminant -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamEdgeZone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew

-- internal

/-!
# Caps and fixed-point plots after removal

Convert sliding estimates into sharp ordinary frequency caps and
fixed-point plot rules for the low *remainder* after elliptic removal.

* At a gate interaction, think of the wavefront test as leaving
  only covectors annihilating slides along the sender screen.
  This is a controlled spacelike span, even when imposing an
  appropriate second velocity constraint. Thus at frequencies
  above cutoff these directions are elliptically removed.
* At print, one constraint along a label modulation is admissible.

This also works throughout exit legs.
For exact statements see `Afterglow`; `afterglow` (in `Send.Afterglow`) obtains it generically.

Proof overview:

* We invoke `Pel.obstacle` (tangency to curvewise plots + almost-null
  from elliptic removal, under mask coverage). Rather than classifying
  all possible wavefront directions, exhibit a trial timelike
  tangent vector at the point. `Trial.pair` rules out any obstacle
  perpendicular to that vector.
* In sill coordinates at a gate interaction, use the flat form of
  this argument. Trial velocity: project the time axis off one
  or two spacelike constraints with controlled Gram (`Space`).
  These constraints are the screen normal and possibly a modulation
  covector, leaving enough plots via gate twist.
* On legs and for print, use a duct. Pass from a trial Minkowski
  velocity to a velocity of duct labels with **last component a
  unit**, using trial/null pairing on the label phase. Now select a
  time velocity too, so the physical velocity is timelike (`ductTrial`).
  This lets us use the same simple timelike obstruction here as well.
* Thus no obstacle at all, hence the sharp cap. Partial masks are
  dealt with in `Gates.active`, using the foreign-slot hypothesis.
* For the plot claims, the given motion is similarly realized as
  chart translation. Use plot evaluation with the reverse motion in
  the chart (via saturation-local renewal of bounds from the caps
  in `Ride.plot`). This removes the spatial motion without altering
  the plot conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

local notation "M" => (mink 3)

open Fifth Fifth.Send

@[expose] public section

/-- A timelike trial velocity, with margin in powers; no time orientation required. -/
structure AG.Trial (g : ℋ (Mat 4)) (V : ℋ (X 4)) : Prop where
  bd : K.Bd 0 V
  neg : Ev (g.bil V V < 0)
  lo : K.Lo 0 (g.bil V V)

/-- A spacelike covector, with margin in powers (Minkowski metric). -/
structure AG.Space (P : ℋ (X 4)) : Prop where
  bd : K.Bd 0 P
  pos : Ev (0 < (M).bil P P)
  lo : K.Lo 0 ((M).bil P P)

variable [Epoch]

/-- Gate cell to test for cap `y`. -/
structure AfterGate (c : ℋ Cell) (y : ℝ) (g : ℋ Gate) : Prop where
  range : e ≤ y ∧ y ≤ 0.051
  ok : Ev c.Ok
  vertex : Ev (c.vertex = .gate g.addr)
  send : Ev (∃ b, g.zone = .send b)
  glide : Glide (y - a) g finalScreen

/-- Fuel for sharp cap at a gate.

The key hypothesis: some timelike velocity `V` (in the Minkowski chart)
along which the slide test succeeds. We ask for `GateMoves` on fine multiples
(`H δ V` to express in width units). Additionally require sharp cap on
foreign traces to handle possible partial mask coverage there. -/
structure AG.Fuel (g : ℋ Gate) (y : ℝ) (f : ℋ LF) (u : ℋ Feed) : Prop where
  foreign (i : ℋ Addr) (_ : Ev (i ∈ g.ins)) (_ : Ev ((g.consumes i).zone ≠ g.zone)) :
    Safe (y - a) (-stepBudget) (u i)
  trial : ∃ V : ℋ (X 4), AG.Trial M V ∧
    ∀ δ : ℋ ℝ, K.Fine (y - a) (H.val • δ • V) →
      GateMoves y g (fun _ => f) (fun _ => u) (H.val • δ • V) 0

/-- Afterglow kit for gate and print.

For clarity in high-level proofs there are separate cap transmission
and fixed-point plot rules. Thus for example to prove analyticity
of remainders under a rotation, first argue at *fixed* angles for cap,
then use rotation+`Slide` (or `GateMoves`) to deduce the plot even
without simultaneous displacement. -/
class Afterglow : Prop where
  gate {c : ℋ Cell} {y : ℝ} {g : ℋ Gate} (_ : AfterGate c y g)
      {f : ℋ LF} {u : ℋ Feed} (_ : AG.Fuel g y f u) :
    (Cell.view c).Cap y (LFRun g f u c .rem)
  gate_plot {c : ℋ Cell} {y : ℝ} {g : ℋ Gate} (_ : AfterGate c y g)
      {f : ℋ LF} {u : ℋ (ℝ → Feed)} {d : ℋ (X 4)}
      (_ : GateMoves y g (fun _ => f) u d 0)
      (_ : ∀ t : ℋ ℝ, K.Bd 0 t → (Cell.view c).Cap y (LFRun g f (u t) c .rem)) :
    (Cell.view c).Plot .arc (fun t => LFRun g f (u t) c .rem)

  print_one {c : ℋ Cell} {s : ℋ Spot} {x y w : ℝ}
      {onBeam : Bool → Prop} {b : Bool} {f : ℋ LF} {u : ℋ Feed}
      (_ : Slide c s x y w onBeam (· = b) (fun _ => 0) f (fun _ => u)) :
    (Cell.view c).Cap y (c.run f u .rem).low
  print_plot {c : ℋ Cell} {s : ℋ Spot} {x y w : ℝ}
      {onBeam : Bool → Prop} {b : Bool} {d : Bool → ℋ ℝ}
      {f : ℋ LF} {u : ℋ (ℝ → Feed)}
      (_ : Slide c s x y w onBeam (· = b) d f u)
      (_ : ∀ t : ℋ ℝ, K.Bd 0 t → (Cell.view c).Cap y (c.run f (u t) .rem).low) :
    (Cell.view c).Plot .arc (fun t => (c.run f (u t) .rem).low)

end

namespace AG
open scoped Dominance Price Sat.Tactic VDom

variable {N V P Q : ℋ (X 4)}

open Scale ER
open scoped Accelerate -- internal

/-! ## Trial velocities

Our strategy to exclude an `Obstacle` is a timelike tangent vector with a margin;
such a vector cannot be annihilated in powers by a normalized approximately null
covector. Here's that last piece of kinematics, common to all cases.
-/

-- begin internal

lemma test {g : Mat 4} {V : X 4} (hg : IsLorentz g) (hv : g.bil V V < 0) (N w : X 4) :
    (2 * ((N ⬝ᵥ V) * g.bil V w - g.bil V V * (N ⬝ᵥ w))) ^ 2 ≤
    4 * ((g.bil V w)^2 - g.bil V V * g.bil w w) *
      ((N ⬝ᵥ V)^2 - g.bil V V * g.inv.bil N N) := by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro t
  have h := hg.reverse_cauchy (v := g.inv.mv N + t • w) hv.le
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
    hg.isMetric.bil_inv_mv, smul_eq_mul] at h
  simp only [hg.isMetric.bil_inv_mv_left, hg.isMetric.bil_inv_mv_right,
    dotProduct_comm _ N] at h
  linear_combination h

theorem Trial.pair {g : ℋ (Mat 4)} (t : Trial g V)
    (hg : Ev (IsLorentz g)) (gb : K.Bd 0 g)
    (m : K.Mag 0 N) (h : K.Fine 0 (g.inv.bil N N)) : K.Lo 0 (N ⬝ᵥ V) := by
  have htest := (Ev.and_iff.mpr ⟨hg, t.neg⟩).mono fun h => test h.1 h.2 N N
  simp only [← len_sq_dot] at htest
  dominance only [t.lo, htest, h, m.2.len, gb.bil t.bd t.bd,
    gb.bil t.bd m.1, gb.bil m.1 m.1]

lemma mink_bd : K.Bd 0 M := by vdom []

def off (P W : X 4) := W - ((M).bil P W / (M).bil P P) • P

lemma projection {P : X 4} (h : 0 < (M).bil P P) (W : X 4) :
    (M).bil P (off P W) = 0 ∧
    (M).bil (off P W) (off P W) = gram P W / (M).bil P P ∧
    (M).bil (off P W) (off P W) ≤ (M).bil W W := by
  suffices hs : (M).bil P (off P W) = 0 by
    refine ⟨hs, ?_⟩
    unfold off at hs
    rw [off, Mat.bil_sub_left, Mat.bil_smul_left, hs, smul_zero, sub_zero,
      Mat.bil_sub_right, Mat.bil_smul_right, (temporal_mink 3).lorentz.symm.bil W P,
      smul_eq_mul, div_mul_eq_mul_div, ← sq]
    exact ⟨by unfold gram; dsimp; field_simp, sub_le_self _ (by positivity)⟩
  rw [off, Mat.bil_sub_right, Mat.bil_smul_right, smul_eq_mul,
    div_mul_cancel₀ _ h.ne', sub_self]

lemma Space.off_bd (p : Space P) (v : K.Bd 0 V) : K.Bd 0 (off P V) := by
  unfold off
  dominance only [v, p.bd, mink_bd.bil p.bd v, p.lo]

lemma Trial.project (v : Trial M V) (p : Space P) : Trial M (off P V) := by
  have h : Ev ((M).bil (off P V) (off P V) ≤ (M).bil V V) :=
    p.pos.mono fun h => (projection h V).2.2
  refine ⟨p.off_bd v.bd, by evt [v.neg, h] with hn h; exact h.trans_lt hn, ?_⟩
  intro c hc
  evt [v.lo c hc, v.neg, h] with hl hn h
  apply hl.trans
  rwa [Real.norm_of_nonpos hn.le, Real.norm_of_nonpos (h.trans hn.le), neg_le_neg_iff]

lemma Trial.raise (v : Trial M V) : Trial M ((M).mv V) := by
  have h (V : X 4) : (M).bil ((M).mv V) ((M).mv V) = (M).bil V V := by
    simpa only [mink_inv] using (temporal_mink 3).lorentz.isMetric.bil_inv_mv V V
  exact ⟨by simpa using mink_bd.mv v.bd, by simpa only [h] using v.neg,
    by simpa only [h] using v.lo⟩

lemma timeTrial : Trial M dtCov := by
  have h : (M).bil dtCov dtCov = -1 := by simp [Mat.bil, Pi.single_apply, dtCov, mink]
  exact ⟨by vdom [], by evt []; rw [h]; norm_num, by rw [h]; vdom []⟩

-- end internal

public theorem Space.single (p : Space P) :
    ∃ V : ℋ (X 4), Trial M V ∧ Ev (P ⬝ᵥ V = 0) := /-impl-/
  ⟨_, (timeTrial.project p).raise,
    p.pos.mono fun h => by rw [← Mat.bil_eq_dot, (projection h _).1]⟩

/-- Gram–Schmidt on the two constraints. Project the time covector off their span;
also produce a dual velocity so we can prescribe the pairing with `Q`. -/
public theorem Space.double (p : Space P) (bq : K.Bd 0 Q)
    (pos : Ev (0 < gram P Q)) (lo : K.Lo 0 (gram P Q)) :
    (∃ V : ℋ (X 4), Trial M V ∧ Ev (P ⬝ᵥ V = 0) ∧ Ev (Q ⬝ᵥ V = 0)) ∧
    (∃ W : ℋ (X 4), K.Bd 0 W ∧ Ev (P ⬝ᵥ W = 0) ∧ Ev (Q ⬝ᵥ W = 1)) := /-impl-/ by
  let R : ℋ (X 4) := off P Q
  have length : Ev ((M).bil R R = gram P Q / (M).bil P P) :=
    p.pos.mono fun h => (projection h Q).2.1
  have r : Space R := ⟨p.off_bd bq,
    by evt [length, pos, p.pos] with h hq hp; rw [h]; positivity,
    by dominance only [length, lo, mink_bd.bil p.bd p.bd, p.lo]⟩
  have sub (W : ℋ (X 4)) (hw : Ev ((M).bil P W = 0)) :
      Ev (Q ⬝ᵥ (M).mv W = (M).bil R W) := by
    evt [hw]; simp [← Mat.bil_eq_dot, R, off, Mat.bil_sub_left, Mat.bil_smul_left, hw]
  constructor
  · let W : ℋ (X 4) := off R (off P dtCov)
    have hp : Ev ((M).bil P W = 0) := by
      evt [p.pos] with h
      rw [show W = off R (off P dtCov) from rfl, off, Mat.bil_sub_right,
        Mat.bil_smul_right, (projection h _).1]
      simp only [R, (projection h _).1, smul_zero, sub_zero]
    exact ⟨_, ((timeTrial.project p).project r).raise,
      hp.mono fun h => (Mat.bil_eq_dot ..).symm.trans h,
      by evt [sub W hp, r.pos] with h hr; exact h.trans (projection hr _).1⟩
  · have hp : Ev ((M).bil P R = 0) := p.pos.mono fun h => (projection h _).1
    refine ⟨((M).bil R R)⁻¹ • (M).mv R, by dominance only [r.lo, mink_bd.mv r.bd], ?_, ?_⟩
    · evt [hp]
      rw [dotProduct_smul, ← Mat.bil_eq_dot, hp, smul_zero]
    · evt [r.pos, sub R hp] with hr h
      rw [dotProduct_smul, h, smul_eq_mul, inv_mul_cancel₀ hr.ne']

variable [Epoch]

public theorem screen : Space finalScreen := /-impl-/ by
  have p : Ev (0 ≤ slopeBias) := .all (inv_nonneg.mpr tiltScale.pos.le)
  have s : Ev (slopeBias ≤ 10⁻¹) := (tiltScale.large 10).mono (inv_anti₀ (by norm_num))
  have l : Ev (1/2 ≤ (M).bil finalScreen finalScreen) := by
    evt [p, s]
    rw [mink_bil, dotProduct, Fin.sum_univ_three]
    change 1/2 ≤ -((1 + slopeBias) * (1 + slopeBias)) + (1*1 + 0*0 + (-1)*(-1))
    nlinarith only [p, s]
  refine ⟨.pi fun i => ?_, l.mono fun h => lt_of_lt_of_le (by norm_num) h, by dominance only [l]⟩
  fin_cases i
  · change K.Bd 0 (1 + slopeBias); dominance only [p, s]
  · exact K.const_bd (1 : ℝ)
  · exact .zero
  · exact K.const_bd (-1 : ℝ)

-- begin internal

/-! ## Duct trial velocities

On a ray duct, if we can move in label space with a velocity whose
last component is a unit, we can tune the time velocity to give the
physical tangent squared length -1. Indeed the time column is, up to a
unit, the metric dual of the last label differential.
-/

section
omit [Epoch]
variable {d : ℋ Duct} {g : ℋ (X 4 → Mat 4)} {q : ℋ (X 4)}

lemma follow {z : ℝ} (h : Duct.Sound d g q z z) (w : ℋ (X 4)) :
    Ev ((jac d.back (d.emb q)).mv ((jac d.emb q).mv w) = w) := by
  evt [h.works, h.emb.diff le_top, h.back.diff le_top] with hw he hb
  rw [← Mat.mm_mv, ← jac_comp hb he, jac_congr hw.back, jac_id, Mat.one_mv]

lemma label_follow {z : ℝ} (h : Duct.Sound d g q z z) (w : ℋ (X 4)) :
    Ev ((jac d.labels (d.emb q)).mv ((jac d.emb q).mv w) = w.tail) := by
  evt [follow h w, h.back.diff le_top] with hf hd
  rw [(Duct.jac_labels hd).2]
  exact congrArg X.tail hf

lemma shoot (D : Duct) (q : X 4) (v : X 3) (b : ℝ) :
    (jac D.emb q).mv (X.cons b v) = (jac D.emb q).mv (X.cons 0 v) + b • pd 0 D.emb q := by
  have : X.cons b v = X.cons 0 v + b • (Pi.single 0 1 : X 4) := by
    ext i; cases i using Fin.cases <;> simp
  rw [this, Mat.mv_add, Mat.mv_smul, jac_mv _ _ (Pi.single _ _)]
  rfl

lemma ductTrial {z : ℝ} (h : Duct.Sound d g q z z)
    (hg : Ev (IsLorentz (g (d.emb q)))) {v : ℋ (X 3)} (bv : K.Bd 0 v) (hv : K.Lo 0 (v 2)) :
    ∃ b : ℋ ℝ, K.Bd 0 b ∧ Trial (g (d.emb q)) ((jac d.emb q).mv (X.cons b v)) := by
  let W : ℋ (X 4) := (jac d.emb q).mv (X.cons 0 v)
  let c : ℋ ℝ := -(1 + (g (d.emb q)).bil W W) / (2 * v 2)
  let b : ℋ ℝ := c * (d.k g (d.emb q) 0 / d.speed q)
  have J : K.Bd 0 (jac d.emb q) := by dominance only [h.jac_emb.val]
  have gb : K.Bd 0 (g (d.emb q)) := by change K.Bd 0 ((g ∘ d.emb) q); dominance only [h.metric.val]
  have wb : K.Bd 0 W := by simpa using J.mv (Bd.zero.cons bv)
  have cb : K.Bd 0 c := by unfold c; dominance only [gb.bil wb wb, hv]
  have bb : K.Bd 0 b := by unfold b; dominance only [cb, h.k, h.speed]
  let T : ℋ (X 4) := (jac d.emb q).mv (X.cons b v)
  -- `W` is the spatial lift; `T` adds exactly `c` times the null generator `k`.
  -- By phase pairing, this changes the quadratic form by `2 * c * v 2`.
  suffices len : Ev ((g (d.emb q)).bil T T = -1) from
    ⟨b, bb, by simpa using J.mv (bb.cons bv),
      len.mono fun h => h.trans_lt (by norm_num),
      by change K.Lo 0 ((g (d.emb q)).bil T T); dominance only [len]⟩
  evt [hg, h.works, follow h (X.cons 0 v), hv.ne_zero] with hg hw hf hv
  have wt : (d.cov (d.emb q)) ⬝ᵥ W = v 2 := congrFun hf 3
  rw [show T = W + c • d.k g (d.emb q) from by
    rw [hw.tangent, smul_smul]
    exact shoot d q v b]
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
    Duct.k, hg.isMetric.bil_inv_mv, hw.eik, smul_eq_mul]
  rw [hg.isMetric.bil_inv_mv_right, hg.isMetric.bil_inv_mv_left, dotProduct_comm W, wt]
  unfold c
  field_simp
  ring

end

/-! ## Riding charts

A ride is a plot estimate incorporating simultaneous translation in a
chart. The two uses are

* infinitesimal tangency test on a potential wavefront obstacle;
* undoing the translation, given adequate spatial caps.
-/

open Twist
variable {c : ℋ Cell} {y d r : ℝ} {x : ℋ (X 4)} {F U : CoordMap}
  {u : ℋ (X 4 → Ten ℂ)} {f : ℋ (ℝ → X 4 → Ten ℂ)}

def Ride (c : ℋ Cell) (F U : CoordMap) (V : ℋ (X 4))
    (f : ℋ (ℝ → X 4 → Ten ℂ)) : Prop :=
  ∀ x : ℋ (X 4), Here c x →
    K.Plot .arc (fun t => f t (F (U x + t • V)))

lemma Ride.at_chart [Twist.Kit] (ride : Ride c F U V f) (A : Atlas c d F U)
    (hx : Here c x) (q : ℋ (X 4)) (hq : K.Fine d (q - U x)) :
    K.Plot .arc (fun t => f t (F (q + t • V))) := by
  apply (ride _ (A.here hx le_rfl hq)).congr
  intro t _
  evt [A.right hx (hq.mono A.lower)] with h; rw [h]

variable [Twist.Kit]

lemma Ride.tangent (ride : Ride c F U (K.val ^ (-r) • V) (fun _ => u))
    (A : Atlas c d F U) (o : Pel.Obstacle y c u x r N) (v : K.Bd 0 V) :
    K.Fine 0 (N ⬝ᵥ (jac F (U x)).mv V) := by
  have : Ladder := inferInstance
  apply o.tangent _ (A.left o.has) v
  · exact fun q h => ride.at_chart A o.has q (h.fine (by price only [A.upper]))
  · exact ⟨fun _ h => A.drift o.has (h.fine (by price only)) z A.upper, A.det o.has⟩

variable {p : ℋ Port}
lemma no_duct (o : Pel.Obstacle y c u x r N) (a : Pel.Active c x)
    (hp : Has c p) {v : ℋ (X 3)} (bv : K.Bd 0 v) (hv : K.Lo 0 (v 2))
    (ride : ∀ b : ℋ ℝ, K.Bd 0 b →
      Ride c (c.tube p).emb (c.tube p).back
        (K.val ^ (-r) • X.cons b v) (fun _ => u)) : False := by
  have hx : Here c x := o.has
  have ds := (Cell.clear hp).sound (hx.place hp).duct
  have lor := ds.works.mono fun h => h.temporal.lorentz
  obtain ⟨b, hb, t⟩ := ductTrial ds lor bv hv
  have f := (ride _ hb).tangent (.duct hp) o (hb.cons bv)
  have l := t.pair lor
    (by change K.Bd 0 ((tensor g0 ∘ _) _); dominance only [ds.metric.val])
    o.mag ((o.null a).congr (by evt [hx.emb hp] with h; rw [h]))
  dominance only [f, l]

/-- `hf` imposes no uniformity in the parameter, but we need uniform
symbol bounds to evaluate on plots. Saturate for uniform value bounds,
then renew by interpolation. -/
lemma pin_uniform (hx : Here c x) (hy : e ≤ y)
    (hf : ∀ t : ℋ ℝ, dom t → (Cell.view c).Cap y (f t)) :
    ∃ b, ∀ t : ℋ ℝ, dom t → ∀ w : ℋ (X 4), K.Fine y (w - x) → Cell.Pin y b (f t) w := by
  have : Ladder := inferInstance
  have pin (t : ℋ ℝ) (ht : dom t) :
      ∃ b, ∀ w : ℋ (X 4), K.Bd (-y) (w - x) → Cell.Pin y b (f t) w := by
    obtain ⟨b, hb⟩ := hf t ht
    exact ⟨b, fun w hw => View.Band.bare_sym (d := Cell.view c) hb (by price only [hy]) w
      (hx.nudge le_rfl (hw.fine (by price only [hy])))⟩
  have hp : Sat (fun p : ℋ (ℝ × X 4) => K.Bd 0 p.1 ∧ K.Bd (-y) (p.2 - x)) := by sati
  obtain ⟨b, hb⟩ := Modt.uniform (f := fun p => f p.1 p.2) hp
    (fun p h => by
      obtain ⟨_, hb⟩ := pin p.1 h.1
      exact (hb p.2 h.2).bd.modt)
  refine ⟨b, fun t ht w hw => ?_⟩
  obtain ⟨b', hb'⟩ := pin t ht
  refine K.renew_ball (a := b') fun q hq => ?_
  have he := hq.hop hw.bd
  exact ⟨hb' _ he, Bd.of_le (hb (t, q) ⟨ht, he⟩)⟩

lemma Ride.plot (ride : Ride c F U V f) (A : Atlas c d F U)
    (hy : e ≤ y) (hv : K.Fine y V)
    (hf : ∀ t : ℋ ℝ, dom t → (Cell.view c).Cap y (f t)) :
    (Cell.view c).Plot .arc f := by
  have : Ladder := inferInstance
  have h : d ≤ y := by price only [hy, A.upper]
  intro x hx
  obtain ⟨b, hb⟩ := pin_uniform hx hy hf
  apply ((Wiggle.line (U x) hv.neg).eval (b := b) (u := fun t q => f t (F (q + t • V))) ?_
    (fun _ he => ride.at_chart A hx _ (he.mono h))).congr
  · intro t _
    evt [A.left hx] with h
    simp [Leap.line, h]
  intro t ht q hq
  change K.Fine y (q - U x) at hq
  change K.Bd 0 t at ht
  have he : K.Fine y (q + t • V - U x) := by
    simp only [add_sub_right_comm]
    dominance only [hq, ht, hv]
  exact Gauge.Sym.translate (Cell.IMap.pull (A.drift hx (he.mono (A.lower.trans h)) y h)
    (hb t ht _ (A.fine hx h he)))

def hood (c : ℋ Cell) (x : ℋ (X 4)) : View K (X 4) :=
  (Cell.view c).restrict (fun w => K.Bd (-2*z) (w - x))

/-- An obstacle is impossible given sharp cap locally. For the
partial-mask case where we don't have nullness. -/
lemma no_local (o : Pel.Obstacle y c u x r N)
    (hy : e ≤ y) (hu : (hood c x).Cap y u) : False := by
  have : Ladder := inferInstance
  have chart : Pel.Chart id x := by
    constructor
    · exact fun q _ => .kid q
    · simp only [jac_id, Mat.det_one]; vdom []
  have hv : K.Fine y (K.val ^ (-r) • N) := by dominance only [o.mag, o.lt]
  obtain ⟨b, hb⟩ := hu
  have tg : K.Fine 0 (N ⬝ᵥ (jac id x).mv N) := by
    apply o.tangent chart (.all rfl) o.mag.1
    intro q hq
    apply (Wiggle.line q hv).fixed (b := b)
    intro w hw
    have he : K.Bd (-2*z) (w - x) := (hw.bd.mono (by price only [hy])).hop hq
    exact View.Band.bare_sym (d := hood c x) hb (by price only [hy]) w
      ⟨Here.nudge o.has le_rfl (he.fine (by price only)), he⟩
  simp only [jac_id, Mat.one_mv, ← len_sq_dot] at tg
  dominance only [tg, o.mag.2.len]

omit [Epoch] [Twist.Kit] in
lemma Trial.last (h : Trial M V) {L : ℋ Label} (l : Label.Reg K L) :
    K.Lo 0 (L.proj.mv V 2) := by
  simp only [Label.proj_phase]
  apply h.pair (.all (temporal_mink 3).lorentz) mink_bd l.cov
  simp only [mink_inv]
  exact Fine.zero.congr (l.ok.mono fun h => h.null_cov.symm)

omit [Twist.Kit] in
lemma low_mem : Ev (Far.Charge.lf ∈ carrier.charges) :=
  Ev.all (mem_charges.mpr ⟨trivial, Nat.zero_le _⟩)

/-! ## Print

Use the duct of the modulated beam when present; otherwise any available
duct. In either case choose velocities respecting the fast-label
constraint (preserving it infinitesimally, for tangency). The mask here
is always active.
-/

namespace Print

variable {s : ℋ Spot} {b : Bool}

omit [Twist.Kit] in
lemma velocities {t : Tint} (h : Spot.Ready t s) (b : Bool) :
    (∃ v : ℋ (X 3), K.Bd 0 v ∧ K.Lo 0 (v 2) ∧ Ev (s.fastDir b ⬝ᵥ v = 0)) ∧
    (∃ w : ℋ (X 3), K.Bd 0 w ∧ Ev (s.fastDir b ⬝ᵥ w = 1)) := by
  have l : Label.Reg K quartet.out := ⟨.all quartet_ok.out, by dominance only [quartet_ok.out.1]⟩
  have e := h.dir b
  obtain ⟨⟨V, t, _, hv⟩, W, bw, _, hw⟩ :=
    screen.double (Q := quartet.out.proj.tp.mv (s.fastDir b))
      (by simpa using l.proj.tp.mv e.bd) e.screen_pos e.screen_lo
  exact ⟨⟨_, by simpa using l.proj.mv t.bd, t.last l,
    hv.mono fun h => by rw [← Mat.dot_tp_mv, dotProduct_comm, h]⟩,
    quartet.out.proj.mv W, by simpa using l.proj.mv bw,
    hw.mono fun h => by rw [← Mat.dot_tp_mv, dotProduct_comm, h]⟩

def Match (c : ℋ Cell) (s : ℋ Spot) (b : Bool) (p : ℋ Port) :=
  Has c (s.loom.beam b).port → Ev ((s.loom.beam b).port = p)

lemma pick (s : ℋ Spot) (b : Bool) (hx : Here c x) :
    ∃ p : ℋ Port, Has c p ∧ Match c s b p := by
  by_cases h : Has c (s.loom.beam b).port
  · exact ⟨_, h, fun _ => .all rfl⟩
  obtain ⟨p, hp⟩ := hx.where
  exact ⟨p, hp, fun hp => (h hp).elim⟩

variable [SlideKit] {j w : ℝ} {onBeam : Bool → Prop} {δ : Bool → ℋ ℝ}
variable {L : ℋ LF} {R : ℋ (ℝ → Feed)}

/-- Translation in the fast beam's duct gives a `GlidePath`: it's
approximately straight in physical coordinates; its head has exactly
the right label velocity where this is required. -/
lemma ride (h : Slide c s j y w onBeam (· = b) δ L R)
    (hp : Has c p) (hm : Match c s b p)
    (hv : K.Fine y V) (hr : Ev (s.fastDir b ⬝ᵥ V.tail = δ b)) :
    Ride c (c.tube p).emb (c.tube p).back V (fun t => (c.run L (R t) .rem).low) := by
  intro x hx
  have : Ladder := inferInstance
  obtain ⟨ye, yj, _, jy⟩ := h.range
  have yz : z ≤ y := by price only [ye]
  let q : ℋ (X 4) := (c.tube p).back x
  let k : ℋ (Leap (X 4)) := Leap.map (c.tube p).emb (.line q V)
  let W : ℋ (X 4) := (jac (c.tube p).emb q).mv V
  have wig : Wiggle y k :=
    (Atlas.duct hp).forward hx yz (.line _ hv) .stay
  have head : Heads j k W :=
    (Heads.line q V).jac (.line _ hv) yz (by price only [ye, jy])
      (fun _ he => (Atlas.duct hp).drift hx (he.mono (by price only [ye])) z le_rfl)
  have fw := head.fine wig yj
  suffices hg : GlidePath c s j y w (· = b) δ k.x W (fun t => k.delta t - t • W) by
    refine (SlideKit.moving h hg .rem .lf low_mem).congr (fun t _ => ?_)
    evt []
    rw [show k.x + t • W + (k.delta t - t • W) = k.path t by unfold Leap.delta; abel]
    rfl
  refine ⟨(Atlas.duct hp).here hx yz .stay, fw, wig.plot.sub ?_, head, ?_⟩
  · simpa [Leap.delta, Leap.line] using (Wiggle.line 0 fw).plot
  · rintro _ rfl hb _
    have ds := (Cell.clear hp).sound (hx.place hp).duct
    apply Fine.zero.congr
    have vel : Ev ((jac (c.tube p).labels k.x).mv W = V.tail) := label_follow ds V
    evt [vel, hr, hm hb] with vel hr he
    rw [he, vel, hr, sub_self]

lemma plot (h : Slide c s j y w onBeam (· = b) δ L R)
    (hf : ∀ t : ℋ ℝ, dom t → (Cell.view c).Cap y (c.run L (R t) .rem).low) :
    (Cell.view c).Plot .arc (fun t => (c.run L (R t) .rem).low) := by
  intro x hx
  obtain ⟨p, hp, hm⟩ := pick s b hx
  obtain ⟨v, hv, he⟩ := (velocities h.ready.choose_spec b).2
  have fv : K.Fine y (X.cons 0 (δ b • v)) := by
    simpa only [← X.cons_smul, mul_zero, sub_zero] using (h.cost b rfl).smul_bd (Bd.zero.cons hv)
  exact (ride h hp hm fv (by evt [he]; rw [X.tail_cons, dotProduct_smul, he]; simp)).plot
    (.duct hp) h.range.1 fv hf x hx

omit [SlideKit] in
/-- No cross-zone port in print cells. -/
lemma active {i : ℋ Bool} (h : Ev (c.vertex = .print i)) :
    Pel.Active c x := by
  have hz : Ev (c.zone = .send i) := by evt [h]; simp [Cell.zone, h]
  intro _ hw _
  apply Cell.elMask_send hz hw
  intro _ p hp hf
  suffices Ev False from (Ev.const_iff.mp this).elim
  evt [h, hp, hf, Cell.cross_zone] with h hp hf cross
  have := (cross c p hp.1 hf).2
  rw [h] at this
  exact this

lemma cap {R : ℋ Feed}
    (h : Slide c s j y w onBeam (· = b) (fun _ => 0) L (fun _ => R)) :
    (Cell.view c).Cap y (c.run L R .rem).low := by
  obtain ⟨hy, yj, jle, _⟩ := h.range
  have lf : LFGood 0.051 1.001 L := h.lf.mono le_rfl (yj.trans jle) le_rfl
  have fed : Fed c.root.inputs 0.051 30 R :=
    fun i hi => (h.fed 0 .zero i hi).mono (by price only [jle]) le_rfl
  have rule := SlideKit.ruled c h.ok (h.place.mono fun h => ⟨_, h⟩) L lf R fed
  have coarse := fun tag => rule.cap tag _ ⟨hy.trans (yj.trans jle), le_rfl⟩ lf fed _ low_mem
  by_contra fail
  obtain ⟨x, r, N, o⟩ := Pel.obstacle (coarse _) (coarse _) hy fail
  obtain ⟨p, hp, hm⟩ := pick s b o.has
  obtain ⟨v, bv, lv, hv⟩ := (velocities h.ready.choose_spec b).1
  apply no_duct o (active h.place) hp bv lv
  intro a ba
  apply ride h hp hm
  · dominance only [ba.cons bv, o.lt]
  · evt [hv]
    rw [← X.cons_smul, X.tail_cons, dotProduct_smul, hv, smul_zero]

end Print

/-! ## Gate

Separate the interaction cell from the various leg cells.
-/

variable {g : ℋ Gate} {L : ℋ LF} {R : ℋ Feed} {j : ℋ ℤ} {i : ℋ Addr}

open scoped Zoom in
lemma Fuel.resources (d : Fuel g y L R) :
    StepData 0.051 (-stepBudget) g L R ∧ LFGood y 1.004 L := by
  obtain ⟨V, _, m⟩ := d.trial
  have h := m 0 (by simpa using Scale.Fine.zero)
  obtain ⟨_, data⟩ := h.data 0 .zero
  exact ⟨data.core_base, (Zoom.LFReg.reg y).renew_bd (h.lf 0 .zero).cap data.lf.bd⟩

namespace Gates

lemma broad (a : AfterGate c y g) : 1.1*z ≤ y := by
  have : Ladder := inferInstance
  price only [a.range.1]

lemma range (h : AfterGate c y g) : TwistRange g y :=
  ⟨by have : Ladder := inferInstance; price only [h.range.1], .inl (broad h)⟩

lemma enough_obstacle [PriceCells] (a : AfterGate c y g)
    (d : StepData 0.051 (-stepBudget) g L R)
    (contra : ∀ (x : ℋ (X 4)) (r : ℝ) (N : ℋ (X 4)),
      Pel.Obstacle y c (LFRun g L R c .rem) x r N → False) :
    (Cell.view c).Cap y (LFRun g L R c .rem) := by
  have level : PowerLevel 0 g c := by
    apply PriceCells.floor d.gate
    have : Ladder := inferInstance
    evt [a.send] with h
    obtain ⟨i, hi⟩ := h; rw [hi]
    cases i <;> simp only [Zone.floor] <;> price only
  have coarse := (PriceCells.cell d.gate a.ok a.vertex)
  by_contra fail
  obtain ⟨x, r, N, o⟩ := Pel.obstacle
    (coarse.band d core_cap level (by simp [FieldTag.lowOnly])).cap
    (coarse.band d core_cap level (by simp [FieldTag.lowOnly])).cap a.range.1 fail
  exact contra x r N o

/-! ### Interaction cell: the partial-mask exception

If the mask is not activated at a point, this can only be because of
an early port from a foreign zone. We're then away from contact (the
sender mask is one near the center); for the sharp cap here, we can
replace the feed by just the single, already sharp, input.
-/

lemma foreign (hg : OnBoard g) (hp : Has (Cell.gate g j) p)
    (hf : Ev ((Cell.flight p 0).zone ≠ (Cell.gate g j).zone)) :
    Ev ((Cell.gate g j).slot p ∈ g.ins) ∧
    Ev ((g.consumes ((Cell.gate g j).slot p)).zone ≠ g.zone) := by
  apply Ev.and_iff.mp
  evt [hg, hp, hf, Cell.cross_zone, cellNet] with hg hp hf cross net
  have := (cross _ _ hp.1 hf).2
  rw [show (Cell.gate g j).vertex = .gate g.addr from rfl] at this
  dsimp only at this
  rw [CellNet.wired.get_addr hg] at this
  exact ⟨this.1, by rwa [this.2, ← Cell.zone_gate hg j]⟩

lemma early [PriceCells] (a : AfterGate c y g)
    (hl : Ev (c.leg = none)) (hp : Has c p) {S : ℋ Feed}
    (d : StepData 0.051 (-stepBudget) g L R)
    (d' : StepData 0.051 (-stepBudget) g L S)
    (he : Ev (S (c.slot p) = R (c.slot p))) :
    ((Cell.view c).restrict (Cell.EarlyOn c p)).Null
      (LFRun g L S c .rem - LFRun g L R c .rem) := by
  have rule := PriceCells.cell d.gate a.ok a.vertex
  exact Cell.solve_early a.ok hp hl (d.core_lf core_cap)
    (rule.diskAct d' core_cap) (rule.diskCmp d' core_cap)
    (rule.diskAct d core_cap) (rule.diskCmp d core_cap)
    (fun _ => .of_eq (by evt [hl, he]; simp [Cell.useAct, hl, Gate.unprice, he]))
    (fun _ => .of_eq (by evt [hl, he]; simp [Cell.useCmp, hl, Cell.pumps, Gate.unprice, he]))
    _ _ low_mem

variable [PriceCells] [GateTwist] [GatePatches]

lemma active (a' : AfterGate (Cell.gate g j) y g) (d : Fuel g y L R)
    (o : Pel.Obstacle y (Cell.gate g j) (LFRun g L R (Cell.gate g j) .rem) x r N) :
    Pel.Active (Cell.gate g j) x := by
  intro w hw wd
  by_contra h
  -- Suppose the mask doesn't fire at `w`.
  let c : ℋ Cell := .gate g j
  have : Ladder := inferInstance
  obtain ⟨b, hb⟩ := Ev.exists_iff.mp a'.send
  obtain ⟨data, sharp⟩ := d.resources
  have hz : Ev (c.zone = .send b) := by
    evt [data.gate, hb, cellNet] with hg hb hn
    exact (Cell.zone_gate hg j).trans hb
  have hl : Ev (c.leg = none) := .all rfl
  have out {m : ℋ (X 4)} (hm : (hood c x).has m) : ¬ K.Bd 0 (minkWidth g j m) := by
    intro bw
    apply h
    apply Cell.elMask_send_center hz hl hw
    have mc := Pel.contact data.gate hm.1 bw
    change K.Bd _ (m - c.loc) at mc
    vdom [mc, wd, hm.2]
  -- So the obstacle is away from contact, even in a whole neighborhood.
  -- And failure to fire is only possible for an early foreign slot.
  apply h
  apply Cell.elMask_send hz hw
  intro _ p hp hf he
  obtain ⟨hi, hf⟩ := foreign data.gate hp hf
  -- Reduce to sharp inputs here: isolate the slot.
  let S : ℋ Feed := fun i => if i = c.slot p then R i else 0
  have ds : StepData y (-stepBudget) g L S := by
    refine ⟨data.gate, a'.range.2, le_rfl, sharp, ?_⟩
    intro i _
    by_cases hi' : Ev (i = c.slot p)
    · apply (d.foreign _ hi hf).congr
      evt [hi']
      rw [hi']
      exact (ite_eq_left rfl).symm
    · exact Safe.zero.congr ((Ev.not_iff.mpr hi').mono fun hi => by simp [S, hi])
  apply no_local o a'.range.1
  have cap := (GateTwist.cap ds (range a') a'.glide j).gate_cap .rem
  exact (cap.restrict (d' := hood c x)
    (fun _ hm => ⟨⟨hm.1, out hm⟩, .refl⟩)).of_null
    ((early a' hl hp data ds.core_top (by evt []; simp [S, c])).restrict
      (fun _ hm => ⟨⟨hm.1, he.ball hp hl (by vdom [hm.2, wd])⟩, .refl⟩))

/-- In the interaction cell: plots when moving along the trial velocity
would force a putative flat obstacle to annihilate that velocity. -/
lemma base (a' : AfterGate (Cell.gate g j) y g) (d : Fuel g y L R) :
    (Cell.view (Cell.gate g j)).Cap y (LFRun g L R (Cell.gate g j) .rem) := by
  apply enough_obstacle a' d.resources.1
  intro x r N o
  obtain ⟨n, b⟩ := o.flat d.resources.1.gate
  obtain ⟨V, v, m⟩ := d.trial
  have l := v.pair (.all (temporal_mink 3).lorentz) mink_bd b.mag
    (by simpa only [mink_inv] using b.null (active a' d o))
  have f := b.tangent v.bd (fun _ h _ =>
    (GateTwist.law (m _ (by vdom [b.lt, v.bd])) j).gate_plot _ h)
  dominance only [l, f]

/-! ### Leg shifts

Project any Minkowski width velocity into the gate labels, then
re-express in physical duct labels. This linear change of velocities
is slow and takes timelike trials to label velocities with unit last
component.
-/

omit [PriceCells] [GatePatches] in
lemma legMatrix (j : ℋ ℤ) (hg : OnBoard g) (hi : Ev (i ∈ g.ports)) (hy : 1.1*z ≤ y) :
    let c : ℋ Cell := (Cell.gate g j).sail i
    let p : ℋ Port := c.port i
    Has c p ∧
    ∃ A : ℋ (Mat 3 4), K.Bd 0 A ∧
      (∀ V : ℋ (X 4), Trial M V → K.Lo 0 (A.mv V 2)) ∧
      ∀ (D : ℋ (X 4)) (L : ℋ LF) (R : ℋ (ℝ → Feed)),
        GateMoves y g (fun _ => L) R D 0 →
        ∀ b : ℋ ℝ, K.Fine y b →
        Ride c (c.tube p).emb (c.tube p).back
          (X.cons b (A.mv (H.val⁻¹ • D))) (fun t => LFRun g L (R t) c .rem) := by
  intro c p
  have hp : Has c p := by
    evt [hg, hi, cellNet]
    exact ((Cell.gate_ok hg j).sail (i := i)
      (show i ∈ (Cell.gate g j).slots by rwa [Cell.slots_gate hg])).leg rfl
  obtain ⟨tx, htx, ht⟩ := local_tx hp.vertex
  have l := hg.valid.clear.label hi
  let A : ℋ (Mat 3 4) := tx.A.inv.mm (g.label i).proj
  refine ⟨hp, A, by simpa using htx.inverse.mm l.proj, ?_, ?_⟩
  · intro V v
    apply (v.last l).congr
    evt [htx.ok] with h
    simp [A, Mat.mm_mv, h.inv_mv_last]
  · intro D L R m b fb x hx
    apply ((GateTwist.law m j).leg_plot hy _ hi fb hx).congr
    intro t _
    evt [ht, htx.ok] with ht h
    apply congrArg (LFRun g L (R t) c .rem)
    apply congrArg (c.tube p).emb
    change X.cons ((c.tube p).time x + t*b)
      (fromLocal p c.vertex (toLocal p c.vertex ((c.tube p).labels x) + _)) = _
    simp only [ht.1, ht.2]
    rw [Tx.back_add, h.back_go, smul_add, inv_smul_smul₀ H.pos.ne',
      Mat.mv_smul, smul_comm _ t, X.cons_add, X.cons_smul]
    simp [Duct.time, Duct.labels, A, Mat.mv_smul, Mat.mm_mv]

omit [GatePatches] in
lemma leg (d : Fuel g y L R) (hi : Ev (i ∈ g.ports)) :
    let c : ℋ Cell := (Cell.gate g j).sail i
    AfterGate c y g → (Cell.view c).Cap y (LFRun g L R c .rem) := by
  obtain ⟨V, v, m⟩ := d.trial
  have hg := d.resources.1.gate
  intro c ag
  apply enough_obstacle ag d.resources.1
  intro x r N o
  obtain ⟨port, A, ba, last, ride⟩ := legMatrix j hg hi (broad ag)
  have act : Pel.Active c x := by
    intro w hw _
    evt [hg, ag.send, cellNet] with hg hs hn
    obtain ⟨b, hb⟩ := hs
    have hz : c.zone = .send b := (Cell.zone_gate hg j).trans hb
    rw [Cell.elMask_send_leg hz (by nofun)]
    rfl
  have bv : K.Bd 0 (A.mv V) := by simpa using ba.mv v.bd
  apply no_duct o act port bv (last V v)
  intro b bb
  have h := ride _ _ _ (m (K.val ^ (-r)) (by vdom [v.bd, o.lt]))
    (K.val ^ (-r) * b) (by vdom [o.lt, bb])
  simpa only [(fun [Cur] (x : X 4) => inv_smul_smul₀ H.pos.ne' x), Mat.mv_smul, X.cons_smul] using h

lemma gate (a : AfterGate c y g) (d : Fuel g y L R) :
    (Cell.view c).Cap y (LFRun g L R c .rem) := by
  have same {c' : ℋ Cell} (h : Ev (c = c')) : AfterGate c' y g :=
    { a with
      ok := by evt [a.ok, h] with ho h; rwa [← h]
      vertex := by evt [a.vertex, h] with hv h; rwa [← h] }
  rcases Cell.gate_split d.resources.1.gate a.ok a.vertex with h | ⟨i, hi, h⟩
  · exact Cell.transfer_cap h (base (same h) d)
  · exact Cell.transfer_cap h (leg d hi (same h))

omit [PriceCells] in
lemma plot (ag : AfterGate c y g) {R : ℋ (ℝ → Feed)}
    (m : GateMoves y g (fun _ => L) R V 0)
    (cap : ∀ t : ℋ ℝ, dom t → (Cell.view c).Cap y (LFRun g L (R t) c .rem)) :
    (Cell.view c).Plot .arc (fun t => LFRun g L (R t) c .rem) := by
  intro x hx
  have hg := (m.data 0 .zero).choose_spec.gate
  have suffices_ride {c' : ℋ Cell} {d : ℝ} {F U : CoordMap} {W : ℋ (X 4)}
      (he : Ev (c = c')) (A : Atlas c' d F U) (fw : K.Fine y W)
      (ride : Ride c' F U W (fun t => LFRun g L (R t) c' .rem)) :
      K.Plot .arc (fun t => LFRun g L (R t) c .rem x) :=
    (ride.plot A ag.range.1 fw
      (fun t ht => Cell.transfer_cap (he.mono Eq.symm) (cap t ht)) x
      (by rwa [← Cell.view_same he])).congr
      (fun _ _ => he.mono fun h => by rw [h])
  have fv : K.Fine y (H.val⁻¹ • V) := by vdom [m.fine]
  rcases Cell.gate_split hg ag.ok ag.vertex with h | ⟨i, hi, h⟩
  · apply suffices_ride h (Atlas.sill hg _) fv
    intro w hw
    apply ((GateTwist.law m _).gate_plot .rem hw).congr
    intro t _
    evt []
    simp [minkMove, smul_comm _ t]
  · obtain ⟨hp, A, ba, _, ride⟩ := legMatrix c.ep hg hi (broad ag)
    refine suffices_ride h (.duct hp) ?_ (ride V L R m 0 .zero)
    obtain ⟨z, hz, bv⟩ := fv.exists_bd
    exact (Bd.zero.cons (ba.mv bv)).fine (by price only [hz])

end Gates

theorem result [GatePatches] [PriceCells] [GateTwist] [SlideKit] :
    Afterglow where
  gate := fun h => Gates.gate h
  gate_plot := fun h => Gates.plot h
  print_one := Print.cap
  print_plot := Print.plot

-- end internal

end AG

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

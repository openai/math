module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q.TransportRicTail -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q.TransportRicLimit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveTransportOpCont -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.SecondRenderSignAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCrossingPseudolocal -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.SecondRenderSign
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDualDefs

/-!
# Trapping tests for periodic para-wave: adjoint reduction to signs

Uses the single-sign defect and regularity theorem for no-polynomial flows
and the Riccati diagonalization; also extracts inputs to the crossing argument.

Highlights:

* The covector state `(a,b)` pairs against displacement and velocity. For
  each Riccati graph A test the equation on the graph itself (lemma `moving`);
  this gives the equation on a sign `y = a + A* b`.
* `source_repr`: source in the sign equation gains an order over b (two
  orders over y), via slice symbols.
* `adj_small`: weak defect lemma. `adj_upgrade`: regularity stepping.
* `adj_extract`: sign equations and reconstruction for the critical-band argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

noncomputable section
open scoped Price

open Set
open Torus (ConeCover)
variable {ι : Type} [Fintype ι]

@[expose] public section
open Torus

/-- Periodic background. -/
structure Osc (L : LinearEq ι) (T : ℝ) : Prop where
  pos : 0 < T
  reg : COn 100 L univ
  good (x : X 4) : (L.prin x).Good
  per (t : ℝ) : Per (slice L t)
  period : Function.Periodic L (X.cons T 0)

def adjPair (a b : V 3 ι) (x : State ι) : ℂ :=
  (H 3 ι).pair a x.1 + (H 3 ι).pair b x.2

/-- Supported solution of the adjoint para-wave. The weak equation tests against
constant curves (differentiation in the time parameter). -/
structure AdjSol (L : LinearEq ι) (c : ConeCover 3) (B : ℕ) (A : Set (X 3)) (T s : ℝ)
    (a b : ℝ → V 3 ι) : Prop where
  disp : (H 3 ι).ContOn (-s) a (Icc 0 T)
  vel : (H 3 ι).ContOn (1-s) b (Icc 0 T)
  ext (χ) : Test χ → Disjoint (tsupport χ) (closure (cell A)) →
    ∀ t ∈ Icc 0 T, localize χ (a t) = 0 ∧ localize χ (b t) = 0
  der (x : State ι) : (∀ r, (Y ι).Has r x) → ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun t => adjPair (a t) (b t) x)
      (-adjPair (a t) (b t) (L.gen (.para c B) t x)) (Icc 0 T) t

end

-- begin internal

section

open Filter PDO Ric Ric.Q Weyl
open scoped Matrix.Norms.Elementwise ComplexConjugate

-- Match the internal Riccati files here only (not used on the public interface).

open scoped Accelerate FastAdditive FastMat WeylNotation
variable {L : LinearEq ι} {T : ℝ} {c : ConeCover 3} {B : ℕ} {U : Set (X 3)}
  {s r j k : ℝ} {l : ℋ (LinearEq ι)}

namespace Osc
variable (h : Osc L T)
include h

theorem left : 0 ∈ Icc 0 T := left_mem_Icc.mpr h.pos.le
theorem right : T ∈ Icc 0 T := right_mem_Icc.mpr h.pos.le

theorem valid (c : ConeCover 3) (B : ℕ) (s : ℝ) : L.Valid (.para c B) (Icc 0 T) s := by
  obtain ⟨M, hl⟩ := LinearEq.exists_low_of_COn ordConnected_Icc isCompact_Icc
    ⟨_, h.left, _, h.right, h.pos.ne⟩
    (fun x _ => (h.reg x trivial).lower (by decide)) (fun t _ => h.per t) (fun x _ => h.good x)
  exact ⟨_, 0, ordConnected_Icc, isCompact_Icc, hl, le_rfl, by simp, by simp⟩

theorem regime_of (hl : Ev (Osc l T))
    (hne : ∀ (x : ℋ (X 4)) (y : X 4), Cv x y → Near l x L y) :
    Regime world l univ L where
  op := isOpen_univ
  base := ⟨fun x _ => (h.reg x trivial).lower (by decide), fun t _ => h.per t, fun x _ => h.good x⟩
  mem _ _ _ _ := trivial
  span := Or.inr ⟨T, h.pos, hl.mono fun h => ⟨rfl, h.period⟩⟩
  per := hl.mono fun h t _ => h.per t
  good := hl.mono fun h x _ => h.good x
  near x y hx _ := hne x y hx

theorem regime : Regime world L univ L :=
  h.regime_of (Ev.all h) fun _ y => near_fixed (h.reg y trivial)

theorem ctrl : Control world L := h.regime.control

end Osc

namespace BySigns
open StableAttractors.Extensions

variable {a b : ℝ → V 3 ι}
local notation "I" => (Icc 0 T)

theorem sub : Ev (I ⊆ world.I) := Ev.all (fun _ => trivial)

set_option backward.isDefEq.respectTransparency.types false in
theorem pair_coord (v : V 3 ι) (i n) :
    conj ((H 3 ι).pair v ((H 3 ι).basis (i, n))) = v i n := by
  erw [HScale.pair_conj, HScale.pair_basis]
  rfl

theorem transpose {x : ℋ (SymbM ι)} (hx : Op k x)
    {w v : ℋ (V 3 ι)} (hw : Ev ((H 3 ι).Fast w)) (hv : Has j v) :
    Ev ((H 3 ι).pair v (x ⋆ₒ w) = (H 3 ι).pair (ct x ⋆ₒ v) w) := by
  have u : Has (k-j) w := hw.mono (fun h => h _)
  evt [hx.opM_pair (1/2) (has_plan u) (has_plan hv) (by price only)] with e
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at e
  exact e

abbrev Nice (T : ℝ) (x : ℝ → V 3 ι) := ∀ s, (H 3 ι).ContOn s x (Icc 0 T)

theorem Nice.fast {x : ℝ → V 3 ι} (hx : Nice T x) {t : ℝ} (ht : t ∈ I) : (H 3 ι).Fast (x t) :=
  fun s => (hx s).has ht

theorem Nice.acc {u v : ℝ → V 3 ι} (hu : Nice T u) (hv : Nice T v) (h : Osc L T) :
    (∀ t ∈ I, (Y ι).Fast (u t, v t)) ∧
      Nice T (fun t => (L.gen (.para c B) t (u t, v t)).2) := by
  have eval (s : ℝ) (i : ι) : (H 3 ι).Op s (Torus.tor 3) s (fun x => x i) 1 :=
    ((H 3 ι).op_lower le_rfl).atIndex i
  have col s : (Y ι).ContOn s (fun t => (u t, v t)) I :=
    Y.contOn_iff.mpr ⟨fun i => (eval _ i).contOn (hu _), fun i => (eval _ i).contOn (hv _)⟩
  exact ⟨fun t ht s => (col s).has ht, fun s =>
    ((Y.snd_op _).contOn ((h.valid c B (s+2)).cont_gen (col _))).lower (by price only)⟩

theorem Nice.act {x : ℝ → V 3 ι} (hx : Nice T x) {p : TM ι} {q : ℕ∞}
    (hp : plan.TS world.t q 1 1 p) : Nice T (fun t => p t ⋆ₒ x t) :=
  fun s => Ev.const_iff.mp (Ct.act (Ev.all (hx (s+1))) hp sub).lower

theorem fixed {w : V 3 ι} (hw : (H 3 ι).Fast w) : Nice T (fun _ => w) :=
  fun s => (hw s).contOn_const

variable [DecidableEq ι]

def sign (L : LinearEq ι) (e : Bool) (a b : ℝ → V 3 ι) : ℝ → V 3 ι :=
  fun t => signState L e t (a t) (b t)

/-- True graph defect, on the displacement input. -/
def defectCol (L : LinearEq ι) (m : Mode) (e : Bool) (t : ℝ) (w : V 3 ι) : V 3 ι :=
  dt (A L e) t ⋆ₒ w + A L e t ⋆ₒ A L e t ⋆ₒ w - (L.gen m t (w, A L e t ⋆ₒ w)).2

/-- Transpose of the graph defect. -/
def source (L : LinearEq ι) (m : Mode) (e : Bool) (t : ℝ) (v : V 3 ι) : V 3 ι :=
  fun i n => conj ((H 3 ι).pair v (defectCol L m e t ((H 3 ι).basis (i, n))))

def force (L : LinearEq ι) (m : Mode) (e : Bool) (b : ℝ → V 3 ι) (t : ℝ) : V 3 ι :=
  source L m e t (b t)

variable (e : Bool)

/-- On every slice the source is PDO of order −1. -/
theorem source_repr (h : Control world l) (t : ℋ ℝ) :
    ∃ p : ℋ (SymbM ι), Op (-1) p ∧
      Ev (∀ v, (H 3 ι).Has j v → source l (.para c B) e t v = p ⋆ₒ v) := by
  obtain ⟨p, q, hp, hq, eqn⟩ := h.velocity (t := t) here c B (fun i => Gauge.Dom.const _) (!e)
  simp only [Bool.not_not] at eqn
  have g := (h.graph e).ts.eval t here
  have qg := hq.cir g
  have d := hp.add (qg.order (by norm_num))
  refine ⟨_, d.ct, Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_⟩
  simp only [funext_iff, Ev.forall_iff]
  intro i n
  let w : ℋ (V 3 ι) := (H 3 ι).basis (i, n)
  have hw : Has 0 w := Ev.all ((H 3 ι).fast_basis ..)
  evt [eqn (w, A l e t ⋆ₒ w) hw (g.act hw), hp.add_act qg hw, hq.cir_act g hw,
    transpose d (w := w) (Ev.all ((H 3 ι).fast_basis _)) hv] with eqn add cmp tr
  simp only [sub_self, opM_zero, zero_sub] at eqn
  have col : defectCol l (.para c B) e t w = (p + q ⋆ₛ A l e t) ⋆ₒ w := by
    rw [defectCol, add, cmp, ← neg_sub, eqn, neg_neg]
  erw [source, col, tr, pair_coord]

theorem small_force {v : ℋ (ℝ → V 3 ι)} (h : Control world l) {t : ℋ ℝ}
    (hv : Weak (H 3 ι) (1-s) (v t)) :
    Small (H 3 ι) (-s) (force l (.para c B) e v t) := by
  obtain ⟨p, hp, eqn⟩ := source_repr (c := c) (B := B) (j := 1-s) e h t
  refine (hp.gainS hv).congr ?_
  evt [eqn, hv.has] with g v
  exact (g _ v).symm

theorem source_bound (h : Osc L T) (j : ℝ) :
    ∃ C : ℝ, ∀ t ∈ I, (H 3 ι).Op j (H 3 ι) (j+1) (source L (.para c B) e t) C := by
  simp only [← eventually_principal]
  refine uniform_of_follows (fun _ _ h _ g => g.mono h) fun t _ => ?_
  obtain ⟨p, hp, he⟩ := source_repr (c := c) (B := B) (j := j) e h.ctrl t
  obtain ⟨C, hC⟩ := opM_std_bound hp (1/2) j
  refine ⟨C, ?_⟩
  rw [sub_neg_eq_add] at hC
  evt [he, hC]
  exact hC.congr fun _ hv => (he _ hv).symm

theorem defect_nice (h : Osc L T) {w : V 3 ι} (hw : (H 3 ι).Fast w) :
    Nice T (fun t => defectCol L (.para c B) e t w) :=
  have u := fixed (T := T) hw
  have g := h.ctrl.graph e
  have v := u.act g.ts
  fun s => ((u.act (ts_dt g) s).add (v.act g.ts s)).sub ((u.acc v h).2 s)

set_option backward.isDefEq.respectTransparency.types false in
theorem ct_force (h : Osc L T) (hb : Ct I j b) :
    Ct I (j+1) (force L (.para c B) e b) := by
  obtain ⟨_, hb₁⟩ := source_bound (c := c) (B := B) e h j
  obtain ⟨_, hb₂⟩ := source_bound (c := c) (B := B) e h (j+1)
  refine Ev.all ((Ev.const_iff.mp hb).op_entries ((Torus.proper_tor 3).pi ι) hb₁ hb₂
    (lt_add_one _) fun i n => ?_)
  change ContinuousOn (fun t => conj ((H 3 ι).pair ((H 3 ι).basis i)
    (defectCol L (.para c B) e t ((H 3 ι).basis n)))) I
  simp only [HScale.pair_basis]
  exact Complex.continuous_conj.comp_continuousOn ((defect_nice e h ((H 3 ι).fast_basis n) 0).read i)

theorem back_eq (L : LinearEq ι) (t : ℝ) :
    backward L e t = -ct (A L e t) := rfl

theorem sign_apply (t : ℝ) :
    sign L e a b t = a t + ct (A L e t) ⋆ₒ b t := by
  rw [sign, signState, back_eq, neg_act, sub_neg_eq_add]

/-! ### Reduction of a fixed adjoint solution -/

section
variable (h : Osc L T) (hs : AdjSol L c B U T s a b)
include h hs

theorem ct_sign : Ct I (-s) (sign L e a b) :=
  Ct.sub (Ev.all hs.disp) (Ct.act (Ev.all hs.vel) (h.ctrl.back e).ts sub).lower

theorem test {t : ℝ} (ht : t ∈ I) {w : V 3 ι} (hw : (H 3 ι).Fast w) :
    (H 3 ι).pair (sign L e a b t) w =
      (H 3 ι).pair (a t) w + (H 3 ι).pair (b t) (A L e t ⋆ₒ w) := by
  have g := (h.ctrl.graph e).ts.eval t here
  have v := Ev.all (hs.vel.has ht)
  rw [sign_apply, Ev.const_iff.mp (transpose g (Ev.all hw) v)]
  exact (hs.disp.has ht).pair_add_left (Ev.const_iff.mp (g.ct.act v).lower) (hw _)

theorem moving {w : V 3 ι} (hw : (H 3 ι).Fast w) (t) (ht : t ∈ I) :
    HasDerivWithinAt (fun z => (H 3 ι).pair (sign L e a b z) w)
      (-(H 3 ι).pair (sign L e a b t) (A L e t ⋆ₒ w) +
        (H 3 ι).pair (b t) (defectCol L (.para c B) e t w)) I t := by
  have u := fixed (T := T) hw
  -- Regularity of the column, and its derivative.
  have g := h.ctrl.graph e
  have v := u.act g.ts
  have d := u.act (ts_dt g)
  have hd : Der I (fun z => A L e z ⋆ₒ w) (fun z => dt (A L e) z ⋆ₒ w) := by
    have du : Der I (fun _ => w) (fun _ => 0) := fun _ _ _ _ => hasDerivWithinAt_const ..
    simpa only [opM_zero, add_zero] using! Ev.const_iff.mp
      (g.ts.opM_der (by decide) (1/2) sub (Ev.all ordConnected_Icc)
        (Ev.all du) (Ev.all (u 0)) (Ev.all (fixed (H 3 ι).fast_zero 0)))
  obtain ⟨fast, acc⟩ := u.acc (c := c) (B := B) v h
  -- Test at a fixed state, then add the correction for its motion.
  have hder := (hs.der _ (fast t ht) t ht).fun_add
    (hd.pair_moving ordConnected_Icc hs.vel (v _) (d _) t ht)
  simp only [adjPair, add_assoc, add_sub_cancel] at hder
  refine HasDerivWithinAt.congr_deriv
    (hder.congr (fun _ hz => test e h hs hz hw) (test e h hs ht hw)) ?_
  -- Derivative algebra: graph defect plus transport term.
  have hb := hs.vel.has ht
  have diff {p q} (hp : (H 3 ι).Has (-(1-s)) p) (hq : (H 3 ι).Has (-(1-s)) q) :
      (H 3 ι).pair (b t) (p-q) = (H 3 ι).pair (b t) p - (H 3 ι).pair (b t) q := by
    rw [eq_sub_iff_add_eq, ← hb.pair_add_right (hp.sub hq) hq, sub_add_cancel]
  have d := d.fast ht (-(1-s))
  have w₂ := (v.act g.ts).fast ht (-(1-s))
  rw [test e h hs ht (v.fast ht), defectCol, diff (d.add w₂) (acc.fast ht _),
    hb.pair_add_right d w₂]
  rw [show (L.gen (.para c B) t (w, A L e t ⋆ₒ w)).1 = A L e t ⋆ₒ w from rfl]
  abel

set_option backward.isDefEq.respectTransparency.types false in
theorem eqn : Eqn I (backward L e) (sign L e a b) (force L (.para c B) e b) := by
  intro i n t ht
  have hw := (H 3 ι).fast_basis (i, n)
  have tr := Ev.const_iff.mp (transpose ((h.ctrl.graph e).ts.eval t here)
    (Ev.all hw) ((ct_sign e h hs).has (Ev.all ht)))
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, tr,
    map_add, map_neg, pair_coord, back_eq, neg_act] using!
    Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (moving e h hs hw t ht)

theorem jump :
    sign L e a b T - sign L e a b 0 =
      (a T - a 0) - backward L e T ⋆ₒ (b T - b 0) := by
  have he := Ev.const_iff.mp (((h.ctrl.back e).ts.eval T here).act_sub
    (Ev.all (hs.vel.has h.right)) (Ev.all (hs.vel.has h.left)))
  have hp : backward L e 0 = backward L e T := by
    rw [back_eq, back_eq, ← show A L e 0 = A L e T from
      (by simpa using (period h.period e 0).symm)]
  unfold sign signState
  rw [he, hp]; abel

theorem jump_has (ha : (H 3 ι).Has j (a T - a 0)) (hb : (H 3 ι).Has (j+1) (b T - b 0)) :
    (H 3 ι).Has j (sign L e a b T - sign L e a b 0) := by
  rw [jump e h hs]
  exact ha.sub (Ev.const_iff.mp (((h.ctrl.back e).ts.eval T here).act (Ev.all hb)).lower)

open Torus (Test cell)

theorem local_sign {χ} (hc : Test χ)
    (hd : Disjoint (tsupport χ) (closure (cell U))) {t} (ht : t ∈ I) :
    localize χ (sign L e a b t) = localize χ (ct (A L e t) ⋆ₒ b t) := by
  have he := Ev.const_iff.mp ((s_spatial plan hc).act_add (Ev.all (hs.disp.has ht))
    (((h.ctrl.graph e).ts.eval t here).ct.act (Ev.all (hs.vel.has ht))))
  rw [opM_spatial, (hs.ext χ hc hd t ht).1, zero_add] at he
  rw [sign_apply, he]

theorem exterior (j : ℝ) : Exterior U j (sign L e a b) I := by
  have hv : Exterior U (j+1) b I :=
    fun χ hc hd => ((H 3 ι).has_zero _).contOn_const.congr fun t ht => (hs.ext χ hc hd t ht).2
  have hy := hv.op isOpen_univ (subset_univ _)
    ((h.ctrl.graph e).ts.conjTranspose.lower (by decide)) hs.vel
  rw [add_sub_cancel_right] at hy
  exact fun _ hc hd => (hy _ hc hd).congr fun _ ht => local_sign e h hs hc hd ht

end

/-! ### Towards the trapping test -/

theorem signOn (h : Regime world l univ L) :
    (flow L e).dual.SignOn I (backward l e) := by
  intro r t _ hr
  refine ⟨(smooth l).root e r, ?_⟩
  have hs := h.sign here hr e
  refine ⟨hs.principal,
    ((h.control.back_zero e).eval r here).lower (by decide),
    hs.lim_p, hs.lim_x, hs.lim_v, fun z hz => ?_⟩
  have eq (x y : EndMat ι) (ps : Symb 3 ℝ) (q) :
      ‖-x.conjTranspose - skew ps q - -y.conjTranspose‖ = ‖x - skew ps q - y‖ := by
    rw [← Matrix.norm_conjTranspose (x - _ - y), ← norm_neg ((x - _ - y).conjTranspose),
      Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, conjTranspose_skew]
    congr 1
    abel
  simpa only [Pi.sub_apply, backward, negStar, Flow.dual, Matrix.star_eq_conjTranspose,
    eq] using! hs.lim_b z hz

open _root_.Function (Periodic)

theorem perP (h : Osc L T) : Periodic (flow L e).dual.p T := by
  intro t; funext z
  change Wave.ham _ _ _ _ = Wave.ham _ _ _ _
  unfold Wave.ham LinearEq.prin
  rw [event_plus, h.period]

theorem perB (h : Osc L T) : Periodic (flow L e).dual.b T := by
  intro t; funext z
  have hp : Periodic L.prin (X.cons T 0) := h.period.comp _
  have he (i) : Periodic (ellDer L.prin i) (X.cons T 0) := (hp.comp WP.ell).pd i
  simp only [Flow.dual, flow, bmat, Wave.gen, speedDer, event_plus, h.period _, he _ _, hp _]

theorem step (h : Osc L T) (hs : AdjSol L c B U T s a b)
    (hr : s ≤ r+1)
    (hn : ∀ k ∈ Icc r s, ∀ e, (flow L e).dual.NoPoly U T (-k))
    (ha : (H 3 ι).Has (-r) (a T - a 0)) (hb : (H 3 ι).Has (1-r) (b T - b 0)) :
    AdjSol L c B U T r a b := by
  have hv : Ct I (1-s) b := Ev.all hs.vel
  have hy (e) : Ct I (-r) (sign L e a b) := by
    refine Ev.all (Flow.upgrade (h.regime.reg e).dual_reg h.pos (perP e h) (perB e h) ?_
      (signOn e h.regime) (Ev.const_iff.mp (ct_sign e h hs)) (eqn e h hs)
      (Ev.const_iff.mp ((ct_force e h hv).lower (by linarith only [hr])))
      (jump_has e h hs ha (hb.lower (by price only))) (exterior e h hs _))
    intro j hj
    simpa only [neg_neg] using hn (-j) ⟨le_neg.mpr hj.2, neg_le.mpr hj.1⟩ e
  have b' : (H 3 ι).ContOn (1-r) b I := by
    have g := ((hy true).sub (hy false)).act h.ctrl.param.ts sub
    exact (Ev.const_iff.mp (g.lower.add ((hv.act h.ctrl.remainder.ts sub).lower
      (by linarith only [hr])))).congr
      fun t ht => Ev.const_iff.mp (h.ctrl.triangular t (a t) (hv.has (Ev.all ht)))
  have g := Ct.act (Ev.all b') (h.ctrl.back false).ts sub
  exact ⟨(Ev.const_iff.mp ((hy false).add g.lower)).congr
    (fun _ _ => (sub_add_cancel ..).symm), b', hs.ext, hs.der⟩

def dualPart (L : LinearEq ι) (a b : ℝ → V 3 ι) (r : ℝ) (e : Bool) (t : ℝ) :=
  up (-r) (sign L e a b t)

end BySigns

end

-- end internal

public section
open Torus PDO
open scoped Matrix.Norms.Elementwise
open Ric.Q Weyl -- internal

open BySigns -- internal

variable [DecidableEq ι]
  {L : LinearEq ι} {T : ℝ} {c : ConeCover 3} {B : ℕ} {A : Set (X 3)} {s r : ℝ}

/-- Adjoint weak defect lemma. -/
theorem adj_small (h : Osc L T)
    {l : ℋ (LinearEq ι)} (hl : Ev (Osc l T)) (hc : JetsCv 100 univ l L)
    (hn : ∀ e, (flow L e).dual.NoPoly A T (-s))
    {a b : ℋ (ℝ → V 3 ι)} (hs : Ev (AdjSol l c B A T s a b))
    (hw : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 T) →
      Weak (H 3 ι) (-s) (a t) ∧ Weak (H 3 ι) (1-s) (b t))
    (ha : Small (H 3 ι) (-s) (a T - a 0)) (hb : Small (H 3 ι) (1-s) (b T - b 0)) :
    ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 T) →
      Small (H 3 ι) (-s) (a t) ∧ Small (H 3 ι) (1-s) (b t) := /-impl-/ by
  have g := h.regime_of hl fun a y hx => near_cv (hc a (Ev.all trivial) y trivial hx)
  have q := g.control
  have signs (e) : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 T) → Small (H 3 ι) (-s) (BySigns.sign l e a b t) := by
    refine (hn e).small (g.reg e).dual_reg h.pos (perP e h) (perB e h) (signOn e g) ?_
      (f := force l (.para c B) e b) ?_ ?_ (fun _ ht => small_force e q (hw _ ht).2) ?_ ?_
    · evt [hl, hs]; exact Ev.const_iff.mp (ct_sign e hl hs)
    · evt [hl, hs]; exact eqn e hl hs
    · intro t ht
      exact (hw t ht).1.sub (((q.back e).ts.eval t here).actW (hw t ht).2)
    · refine (ha.sub (((q.back e).ts.eval T here).actS hb)).congr ?_
      evt [hl, hs]; exact (jump e hl hs).symm
    · intro χ hχ hd t ht
      have hv := (hw t (Ev.all ht)).2.small (t := -s) (by price only)
      rw [← add_sub_cancel_right (-s) 1]
      refine (ext_small_opM ((q.graph e).ts.eval t here).ct hv ?_ χ hχ hd).congr ?_
      · intro ψ hψ hd
        refine (Small.zero _ _).congr ?_
        evt [hs]; exact (hs.ext ψ hψ hd t ht).2.symm
      · evt [hl, hs]; exact (local_sign e hl hs hχ hd ht).symm
  intro t ht
  have hv := (hw t ht).2
  have u : Small (H 3 ι) (1-s) (b t) :=
    (((q.param.ts.eval t here).actS ((signs true t ht).sub (signs false t ht))).add
      ((q.remainder.ts.eval t here).gainS hv)).congr
      ((q.triangular t (a t) hv.has).mono fun g => g.symm)
  exact ⟨((signs false t ht).add (((q.back false).ts.eval t here).actS u)).congr
    (Ev.all (sub_add_cancel ..)), u⟩

variable {a b : ℝ → V 3 ι}

/-- Regularity improvement across a band passing the trapping test. -/
theorem adj_upgrade (h : Osc L T) (hs : AdjSol L c B A T s a b)
    (hn : ∀ k ∈ Icc r s, ∀ e, (flow L e).dual.NoPoly A T (-k))
    (ha : (H 3 ι).Has (-r) (a T - a 0)) (hb : (H 3 ι).Has (1-r) (b T - b 0)) :
    AdjSol L c B A T r a b := /-impl-/ by
  refine arch_back (fun k => AdjSol L c B A T k a b) zero_lt_one s
    (fun k hk => ⟨hs.disp.lower (neg_le_neg hk), hs.vel.lower (sub_le_sub_left hk _),
      hs.ext, hs.der⟩) fun k hk ih => ?_
  have prev : AdjSol L c B A T (min s (k+1)) a b := by
    rcases min_choice s (k+1) with h | h <;> rw [h]
    · exact hs
    · exact ih
  exact step h prev (min_le_right ..)
    (fun _ hj => hn _ ⟨hk.trans hj.1, le_of_le_min_left hj.2⟩)
    (ha.lower (neg_le_neg hk)) (hb.lower (sub_le_sub_left hk _))

/-- Extracting the pair of signs for the critical band. -/
theorem adj_extract (h : Osc L T) (hs : AdjSol L c B A T (r+1) a b)
    (ha : (H 3 ι).Has (1-r) (a T - a 0)) (hb : (H 3 ι).Has (2-r) (b T - b 0)) :
    ∃ y : Bool → ℝ → V 3 ι,
      (∀ e,
        (H 3 ι).ContOn (-1) (y e) (Icc 0 T) ∧
        (H 3 ι).Has 1 (y e T - y e 0) ∧
        Exterior A 1 (y e) (Icc 0 T) ∧
        ∃ Q g, Generator (((flow L e).shift r).dual) Q ∧
          (H 3 ι).ContOn 1 g (Icc 0 T) ∧ Eqn (Icc 0 T) Q (y e) g) ∧
      FromSigns T y 1 (dispSym L) (up (1-r) (a T)) ∧
      FromSigns T y 0 (velSym L) (up (1-r) (b T)) := /-impl-/ by
  refine ⟨dualPart L a b r, fun e => ?_,
    h.ctrl.recover (Ev.all (hs.disp.has h.right)) (Ev.all (hs.vel.has h.right)) (fun _ => rfl)⟩
  have hy := ct_sign e h hs
  refine ⟨Ev.const_iff.mp (hy.lift _), ?_, ?_,
    _, _, h.ctrl.generator e r,
    Ev.const_iff.mp ((ct_force (c := c) (B := B) e h (Ev.all hs.vel)).lift (-r)), ?_⟩
  · rw [dualPart, dualPart, ← up_sub, has_up, ← sub_eq_add_neg]
    exact jump_has e h hs ha (hb.lower (by price only))
  · have ho := (exterior e h hs (1-r)).op isOpen_univ (subset_univ _)
      (wt_op (-r)).ts (Ev.const_iff.mp hy)
    rw [show 1-r - -r = 1 by ring] at ho
    simpa only [wt_act] using! ho
  · refine ((eqn e h hs).up (-r)).congr (fun _ _ => rfl) ?_
    intro t ht
    simp only [up_add, dualPart, conjugate, Ev.const_iff.mp
      (((h.ctrl.back e).ts.eval t here).shift_act (-r) (hy.has (Ev.all ht)))]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

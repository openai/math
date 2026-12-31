module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Porta
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Record
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.KPhaseEstimates

/-!
# Working tables

Choose a world suited to the observed workspace, short or long.
The normalized rise is a good window weight on the whole time collar;
in the short case it is identically zero.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Relay.Rudder

open Analysis.AsymptoticField Set Filter PressureFeedback SymbolAlgebra NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

section
/-- Workspace at one time collar. Used on either the original or
the skim deck. -/
structure Table (e : Ship) (g : Deck) (b : ℝ) (w : World Index) : Prop
    extends board : Board e g b g.stop w where
  yard : e.Yard g
  pass : Passes e g b

namespace Table

variable {e : Ship} {g : Deck} {b : ℝ} {w : World Index}
variable (h : Table e g b w)
include h

lemma sea : w.U = g.sea b := h.U
lemma span : g.span ⊆ w.U := h.board.span
lemma S : w.S = g.labels b := by rw [World.S, h.sea, h.W]; rfl

lemma lane : g.lanes ⊆ w.W := by
  rw [h.W]
  obtain ⟨_, _, hc, hs⟩ := h.yard.inset
  exact h.yard.lanes_core.trans (hc.trans hs)

lemma pose : e.Pose g b := h.pass.clearance.toPose

end Table

abbrev rate (i : Fin 3) := if i = 2 then vert else horiz

private def lab (g : Deck) (b : ℝ) (t : 𝓡) : World Index where
  U := (watch g t).sea b
  W := g.W
  start := g.start
  bt := b
  dx i := cpowN (rate i)
  da i := cpowN (Deck.angleRate i)

omit [Params] in
private lemma box {I : Type} [Fintype I] (a : I → ℝ) (x : I → 𝓡) :
    ‖(fun i => cpowN (a i)) * x‖ ≤ 1 ↔ ∀ i, ‖x i‖ ≤ exp (-a i) := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' (fun i => ?_)
  rw [Pi.mul_apply, norm_mul, norm_cpowN, Real.exp_neg, ← one_div,
    le_div_iff₀' (Real.exp_pos _)]

section
variable [Separated p] {e : Ship} {g : Deck} {b : ℝ} {t : 𝓡}

private lemma ok (r : e.Ready g) (b0 : 0 ≤ b) (ht : t ∈ g.span) :
    (lab g b t).OK where
  bt := b0
  dx _ := cpowN_pos _
  da _ := cpowN_pos _
  start := (watch g t).span_subset_sea _ ⟨le_rfl, ht.1⟩
  ord := (watch g t).ordConnected_sea _
  span v hv := by
    obtain ⟨s, hs, k⟩ := hv
    change ‖v - g.start‖ ≤ 1
    rw [← sub_add_sub_cancel v s]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (k.le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr b0)))
      ((norm_mono (sub_nonneg.mpr hs.1) (sub_le_sub (hs.2.trans ht.2) le_rfl)).trans r.short))
  u_add {v s} hv hs := by
    apply (watch g t).ball_subset_sea hv
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  w_add hx hy := r.rim _ hx _ (dirs_mono le_rfl (by separate : _ ≤ vert)
    ⟨norm_zero.trans_le (Real.exp_pos _).le, (box rate _).mp hy.le⟩)
  ne := r.ne

private lemma arrange (r : e.Ready g) (ht : t ∈ g.span)
    (hb : Ship.boom ≤ b) (full : (watch g t).full b) :
    ∃ w, Board e g b t w := by
  let w := lab g b t
  have h : w.OK := ok r ((by separate : 0 ≤ Ship.boom).trans hb) ht
  refine ⟨w, h, rfl, rfl, rfl, full, rfl, fun _ => norm_cpowN _, fun _ => norm_cpowN _, ?_, ?_⟩
  · ext x
    simp only [World.dirs, w, World.cap, lab, Prod.norm_def, max_le_iff, box,
      Deck.cap, dirs, mem_ofPred_eq, and_assoc]
  unfold Ship.boost
  constructor
  · exact ⟨Expo.gain, fun _ _ _ _ =>
      (abs_of_nonneg (e.rise_range ..).1).trans_le (e.rise_range ..).2⟩
  · intro u _ x _ s hs
    rw [mem_uIcc] at hs
    rcases hs with hs | hs
    · exact e.rise_mono _ (add_le_add_left hs.2 _)
    rw [r.low _ (s + w.start) ((add_le_of_nonpos_left hs.2).trans r.start.le)]
    exact (e.rise_range ..).1
  · rw [h.box_bt, h.box_b, neg_zero, Real.exp_zero]
    intro u _ x _ s hs y hy
    rw [Metric.mem_ball, dist_eq_norm] at hs hy
    have m : ‖w.dx * (w.dx⁻¹ * y - w.dx⁻¹ * x)‖ < 1 := by
      rwa [mul_sub, h.dx_inv, h.dx_inv]
    rw [e.rise_time _ (by rw [add_sub_add_right_eq_sub]
                          exact hs.le.trans (Real.exp_le_exp.mpr (neg_le_neg hb)) :
      ‖s + w.start - (u + w.start)‖ ≤ _)]
    apply r.locality
    have hz := (box rate _).mp m.le 2
    simp only [rate, ↓reduceIte] at hz
    exact hz.trans (Real.exp_le_exp.mpr (by separate))

end

variable [Separated p] [NearlyInternal.ColKernelTheory] {e : Ship} {g : Deck}

lemma tables (r : e.Ready g) : ∀ᶠ b in atTop,
    (∃ w, Table e g b w) ∧ (∃ w, Table e (g.skim e.early) b w) := by
  let d := g.skim e.early
  have phase : Regular g.phase := r.phase.symm ▸ FinalInsertion.Phrase.reg r.reed
  have yard : e.Yard d := r.toYard.skim _
  have span := r.start.trans_le r.early
  filter_upwards [
    Porta.passes e g phase span r.toYard r.pose,
    Porta.passes e d phase r.start yard (r.pose.imp fun _ h => h.skim r.early),
    g.eventually_full span, d.eventually_full r.start, eventually_ge_atTop Ship.boom
  ] with b long short full skim hb
  obtain ⟨_, board⟩ := arrange r ⟨span.le, le_rfl⟩ hb full
  obtain ⟨_, other⟩ := arrange r ⟨r.start.le, r.early⟩ hb skim
  exact ⟨⟨_, board, r.toYard, long⟩, ⟨_, { other with }, yard, short⟩⟩

end

/-!
# Exposing fields at a table

World symbols on deck labels.
-/

section
/-- Score workspace. -/
structure Bearing (e : Ship) (g : Deck) (b : ℝ)
    {w : World Index} (s : Score w 16) : Prop
    extends table : Table e g b w where
  solo : Flight.Solo s probe
  slot : s.slot = FinalInsertion.Master.slot
  ell : s.ell = FinalInsertion.Master.ell
  theta : s.phase.theta = g.phase
  d0 : s.d0 = 1
  core : s.core = g.core
  active (i) (x) : x.1 ∈ w.W → s.Active i x → x.1 ∈ g.lanes
  grad (i : Index) (x) : x.1 ∈ w.W → ∀ t ∈ w.U,
    w.pathV x (s.phase.grad i) t = e.reed.grad i x.1

variable {e : Ship} {g : Deck} {b : ℝ} {w : World Index}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace Table

variable (h : Table e g b w)
include h

lemma area : w.U ×ˢ w.W = g.area b := by rw [h.sea, h.W]; rfl

lemma symbol {f : Relay.Pt → E} (hf : g.Symbol b vert f) : w.Nice f where
  reg := h.S.symm ▸ hf.reg
  loops := by unfold World.Loops; rw [h.S]; exact hf.periodic
  jet := by rw [h.S, h.dirs]; exact hf.jet

variable [ModelVectorSpace E E₀]

lemma nice_aside {f : Tx → E} (hf : g.Speed b f) : w.Nice (aside f) where
  reg := by
    rw [h.S]
    exact hf.reg.comp (.prod (.fst .id) (.fst (.snd .id))) fun _ hz => ⟨hz.1, hz.2.1⟩
  loops _ _ _ := by simp [aside, ea]
  jet := by
    rw [h.S, h.dirs]
    let L : Relay.Pt →L[𝓡] Tx :=
      (ContinuousLinearMap.fst ..).prod ((ContinuousLinearMap.fst ..).comp
        (ContinuousLinearMap.snd ..))
    exact hf.jet.imp fun _ j z hz =>
      (j (L z) ⟨hz.1, hz.2.1⟩).comp (PositiveOrderJetBound.of_clm _ zero_mem_dirs (fun _ hx => hx.1))

lemma speed {f : Tx → E} (hf : w.Nice (aside f)) : g.Speed b f := by
  let L : Tx →L[𝓡] Relay.Pt :=
    (ContinuousLinearMap.fst ..).prod ((ContinuousLinearMap.snd ..).prod 0)
  have m : MapsTo L (g.area b) w.S := fun _ hz => h.S.symm ▸ ⟨hz.1, hz.2, trivial⟩
  have j (z) : PositiveOrderJetBound (dirs b vert) L z w.dirs := by
    rw [h.dirs]
    exact PositiveOrderJetBound.of_clm _ Deck.zero_mem_cap (fun _ hx =>
      ⟨hx, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩)
  exact ⟨hf.reg.comp (.clm .id _) m, hf.jet.imp fun _ k z hz => (k _ (m hz)).comp (j z)⟩

end Table

namespace Table

variable (h : Table e g b w)
include h

lemma normV {y : DifferentialLayer.Vec w.Sym} {A : ℝ} :
    ‖y‖ ≤ A ↔ ∀ t ∈ g.span, ∀ x : Venue Index, x.1 ∈ w.W → ‖w.pathV x y t‖ ≤ A := by
  refine ⟨fun r _ _ _ _ => (SymbolAlgebra.A.norm_vec_le ..).trans r, fun r => ?_⟩
  refine (SymbolAlgebra.A.norm_le_iff_vec _).mpr fun q hq => ?_
  rw [← h.world.here_there q]
  have m := h.world.there_mem.mpr hq
  exact h.extrapolate (Beat.of_nice (h.world.nice_vec y) m.2.1 subset_rfl subset_rfl)
    m.1 (fun _ hs _ => r _ hs _ m.2.1)

end Table

/-- Plain world gauge. -/
abbrev plain (w : World Index) := Gauge.norm w.Sym

omit [Params] in
lemma plainV {y : DifferentialLayer.Vec w.Sym} {A : ℝ} : (plain w).vec.B y A ↔ ‖y‖ ≤ exp A :=
  (pi_norm_le_iff_of_nonempty _).symm

end

/-!
# Cleared keel

Positions written at the table. Their absolute deformations are
close. On each section we may read position-gradient and vorticity
just by differentiation on the section.
-/

open Screen

variable {e : Ship} {g : Deck} {b : ℝ} {w : World Index}
variable {s : Score w 16}

/-- Cleared position as symbol. -/
def clearY (w : World Index) (e : Ship) :=
  w.writeV (aside e.CY)

/-- True root position as symbol. -/
def trueY (w : World Index) (e : Ship) :=
  w.writeV (aside e.RY)

namespace Table

variable (h : Table e g b w)
include h

lemma clear_line : Line (clearY w e) (aside e.CY) :=
  .write h.world (h.nice_aside h.pose.cy)

lemma true_line : Line (trueY w e) (aside e.RY) :=
  .write h.world (h.nice_aside h.pose.ry)

lemma le_line {y : DifferentialLayer.Vec w.Sym}
    {Y : Tx → AsymptoticVector3} (l : Line y (aside Y)) (A : ℝ) :
    ‖y‖ ≤ A ↔ g.Le Y A := by
  rw [h.normV]
  have path (t) (ht : t ∈ g.span) (x : Venue Index) (hx : x.1 ∈ w.W) :
      w.pathV x y t = Y (t, x.1) :=
    l _ ⟨h.span ht, hx, trivial⟩
  constructor
  · rintro r ⟨t, x⟩ ⟨ht, hx⟩
    rw [← h.W] at hx
    exact (congrArg norm (path t ht (x, 0) hx)).symm.trans_le (r _ ht _ hx)
  · intro r t ht x hx
    rw [path _ ht _ hx]
    exact r _ ⟨ht, h.W ▸ hx⟩

lemma paid {y : DifferentialLayer.Vec w.Sym}
    {Y : Tx → AsymptoticVector3} (l : Line y (aside Y)) {A : ℝ}
    (hY : g.Le Y (exp A)) : (plain w).vec.B y A :=
  plainV.mpr ((h.le_line l _).mpr hY)

end Table

omit [Params] in
lemma line_sub {u v : DifferentialLayer.Vec w.Sym}
    {U V : Tx → AsymptoticVector3} (l : Line u (aside U))
    (m : Line v (aside V)) : Line (u - v) (aside (U - V)) := by
  intro q hq
  rw [A.vec_sub, l _ hq, m _ hq]
  rfl

/-- Absolute deformation for the cleared position. -/
def clearF (s : Score w 16) (e : Ship) :=
  s.stack.deform (clearY w e)

namespace Bearing

variable (h : Bearing e g b s)
include h

lemma ok : s.OK := h.solo.ok

lemma frame : Plate (clearF s e).1 (aside (MovingDomain.frame e.CY)) :=
  h.clear_line.frame h.ok h.d0

lemma spin_on {y : DifferentialLayer.Vec w.Sym}
    {Y : Tx → AsymptoticVector3} {ξ : Ang} (k : s.RepV ξ y Y)
    {z} (hz : z ∈ D w) :
    A.mat (s.phase.seat ξ z) (DifferentialLayer.beta (s.stack.deform y)) = spin Y z := by
  have first : EqOn (fun p => A.mat (s.phase.seat ξ p) (s.stack.deform y).1)
      (MovingDomain.frame Y) (D w) := fun _ => k.frame h.ok h.d0
  have vel : (s.stack.deform y).2 = (s.stack.deform y).1.map A.dt :=
    Matrix.ext fun _ j => (h.ok.stackLaws.tx j _).symm
  have second : A.mat (s.phase.seat ξ z) (s.stack.deform y).2 =
      MovingDomain.dot (MovingDomain.frame Y) z := by
    rw [vel]
    exact (h.ok.phase.dt_mat h.world _ _ hz).trans (dirDerivWithin_congr_near
      (first.eventuallyEq_of_mem ((h.world.open_U.prod h.world.open_W).mem_nhds hz)) _)
  simp only [DifferentialLayer.beta, A.mat_sub, A.mat_mul, A.mat_transpose]
  have eq : A.mat _ _ = _ := first hz
  rw [eq, second]
  rfl

lemma spin_line {y : DifferentialLayer.Vec w.Sym}
    {Y : Tx → AsymptoticVector3} (l : Line y (aside Y)) :
    Plate (DifferentialLayer.beta (s.stack.deform y)) (aside (spin Y)) := by
  rintro ⟨t, x, θ⟩ hp
  have k : s.RepV (-s.phase.theta x + θ) y Y := l.sectionAt h.d0 _
  simpa [Phase.seat, aside] using h.spin_on k (z := (t, x)) ⟨hp.1, hp.2.1⟩

lemma B : Plate (DifferentialLayer.beta (clearF s e)) (aside (spin e.CY)) :=
  h.spin_line h.clear_line

lemma volume {y : DifferentialLayer.Vec w.Sym} {Y : Tx → AsymptoticVector3} (l : Line y (aside Y))
    (d : ∀ z ∈ g.area b, (MovingDomain.frame Y z).det = 1) :
    (s.stack.deform y).1.det = 1 := by
  apply h.world.ext
  intro q hq
  have first : A.mat (w.here q) (s.stack.deform y).1 = MovingDomain.frame Y (q.1, q.2.1) :=
    l.frame h.ok h.d0 q hq
  rw [A.det_apply, first]
  exact d _ (h.area ▸ ⟨hq.1, hq.2.1⟩)

lemma det : (clearF s e).1.det = 1 :=
  h.volume h.clear_line fun _ hz => (h.pose.place _ hz.1).vol _ hz.2

lemma true_det : (s.stack.deform (trueY w e)).1.det = 1 :=
  h.volume h.true_line h.pose.vol

lemma pref {y : DifferentialLayer.Vec w.Sym} {Y : Tx → AsymptoticVector3} (l : Line y (aside Y)) :
    DifferentialLayer.VPred (s.stack.pref 0) y := by
  intro j
  have quiet (q) (hq : q ∈ w.S) (θ) :
      y j (w.here (q.1, q.2.1, θ)) = y j (w.here q) :=
    congrFun ((l (q.1, q.2.1, θ) ⟨hq.1, hq.2.1, trivial⟩).trans (l q hq).symm) j
  exact ⟨h.world.early_iff.mpr fun q hq θ _ => quiet q hq θ, fun q hq _ _ _ => quiet q hq _⟩

variable [Separated p]

lemma dx_cost {a : w.Sym} (e0 : s.Early 0 a) {r} {u}
    (hw : A.GoodWeight w.box u) (ha : (A.amp u).B a r) (j) :
    (A.amp u).B (s.stack.dx j a) (r + vert) := by
  have dx := Gauge.B.amp_dx ha hw j
  rw [h.world.box_b, add_zero] at dx
  have coef : ‖(A.const (w.dx j) : w.Sym)‖ ≤ exp vert := by
    rw [A.norm_const, h.dx, Real.exp_le_exp]
    split <;> separate
  change (A.amp u).B (s.full j a) _
  rw [e0.zero_full, s.diag_one h.d0, one_smul, add_comm]
  exact Gauge.B.amp_mul_left dx coef

lemma jac_cost {y : DifferentialLayer.Vec w.Sym} (e0 : DifferentialLayer.VPred (s.stack.pref 0) y)
    {r} (hy : (plain w).vec.B y r) :
    (plain w).mat3.B (DifferentialLayer.jacobian s.stack.dx y) (r + vert) := by
  unfold plain at *
  rw [← A.amp_zero] at hy ⊢
  exact fun i j => h.dx_cost (e0 i).1 (A.goodWeight_const ..) (hy i) j

lemma jac_paid {y : DifferentialLayer.Vec w.Sym} {Y : Tx → AsymptoticVector3} (l : Line y (aside Y))
    {r : ℝ} (c : g.Le Y (exp r)) :
    (plain w).mat3.B (DifferentialLayer.jacobian s.stack.dx y) (r + vert) :=
  h.jac_cost (h.pref l) (h.paid l c)

lemma cheap : (plain w).defo.B (clearF s e) (p.B 812.1) := by
  apply Gauge.B.mono _ (by separate : vert + vert ≤ _)
  exact ⟨h.jac_paid h.clear_line h.pose.cy_le,
    h.jac_paid (h.clear_line.velocity h.ok h.d0) h.pose.vel_le⟩

lemma root : Flight.Root s (clearF s e) :=
  ⟨Stack.Structure.pref_deform h.ok.stackLaws
    (h.pref h.clear_line), h.det, h.cheap.mono (by separate)⟩

lemma tiny : (plain w).defo.B (s.stack.deform (trueY w e) - clearF s e) (-p.B 819) := by
  apply Gauge.B.mono _ (by separate : -p.B 820 + vert ≤ _)
  have y := h.jac_paid (line_sub h.true_line h.clear_line) h.pose.tiny
  have v := h.jac_paid (line_sub (h.true_line.velocity h.ok h.d0)
    (h.clear_line.velocity h.ok h.d0)) h.pose.tiny_vel
  rw [DifferentialLayer.jacobian_sub] at y v
  exact ⟨y, v⟩

end Bearing

/-- Bearing and flight through apertures with absolute deformation. -/
structure Rig (e : Ship) (g : Deck) (b : ℝ)
    (s : Score w 16) (f : Flight w 16) : Prop extends
    bearing : Bearing e g b s where
  ready : f.Ready s probe
  first : f.F 0 = clearF s e

end PressureFeedback.Relay.Rudder

end

end OAI.MathematicalPhysics.NavierStokes

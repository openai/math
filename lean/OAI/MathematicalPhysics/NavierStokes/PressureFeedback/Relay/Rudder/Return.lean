module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Rudder.PreparingRFStabilityEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReplayEstimates

/-!
# Response from leaf to clearance

Paper III RF.r. Construction of the low pressure candidate; estimates later.
We use replay to recognize the candidate in the coupled slots.
Here we relate the section div-curl and vorticity identities to the
stack algebra, apply the backward return, take the result to the
cleared positions, and predict the stress by the leading calculation.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Relay.Rudder

open Analysis.AsymptoticField Set Filter PressureFeedback SymbolAlgebra NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] {w : World Index}

open Screen

/-! ## Reading div-curl and force -/

section Algebra
omit [Params]
variable {y : DifferentialLayer.Vec w.Sym} {Y : Relay.Pt → AsymptoticVector3}
  {M : DifferentialLayer.Mat3 w.Sym} {N : Relay.Pt → AsymptoticMatrix3}

lemma line_mulVec (a : Plate M N) (b : Line y Y) :
    Line (M *ᵥ y) (fun q => N q *ᵥ Y q) := by
  intro q hq
  rw [A.vec_mulVec, a _ hq, b _ hq]

lemma plate_adj (a : Plate M N) :
    Plate M.adjugate (fun q => (N q).adjugate) := by
  intro q hq
  rw [A.mat_adjugate, a _ hq]

end Algebra

namespace Bearing
variable {e : Ship} {g : Deck} {b : ℝ} {s : Score w 16} (h : Bearing e g b s)
  {y : DifferentialLayer.Vec w.Sym} {Y : Relay.Pt → AsymptoticVector3}
include h

lemma all_sections (P : Relay.Pt → Prop) :
    (∀ q ∈ w.S, P q) ↔ ∀ ξ, ∀ z ∈ g.area b, g.sect ξ P z := by
  rw [← h.area]
  refine ⟨fun k _ _ hz => k _ (at_pt hz _), ?_⟩
  rintro k ⟨t, x, θ⟩ hq
  simpa [Deck.sect] using k (-g.phase x + θ) (t, x) ⟨hq.1, hq.2.1⟩

lemma seat (ξ z) :
    w.here (z.1, z.2, g.phase z.2 + ξ) = s.phase.seat ξ z := by
  rw [Phase.seat, h.theta]

lemma carried (a : Line y Y) (ξ) : s.RepV ξ y (g.sect ξ Y) := by
  unfold Deck.sect
  rw [← h.theta]
  exact a.sectionAt h.d0 ξ

lemma at_area : g.area b ⊆ D w := h.area.symm.subset

lemma jacobian (a : Line y Y) (ξ) {z} (hz : z ∈ g.area b) :
    A.mat (s.phase.seat ξ z) (DifferentialLayer.jacobian s.stack.dx y) =
      MovingDomain.frame (g.sect ξ Y) z :=
  (h.carried a ξ).frame h.ok h.d0 (h.at_area hz)

lemma div_iff (a : Line y Y) :
    DifferentialLayer.divergence s.stack.dx y = 0 ↔ ∀ ξ, ∀ z ∈ g.area b,
      cdiv univ (MovingDomain.freeze (g.sect ξ Y) z.1) z.2 = 0 := by
  have ext {d : w.Sym} : d = 0 ↔ ∀ q ∈ w.S, d (w.here q) = 0 :=
    ⟨by rintro rfl; exact fun _ _ => rfl, fun k => h.world.ext k⟩
  change (DifferentialLayer.jacobian s.stack.dx y).trace = _ ↔ _
  rw [ext, h.all_sections]
  refine forall_congr' fun ξ => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [Deck.sect, h.seat, A.trace_apply, h.jacobian a ξ hz, MovingDomain.frame, trace_jacobianWithin]

lemma curl_iff (a : Line y Y) :
    DifferentialLayer.curl s.stack.dx y = 0 ↔ ∀ ξ, ∀ z ∈ g.area b,
      ccurl univ (MovingDomain.freeze (g.sect ξ Y) z.1) z.2 = 0 := by
  have ext {d : DifferentialLayer.Vec w.Sym} : d = 0 ↔ ∀ q ∈ w.S, A.vec (w.here q) d = 0 :=
    ⟨by rintro rfl; exact fun _ _ => rfl, fun k => h.world.vec_ext k⟩
  rw [ext, h.all_sections]
  refine forall_congr' fun ξ => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [Deck.sect, h.seat]
  change _ ↔ axial (MovingDomain.frame _ _) = _
  rw [← h.jacobian a ξ hz]
  refine eq_iff_iff.mp (congrArg (· = 0) (funext fun i => ?_))
  rw [axial_apply]
  change (DifferentialLayer.curl _ y i) _ = _
  rw [DifferentialLayer.curl_apply]
  rfl

lemma primitive (a : Line y Y) :
    Line (s.stack.prim ∘ y)
      (fun q => intervalIntegral g.start q.1 (fun t => Y (t, q.2))) := by
  intro q hq
  rw [← h.start]
  exact (h.world.prim_vec y hq).trans (intervalIntegral_congr fun _ ht =>
    a _ ⟨h.world.ord.uIcc_subset h.world.start hq.1 ht, hq.2⟩)

variable {T : DifferentialLayer.Mat3 w.Sym} {S : Tx → AsymptoticMatrix3}

lemma inverse_frame :
    Plate (clearF s e).1.adjugate (aside (fun z => (MovingDomain.frame e.CY z)⁻¹)) := by
  intro q hq
  refine (plate_adj h.frame _ hq).trans (inv_of_det_one ?_).symm
  rw [← h.frame _ hq, ← A.det_apply, h.det]
  rfl

lemma force (a : Plate T (aside S)) :
    Line (DifferentialLayer.force s.stack.dx (clearF s e).1 T) (aside (Relay.force e.CY S)) := by
  intro q hq
  rw [DifferentialLayer.force, A.vec_mulVec, A.mat_transpose, h.frame _ hq]
  dsimp only [aside, Relay.force]
  refine congrArg (_ *ᵥ ·) (funext fun i => ?_)
  have row : Line (T i) (aside (fun z => S z i)) :=
    fun p hp => congrArg (fun M : AsymptoticMatrix3 => M i) (a p hp)
  rw [A.vec_apply, DifferentialLayer.div_apply,
    DifferentialLayer.divergence_trace, Matrix.trace_mul_comm,
    A.trace_apply, A.mat_mul, row.frame h.ok h.d0 _ hq, h.inverse_frame _ hq]
  rfl

variable {v : Tx → AsymptoticVector3}

lemma drift (a : Line y (aside v)) :
    Line (Stack.drift s.stack (clearF s e) y) (aside (shift g.toDesk e.CY v)) :=
  h.primitive (line_mulVec h.inverse_frame a)

lemma tilt (a : Line y (aside v)) :
    Plate ((Stack.steer s.stack (clearF s e) y).1 * (clearF s e).1.adjugate)
      (aside (tilt g.toDesk e.CY v)) := by
  have k : Line ((clearF s e).1 *ᵥ (Stack.drift s.stack) (clearF s e) y)
      (aside (fun z => MovingDomain.frame e.CY z *ᵥ shift g.toDesk e.CY v z)) :=
    line_mulVec h.frame (h.drift a)
  intro q hq
  rw [Stack.steer_first, A.mat_mul, k.frame h.ok h.d0 _ hq, h.inverse_frame _ hq]
  rfl

lemma discrepancy {u : Root} {m}
    (v : Line y (aside u.v)) (l : Line m (aside u.m)) (a : Plate T (aside u.S)) :
    Line (Stack.discrepancy s.stack (clearF s e) y m T)
      (aside (u.error g.toDesk e.CY)) := by
  intro q hq
  rw [Stack.discrepancy, Stack.integrated, A.vec_add, A.vec_add,
    h.primitive (h.force a) _ hq, A.vec_mulVec, l _ hq, A.mat_transpose, h.frame _ hq,
    line_mulVec h.B (h.drift v) _ hq]
  rfl

end Bearing

/-! ## Reading the leaf -/

namespace Cruise

variable (P : Cruise w)

/-- The replay on a leaf candidate. -/
def back (l : Leaf) : Replay w.Sym 16 where
  s := P.stack
  y := P.r.y
  v := P.r.v
  leaf := w.writeV l.a
  k := w.writeV l.k
  pulse := P.pulse
  lane := P.Muted

lemma f_eq (l) : (P.back l).f = P.F := rfl

lemma frame (l) : Plate (P.back l).leafF.1 P.g.F := by
  rw [Replay.leafF, P.f_eq]
  refine (P.rig.all_sections _).mpr fun ξ z hz => ?_
  rw [Deck.sect, P.rig.seat]
  exact (P.rig.jacobian P.carriage.leaf ξ hz).trans (P.rig.pose.jac ξ hz)

lemma spin (l) : Plate (DifferentialLayer.beta (P.back l).leafF) P.g.B := by
  rw [Replay.leafF, P.f_eq]
  refine (P.rig.all_sections _).mpr fun ξ z hz => ?_
  rw [Deck.sect, P.rig.seat]
  exact (P.rig.spin_on (P.rig.carried P.carriage.leaf ξ) (P.rig.at_area hz)).trans
    (P.rig.pose.spin ξ hz)

lemma label : w.S ⊆ P.g.labels P.b := P.rig.S.subset

lemma vorticity (l) {q} (hq : q ∈ w.S) (a) :
    A.mat (w.here q) (DifferentialLayer.beta (P.back l).leafF) *ᵥ a =
      -crossProduct a (P.e.flux q.2) := by
  rw [P.spin l q hq, P.rig.pose.flux q (P.label hq)]

lemma static (l) :
    (DifferentialLayer.beta (P.back l).leafF).map A.start =
      DifferentialLayer.beta (P.back l).leafF := by
  refine P.rig.world.mat_ext fun q hq => ?_
  rw [P.rig.world.initial_mat _ hq]
  exact Matrix.ext_of_mulVec_single fun _ =>
    (P.vorticity l (q := (w.start, q.2)) ⟨P.rig.world.start, hq.2⟩ _).trans (P.vorticity l hq _).symm

lemma core (l) : DifferentialLayer.MPred P.s.Seal (DifferentialLayer.beta (P.back l).leafF) := by
  intro i j q hq lo
  rw [P.rig.core] at lo
  have z : P.e.flux q.2 = 0 :=
    P.rig.pose.supported _ ⟨(P.label hq).2.1, fun h => lo (P.rig.yard.active_core h)⟩ _
  have mz : A.mat (w.here q) (DifferentialLayer.beta (P.back l).leafF) = 0 := by
    refine Matrix.ext_of_mulVec_single fun _ => ?_
    rw [P.vorticity l hq, z, map_zero, neg_zero, Matrix.zero_mulVec]
  exact congrArg (fun M : AsymptoticMatrix3 => M i j) mz

lemma inset {x} (hx : P.Muted x) : P.s.Seal x :=
  fun q hq k => hx q hq fun a => k (P.rig.core.symm ▸ P.rig.yard.lanes_core a)

section

variable {p₀ : Post} {l : Leaf} (c : Candidate P.g P.b vert p₀ l)
include c

lemma k : Line (P.back l).k l.k :=
  .write P.rig.world (P.rig.symbol c.k.toSymbol)

lemma k_core : DifferentialLayer.VPred P.s.Seal (P.back l).k :=
  fun i q hq lo => congrFun ((P.k c q hq).trans
    (c.core q (P.label hq) (P.rig.core ▸ lo))) i

lemma a : Line (P.back l).leaf l.a :=
  .write P.rig.world (P.rig.symbol c.a.toSymbol)

lemma v : Line ((P.back l).leafF.1 *ᵥ (P.back l).leaf) (l.v P.g) :=
  line_mulVec (P.frame l) (P.a c)

lemma grad : Line ((P.back l).k - DifferentialLayer.gram
    (P.back l).leafF *ᵥ (P.back l).leaf) (l.grad P.g) := by
  intro q hq
  rw [DifferentialLayer.gram, ← Matrix.mulVec_mulVec, A.vec_sub, A.vec_mulVec, A.mat_transpose,
    P.k c q hq, P.v c q hq, P.frame l q hq]
  rfl

lemma sane_leaf : DifferentialLayer.VPred (w.Sane probe) (P.back l).leaf := by
  intro i t ht x hx θ
  refine Eq.mpr (congrArg StdBandR (funext fun ξ => ?_))
    (c.a.tame (t, x, θ) (P.label ⟨ht, hx, trivial⟩) i)
  exact congrFun (P.a c _ ⟨ht, hx, trivial⟩) i

lemma quiet_leaf (i) :
    DifferentialLayer.VPred P.Muted ((P.s.cell i).avg ∘ (P.back l).leaf - (P.back l).leaf) := by
  intro j q hq hn
  refine sub_eq_zero.mpr (Score.avg_local P.rig.world i (O := P.g.lanesᶜ)
    (f := (P.back l).leaf j) ?_ q hq hn)
  rintro ⟨t, x, θ⟩ hq lo k _ u
  simp only [ea, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have hz := P.label hq
  exact congrFun ((P.a c (t, x, θ + u • Pi.single k 1) ⟨hq.1, hq.2.1, trivial⟩).trans
    ((c.a.quiet _ hz.1 _ ⟨hz.2.1, lo⟩ _ _).trans (P.a c _ hq).symm)) j

lemma defect :
    Displays P.g (P.back l).defect (l.defect P.g P.call.pulse) := by
  intro t ht x hx θ
  have hz : (t, x, θ) ∈ w.S := ⟨P.rig.span ht, hx, trivial⟩
  rw [World.pathV, Replay.defect, Replay.act, A.vec_sub, A.vec_smul, A.vec_add,
    P.k c _ hz, A.vec_mulVec, P.spin l _ hz]
  change _ = _ + _ *ᵥ A.vec _ (P.s.stack.prim ∘ (P.back l).leaf) - _
  rw [P.rig.primitive (P.a c) _ hz, Leaf.defect,
    P.playsPulse (x, θ) (P.rig.W ▸ hx) t ht]
  rfl

omit c in
lemma displays {a : DifferentialLayer.Vec w.Sym} {F} (h : Line a F) : Displays P.g a F :=
  fun _ ht _ hx _ => (h _ ⟨P.rig.span ht, hx, trivial⟩).symm

end

/-! ### Replaying -/

variable [Separated p]

lemma launch : P.s.stack.LaunchCov last P.pulse := by
  refine ⟨funext P.plays.static, funext fun i => (P.arena.final_avg (P.pulse i)).trans ?_⟩
  have z : A.avg FirstVariation.probe (P.pulse i) = 0 := (P.plays.actuator i).2.1
  rw [z, map_zero, Pi.zero_apply]

lemma dual (i) : P.s.Dual i FirstVariation.fee := by
  intro k hk
  obtain ⟨v, q, r, d⟩ := P.rig.solo.dual i k hk
  exact ⟨v, q, fun j => (r j).trans (Real.exp_le_exp.mpr (by separate)), d⟩

section
variable {p₀ : Post} {l : Leaf} (c : Candidate P.g P.b vert p₀ l)
include c

lemma good : (P.back l).Good P.arena.tight FirstVariation.fee FirstVariation.solverGap where
  toGood := P.arena.solid P.arena.wall_edges.2
  large := by separate
  last := fun _ _ h => (not_le_of_gt (Fin.castSucc_lt_last _) h).elim
  fast i := P.rig.ok.fastHom_window (P.dual i) _ _
  lanes := P.ideal
  inset := P.inset
  pref_y := P.carriage.node
  vol := P.carriage.vol
  pref_v := P.carriage.voice
  muted i j q hq lo := congrFun (P.carriage.lanes i q hq lo) j
  bound_v i := (P.tightVoice i).mono (by separate)
  y_child := P.carriage.lift
  push := P.carriage.push
  static := P.static l
  supported := P.core l
  leaf_div := (P.rig.div_iff (P.a c)).mpr fun ξ _ hz => c.div ξ _ hz.1 _ hz.2
  curl_k := (P.rig.curl_iff (P.grad c)).mpr fun ξ _ hz => c.curl ξ _ hz.1 _ hz.2
  k_core := P.k_core c
  quiet := P.quiet_leaf c
  pulse_launch := P.launch
  pulse_core i := P.inset (P.plays.actuator i).2.2

lemma wake : P.Wake (fun j => FirstVariation.base ((P.back l).S j)) where
  child := (P.good c).base_child
  stress := (P.good c).base_S
  tip := by rw [Replay.S_last]; rfl

lemma priced :
    (P.back l).Priced P.arena.tight P.final FirstVariation.fee FirstVariation.solverGap where
  valid := P.good c
  bound_F j := by rw [P.f_eq]; exact ((P.wake c).bound j).mono (by separate)
  prices := P.arena.moduleGood (P.arena.window_good last)

lemma sane_a (j) : DifferentialLayer.VPred (w.Sane probe) ((P.back l).a j) := by
  cases j using Fin.lastCases with
  | last => rw [Replay.a_last]; exact P.sane_leaf c
  | cast i =>
    exact fun k => Asymptotic.Prism.sane_indep P.rig.world probe
      (P.quiet ((P.good c).pref_a i.castSucc k))

lemma sane_V (i) : DifferentialLayer.VPred (w.Sane probe) (FirstVariation.var ((P.back l).V i)) :=
  (P.good c).inv_var_V i (Asymptotic.Prism.saneInv probe P.rig.ok i) (P.carriage.sane i)
    (Asymptotic.Prism.sane_const probe _) (P.sane_a c _) (P.sane_a c _)

end

/-! ## To clearance -/

/-- Read a vector without angles. -/
def hear (y : DifferentialLayer.Vec w.Sym) := sample (free P.s).phase.theta 0 ((free P.s).physical y)

abbrev trueV (l) := P.hear (P.back l).current
abbrev trueM (l) := P.hear (P.back l).moment

section
omit [Separated p]

lemma true_root (l) : (P.back l).f 0 = P.s.stack.deform (trueY w P.e) :=
  congrArg P.s.stack.deform P.carriage.root

lemma true_plate (l) : Plate ((P.back l).f 0).1 (aside (MovingDomain.frame P.e.RY)) := by
  rw [P.true_root]
  exact P.rig.true_line.frame P.rig.ok P.rig.d0

lemma heard {y} (h : DifferentialLayer.VPred (P.stack.pref 0) y) :
    Line y (aside (P.hear y)) := by
  rw [P.stack_free] at h
  exact early_line P.rig.world P.rig.d0 h

lemma speed {y Y} (h : Line (w := w) y (aside Y)) : P.g.Speed P.b Y :=
  P.rig.speed (h.nice P.rig.world)

end

section
variable {p₀ : Post} {l : Leaf} (c : Candidate P.g P.b vert p₀ l)
include c

lemma true_velocity : Line (P.back l).current (aside (P.trueV l)) :=
  P.heard (P.good c).pref_current

lemma true_moment : Line (P.back l).moment (aside (P.trueM l)) :=
  P.heard (P.good c).pref_moment

lemma stitch : Stitch P.g.toDesk P.b P.e.RY (P.trueM l) (P.trueV l) where
  impulse := P.speed (P.true_moment c)
  field := P.speed (P.true_velocity c)
  core z hz lo :=
    have k := at_pt (P.rig.at_area hz) 0
    (P.true_moment c _ k).symm.trans (funext fun i =>
      (P.good c).core_moment i _ k (P.rig.core.symm ▸ lo))
  div z hz := by
    have line := line_mulVec (plate_adj (P.true_plate l)) (P.true_velocity c)
    rw [(P.good c).piola] at line
    exact (P.rig.div_iff line).mp ((P.good c).div_a 0) 0 z hz
  curl z hz := by
    have k : Plate ((P.back l).f 0).1ᵀ (aside (fun z => (MovingDomain.frame P.e.RY z)ᵀ)) := by
      intro q hq
      rw [A.mat_transpose, P.true_plate l q hq]; rfl
    exact (P.rig.curl_iff (line_mulVec k (line_sub (P.true_moment c) (P.true_velocity c)))).mp
      (P.good c).curl_moment 0 z hz

lemma collar (z) (hz : z ∈ P.g.zone) (lo : z.2 ∉ P.g.core) :
    P.trueV l z = P.g.sect 0 (l.v P.g) z := by
  have k : (z.1, z.2, P.g.phase z.2 + 0) ∈ w.S :=
    ⟨P.rig.span hz.1, P.rig.W.symm ▸ hz.2, trivial⟩
  refine (P.true_velocity c _ k).symm.trans (Eq.trans ?_ (P.v c _ k))
  rw [← sub_eq_zero, ← A.vec_sub]
  exact funext fun i => (P.good c).velocity_collar i _ k (P.rig.core.symm ▸ lo)

end

/-! ## Predicting the stress -/

abbrev sound (w : World Index) (v : Tx → AsymptoticVector3) := w.writeV (aside v)

abbrev C := clearF P.s P.e
def steer (v) := Stack.steer P.s.stack P.C (sound w v)
def early (v) := P.f.early P.s (P.steer v)

/-- Our choice of pressure response to a candidate: predicted stress
from Echo, matching velocity and momentum. The equation error hasn't
been estimated yet. -/
structure Reading (p₀ : Post) (l : Leaf) (u : Root)
    (f : FirstVariation.Fast w.box) (z : FirstVariation.Late w.box 16) : Prop where
  candidate : Candidate P.g P.b vert p₀ l
  response : Response P.g.toDesk P.b P.e.CY P.call.law p₀ u
  v : Match P.g.toDesk (P.trueV l) u.v
  m : Match P.g.toDesk (P.trueM l) u.m
  S : Plate (z.S 0) (aside u.S)
  varies : P.f.Varies P.s 0 (P.steer u.v)
  reads : SeedResponse.Reads P.play P.s P.f (P.steer u.v) f z

section
omit [Separated p]

lemma sounded {v} (h : P.g.Speed P.b v) : Line (sound w v) (aside v) :=
  .write P.rig.world (P.rig.nice_aside h)

lemma pref_C : DifferentialLayer.DPred (P.s.stack.pref 0) P.C :=
  Stack.Structure.pref_deform P.rig.ok.stackLaws (P.rig.pref P.rig.clear_line)

lemma varies {m v} (h : Stitch P.g.toDesk P.b P.e.CY m v) : P.f.Varies P.s 0 (P.steer v) where
  pref := Stack.Structure.pref_steer P.rig.ok.stackLaws P.pref_C (P.rig.pref (P.sounded h.field))
  beta := by rw [P.rig.first]; exact Stack.steer_beta _ P.rig.det _
  trace := by
    rw [P.rig.first]
    apply Stack.Structure.trace_steer P.rig.ok.stackLaws P.rig.det
    exact (P.rig.div_iff (line_mulVec (plate_adj P.rig.frame)
      (P.sounded h.field))).mpr fun _ => h.div

lemma early_root (v) : (P.early v).F 0 = P.steer v :=
  rfl

lemma law {v f z S} (h : P.g.Speed P.b v)
    (r : SeedResponse.Reads P.play P.s P.f (P.steer v) f z) (k : Plate (z.S 0) (aside S)) :
    P.call.law (tilt P.g.toDesk P.e.CY v) S := by
  have tilted := P.rig.tilt (P.sounded h)
  refine P.playsStress _ _
    ((P.rig.speed (tilted.nice P.rig.world)).reg.ni.mono (P.g.zone_subset_area _)) ?_
  intro x hx
  rw [← P.rig.W] at hx
  refine ⟨P.f.test (P.early v) 0 (x, 0), fun t ht => ?_, fun t ht => ?_⟩
  · rw [Flight.test, P.early_root, P.rig.first]
    exact tilted _ ⟨P.rig.span ht, hx, trivial⟩
  · have ht' : t ∈ uIcc w.start P.g.stop := P.rig.start.symm ▸ Icc_subset_uIcc ht
    exact (r.output (x, 0) hx ht').symm.trans (k _ ⟨P.rig.span ht, hx, trivial⟩)

end

/-- Produce the response: replay, stitch, go to cleared positions,
then forecast with Echo. -/
theorem reading {p₀ l} (c : Candidate P.g P.b vert p₀ l) :
    ∃ u f z, P.Reading p₀ l u f z := by
  obtain ⟨m, v, h, n, M, V⟩ := P.rig.pass.relay c (P.stitch c) (P.collar c)
  have drive := P.varies h
  obtain ⟨f, z, r⟩ := P.plays.echo _ drive
  have pref : DifferentialLayer.MPred (P.s.stack.pref 0) (z.S 0) := r.facts.S 0
  have S := early_plate P.rig.world pref
  exact ⟨⟨m, v, _⟩, f, z, c, ⟨h.impulse, h.field, P.rig.speed (S.nice P.rig.world),
    h.core, n, P.law h.field r S⟩, V, M, S, drive, r⟩

end Cruise
end PressureFeedback.Relay.Rudder

end

end OAI.MathematicalPhysics.NavierStokes

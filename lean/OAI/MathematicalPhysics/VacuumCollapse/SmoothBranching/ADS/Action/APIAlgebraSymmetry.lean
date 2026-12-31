module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage

/-!
# Reflection symmetries of the action tensors

Pointwise tensor algebra for ESU frame geometry, with the two
reflections. Both have the same frame derivative. Includes
identities at wall tangent vectors for equatorial reflection.
See ADS `xlocal` §§1–2.

For the cubic tensor the covariance carries a sign at the wall
reflection: all three tensor slots are transformed as perturbations.
Equivalently, with **ordinary** tensor transformation on the
distinguished first (connection) slot, this sign disappears.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Reflection Matrix
open scoped ContDiff
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-! ## Fiber transformations -/

/-- Restrictions of real polynomials of total degree at most `d`. -/
inductive SpherePoly : ℕ → (S3 → ℝ) → Prop
  | const (x) : SpherePoly 0 (fun _ => x)
  | coord (i) : SpherePoly 1 (fun q => q.1 i)
  | add {d f g} : SpherePoly d f → SpherePoly d g → SpherePoly d (f + g)
  | mul {d e f g} : SpherePoly d f → SpherePoly e g → SpherePoly (d + e) (f * g)
  | mono {d e f} : SpherePoly d f → d ≤ e → SpherePoly e f

section

variable {E I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- A polynomial action on fibers over either reflection. -/
structure Turns (T : S3 → E → E) (d : ℕ) : Prop where
  lin (q) : IsLinearMap ℝ (T q)
  inv (r : Reflection) (q x) : T q (T (r.space q) x) = x
  smooth (x) : Cm S3 ∞ (fun q => T q x)
  degree (x) (l : E →ₗ[ℝ] ℝ) : SpherePoly d (fun q => l (T q x))

structure UnitTurns (T : S3 → E → E) (d : ℕ) (e : E ≃ₗ[ℝ] (I → ℝ)) : Prop
    extends Turns T d where
  dot (q x y) : e (T q x) ⬝ᵥ e (T q y) = e x ⬝ᵥ e y

/-- Complexified matrix form. -/
structure Swing [DecidableEq I] (M : S3 → Matrix I I ℂ) (d : ℕ) : Prop where
  inv (r : Reflection) (q) : M q * M (r.space q) = 1
  adjoint (r : Reflection) (q) : (M q)ᴴ = M (r.space q)
  real (q i j) : (M q i j).im = 0
  smooth : Cm S3 ∞ M
  degree (i j) : SpherePoly d (fun q => (M q i j).re)

/-- Fiber transformations commute over the commuting reflections. -/
def TurnComm {F : Type} (T : Reflection → S3 → F → F) : Prop :=
  ∀ (r s : Reflection) q x, T r q (T s (r.space q) x) = T s q (T r (s.space q) x)

def SwingComm (M : Reflection → S3 → Matrix I I ℂ) : Prop :=
  ∀ (r s : Reflection) q, M r q * M s (r.space q) = M s q * M r (s.space q)
end

def turnLeg (q : S3) (v : V 4) := (rot4 q)ᵀ *ᵥ v

/-- Ordinary tensor transformation on solder matrices. -/
def turnSolder (q : S3) (e : Mat 4 4) := (rot4 q)ᵀ * e * rot4 q

def turnHP (q : S3) (x : HP) : HP := (turnLeg q x.1, -(turnLeg q x.2))

def turnSlot (q : S3) (m : CEFE.Slot) : CEFE.Slot :=
  (turnLor q m.1, turnHP q m.2)

class ReflectionAPI : Prop where
  space_smooth (r : Reflection) : Cd S3 S3 ∞ r.space
  space_inv (r : Reflection) (q) : r.space (r.space q) = q
  space_comm (r s : Reflection) (q) : r.space (s.space q) = s.space (r.space q)
  map_smooth (r : Reflection) : Cd ESU ESU ∞ r.map
  map_inv (r : Reflection) (p) : r.map (r.map p) = p
  map_comm (r s : Reflection) (p) : r.map (s.map p) = s.map (r.map p)
  space_z (r : Reflection) (q) : S3.z (r.space q) = connSign r * S3.z q
  map_z (r : Reflection) (p) : ESU.z (r.map p) = connSign r * ESU.z p
  fixed {p} : ESU.z p = 0 → Reflection.wall.map p = p
  rot_smooth : Cm S3 ∞ rot
  rot_degree (i j) : SpherePoly 2 (fun q => rot q i j)
  rot_orth (q) : (rot q)ᵀ * rot q = 1
  rot_orth' (q) : rot q * (rot q)ᵀ = 1
  rot_det (q) : (rot q).det = -1
  rot_space (r : Reflection) (q) : rot (r.space q) = (rot q)ᵀ
  rot4_smooth : Cm S3 ∞ rot4
  rot4_degree (i j) : SpherePoly 2 (fun q => rot4 q i j)
  rot4_orth (q) : (rot4 q)ᵀ * rot4 q = 1
  rot4_orth' (q) : rot4 q * (rot4 q)ᵀ = 1
  rot4_det (q) : (rot4 q).det = -1
  rot4_space (r : Reflection) (q) : rot4 (r.space q) = (rot4 q)ᵀ
  spherePoly_smooth {d f} : SpherePoly d f → Cm S3 ∞ f
  turnLeg_unit : UnitTurns turnLeg 2 (Pack.flat 4)
  turnAlg_unit : UnitTurns turnAlg 2 Pack.alg
  turnLor_unit : UnitTurns turnLor 2 Pack.lor
  turnTcr_turns : Turns turnTcr 2
  turnHP_turns : Turns turnHP 2
  turnSlot_turns : Turns turnSlot 2
  turnSolder_turns : Turns turnSolder 4
  viaConn_unit (r) : UnitTurns (viaConn r) 4 (Pack.one Pack.alg)
  viaPhase_unit (r) : UnitTurns (viaPhase r) 6 Pack.phase
  viaState_unit (r) : UnitTurns (viaState r) 6 Pack.state
  viaConn_comm : TurnComm viaConn
  viaPhase_comm : TurnComm viaPhase
  viaState_comm : TurnComm viaState
  turnOne_turns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {T : S3 → E → E} {d} :
    Turns T d → Turns (turnOne T) (d + 2)
  turnOne_unit {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
      {T : S3 → E → E} {d} {e : E ≃ₗ[ℝ] (I → ℝ)} :
    UnitTurns T d e → UnitTurns (turnOne T) (d + 2) (Pack.one e)
  turnTwo_turns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {T : S3 → E → E} {d} :
    Turns T d → Turns (turnTwo T) (d + 4)
  turnTwo_unit {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
      {T : S3 → E → E} {d} {e : E ≃ₗ[ℝ] (I → ℝ)} :
    UnitTurns T d e → UnitTurns (turnTwo T) (d + 4) (Pack.two e)
  turnTri_turns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {T : S3 → E → E} {d} :
    Turns T d → Turns (turnTri T) (d + 2)
  turnTri_unit {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
      {T : S3 → E → E} {d} {e : E ≃ₗ[ℝ] (I → ℝ)} :
    UnitTurns T d e → UnitTurns (turnTri T) (d + 2) (Pack.one e)
  swing {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq I]
      {T : S3 → E → E} {d} {e : E ≃ₗ[ℝ] (I → ℝ)} :
    UnitTurns T d e → Swing (fun q => Pack.matrix e e (T q)) d
  swingComm {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
      {T : Reflection → S3 → E → E} {d} {e : E ≃ₗ[ℝ] (I → ℝ)} :
    (∀ r, UnitTurns (T r) d e) → TurnComm T →
      SwingComm (fun r q => Pack.matrix e e (T r q))
  pull_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {T : S3 → E → E} {d} (hT : Turns T d) (r : Reflection) (f) :
    r.pull T (r.pull T f) = f
  pull_comm {E : Type} {T : Reflection → S3 → E → E}
      (hT : TurnComm T) (r s : Reflection) (f) :
    r.pull (T r) (s.pull (T s) f) = s.pull (T s) (r.pull (T r) f)
  turns_apply {b} {M : Mfd b} {k : ℕ∞ω} (hk : k ≤ ∞)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {T : S3 → E → E} {d} (hT : Turns T d)
      {q : M → S3} {f : M → E} {p} :
    CdAt M S3 k q p → CmAt M k f p → CmAt M k (fun x => T (q x) (f x)) p
  pull_smooth {k : ℕ∞ω} (hk : k ≤ ∞)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {T : S3 → E → E} {d} (hT : Turns T d) (r : Reflection) {f p} :
    CmAt ESU k f (r.map p) → CmAt ESU k (r.pull T f) p

/-! ## Pointwise covariance -/

class CovarianceAPI : Prop where
  turn_I (r : Reflection) (p) :
    turnTcr p.2 (ESU.I₀ (r.map p)) = connSign r • ESU.I₀ p
  mdot_turn (q x y) : mdot (turnLeg q x) (turnLeg q y) = mdot x y
  dual_turn (q c) : (turnLor q c).dual = -turnLor q c.dual
  lorAct_turn (q c x) :
    (turnLor q c).act (turnLeg q x) = turnLeg q (c.act x)
  lorBr_turn (q c d) :
    (turnLor q c).br (turnLor q d) = turnLor q (c.br d)
  act_turn (q a x) :
    (turnAlg q a).act (turnTcr q x) = turnTcr q (a.act x)
  br_turn (q a b) :
    (turnAlg q a).br (turnAlg q b) = turnAlg q (a.br b)
  op_turn (q a c) :
    (turnAlg q a).op (turnLor q c) = turnLor q (a.op c)
  couple_turn (q I m) :
    couple (turnTcr q I) (turnSlot q m) = turnAlg q (couple I m)
  bCouple_turn (q I m) :
    bCouple (turnTcr q I) (turnSlot q m) = -turnAlg q (bCouple I m)
  insertJ_turn (q I c) :
    insertJ (turnTcr q I) (turnLor q c) = turnAlg q (insertJ I c)
  insertJ_two_turn (r : Reflection) (p : ESU) (F) :
    map₂ (insertJ (ESU.I₀ p)) (turnTwo turnLor p.2 F) =
      connSign r • turnTwo turnAlg p.2 (map₂ (insertJ (ESU.I₀ (r.map p))) F)
  insertJ_one_turn (r : Reflection) (p : ESU) (c) :
    insertJ₁ (ESU.I₀ p) (turnOne turnLor p.2 c) =
      connSign r • turnOne turnAlg p.2 (insertJ₁ (ESU.I₀ (r.map p)) c)
  tSquare_turn (q A) :
    tSquare (turnOne turnAlg q A) = turnTwo turnAlg q (tSquare A)
  br_one_turn (q A B) :
    w11 TAlg.br (turnOne turnAlg q A) (turnOne turnAlg q B) =
      turnTwo turnAlg q (w11 TAlg.br A B)
  op_one_turn (q A c) :
    w11 TAlg.op (turnOne turnAlg q A) (turnOne turnLor q c) =
      turnTwo turnLor q (w11 TAlg.op A c)
  turn_dt_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {T : S3 → E → E} {d} (hT : Turns T d) (q x) :
    turnTwo T q (w11 (· • ·) (ESU.leg 0) x) = w11 (· • ·) (ESU.leg 0) (turnOne T q x)
  turn_dt_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {T : S3 → E → E} {d} (hT : Turns T d) (q x) :
    turnTri T q (w12 (· • ·) (ESU.leg 0) x) = w12 (· • ·) (ESU.leg 0) (turnTwo T q x)
  legPart_turn (q A) :
    legPart (turnOne turnAlg q A) = turnSolder q (legPart A)
  turnSolder_apply (q e v) :
    turnSolder q e *ᵥ turnLeg q v = turnLeg q (e *ᵥ v)
  plane_via (r q u e) :
    (viaPhase r q u).plane (turnSolder q e) = turnTwo turnSlot q (u.plane e)
  solder_inversion (q u) :
    (viaPhase .inversion q u).solder = turnSolder q u.solder
  otherSolder_eq (f p) :
    otherSolder f p = turnSolder p.2 (f (Reflection.wall.map p)).solder
  conjugateB_inversion (p : ESU) (u) :
    conjugateB ((viaPhase .inversion p.2 u).split p) =
      -turnTwo turnAlg p.2 (conjugateB (u.split (Reflection.inversion.map p)))
  fixes_turn (r : Reflection) (p : ESU) (A) :
    (∀ i, (turnOne turnAlg p.2 A i).act (ESU.I₀ p) = 0) ↔
      ∀ i, (A i).act (ESU.I₀ (r.map p)) = 0
  admissible_via (r p u) :
    Admissible p (viaPhase r p.2 u) ↔ Admissible (r.map p) u
  good_inversion (p : ESU) (u) :
    (viaPhase .inversion p.2 u).Good p ↔ u.Good (Reflection.inversion.map p)
  projectAlg_turn (r : Reflection) (p a) :
    projectAlg p (turnAlg p.2 a) = turnAlg p.2 (projectAlg (r.map p) a)
  project_via (r p u) :
    project p (viaPhase r p.2 u) = viaPhase r p.2 (project (r.map p) u)
  metric_turn (q e) :
    solderMetric (turnSolder q e) = turnSolder q (solderMetric e)
  raised_turn (q e ζ) :
    raised (turnSolder q e) (turnLeg q ζ) = turnLeg q (raised e ζ)

/-! ## Covariance of the action tensors -/

class SymmetryAPI : Prop where
  algPair_turn (q x y) : algPair (turnAlg q x) (turnAlg q y) = algPair x y
  pair22_turn (q x y) :
    pair22 (turnTwo turnAlg q x) (turnTwo turnAlg q y) = -pair22 x y
  pairBracket_turn (q b A B) :
    pairBracket (turnTwo turnAlg q b) (turnOne turnAlg q A) (turnOne turnAlg q B) =
      -pairBracket b A B
  moment_turn (q A b) :
    moment (turnOne turnAlg q A) (turnTwo turnAlg q b) = pull₃ (rot4 q) (moment A b)
  quadratic_via (r p e u v) :
    quadratic p (turnSolder p.2 e) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      quadratic (r.map p) e u v
  current_via (r p e d u v) :
    current p (turnSolder p.2 e) (turnSolder p.2 d) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      current (r.map p) e d u v
  contact_via (r p d g u v) :
    contact p (turnSolder p.2 d) (turnSolder p.2 g) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      contact (r.map p) d g u v
  triple_via (r p e A u v) :
    triple p (turnSolder p.2 e) (viaConn r p.2 A) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      connSign r * triple (r.map p) e A u v
  quart_via (r p A B u v) :
    quart p (viaConn r p.2 A) (viaConn r p.2 B) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      quart (r.map p) A B u v
  second_via (r p P u κ v η) :
    second p (viaPhase .inversion p.2 P)
      (viaPhase r p.2 u) (connSign r • turnTwo turnAlg p.2 κ)
      (viaPhase r p.2 v) (connSign r • turnTwo turnAlg p.2 η) =
        second (r.map p) P u κ v η
  pushError_via (r p) {x y : Res} :
    x.F = connSign r • turnTwo turnAlg p.2 y.F →
    x.G = turnTri turnLor p.2 y.G →
    x.H = turnTri turnHP p.2 y.H →
    pushError p x = viaPhase r p.2 (pushError (r.map p) y)

/-! ## Wall tangent traces -/

class EdgeAPI : Prop where
  tangent_eq {p} (hz : ESU.z p = 0) :
    tangent p = 1 - vecMulVec (ESU.I₀ p).n (ESU.I₀ p).n
  tangent_mul {p} (hz : ESU.z p = 0) : tangent p * tangent p = tangent p
  tangent_symm {p} (hz : ESU.z p = 0) : (tangent p)ᵀ = tangent p
  tangent_rot {p} (hz : ESU.z p = 0) :
    tangent p * rot4 p.2 = tangent p
  rot_tangent {p} (hz : ESU.z p = 0) :
    rot4 p.2 * tangent p = tangent p
  tangent_n {p} (hz : ESU.z p = 0) :
    tangent p *ᵥ (ESU.I₀ p).n = 0
  turnAlg_iff {p} (hz : ESU.z p = 0) (a) :
    turnAlg p.2 a = a ↔ a.act (ESU.I₀ p) = 0
  turnLor_iff {p} (hz : ESU.z p = 0) (c) :
    turnLor p.2 c = c ↔ insertJ (ESU.I₀ p) c = 0
  fixes_one {p} (hz : ESU.z p = 0) {A : Frm TAlg}
      (hA : ∀ i, (A i).act (ESU.I₀ p) = 0) :
    pull₁ (tangent p) A = pull₁ (tangent p) (turnOne turnAlg p.2 A)
  fixes_two {p} (hz : ESU.z p = 0) {b : Two TAlg}
      (hb : ∀ i j, (b.get i j).act (ESU.I₀ p) = 0) :
    pull₂ (tangent p) b = pull₂ (tangent p) (turnTwo turnAlg p.2 b)
  vanishes_iff {p} (hz : ESU.z p = 0) {A : Frm TAlg}
      (hA : ∀ i, (A i).act (ESU.I₀ p) = 0) :
    pull₁ (tangent p) A = 0 ↔ viaConn .wall p.2 A = A
  vanishes_moment {p} (hz : ESU.z p = 0) {A}
      (hA : pull₁ (tangent p) A = 0) (b) :
    (ESU.I₀ p).n ⬝ᵥ moment A b = 0
  traceOne_iff {p} (hz : ESU.z p = 0) (c) :
    traceOne p c ↔ pull₁ (tangent p) (insertJ₁ (ESU.I₀ p) c) = 0
  traceTwo_iff {p} (hz : ESU.z p = 0) (F) :
    traceTwo p F ↔ pull₂ (tangent p) (map₂ (insertJ (ESU.I₀ p)) F) = 0
  traceTwo_op {p} {A : Frm TAlg}
      (hA : pull₁ (tangent p) A = pull₁ (tangent p) (turnOne turnAlg p.2 A))
      {c} (hc : traceOne p c) :
    traceTwo p (w11 TAlg.op A c)
  traceOne_congr {p} (hz : ESU.z p = 0)
      {c c'} (hc : pull₁ (tangent p) c = pull₁ (tangent p) c') :
    traceOne p c ↔ traceOne p c'
  traceTwo_congr {p} (hz : ESU.z p = 0)
      {F F'} (hF : pull₂ (tangent p) F = pull₂ (tangent p) F') :
    traceTwo p F ↔ traceTwo p F'
  traceOne_zero (p) : traceOne p 0
  traceOne_add {p x y} : traceOne p x → traceOne p y → traceOne p (x + y)
  traceOne_sub {p x y} : traceOne p x → traceOne p y → traceOne p (x - y)
  traceOne_smul {p x} (t : ℝ) : traceOne p x → traceOne p (t • x)
  traceTwo_zero (p) : traceTwo p 0
  traceTwo_add {p x y} : traceTwo p x → traceTwo p y → traceTwo p (x + y)
  traceTwo_sub {p x y} : traceTwo p x → traceTwo p y → traceTwo p (x - y)
  traceTwo_smul {p x} (t : ℝ) : traceTwo p x → traceTwo p (t • x)
  edge_zero (p) : Edge p 0
  edge_add {p x y} : Edge p x → Edge p y → Edge p (x + y)
  edge_sub {p x y} : Edge p x → Edge p y → Edge p (x - y)
  edge_smul {p x} (t : ℝ) : Edge p x → Edge p (t • x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

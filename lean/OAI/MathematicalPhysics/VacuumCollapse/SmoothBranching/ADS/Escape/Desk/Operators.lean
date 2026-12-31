module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Desk.Store
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastActionAPIEnergySharper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFloor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum

/-!
# The escape equation and recovery

Derivation of the effective temporal equation and fitting it
to the symbol. We prove `EquationAPI`.

Then we construct the temporal approximation and the
residual; using equation, weight and tail contracts
we recover the physical bootstrap.
See ADS yescape and ydegree.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Desk

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix RM.Charge RM.Matcalc FilterAll Ultra.Auction

section
open Action Micro Ultra RM Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open MeasureTheory

variable [Request] [Design] [Scene] {I J K : Type}

/-! ## Stationarity -/

local notation "δ" => frameOp 0

abbrev Still (T : Hy (COp I J)) := Ev (δ ⊚ T = T ⊚ δ)

lemma mob (I : Type) : Swift (frameOp (I := I) 0) := Flight.frame0.swift

lemma turn_frame [BaseAPI] (I : Type) : Ev ((frameOp (I := I) 0)† = -δ) :=
  .of_forall (dag_frameOp 0)

lemma Still.dag [BaseAPI] {T : Hy (COp I J)} (h : Still T) : Still T† := by
  matcalc [turn_frame I, turn_frame J] subtracting [MC.lift h (fun X => X†)]

lemma Still.time {T : Hy (COp I J)} (h : Still T) (g : Swift T) (n : ℕ) :
    Ev (timeOp n ⊚ T = T ⊚ timeOp n) := by
  induction n with
  | zero => simp only [timeOp_zero]; matcalc
  | succ n ih =>
    simp only [timeOp_succ]
    matcalc [ih, h] using [g, mob I, mob J, Swift.time (I := I) n, Swift.time (I := J) n]

lemma station_still {m : ℝ} {T : PerOp I J} (h : Station m T) : Still T := by
  obtain ⟨_, _, e⟩ := h.coherent
  apply Ev.of_forall
  intro i; dsimp only at e ⊢
  rw [e, frameOp_zero, frameOp_zero]
  refine MatOp.ext fun j i => ?_
  rw [MatOp.diag_mul_get, MatOp.mul_diag_get, fiberOp_get]
  split
  · rename_i e'; rw [e', mul_comm]
  · rw [mul_zero, zero_mul]

/-! ## Operator reduction

Here `K` (vacuum), `L` (phase extraction) and `P` (its
principal part) commute with time differentiation.
`R = L - P` has order −1.
`B` is a multiplication (Hessian coefficient), `Y` its derivative.

After differentiating D+1 times, the operator acting on
the Dth derivative becomes

  `K δ + L† (B δ + (D+1) Y) L`.

We reduce this to a form using

* `K`
* the mass `P† B P`
* the order-zero skew term contributed by `P† B R δ`.
-/

local notation "ν" => ((D : ℂ) + 1)

structure Locker (L P R : Hy (COp I J)) (B Y : Hy (COp J J)) : Prop where
  split : Ev (L = P + R)
  layer : Flight 0 0 L
  board : Flight 0 0 P
  sub : Flight (-1) 0 R
  stiff : Flight 0 0 B
  dot : Flight 0 0 Y
  herm : Ev (B† = B)
  layer_comm : Still L
  board_comm : Still P
  deriv : Ev (δ ⊚ B - B ⊚ δ = Y)

namespace Locker
variable {L P R : Hy (COp I J)} {B Y : Hy (COp J J)}
variable (a : Locker L P R B Y)
include a

lemma rem_comm : Still R := by
  matcalc [a.split, a.board_comm] subtracting [a.layer_comm]

variable [BaseAPI]

lemma mass_comm :
    Ev (δ ⊚ (P† ⊚ B ⊚ P) - (P† ⊚ B ⊚ P) ⊚ δ = P† ⊚ Y ⊚ P) := by
  matcalc [a.board_comm, a.board_comm.dag, a.deriv] using
    [a.board.swift, a.stiff.swift, a.dot.swift, mob I, mob J]

lemma main :
    Flight (-1) 1
      (L† ⊚ B ⊚ L ⊚ δ
        - ((P† ⊚ B ⊚ P) ⊚ δ +
          ((P† ⊚ B) ⊚ (R ⊚ δ) - ((P† ⊚ B) ⊚ (R ⊚ δ))†))) := by
  have g : Flight (-1) 1 (R† ⊚ B ⊚ R ⊚ δ - R† ⊚ Y ⊚ P) := by
    charge [a.board, a.stiff, a.sub, a.dot] <;> norm_num
  refine g.congr ?_
  matcalc [a.split, MC.lift a.split (fun X => X†), a.herm, turn_frame I,
    a.rem_comm.dag, a.deriv, a.board_comm] using
    [a.layer.swift, a.board.swift, a.sub.swift, a.stiff.swift, a.dot.swift, mob I, mob J]

omit [BaseAPI] in
lemma lower :
    Flight (-1) 0 (L† ⊚ Y ⊚ L - P† ⊚ Y ⊚ P) := by
  have g : Flight (-1) 0 (R† ⊚ Y ⊚ L + P† ⊚ Y ⊚ R) := by
    charge [a.layer, a.board, a.sub, a.dot] <;> norm_num
  refine g.congr ?_
  matcalc [a.split, MC.lift a.split (fun X => X†)]

end Locker

-- Shorter names for the multiplication terms in a Nib

def bulk [Period] (b : Nib I J) := matrixOp (fun y => b.M (face y) y)
def side [Period] (b : Nib I J) := matrixOp (fun y => b.e (face y) y)

structure Load [Fintype I] (b : Hy (Nib I J)) (L P R : Hy (COp I J)) (B Y : Hy (COp J J)) :
    Prop extends Locker L P R B Y where
  bulk_eq : Ev (bulk b = P† ⊚ B ⊚ P)
  side_eq : Ev (side b = P† ⊚ B)
  c_eq : Ev (b.c = R ⊚ δ)
  both (s : Bool) : LowCoeff (b.M s)
  vac : Flight 0 0 b.vac
  vac_comm : Still b.vac

section
variable [Fintype I] [BaseAPI] {b : Hy (Nib I J)}

lemma bulk_comm (g : ∀ s, LowCoeff (b.M s)) :
    Ev (δ ⊚ bulk b - bulk b ⊚ δ = b.Mt) :=
  filter_all _ => (¡(LowCoeff.halves g)).comm 0

lemma bulk_dag (g : ∀ s, LowCoeff (b.M s)) (hh : Ev ((bulk b)† = bulk b)) :
    Ev (b.Mt† = b.Mt) := by
  matcalc [MC.rev (bulk_comm g), MC.lift (MC.rev (bulk_comm g)) (fun X => X†),
    turn_frame I, hh]

namespace Load

variable {L P R : Hy (COp I J)} {B Y : Hy (COp J J)}
variable (a : Load b L P R B Y)
include a

lemma dot_eq : Ev (b.Mt = P† ⊚ Y ⊚ P) := by
  filter_upwards [bulk_comm a.both, a.bulk_eq, a.mass_comm] with _ g e h
  rw [← g, e, h]

lemma left_right : Ev (b.leftOp = b.rightOp) := by
  have h : Ev (b.A = b.vac + bulk b) := .of_forall rfl
  unfold Nib.leftOp Nib.rightOp
  matcalc [h, a.vac_comm, bulk_comm a.both]

lemma drop : Flight (-1) 1
    (b.vac ⊚ δ + L† ⊚ B ⊚ L ⊚ δ + ν • (L† ⊚ Y ⊚ L) - b.rightOp) := by
  refine (a.main.add ((a.lower.smul (c := ν) (by price [])).adjust le_rfl zero_le_one)).congr ?_
  have h : Ev (b.A = b.vac + P† ⊚ B ⊚ P) :=
    MC.lift a.bulk_eq (b.vac + ·)
  have g : Ev (b.skew = (P† ⊚ B) ⊚ (R ⊚ δ) - ((P† ⊚ B) ⊚ (R ⊚ δ))†) := by
    filter_upwards [a.side_eq, a.c_eq] with _ p q
    rw [← p, ← q]; rfl
  unfold Nib.rightOp
  matcalc [h, g, a.dot_eq]

local notation "Θ" => timeOp D
local notation "Θ'" => timeOp (D+1)

/-- From the chain rule modulo controlled errors, get the differentiated
equation modulo controlled errors. -/
lemma apply {v F : Hy (CField I)} {x g : Hy (CField J)}
    (hv : Nimble v) (ht : Tier D v) (hg : Nimble g)
    (hf : Ev (F = b.vac v + L† g)) (hx : Ev (x = L v))
    (he : Tier 1 (Θ' g - B (Θ' x) - ν • Y (Θ x))) :
    Tier 1 (Θ' F - b.rightOp (Θ v)) := by
  have hw : Tier 0 (Θ v) := ht.ap ((.time D 0 : Cost _ _ _).raise (zero_add _).le)
  refine ((he.ap (a.layer.dag.basic (by norm_num))).add
    (hw.ap ((a.drop.cost (s := 1) (by norm_num)).raise (by norm_num)))).congr ?_
  have e : Ev (timeOp (I := I) (D+1) = δ ⊚ Θ) := .of_forall (timeOp_succ _)
  have hn : Nimble x := (a.layer.swift.ap hv).congr (MC.rev hx)
  have hm : Nimble F := ((a.vac.swift.ap hv).add (a.layer.dag.swift.ap hg)).congr (MC.rev hf)
  matcalc [hf, hx,
      a.vac_comm.time a.vac.swift (D+1),
      a.layer_comm.dag.time a.layer.dag.swift (D+1),
      a.layer_comm.time a.layer.swift (D+1),
      a.layer_comm.time a.layer.swift D, e] using
    [Swift.time (I := I) D, Swift.time (I := J) D,
     Swift.time (I := I) (D+1), Swift.time (I := J) (D+1), mob I,
     a.layer.swift, a.vac.swift, a.stiff.swift, a.dot.swift, hv, hg, hn, hm]

end Load
end

/-! ## The specific operators -/

def board (p : ESU) := Pencil.main p.2

def panel [Period] := matrixOp board

def rest [RawKit] [Period] := projectPhase - panel

omit [Request] [Design] [Scene] in
lemma fixed_conic [KitSym] [KitSymOK] : Conic fixed := by
  intro y p r hp hr
  simpa only [Real.rpow_zero, one_smul, fixed] using
    ((mem_of_mem_nhds KitSymOK.k) y.2 p hp).2 r hr

section

lemma board_blend [Pencil.API] [LocalGeoAPI] (k : ℕ) : Blend k board :=
  (board_stock k).blend

lemma panel_still [Pencil.API] [LocalGeoAPI] [BaseAPI] : Still panel := by
  filter_upwards [(board_blend 0).thread] with _ h
  have e : td 1 board = 0 := by
    funext p; unfold td row board; simp
  rw [← sub_eq_zero, panel, h.comm, e]
  exact map_zero _

variable [RawKit]

lemma phase_smooth [RawStation] [RoughAPI] : Smooth coarse 1 0 projectPhase :=
  RawStation.phase.smooth.mono_budget (Budget.base_le _)

lemma phase_flight [RawStation] [RoughAPI] : Flight 0 0 projectPhase :=
  .smooth phase_smooth le_rfl

lemma empty_flight [RawStation] [RoughAPI] : Flight 0 0 opEmpty :=
  .smooth (RawStation.k.smooth.mono_budget (Budget.base_le _)) le_rfl

variable [Pencil.API] [Primitive] [KitSym] [KitPencil] [ExtractionGloss]
variable [LocalGeoAPI] [SymbolAPI] [RoughAPI]

lemma rest_order : Smooth coarse 1 (-1) rest := by
  have hb : Coeff coarse 1 board :=
    ⟨(board_stock 0).per, fun _ => (board_stock 0).cm.mono fun g =>
        g.of_le (WithTop.coe_le_coe.mpr le_top),
      fun l => (board_stock _).bound l le_rfl⟩
  have hp : Principal coarse 1 0 projectPhase (fun p _ => board p) :=
    (ExtractionGloss.phase.mono_budget (Budget.base_le _)).congr (.of_forall rfl)
      (.of_forall (fun _ _ _ => KitPencil.phase0 ..))
  have h := hp.smooth_sub_leftOp.sub hb.principal_matrixOp.smooth_sub_leftOp
  simpa only [rest, panel, sub_sub_sub_cancel_right, zero_sub] using h

lemma c_order : Smooth coarse 1 0 (rest ⊚ δ) := by
  simpa only [neg_add_cancel, mul_one] using rest_order.mul (principal_frameOp coarse 0).smooth

end

lemma mul_op [Fintype I] [Fintype J] [Fintype K] [BaseAPI]
    {k : ℕ} {A : Hy (ESU → Matrix K J ℂ)} {B : Hy (ESU → Matrix J I ℂ)}
    (ha : Blend k A) (hb : Blend k B) :
    Ev (matrixOp A ⊚ matrixOp B = matrixOp fun p => A p * B p) :=
  filter_all _ => matrixOp_mul_matrixOp (¡(ha.thread)).lp (¡(hb.thread)).lp

def shines (A : ESU → Matrix J J ℂ) := ∀ p, (A p)ᴴ = A p

omit [Request] [Design] [Scene] in
lemma herm_op [Period] {A : ESU → Matrix J J ℂ} (h : shines A) :
    (matrixOp A)† = matrixOp A := by rw [dag_matrixOp, funext h]

section
variable [RawKit]

structure Laden [KitSym] (A : Hy (ESU → Matrix Ix.Phase Ix.Phase ℂ))
    (f : Hy (ESU → Phase)) (b : Hy (Nib Ix.State Ix.Phase)) : Prop where
  ok : Nib.OK b
  load : Load b projectPhase panel rest (matrixOp A) (matrixOp (td 1 A))
  mass [UIdx] : (b.M = weightMass f)
  k [UIdx] : (b.k = fixed)
  vac : Ev (b.vac = opEmpty)

section
variable [RawBasic] [RawStation]
variable [Pencil.API] [Primitive] [KitSym] [KitPencil] [KitSymOK]
variable [Vac] [VacGloss] [ExtractionGloss]
variable [LocalGeoAPI] [SymbolAPI] [RoughAPI] [BaseAPI]

lemma make {A : Hy (ESU → Matrix Ix.Phase Ix.Phase ℂ)} (ha : Blend (D-8) A)
    (hh : Ev (shines A)) {f : Hy (ESU → Phase)} (hf : Uniform f)
    (hm : Ev (∀ p, (board p)ᴴ * A p * board p = weightMass f (face p) p)) :
    ∃ b : Hy (Nib Ix.State Ix.Phase), Laden A f b := by
  have hb := board_blend (D-8)
  have hd : Blend (D-8) (fun p => (board p)ᴴ) := (board_stock _).adj.blend
  obtain ⟨e, he, eq⟩ := hd.mat_mul ha
  let b : Hy (Nib Ix.State Ix.Phase) :=
    ⟨opEmpty, fixed, weightMass f, rest ⊚ δ, e⟩
  have both : ∀ s, LowCoeff (b.M s) := hf.low
  have shine : Ev (∀ y, (b.M (face y) y)ᴴ = b.M (face y) y) :=
    .of_forall fun y => mass_herm ..
  refine ⟨b, ⟨VacGloss.k.mono_budget (Budget.base_le _), .of_forall RawBasic.k_dag,
    .of_forall fixed_conic, .of_forall (fun _ _ _ _ => rfl), both, shine,
    bulk_dag both (shine.mono fun h => herm_op h), c_order, fun s => (he s).low depth⟩,
    ?_, rfl, rfl, .of_forall rfl⟩

  refine {
    split := by unfold rest; matcalc
    layer := phase_flight
    board := hb.flight depth
    sub := Flight.smooth rest_order (by norm_num)
    stiff := ha.flight depth
    dot := ha.flight_td depth 1 (by decide)
    herm := hh.mono fun h => herm_op h
    layer_comm := station_still RawStation.phase
    board_comm := panel_still
    deriv := ha.thread.mono fun h => h.comm
    bulk_eq := ?_
    side_eq := ?_
    c_eq := .of_forall rfl
    both := both
    vac := empty_flight
    vac_comm := station_still RawStation.k }
  · filter_upwards [mul_op ha hb, mul_op hd (ha.mat_mul hb), hm] with _ e₁ e₂ e₃
    rw [panel, dag_matrixOp, e₁, e₂]
    exact congrArg matrixOp (funext fun p => ((Matrix.mul_assoc ..).symm.trans (e₃ p)).symm)
  · filter_upwards [mul_op hd ha, eq] with _ e₁ e₂
    rw [panel, dag_matrixOp, e₁]
    exact congrArg matrixOp (funext e₂).symm

end

variable [Stage] [Kit]

lemma induce [KitCook] (x : Hy (ESU → Arr Ix.Phase)) (v : Hy (CField Ix.State)) :
    Ev (induced x v = opEmpty v +
      (projectPhase† ⊚ matrixOp (press x) ⊚ projectPhase) v) := by
  filter_upwards [KitCook.k_eq] with i h
  have e : press x = baseMatrix +
      (1/6 : ℂ) • (fun p => powMatrix p (x p)) +
      (2/3 : ℂ) • (fun p => powMatrix p (((1/2 : ℂ) • x) p)) := rfl
  unfold induced selfEnergy
  rw [h, e, map_add, map_add, map_smul, map_smul]
  matcalc

section
variable [KitCook] [RawStation] [LocalGeoAPI] [RoughAPI] [BaseAPI]
variable (shelf : Shelves) {x : Hy (ESU → Arr Ix.Phase)} {v : Hy (CField Ix.State)}
variable (hx : Blend (D-8) x) (hv : Nimble v) (ph : Ev (CRep (projectPhase v) x))
include shelf hx hv ph

lemma force_eq : Ev (induced x v = opEmpty v + projectPhase† (coeff (push x))) := by
  have hp := press_blend shelf hx
  have e : Ev (coeff (push x) = matrixOp (press x) (projectPhase v)) :=
    filter_all _ => ((¡ph).mat (¡(hp.thread)).basic (¡(hp.thread)).lp).coeff_eq
  matcalc [induce x v, e] using [phase_flight.swift, (hp.flight depth).swift, hv]

variable [KitSym] {f : Hy (ESU → Phase)} {b : Hy (Nib Ix.State Ix.Phase)}
variable (h : Laden (stiff x) f b) {F : Hy (CField Ix.State)} (hf : Ev (F = induced x v))
include hf

omit [KitSym] in
lemma force_nimble : Nimble F := by
  have g := nimble_thread (push_blend shelf hx).thread
  exact ((empty_flight.swift.ap hv).add (phase_flight.dag.swift.ap g)).congr
    (filter_all _ => ((¡hf).trans ¡(force_eq shelf hx hv ph)).symm)

include h
lemma differentiated [RawBasic] [Sparse] (ht : Tier D v) :
    Tier 1 (timeOp (D+1) F - b.rightOp (timeOp D v)) := by
  have e := ph.mono fun p => p.coeff_eq
  have cost := (Cost.smooth phase_smooth le_rfl D).raise (add_zero _).le
  have hx' := (ht.ap cost).congr (MC.rev e)
  refine h.load.apply hv ht (nimble_thread (push_blend shelf hx).thread)
    ?_ e (push_tier shelf hx hx')
  filter_upwards [hf, force_eq shelf hx hv ph, h.vac] with _ e₁ e₂ e₃
  rw [e₁, e₂, e₃]

end

end

/-! ## Tail data and application -/

section
omit [Request] [Design] [Scene]

lemma per_graph [Period] {f : ESU → Phase} [BaseAPI] (hc : Cm ESU ∞ f) (hf : Per f) :
    Per (graph f) := by
  intro p
  refine Prod.ext (hf p) ?_
  have h : Per (fun p => (f p).a) := fun p => congrArg _ (hf p)
  unfold graph connGrad ED₁
  funext i j
  dsimp only
  have hcm : Cm ESU ∞ (fun p => (f p).a) := hc.postcomp fstA.contDiff
  rw [h.ederiv (hcm.of_le (by simp)) i p, hf p]

lemma turn_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : S3 → E → E} {d} (ht : Turns T d) {f : ESU → E} (h : Cm ESU ∞ f) :
    Cm ESU ∞ (fun p => T p.2 (f p)) := by
  let b := Module.finBasis ℝ E
  have e : (fun p : ESU => T p.2 (f p)) =
      fun p => ∑ i, b.coord i (f p) • T p.2 (b i) := funext fun p => turn_expand ht ..
  rw [e]
  exact Cm.sum fun i _ => (h.postcomp (b.coord i).toContinuousLinearMap.contDiff).smul
    (static_cm (ht.smooth _))

open Reflection

lemma thread_state [Period] [BaseAPI] [ReflectionAPI]
    {g : ESU → State} (h : Cm ESU ∞ g) (hp : Per g) :
    Thread (Pack.enc Pack.state ∘ doubleState g) := by
  let e := (Pack.enc Pack.state).toContinuousLinearMap
  let a := fun b : Bool => if b then g else pullState .wall g
  have hs : Halves (fun b => e ∘ a b) := by
    constructor
    · intro b p
      apply congrArg e
      cases b
      · exact congrArg (viaState .wall p.2) (hp (Reflection.wall.map p))
      exact hp p
    · intro b
      apply Cm.postcomp _ e.contDiff
      cases b
      · exact turn_smooth (ReflectionAPI.viaState_unit _).toTurns
          (h.comp (ReflectionAPI.map_smooth _))
      exact h

  have eq : Pack.enc Pack.state ∘ doubleState g = faceJet (fun b => e ∘ a b) 0 := by
    funext p
    apply congrArg e
    by_cases hz : 0 ≤ ESU.z p
    · simp [doubleState, doubled, a, face, hz]
    · simp [doubleState, doubled, a, face, hz]; rfl
  rw [eq]
  exact thread_halves hs

end

section
variable [Pace] [Dial] [Fleet] [Stage] [RawKit] [Kit] [Strip.Seed] [Vessel] [Cargo]
variable [Voyage] [Shot] [Span] [CargoOn]
variable [BaseAPI] [ReflectionAPI]

lemma tail_thread : Ev (Thread (Pack.enc Pack.state ∘ tailState actual)) :=
  CargoOn.taper.mono fun g => thread_state (graph_cm g.1) (per_graph g.1 g.2)

lemma raw_nimble : Nimble rawV :=
  (nimble_thread tail_thread).congr (CargoOn.rep.mono fun g => g.coeff_eq)

omit [BaseAPI] [ReflectionAPI] in
lemma raw_tier [ConAPI] : Tier D rawV := CargoOn.v.temp

omit [BaseAPI] [ReflectionAPI] in
lemma raw_induced : Ev (rawF = induced (tailValues actual) rawV) := by
  filter_upwards [CargoOn.v_eq, CargoOn.f_eq] with _ h₁ h₂
  rw [h₁, h₂]; rfl

variable [RawBasic] [RawStation]
variable [Pencil.API] [Primitive] [KitSym] [KitPencil] [KitSymOK]
variable [Vac] [VacGloss] [ExtractionGloss]
variable [LocalGeoAPI] [SymbolAPI] [RoughAPI]
variable [Sparse] [StageOK] [HalfTheory] [PairingAPI] [CovarianceAPI]

lemma laden : ∃ b : Hy (Nib Ix.State Ix.Phase), Laden (stiff (tailValues actual)) coat b := by
  apply make (stiff_blend shelves coat_values) _ coat_uniform
  · filter_upwards [coat_stock.per] with _ hp
    intro p
    rw [values_layer, weightMass, mast_face hp]
    exact RawBasic.base_pow layer _
  · apply Ev.of_forall
    intro i p
    exact stiff_herm _ _ (fun j => by
      simp only [tailValues, Function.comp_apply, Pack.enc_apply, Complex.star_def,
        Complex.conj_ofReal])
end

/-! ## A quilt for localization -/

section
section
omit [Scene]
variable [Moment] [Horizon]

structure Ample : Prop where
  room : Room
  size : 2000 ≤ L
  time : 10 * L ≤ tT

lemma Ample.close (h : Ample) {t u : ℝ} (ht : t ∈ hearth)
    (ha : arc u t < 5) : |fold u - t| = arc u t := by
  have htar : |fold (u-t)| < 5 := ha
  have e : fold (fold (u-t) + t) = fold (u-t) + t := by
    apply fold_self
    rw [len_eq, abs_lt]
    constructor <;> linarith only [h.size, h.room.1, h.room.2, ht.1, ht.2, abs_lt.mp htar]
  rw [fold_fold_add, sub_add_cancel] at e
  rw [e, add_sub_cancel_right]
  rfl

def hem := Set.Icc (-0.98 * L) (tT - 5e-3 * L)

open Classical in
def spans (s : Set ℝ) : Finset Pane := Finset.univ.filter (fun i => mark i ∈ s)
omit [Horizon] in
lemma mem_spans {s : Set ℝ} {i : Pane} : i ∈ spans s ↔ mark i ∈ s := by simp [spans]

def cover (s : Set ℝ) (p : ESU) : ℂ := quiltFn (spans s) p.1

lemma hem_sub : hem ⊆ history :=
  Set.Icc_subset_Icc (by linarith only [L_pos]) (by linarith only [L_pos])

omit [Horizon] in
lemma near_arc (p : ESU) : ∀ᶠ y in 𝓝 p, arc y.1 p.1 < 1 :=
  ((continuous_fst.tendsto p).eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono
    fun y hy => (arc_le ..).trans_lt (by rwa [← Real.dist_eq])

variable [GalaxyAPI]

lemma cover_one (h : Ample) {s : Set ℝ} {p : ESU} (hp : fold p.1 ∈ hearth)
    (hs : ∀ u : ℝ, |u - fold p.1| < 2 → u ∈ s) :
    ∀ᶠ y in 𝓝 p, cover s y = 1 := by
  filter_upwards [near_arc p] with y hy
  unfold cover
  rw [quiltFn_one, Complex.ofReal_one]
  intro i hi
  have g : arc (mark i) (fold p.1) < 2 := by
    rw [arc_fold_right]; rw [arc_comm] at hi
    linarith only [arc_triangle (mark i) y.1 p.1, hi, hy]
  exact mem_spans.mpr (hs _ (by
    rw [← fold_mark i, h.close hp (g.trans (by norm_num))]
    exact g))

lemma cover_warm (h : Ample) {p : ESU} (hp : fold p.1 ∈ warm) :
    ∀ᶠ y in 𝓝 p, cover hem y = 1 :=
  cover_one h (Hour.warm_hearth hp) (fun u hu => by
    constructor <;> linarith only [hp.1, hp.2, h.size, abs_lt.mp hu])

end

attribute [local price_def] L

lemma ample [Sparse] [Pace] [Timing] [Span] [GoodSpan] : Ev Ample := by
  have h : Ev (2000 ≤ L) := by price []
  exact filter_all _ => ⟨¡Timing.room, ¡h, (¡GoodSpan.timeOK).1⟩

lemma mask_cover [GalaxyAPI] (s : Hy (Set ℝ)) : Mask (cover s) :=
  coeff_quiltFn coarse (spans s)

omit [Request] [Design] [Scene] in
lemma shutter_cm [Period] {f : ℝ → ℝ} {X : (I : Type) → COp I I}
    (h : Shutter f X) : Cm ESU ∞ (fun p => (f p.1 : ℂ)) :=
  (ESU.cm_fst.postcomp h.smooth).postcomp Complex.ofRealCLM.contDiff

end

/-! ## Force and end of equation construction -/

omit [Scene] in
lemma keep_warm [Moment] [Horizon] [Fintype I] [GalaxyAPI] [BaseAPI]
    (h : Ample) (n : ℕ) {x : CField I} (hx : Fits (temp n) x) :
    gate warm (timeOp n (quilt (spans hem) x)) = gate warm (timeOp n x) := by
  have g := quilt_shutter (spans hem)
  refine timeOp_keep g.per (shutter_cm g) (memLp_switch measurableSet_Icc) (fun p hp => ?_) _ hx
  exact cover_warm h (by by_contra ht; exact hp (ite_eq_right ht))

variable [Pace] [Dial] [Fleet] [Stage] [RawKit] [Kit] [Strip.Seed] [Vessel] [Cargo]
variable [Sparse] [Timing] [GalaxyAPI] [BaseAPI]

section
variable [Voyage] [Shot] [Span] [GoodSpan] [CargoOn]

lemma force_slop (hf : Nimble rawF) : Slop (timeOp (D+1) rawF) := by
  have h : Tier ((D : ℝ)+2) (clipError (trailError actual)) := CargoOn.clip
  refine ⟨_, (h.ap ((Cost.time (D+1) 1).raise (by push_cast; linarith))).rb, ?_⟩
  filter_upwards [ample, CargoOn.tile_eq, hf ((D+1 : ℕ) : ℝ),
    (h.mono (r := ((D+1 : ℕ) : ℝ)) (by push_cast; linarith)).fits] with _ a he hf hg
  rw [← keep_warm a _ hf, ← keep_warm a _ hg,
      quilt_sum, MatOp.sum_ap, MatOp.sum_ap]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun i hi => he i fun e => by
    linarith only [e.1, (mem_spans.mp hi).2, L_pos]))

end

variable [RawBasic] [RawStation] [KitCook] [CargoOK]
variable [Pencil.API] [Primitive] [KitSym] [KitPencil] [KitSymOK]
variable [Vac] [VacGloss] [ExtractionGloss]
variable [LocalGeoAPI] [SymbolAPI] [RoughAPI] [ConAPI]
variable [StageOK] [HalfTheory] [PairingAPI] [CovarianceAPI] [ReflectionAPI]
variable [Bench] [DispersionAPI]

public theorem equation : EquationAPI where
  build := by
    intro _ _ _ _ _ _ _ _
    obtain ⟨b, h⟩ := laden
    refine ⟨coat, coat_fitted, b, h.ok, fun _ => polarity coat_uniform h.k h.mass, ?_⟩
    obtain ⟨e, he, eq⟩ :=
      force_slop (force_nimble shelves coat_values raw_nimble CargoOn.phase raw_induced)
    have z := differentiated shelves coat_values raw_nimble CargoOn.phase h raw_induced raw_tier
    have w := (show Tier 1 e from he).sub z
    refine ⟨⟨_, w.rb, ?_⟩, ⟨_, w.rb, ?_⟩⟩
    · filter_upwards [eq] with _ g
      rw [Nib.right_eq, map_sub, map_sub, g, sub_sub_cancel]
      rfl
    · filter_upwards [eq, h.load.left_right] with _ g l
      rw [Nib.left_eq, l, map_sub, map_sub, g, sub_sub_cancel]
      rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.Desk.equation

/-!
# Temporal recovery by quilting

Construction and use of the single temporal tail.

At significant times `FloorAPI` gives local representatives
obeying good bounds, but up to negligible errors. Patch these
representatives together using the unit tiles. Compare a crop
of v ("tip") to this patchwork, getting a defect that is
negligible in L² and controlled through temporal order D.
To show that the defect is still negligible after D temporal
derivatives (on the target interval), apply the tail argument.
This Dth derivative itself can serve as the single tail,
no further frequency localization needed.

`Reel.residual` shows it satisfies the tail equation on a suitable
interval. There the residual of the differentiated equation on
the full v is controlled with one derivative; this persists
for the defect because

* the patchwork is controlled through order D+2, and
* cropping v has small enough effect. Here one uses commutator
  gains since some terms are nonlocal (`off_tip`).

But for the tail, we also have negligibility in negative temporal orders,
so we can finish by interpolation.
-/

section
open Action Micro Ultra RM Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open MeasureTheory

variable {I J : Type}

lemma select {α β : Hy Type} [∀ [UIdx], Nonempty α] [∀ [UIdx], Nonempty β]
    (p : [UIdx] → ℕ → α → β → Prop)
    (h : ∀ a : [UIdx] → α, ∃ b : [UIdx] → β, ∀ n : ℕ, Ev (p n a b)) :
    ∃ f : [UIdx] → α → β, ∀ a : [UIdx] → α, ∀ n : ℕ, Ev (p n a (f a)) := by
  have r (n : ℕ) : Ev (∃ f : α → β, ∀ a, ∀ k ≤ n, p k a (f a)) := by
    have t : Ev (∀ a, ∃ b, ∀ k ≤ n, p k a b) := by
      refine ev_forall'.mpr fun a => ?_
      obtain ⟨b, hb⟩ := h a
      refine ev_exists'.mpr ⟨b, ?_⟩
      exact (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => hb k
    exact t.mono fun u => Classical.skolem.mp u
  obtain ⟨m, g, e⟩ := overspill _ r
  obtain ⟨f, hf⟩ := ev_exists'.mp e
  exact ⟨f, fun a n => filter_all _ => (¡hf) a n ¡(near_atTop.mp g n)⟩

variable [Request] [Design] [Scene]
open scoped Years.TimePrice

open scoped RM.BudgetPrice

lemma moot_iff {x : Hy (CField I)} : Moot x ↔ ∀ n : ℕ, Ev (Ball 1 x (m^n)) := by
  constructor
  · intro h n
    have g : wnorm 1 x ≺[coarse] 1 := by aprice [h.norm]
    have k : Ev (wnorm 1 x ≤ m^n) := by price [g]
    exact filter_all _ => (¡(h.fits)).self.mono ¡k
  · intro h
    have g : wnorm 1 x ≺[coarse] 1 := by
      refine BudgetPrice.huge.strict_poly_iff.mpr fun z hz => ?_
      obtain ⟨r, e⟩ := std_zero_iff.mp hz
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have k : Ev (wnorm 1 x ≤ m^n) := (h n).mono fun b => b.wnorm_le
      have nn : Ev (0 ≤ wnorm 1 x) := .of_forall (wnorm_nonneg ..)
      price [e, k, hn, nn]
    exact RBall.iff.mpr ⟨(h 0).mono fun b => b.fits, by aprice [g]⟩

section
variable [Sparse]

open scoped Finset

lemma count (s : [UIdx] → Finset Pane) : (fun [UIdx] => (#s : ℝ)) ≲[faint] 1 := by
  have h : Ev (#s ≤ paneCount) := .of_forall (by intro _; simpa using s.card_le_univ)
  have b : Yperiod ≲[faint] 1 := by price [Yperiod_bounds, Hour.faint_M]
  unfold paneCount at h
  simp only [len_eq] at h
  aprice [h, b]

lemma count_coarse (s : [UIdx] → Finset Pane) : (fun [UIdx] => (#s : ℝ)) ≲[coarse] 1 :=
  (count s).mono (Budget.subpow_le_poly ..)

variable {s : [UIdx] → Finset Pane} {x : [UIdx] → Pane → CField I}

lemma tier_sum {r : ℝ} (h : ∀ i : HPane, Ev (i ∈ s) → Tier r (x i)) :
    Tier r (∑ i ∈ s, x i) :=
  (RBall.hsum_const h).trans (by simpa only [mul_one] using count_coarse s)

lemma moot_sum (h : ∀ i : HPane, Ev (i ∈ s) → Moot (x i)) :
    Moot (∑ i ∈ s, x i) :=
  (RBall.hsum_const h).trans (by simpa only [mul_one] using count_coarse s)

lemma cheap_sum {c : Hy ℝ} (h : ∀ i : HPane, Ev (i ∈ s) → OBall faint 1 (x i) c) :
    OBall faint 1 (∑ i ∈ s, x i) c :=
  (RBall.hsum_const h).trans (by price [count s])

omit [Sparse] in
lemma nimble_sum (h : ∀ i : HPane, Ev (i ∈ s) → Nimble (x i)) :
    Nimble (∑ i ∈ s, x i) := by
  intro r
  have g : Ev (∀ i ∈ s, Fits (temp r) (x i)) :=
    ev_forall'.mpr fun i => ev_imp.mpr fun hi => h i hi r
  exact g.mono fun a => Fits.sum a

end

lemma nimble_conorm [Fintype I] [ConAPI] {x : Hy (CField I)} (h : Conorm x) : Nimble x := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt s
  obtain ⟨_, a⟩ := h.exists_motif n .base
  exact (a.temp.wmono_ev (.of_forall (rate.mono hn.le))).fits

local notation "piece" => RM.tile
local notation "chosen" => spans hem

section
variable [Pace]

def changeDue [UIdx] [Span] (k : ℕ) (t : ℝ) := mu t * P t ^ (k+31)

variable [Span]

/-- A usable approximation before applying a tile. -/
structure Hem (i : HPane) (v r : Hy (CField I)) : Prop where
  fast : Nimble r
  cheap (k : ℕ) (hk : k ≤ D+2) : Ev (Ball (temp k) r (changeDue k (mark i)))
  lost : Moot (piece i (v-r))

def seek [UIdx] (v : CField I) (n : ℕ) (i : Pane) (r : CField I) :=
  Fits (temp n) r ∧
  (n ≤ D+2 → Ball (temp n) r (changeDue n (mark i))) ∧
  Ball 1 (piece i (v-r)) (m^n)

lemma sought (v r : Hy (CField I)) (i : HPane) :
    Hem i v r ↔ ∀ n : ℕ, Ev (seek v n i r) := by
  constructor
  · intro h n
    exact (h.fast n).and ((ev_imp.mpr (fun hn => h.cheap _ (eventually_const.mp hn))).and
      (moot_iff.mp h.lost n))
  · intro h
    refine ⟨?_, fun n hn => (h n).mono fun g => g.2.1 hn,
      moot_iff.mpr fun n => (h n).mono fun g => g.2.2⟩

    intro s
    obtain ⟨n, hn⟩ := exists_nat_gt s
    exact (h n).mono fun g => g.1.wmono (rate.mono hn.le)

lemma hem_family (v : Hy (CField I))
    (h : ∀ i : HPane, Ev (i ∈ chosen) → ∃ r : Hy (CField I), Hem i v r) :
    ∃ r : [UIdx] → Pane → CField I, ∀ i : HPane, Ev (i ∈ chosen) → Hem i v (r i) := by
  obtain ⟨f, hf⟩ := select (fun n i r => i ∈ chosen → seek v n i r) (by
    intro i
    by_cases e : Ev (i ∈ chosen)
    · obtain ⟨r, g⟩ := h i e
      exact ⟨r, fun n => ((sought ..).mp g n).mono fun a _ => a⟩
    · exact ⟨0, fun n => ev_imp.mpr fun g => (e g).elim⟩)
  exact ⟨f, fun i hi => (sought ..).mpr fun n => ev_imp.mp (hf i n) hi⟩

section
variable [Dial] [Fleet] [Vessel] [Bench] [Cargo] [Tow] [Kit] [Null.Tie]
variable [Voyage] [Shot] [GoodSpan] [GoodShot] [Loaded] [Sealed]
variable [Timing] [FloorAPI] [ConAPI] [GalaxyAPI]

lemma hem_local (i : HPane) (hi : Ev (i ∈ chosen)) : ∃ r : Hy RawField, Hem i rawV r := by
  have w := Timing.pre (mark i) (hi.mono fun g =>
    have a := mem_spans.mp g
    ⟨history_subset (hem_sub a), by linarith only [a.2, L_pos]⟩)
  obtain ⟨xr, h⟩ := FloorAPI.representative i (by price [w, Timing.mu_upper (mark i)])
  have f := nimble_conorm (h.tied_bound 0 (Nat.zero_le _)).conorm
  have g := nimble_conorm FloorAPI.manifest.motifV.conorm
  refine ⟨_, f, ?_, h.agree.symm.moot_tile (g.sub f).fits⟩
  intro k hk
  have hp := (h.tied_bound k hk).temp
  unfold changeDue
  have he : Ev (wnorm (temp k) (tied (injectPair xr)) ≤ mu (mark i) * P (mark i) ^ (k+31)) := by
    price [w, hp.norm, Timing.P_lower (mark i)]
  exact filter_all _ => (¡(hp.fits)).self.mono ¡he

end

variable [Fintype I] [GalaxyAPI] [RoughAPI]

omit [Pace] [Span] in
lemma swift_piece (i : HPane) : Swift (RM.tile (I := I) i) :=
  (Flight.smooth (smooth_tile coarse i) le_rfl).swift

variable {v r : Hy (CField I)} {i : HPane}

lemma Hem.tile (h : Hem i v r) (k : ℕ) (hk : k ≤ D+2) :
    OBall faint (temp k) (piece i r) (changeDue k (mark i)) := by
  have a := ((smooth_tile (I := I) faint i).tt le_rfl).shift.bound k
  simp only [add_zero] at a
  simpa only [one_mul] using! RBd.ap_right a (RBall.of_ball (h.cheap k hk))

lemma Hem.der (h : Hem i v r) (k : ℕ) (hk : k ≤ D+2) :
    OBall faint 1 (timeOp k (piece i r)) (changeDue k (mark i)) := by
  have a : OMB faint (temp k) 1 (timeOp (I := I) k) 1 :=
    RBd.of_ball (.of_forall (mbd_timeOp0 k))
  simpa only [one_mul] using RBd.ap_right a (h.tile k hk)

lemma Hem.tier [Timing] [GoodSpan] (h : Hem i v r) :
    Tier ((D : ℝ)+2) (piece i r) := by
  have b : changeDue (D+2) (mark i) ≲[coarse] 1 := by
    unfold changeDue
    price [Timing.mu_upper (mark i), Timing.P_upper (mark i)]
  have a : Tier ((D+2 : ℕ) : ℝ) (piece i r) :=
    ((h.tile (D+2) le_rfl).mono (Budget.subpow_le_poly ..)).trans b
  exact a.mono (by push_cast; exact le_rfl)

end

variable [Fintype I]

section
omit [Scene]
variable [Moment]

lemma fold_switch {s : Set ℝ} {p : ESU} (hp : switch s p ≠ 0) : fold p.1 ∈ s :=
  by_contra fun hz => hp (ite_eq_right hz)

variable [GalaxyAPI] [BaseAPI]

lemma vanish_piece {s : Set ℝ} (hs : MeasurableSet s) (i : Pane)
    (h : ∀ u, fold u ∈ s → 2 ≤ arc u (mark i)) (k : ℕ)
    {x : CField I} (hx : Fits (temp k) x) :
    gate s (timeOp k (piece i x)) = 0 := by
  refine timeOp_vanish (tile_shutter i).per (shutter_cm (tile_shutter i))
    (memLp_switch hs) (fun p hp => ?_) _ hx
  filter_upwards [near_arc p] with y hy
  have g : 3/4 ≤ arc y.1 (mark i) := by
    rw [arc_comm] at hy
    linarith only [arc_triangle p.1 y.1 (mark i), hy, h _ (fold_switch hp)]
  simp [tileFn, window_zero g]

lemma vanish_box {i : Pane} {t : ℝ} (h : 3 ≤ arc (mark i) t)
    (k : ℕ) {x : CField I} (hx : Fits (temp k) x) :
    gate (box t) (timeOp k (piece i x)) = 0 := by
  refine vanish_piece measurableSet_Icc i (fun u hu => ?_) _ hx
  have g : arc u t ≤ 1 := by
    rw [← arc_fold_left]
    exact (arc_le ..).trans (abs_le.mpr (by constructor <;> linarith only [hu.1, hu.2]))
  rw [arc_comm]
  linarith only [arc_triangle (mark i) u t, g, h]

def early : Set ℝ := Set.Iic (-0.60 * L)

variable [Horizon]

def late : Finset Pane := (chosen).filter fun i => -0.5 * L < mark i

lemma vanish_early (a : Ample) {i : Pane} (hi : i ∈ late)
    (k : ℕ) {x : CField I} (hx : Fits (temp k) x) :
    gate early (timeOp k (piece i x)) = 0 := by
  obtain ⟨mem, gt⟩ := Finset.mem_filter.mp hi
  refine vanish_piece measurableSet_Iic i (fun u hu => ?_) _ hx
  by_contra! h
  have e := a.close (history_subset (hem_sub (mem_spans.mp mem))) (h.trans (by norm_num))
  change fold u ≤ _ at hu
  linarith only [neg_le_abs (fold u - mark i), hu, gt, a.size, e, h]

end

section
variable [GalaxyAPI] [BaseAPI] [Pace] [Span]

omit [GalaxyAPI] [Pace] [Span] in
lemma shelf_gate (t : Hy ℝ) {r : Hy ℝ} {x : Hy (CField I)} (h : OBall faint 1 x r) :
    OBall faint 1 (gate (box t) x) r := by
  have a : OMB faint 1 1 (gate (I := I) (box t)) 1 :=
    RBd.of_ball (.of_forall (mbd_gate measurableSet_Icc))
  simpa only [one_mul] using RBd.ap_right a h

lemma Hem.gate [Timing] [GoodSpan] [RoughAPI] {i : HPane} {v r : Hy (CField I)}
    (h : Hem i v r) (t : Hy ℝ) (k : ℕ) (hk : k ≤ D) :
    OBall faint 1 (gate (box t) (timeOp k (piece i r))) (changeDue k t) := by
  by_cases far : Ev (3 ≤ arc (mark i) t)
  · exact RBall.zero.congr (filter_all _ => (vanish_box ¡far k ¡(h.fast k)).symm)
  have close : Ev (arc (mark i) t ≤ d ^ (-4 : ℝ)) :=
    (ev_not.mpr far).and (show Ev (3 ≤ d ^ (-4 : ℝ)) by price []) |>.mono fun g =>
      (lt_of_not_ge g.1).le.trans g.2
  have cost := Timing.drift (mark i) t close
  refine (shelf_gate t (h.der k (by omega))).trans ?_
  unfold changeDue
  price [cost]

local notation "Θ" => timeOp D

def tip [UIdx] (v : CField I) := quilt chosen v

/-- The approximation of `tip v`. -/
structure Patchwork (v u : Hy (CField I)) : Prop where
  fast : Nimble u
  tier : Tier ((D : ℝ)+2) u
  cost (t : Hy ℝ) (k : ℕ) (hk : k ≤ D) :
    OBall faint 1 (gate (box t) (timeOp k u)) (changeDue k t)
  lost : Moot (tip v - u)
  dark : Ev (gate early (Θ (tip v - u)) = 0)

variable [Timing] [GoodSpan] [Sparse] [RoughAPI]

lemma make_patch {v : Hy (CField I)} (hv : Nimble v)
    (he : Ev (∀ i ∈ chosen, i ∉ late → piece i v = 0))
    (h : ∀ i : HPane, Ev (i ∈ chosen) → ∃ r : Hy (CField I), Hem i v r) :
    ∃ u : Hy (CField I), Patchwork v u := by
  obtain ⟨r, hr⟩ := hem_family v h
  let u : Hy (CField I) := ∑ i ∈ late, piece i (r i)
  have g (i : HPane) (hi : Ev (i ∈ late)) := hr i (hi.mono fun e => (Finset.mem_filter.mp e).1)
  have eq : Ev ((∑ i ∈ late, piece i (v-r i)) = tip v - u) := by
    filter_upwards [he] with _ a
    unfold tip
    simp only [map_sub, Finset.sum_sub_distrib, quilt_sum, MatOp.sum_ap]
    exact congrArg (· - _) (Finset.sum_subset (Finset.filter_subset ..) a)
  refine ⟨u, nimble_sum (fun i hi => (swift_piece i).ap (g i hi).fast),
    tier_sum (fun i hi => (g i hi).tier), ?_, (moot_sum (fun i hi => (g i hi).lost)).congr eq, ?_⟩

  · intro t k hk
    simp only [u, map_sum]
    exact cheap_sum fun i hi => (g i hi).gate t k hk
  · have a : Ev (∀ i ∈ late, Fits (temp D) (v-r i)) :=
      ev_forall'.mpr fun i => ev_imp.mpr fun hi => hv.sub (g i hi).fast _
    filter_upwards [a, eq, ample] with _ hfit e l
    rw [← e, map_sum, map_sum]
    exact Finset.sum_eq_zero (fun _ hi => vanish_early l hi D (hfit _ hi))

end

/-! ## Localization in the warm interval -/

section
omit [Scene]
variable [Moment] [Horizon]

/-- Stage with a little margin. -/
def pad (n : ℝ) := Set.Icc (-0.90*L-n) (tT-3e-2*L+n)

lemma pad_zero : pad 0 = stage := by simp [pad, stage]

variable (a : Ample) {n : ℝ}
include a

lemma pad_sub (hn : n ≤ 10) : pad n ⊆ warm :=
  Set.Icc_subset_Icc (by linarith only [hn, a.size]) (by linarith only [hn, a.size])

variable [GalaxyAPI]

lemma cover_inner {p : ESU} (n : ℝ) (hn : n ≤ 10) (hp : fold p.1 ∈ pad n) :
    cover (pad (n+2)) p = 1 :=
  (cover_one a (s := pad (n+2)) (Hour.warm_hearth (pad_sub a hn hp)) (by
    intro u hu
    constructor <;> linarith only [hp.1, hp.2, abs_lt.mp hu])).self_of_nhds

lemma cover_outer (n : ℝ) (hn : n ≤ 10) : ActiveIn (cover (pad n)) (pad (n+1)) := by
  intro p hp
  change fold p.1 ∈ _
  by_contra hz
  apply hp
  unfold cover
  rw [quiltFn_zero, Complex.ofReal_zero]
  intro i hi e
  have g := mem_spans.mp e
  have d : |fold p.1 - mark i| < 1 := by
    rw [a.close (Hour.warm_hearth (pad_sub a hn g)) (hi.trans (by norm_num))]
    exact hi
  apply hz
  constructor <;> linarith only [abs_lt.mp d, g.1, g.2]

end

local notation "Θ" => timeOp D
local notation "wrap" => cover (pad (0+2))
local notation "outer" => cover (pad ((0+2+1)+2))
local notation "Λ" => scalarOp wrap

section
variable [Pace] [Span]

/-- Inputs: the approximation and basic temporal bounds. -/
structure Reel (v u : Hy (CField I)) : Prop extends Patchwork v u where
  ample : Ev Ample
  nim : Nimble v
  atD : Tier D v

namespace Reel
variable {v u : Hy (CField I)} (h : Reel v u)
include h

variable [GalaxyAPI] [RoughAPI]

lemma tip_fast : Nimble (tip v) := (mask_cover hem).swift.ap h.nim

lemma tip_tier : Tier D (tip v) := h.atD.ap ((mask_cover hem).cost D)

/-- The defect. -/
def snag [UIdx] (v u : CField I) := tip v - u

lemma snag_fast : Nimble (snag v u) := h.tip_fast.sub h.fast

lemma snag_tier : Tier D (snag v u) := h.tip_tier.sub (h.tier.mono (by linarith))

lemma snag_dust : Dust ((D:ℝ)-1) (snag v u) :=
  (dust0.mpr h.lost).up h.snag_tier (by linarith)

/-- The actual tail. -/
def thread [UIdx] (v u : CField I) := Θ (snag v u)

lemma run : Nimble (thread v u) := (Swift.time D).ap h.snag_fast

lemma high : Dust (-1) (thread v u) :=
  h.snag_dust.ap ((Cost.time _ _).raise (by linarith))

lemma bound : Tier 0 (thread v u) :=
  h.snag_tier.ap ((Cost.time _ _).raise (zero_add _).le)

variable [BaseAPI]

omit [RoughAPI] in
lemma keep (n : ℕ) : Ev (gate warm (timeOp n (tip v)) = gate warm (timeOp n v)) :=
  filter_all _ => keep_warm ¡(h.ample) n ¡(h.nim n)

section
variable {A : Hy (COp I I)} (ha : Hover 1 1 A)
include ha

lemma off_tip : Tier 1 (Λ (A (Θ (tip v) - Θ v))) := by
  have link : Ev (∀ y, wrap y * outer y = wrap y) := by
    filter_upwards [h.ample] with _ a y
    by_cases e : wrap y = 0
    · rw [e, zero_mul]
    rw [cover_inner a _ (by norm_num) (cover_outer a _ (by norm_num) y e), mul_one]
  have active : Ev (ActiveIn outer warm) :=
    h.ample.mono fun a _ e => pad_sub a (by norm_num) (cover_outer a _ (by norm_num) _ e)
  have n := ((Swift.time D).ap h.tip_fast).sub ((Swift.time D).ap h.nim)
  have z := (mask_cover _).absorb_gate (S := warm) (.of_forall measurableSet_Icc) active n.fits
  have cut : Ev (scalarOp outer (Θ (tip v) - Θ v) = 0) := by
    filter_upwards [z, h.keep D] with _ g e
    rw [← g, map_sub (gate (I := I) warm).run, e, sub_self, map_zero]
  obtain ⟨U, f, g⟩ := ha.distant (mask_cover _) (mask_cover _) link n cut
  have c := (Cost.time (I := I) D 0).raise (zero_add _).le
  have p := (h.tip_tier.ap c).sub (h.atD.ap c)
  exact (p.ap ((f.cost (s := 1) (by norm_num)).raise (by norm_num))).congr g

/-- `Slop` notation for general state indices. -/
def Mop (x : Hy (CField I)) :=
  ∃ y : Hy (CField I), Tier 1 y ∧ Ev (gate warm x = gate warm y)

lemma erase (hs : Mop (A (Θ v))) :
    Dust 0 (Λ (A (thread v u))) := by
  have m : Mask wrap := mask_cover _
  have active : Ev (ActiveIn wrap warm) :=
    h.ample.mono fun a _ e => pad_sub a (by norm_num) (cover_outer a _ (by norm_num) _ e)
  obtain ⟨y, t, e⟩ := hs
  have s : Ev (MeasurableSet warm) := .of_forall measurableSet_Icc
  have xt := ha.flight.swift.ap ((Swift.time D).ap h.nim)
  have main : Tier 1 (Λ (A (Θ v))) := by
    refine (t.ap (m.cost 1)).congr ?_
    filter_upwards [m.absorb_gate s active xt.fits,
      m.absorb_gate s active (tier0.mp (t.mono zero_le_one)).fits, e] with _ a b c
    rw [← a, c, b]
  have loose := h.tier.ap ((Cost.time D 2).raise (by linarith))
  have low : Tier 1 (Λ (A (Θ u))) := by
    charge [loose, m.flight (I := I), ha.flight] <;> norm_num
  have total : Tier 1 (Λ (A (thread v u))) :=
    (((h.off_tip ha).add main).sub low).congr (by unfold thread snag; matcalc)
  have small : Dust (-2) (Λ (A (thread v u))) := by
    charge [h.high, m.flight (I := I), ha.flight] <;> norm_num
  exact small.up total zero_lt_one

end

lemma clean {x : Hy (CField I)} (hx : Nimble x) (g : Dust 0 (Λ x)) :
    Moot (gate stage x) := by
  have s : Ev (MeasurableSet stage) := .of_forall measurableSet_Icc
  have e : Ev (∀ y : ESU, foldTime y.1 ∈ stage → wrap y = 1) :=
    h.ample.mono fun a _ hy => cover_inner a _ (by norm_num) (pad_zero.symm ▸ hy)
  exact dust0.mp ((g.ap (Cost.gate s)).congr ((mask_cover _).gate_absorb s e hx.fits))

variable [Fintype J] {b : Hy (Nib I J)} (hb : Nib.OK b)
include hb

lemma erase_base (g : Dust 0 (Λ (b.leftOp (thread v u)))) :
    Dust 0 (Λ (b.A (thread v u))) := by
  have m : Mask wrap := mask_cover _
  have x : Tier 0 (Λ (frameOp 0 (b.A (thread v u)))) := by
    have k : Tier 0
        (Λ (b.skew (thread v u) + (D : ℂ) • b.Mt (thread v u))) := by
      charge [h.bound, m.flight (I := I), hb.skew_hover.flight, hb.Mt_hover.flight] <;> price []
    refine (g.tier.sub k).congr ?_
    simp only [← Nib.left_eq, Nib.left]
    matcalc
  have t := h.bound.ap (hb.A_hover.flight.basic (by norm_num))
  have y : Tier 0 (peel wrap (frameOp 0) (b.A (thread v u))) :=
    t.ap (((Hover.frame0.peel1 m).cost (s := 0) (by norm_num)).raise (by norm_num))

  have d := (h.high.ap (hb.A_hover.flight.basic (by norm_num))).ap (m.cost _)
  refine d.up ((t.ap (m.cost _)).step ((x.sub y).congr ?_)) (by norm_num)
  simp only [peel, frameOp_zero, MatOp.sub_ap, MatOp.mul_diag_ap, MatOp.diag_mul_ap]
  matcalc

lemma residual (r : Mop (b.right (Θ v))) (l : Mop (b.left (Θ v))) :
    Residual b (thread v u) := by
  simp only [Nib.right_eq] at r
  simp only [Nib.left_eq] at l
  have g := h.erase hb.left_hover l
  refine ⟨h.run, tier0.mp h.bound, h.high, h.dark,
    h.clean (hb.A_hover.flight.swift.ap h.run) (h.erase_base hb g), ?_, ?_⟩
  · simp only [Nib.right_eq]
    exact h.clean (hb.right_hover.flight.swift.ap h.run) (h.erase hb.right_hover r)
  · simp only [Nib.left_eq]
    exact h.clean (hb.left_hover.flight.swift.ap h.run) g

end Reel

variable [GalaxyAPI] [RoughAPI] [BaseAPI]

omit [Pace] [Span] [GalaxyAPI] [RoughAPI] in
lemma gate_gate {s t : Hy (Set ℝ)} (hs : Ev (MeasurableSet s)) (ht : Ev (MeasurableSet t))
    (h : Ev (s ⊆ t)) {x : Hy (CField I)} (hx : Nimble x) :
    Ev (gate s (gate t x) = gate s x) := by
  filter_upwards [hs, ht, h, hx.fits] with _ s' t' sub f
  exact gate_absorb s' (memLp_switch t') (fun _ hy => ite_eq_left (sub hy)) f

lemma Reel.moot_box {v u : Hy (CField I)} (h : Reel v u) (g : Moot (gate target (thread v u)))
    {t : Hy ℝ} (ht : Ev (box t ⊆ target)) (k : ℕ) (hk : k ≤ D) :
    Moot (gate (box t) (timeOp k (v-u))) := by
  have q : Ev (MeasurableSet (box t)) := .of_forall measurableSet_Icc
  have d : Dust 0 (gate (box t) (timeOp k (snag v u))) := by
    rcases hk.eq_or_lt with e | e
    · subst k
      exact ((dust0.mpr g).ap (Cost.gate q)).congr
        (gate_gate q (t := target) (.of_forall measurableSet_Icc) ht h.run)
    · exact (h.snag_dust.ap ((Cost.time k 0).raise (by
        have : (k:ℝ)+1 ≤ D := by exact_mod_cast e
        linarith))).ap (Cost.gate q)
  have inside : Ev (box t ⊆ warm) :=
    ht.mono fun sub => sub.trans
      (Set.Icc_subset_Icc (by linarith only [L_pos]) (by linarith only [L_pos]))
  have qw : Ev (MeasurableSet warm) := .of_forall measurableSet_Icc

  refine dust0.mp (d.congr ?_)
  filter_upwards [h.keep k,
    gate_gate q qw inside ((Swift.time k).ap h.tip_fast),
    gate_gate q qw inside ((Swift.time k).ap h.nim)] with _ e p r
  unfold snag
  rw [map_sub, map_sub, map_sub, map_sub, ← p, e, r]

lemma Reel.cost_box [Timing] [GoodSpan]
    {v u : Hy (CField I)} (h : Reel v u) (g : Moot (gate target (thread v u)))
    {t : Hy ℝ} (ht : Ev (box t ⊆ target)) (k : ℕ) (hk : k ≤ D) :
    OBall faint 1 (gate (box t) (timeOp k v)) (changeDue k t) := by
  have d := h.moot_box g ht k hk
  have s : OBall faint 1 (gate (box t) (timeOp k (v-u))) (changeDue k t) := by
    have a := moot_iff.mp d 1
    refine (RBall.of_ball a).trans ?_
    unfold changeDue
    price [Timing.mu_lower t, Timing.P_lower t]
  exact (s.add (h.cost t k hk)).congr (by matcalc)
end

/-! ## Reading back on the physical slab -/

section
omit [Request] [Design] [Scene]
open Set

lemma slab_box (t : ℝ) : MeasurableSet (iSlab (box t)) :=
  (measurable_fst measurableSet_Icc).inter
    (measurableSet_le measurable_const (ESU.cm_z (k := 1)).continuous.measurable)

variable [Period] [BaseAPI] {t : ℝ}
variable {E : Type} [NormedAddCommGroup E]

lemma read_bound {f g : ESU → E} (hp : Per g) (hg : MemLp g 2 cylVol)
    (e : EqOn f g (iSlab (box t))) :
    lpNorm f 2 (iSlabVol (box t)) ≤ lpNorm g 2 cylVol := by
  have hm : iSlabVol (box t) ≤ cellVol (t-1) := by
    unfold iSlabVol cellVol
    refine Measure.restrict_mono ?_ le_rfl
    intro p h; refine ⟨⟨?_, ?_⟩, trivial⟩ <;>
      linarith only [h.1.1, h.1.2, four_le_len]
  have eq : f =ᵐ[iSlabVol (box t)] g := (ae_restrict_mem (slab_box t)).mono fun _ h => e h
  by_cases h : MemLp f 2 (iSlabVol (box t))
  swap
  · rw [lpNorm_of_not_memLp h]
    exact lpNorm_nonneg
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  apply ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
  rw [eLpNorm_congr_ae eq,
    ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (mp_cylWrap (t-1)),
    show g ∘ cylWrap = g from funext hp.wrap]
  exact eLpNorm_mono_measure g hm

lemma read_zero {f : ESU → E} (e : EqOn f 0 (iSlab (box t))) :
    lpNorm f 2 (iSlabVol (box t)) ≤ 0 := by
  rw [← lpNorm_zero (E := E) 2 cylVol]
  exact read_bound (.const _) MemLp.zero e

lemma render [NormedSpace ℝ E] {f : ESU → E} {g : ESU → Arr I}
    {x : CField I} (hx : CRep x g) (L : Arr I →L[ℝ] E)
    (e : EqOn f (L ∘ g) (iSlab (box t))) :
    lpNorm f 2 (iSlabVol (box t)) ≤ ‖L‖ * wnorm 1 x := by
  apply (read_bound (hx.per.map _) (L.comp_memLp' hx.memLp) e).trans
  apply (lpNorm_mono_real (hx.memLp.norm.const_smul ‖L‖) (fun _ => L.le_opNorm _)).trans
  rw [lpNorm_const_smul, lpNorm_norm hx.memLp.aestronglyMeasurable, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg _),
    ← hx.coeff_eq]
  exact mul_le_mul_of_nonneg_left (lpNorm_le_wnorm_coeff hx.memLp) (norm_nonneg _)

end

omit [Request] [Design] [Scene] in
lemma td_cm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hf : Cm ESU ∞ f) (n : ℕ) :
    td n f = Ederivs (List.replicate n 0) f := by
  induction n with
  | zero => exact td_zero _
  | succ n ih =>
    funext p
    rw [td, iteratedDeriv_succ]
    change deriv (row (td n _) p.2) p.1 = _
    rw [ih]
    exact (hasDerivAt_Ederiv (((hf.Ederivs _).of_le (by simp)).cmAt)).deriv

def decoder : Arr Ix.State →L[ℝ] State := Pack.asCLM (Pack.re Pack.state)

def reflectee (f : ESU → State) := Pack.enc Pack.state ∘ doubleState f

omit [Request] [Design] [Scene] in
lemma back {f : ESU → State} {p : ESU} (hp : p ∈ ESU.half) :
    decoder (reflectee f p) = f p := by
  unfold reflectee doubleState
  change 0 ≤ ESU.z p at hp
  rw [Function.comp_apply, Reflection.doubled, ite_eq_left hp]
  exact Pack.re_enc ..

section
omit [Scene]
open Set
variable [Moment] [Horizon]

def active := Icc (-L) (tT+1.4*L)

/-- Matching to the physical state. -/
structure Match (v : RawField) (f : ESU → State) where
  copy : ESU → Arr Ix.State
  thread : Thread copy
  rep (k : ℕ) : CRep (timeOp k v) (td k copy)
  eq : EqOn copy (reflectee f) (Slab active)
  smooth : Cm ESU ∞ f
  before : ∀ p ∈ iSlab (Iic 0), f p = 0

namespace Match
variable {v : RawField} {f : ESU → State} (m : Match v f)

lemma interior (k : ℕ) {p : ESU} (hp : p ∈ iSlab (Ioo (-L) (tT+1.4*L))) :
    Ederivs (List.replicate k 0) f p = decoder (td k m.copy p) := by
  have e : row f p.2 =ᶠ[𝓝 p.1] (fun t => decoder (row m.copy p.2 t)) := by
    filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with t ht
    rw [row, row, m.eq (show (t, p.2) ∈ Slab active from ⟨ht.1.le, ht.2.le⟩),
      back (p := (t, p.2)) hp.2]
  rw [← td_cm m.smooth]
  exact (e.iteratedDeriv_eq k).trans (iter_map (m.thread.smooth _) decoder ..)

include m

lemma early (k : ℕ) {p : ESU} (hp : p ∈ iSlab (Iio 0)) :
    Ederivs (List.replicate k 0) f p = 0 := by
  have e : row f p.2 =ᶠ[𝓝 p.1] 0 :=
    (eventually_lt_nhds (show p.1 < 0 from hp.1)).mono fun _ ht => m.before _ ⟨ht.le, hp.2⟩
  rw [← td_cm m.smooth, td, e.iteratedDeriv_eq k]
  simp

lemma vanish [ReflectionAPI] (p : ESU) (hp : fold p.1 ∈ active) (he : fold p.1 ≤ 0) :
    m.copy p = 0 := by
  let q := (fold p.1, p.2)
  have e : m.copy q = m.copy p := periodic_fold (m.thread.basic.periodic _) p.1
  rw [← e, m.eq (show q ∈ Slab active from hp)]
  suffices h : doubleState f q = 0 by rw [reflectee, Function.comp_apply, h, map_zero]
  unfold doubleState Reflection.doubled
  split
  next hz => exact m.before q ⟨he, hz⟩
  next hz =>
    rw [Reflection.pull, m.before _ ⟨he, wall_half hz⟩]
    exact ((ReflectionAPI.viaState_unit _).lin _).map_zero

variable [BaseAPI]

lemma initial [GalaxyAPI] [ReflectionAPI] (a : Ample) :
    ∀ i ∈ chosen, i ∉ late → piece i v = 0 := by
  intro i hi he
  have hr : CRep v m.copy := by simpa only [timeOp_zero_ap, td_zero] using m.rep 0
  have g := mem_spans.mp hi
  have early : mark i ≤ -0.5*L := not_lt.mp fun h => he (Finset.mem_filter.mpr ⟨hi, h⟩)
  have e : (fun p => (tileFn i p.1 : ℂ) • m.copy p) = 0 := by
    funext p
    rcases le_or_gt (3/4) (arc p.1 (mark i)) with h | h
    · simp [tileFn, window_zero h]
    rw [← a.close (history_subset (hem_sub g)) (h.trans (by norm_num)), abs_lt] at h
    rw [m.vanish, smul_zero]
    · rfl
    · constructor <;> linarith only [h, g.1, g.2, a.size]
    · linarith only [h, early, a.size]

  have hx := (hr.scalar (tile_shutter i).per (tile_shutter i).memLp).coeff_eq
  rw [e, map_zero] at hx
  exact hx.symm

def bill (t : ℝ) (k : ℕ) :=
  lpNorm (Ederivs (List.replicate k 0) f) 2 (iSlabVol (box t))

lemma bill_cases (a : Ample) {t : ℝ} (ht : t ∈ centers (-L) (tT - 0.15 * L)) (k : ℕ) :
    bill (f := f) t k ≤ 0 ∨
    (box t ⊆ target ∧
     bill (f := f) t k ≤ ‖decoder‖ * wnorm 1 (gate (box t) (timeOp k v))) := by
  rcases lt_or_ge t (-0.5 * L) with h | h
  · left
    exact read_zero fun p hp => m.early k
      ⟨show p.1 < 0 by linarith only [hp.1.2, h, a.size], hp.2⟩
  right
  constructor
  · exact Icc_subset_Icc (by linarith only [h, a.size]) (by linarith only [ht.2, a.size])
  have per : Per (switch (box t)) := by
    intro p
    have e : foldTime (ESU.shift Period.len p).1 = foldTime p.1 := foldTime_periodic _
    rw [switch, switch, e]
  refine render ((m.rep k).scalar per (memLp_switch measurableSet_Icc)) decoder ?_
  intro p hp
  have i : p.1 ∈ Ioo (-L) (tT+1.4*L) :=
    by constructor <;> linarith only [hp.1.1, hp.1.2, h, ht.2, a.size]
  have j : p.1 ∈ hearth := by constructor <;> linarith only [i.1, i.2, a.size]
  rw [Function.comp_apply, switch, a.room.fold_eq j, ite_eq_left (show p.1 ∈ box t from hp.1), one_smul]
  exact m.interior k ⟨i, hp.2⟩

end Match
end

variable [Pace] [BaseAPI]

lemma Reel.sharper [GalaxyAPI] [RoughAPI] [Timing] [Span] [GoodSpan]
    {f : Hy (ESU → State)} {v u : Hy RawField} (h : Reel v u)
    (g : Moot (gate target (thread v u))) (hw : Ev (Nonempty (Match v f))) :
    Ev (Sharper f) := by
  unfold Sharper
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    (eventually_all_finite (Set.finite_Iic D)).mpr fun k hk => ?_
  have z := ev_or.mp (filter_all _ => (Classical.choice ¡hw).bill_cases ¡(h.ample) ¡ht k)
  rcases z with e | e
  · exact e.mono fun b => b.trans (mul_nonneg (mu_pos _).le (pow_nonneg (P_pos _).le _))
  have c := h.cost_box g (e.mono fun b => b.1) k hk
  have cn := c.norm
  unfold changeDue at cn
  have k' : Ev (‖decoder‖ * wnorm 1 (gate (box t) (timeOp k v)) ≤ mu t * P t^(k+40)) := by
    price [cn, Timing.P_lower t]
  exact (e.and k').mono fun b => b.1.2.trans b.2

variable [Dial] [Fleet] [Stage] [RawKit] [Primitive] [Kit] [Strip.Seed] [Vessel] [Cargo]
variable [CargoOK] [Spine] [StageOK] [ReflectionAPI]

lemma matching [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed] :
    Ev (Nonempty (Match rawV phV)) := by
  filter_upwards [tail_thread, CargoOn.rep, CargoOn.physical, Hour.phV_smooth, Hour.phV_before]
    with _ ht rep eq hs hz
  exact ⟨⟨_, ht, fun k => rep.coeff_eq ▸ ht.time k,
    fun _ hp => congrArg (Pack.enc Pack.state) (eq hp), hs, hz⟩⟩

variable [Bench] [Tow] [Null.Tie]
variable [Timing] [Sparse] [ConAPI] [GalaxyAPI] [RoughAPI]
variable [Bounds] [FloorAPI] [SharperPhysical] [EquationAPI] [WeightAPI] [TailAPI]

public theorem restore : RestorePhysical where
  improve := by
    intro _ _ _ _ _ _ _ _
    have hw := matching
    obtain ⟨u, p⟩ := make_patch raw_nimble
      (filter_all _ => (Classical.choice ¡hw).initial ¡ample) hem_local
    have h : Reel rawV u := ⟨p, ample, raw_nimble, raw_tier⟩
    obtain ⟨f, hf, b, hb, pol, r, l⟩ := EquationAPI.build
    obtain ⟨small, pen, beacon⟩ := WeightAPI.build hf
    have gone := TailAPI.vanish hb beacon.policy (pol pen beacon) (h.residual hb r l)
    have sharp := h.sharper gone hw
    have cheap := SharperPhysical.improve sharp
    have half := improved (Hour.phV_paid.mono fun g => g.regular) cheap small
    exact half.mono fun c => c.trans_lt (by norm_num)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.Desk.restore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Desk

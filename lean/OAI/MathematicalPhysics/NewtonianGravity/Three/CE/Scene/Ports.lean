module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene.Select
import OAI.MathematicalPhysics.NewtonianGravity.NC.PairsNC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC

/-!
# Linear calibration and port placements (§CE)

## Calibrating the linear responses

Fold in a linear symplectic map on each side of a raw call. The exact
calibration is designed so that:

* the resulting centered map of offsets has identity reduced differential;
* its sensitivity to parameter change is the `kick`, obtained by transforming
  the raw sensitivity by our chosen matrix (and taking account of orientation).

Choose the matrices by `Amp.amplification`, which also gives good properties
of summed kick `response`. Finally factor both calibration maps into templates,
and quantize, for the strip calls (as opposed to nominal calibration).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

open Filter Metric NC Two Final
open scoped FastNormed FastCore

variable {D : Dim}

@[expose] public section
variable (x : Scene D)

theorem runs_chip : Runs (low x.k) x.J x.chip :=
  x.dial.runs_chip.rate_mono (by cost)

/-- Selected matched point. -/
abbrev mark (y : PrivIndex D) := x.hit y (x.chip y)
abbrev center (y : PrivIndex D) := x.point y (x.chip y)
abbrev rawD (y : PrivIndex D) := x.jac y (x.chip y)

/-- Response with forward sending coordinates held fixed. -/
def direct (y : PrivIndex D) : Amp.Mat D.d :=
  (pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((x.rawD y).comp (.inl ℝ _ _))

/-- The version to amplify, incorporating orientation. -/
def signed (y) := bif x.fwd then x.direct y else -x.direct y

theorem direct_apply (y v) :
    x.direct y v = (pairsPC _).symm (x.rawD y (v, 0)) := rfl

end

variable (x : Scene D)

theorem runs_rawD : RunsR x.selectorMode x.J x.rawD :=
  RunsR.switch (x := fun y chip => x.jac y chip)
    (fun b => (x.runs_jac b).up) x.dial.runs_chip

theorem runs_signed : RunsR x.selectorMode x.J x.signed := by
  have h : RunsR x.selectorMode x.J x.direct :=
    RunsR.clm fun _ hv => (x.runs_rawD.clm_apply (hv.pair .zero)).pairsPC_symm
  unfold signed
  cases x.fwd
  · exact h.neg
  · exact h

theorem Valid.signed {x} {y : PrivIndex D} (h : Valid x y) :
    ‖x.signed y‖ ≤ x.b y.1 30400 := by
  suffices ‖x.direct y‖ ≤ x.b y.1 30400 by
    unfold Scene.signed
    cases x.fwd
    · exact (norm_neg _).le.trans this
    · exact this
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [direct_apply, LinearIsometryEquiv.norm_map]
  exact ((x.rawD y).le_of_opNorm_le (h.jac (x.chip y)) _).trans_eq
    (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)])

theorem input {p} (h : x.Here p) :
    Amp.Input x.axes (x.count p.n) (fun i => x.signed (p, i)) (x.b p 30400) := by
  have ge : 3 ≤ x.count p.n := Nat.le_of_succ_le (Layout.count_ge ..)
  refine ⟨ge, h.count.trans ?_, (fun i hi => Valid.signed (y := (p, i)) ⟨h, hi⟩), ?_⟩
  · power_bound h.hb; cost
  intro v
  let z (i : Fin 3) := x.crossed (p, i) (x.chip (p, i))
  have hz (i) : z i ∈ closedBall (x.l.center (Lab.probe i)) (x.r p 40000) := by
    rw [← Layout.who_probe x.u i]
    have valid : x.Valid (p, i.val) := ⟨h, i.isLt.trans_le ge⟩
    refine (valid.near _).trans ?_
    power_bound h.hb; cost
  refine (h.bounds.raw.sense z hz v).trans ?_
  have eq (i) :
      x.l.reading p.n (Lab.probe i) (z i) v (x.axes i) =
        x.direct (p, i.val) v (x.axes i) := by
    rw [← Layout.who_probe x.u i]; rfl
  simp only [eq]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · power_bound h.hb; cost
  · unfold signed
    cases x.fwd
    · exact (norm_neg (fun i : Fin 3 => x.direct (p, i) v (x.axes i))).symm.le
    · exact le_rfl

/-- Matrices chosen for their amplification property. -/
public structure Mixer where
  M : PrivIndex D → Sp D.d ℝ
  response : Priv D → Response D
  runs_M : RunsSp (low x.k) x.J M
  runs_V : RunsR (low x.k) x.W (fun p => (response p).V)
  amps : ∀ᶠ p in x.W.l, Amp.Output (x.count p.n) (fun i => x.signed (p, i)) (fun i => M (p, i))
    (response p) (x.b p 30400 ^ x.ampK)

theorem mix {M} (hm : RunsSp x.selectorMode x.J M) :
    RunsR (low x.k) x.W
      (fun p => Amp.mix (x.count p.n) (fun i => x.signed (p, i)) (fun i => M (p, i))) := by
  let term y := (M y).clm.comp (x.signed y)
  have hr : RunsR x.selectorMode x.J term :=
    RunsR.clm fun _ hv => hm.apply (x.runs_signed.clm_apply hv)
  have he : EachR x.selectorMode x.W (fun p => x.count p.n) (fun p i => term (p, i)) :=
    fun _ _ _ e _ ri hi => hr.lift (Loop.of_priv e ri hi)
  exact (RunsR.rate_sum_range (Layout.runs_count x.k Runs.n IsPoly.self)
    (Layout.count_rate x.k) he (by cost)).rate_mono (by cost)

theorem has_mixer : Nonempty x.Mixer := by
  have le : Below x.selectorMode (low x.k) := by unfold selectorMode low; rw [Below]; cost
  obtain ⟨M, r, rm, rv, h⟩ := x.amp (C := x.W) (n := fun p => x.count p.n)
    (Layout.count_rate x.k).poly x.axes x.signed le (x.runs_b 30400).up
    (x.here.mono fun _ h => ⟨h.amp, x.input h⟩) (fun _ => x.mix)
  exact ⟨M, r, rm, rv, h⟩

public def mixer : x.Mixer := Classical.choice x.has_mixer

@[expose] public section

abbrev M := x.mixer.M
abbrev response := x.mixer.response

/-- Desired contribution to the response, in pairs coordinates. -/
def kick (y : PrivIndex D) (p : Param) := x.M y (x.signed y p)

structure Amplified (p : Priv D) : Prop extends x.Here p where
  dial : x.Correct x.chip x.lap p
  output : Amp.Output (x.count p.n) (fun i => x.signed (p, i)) (fun i => x.M (p, i))
    (x.response p) (x.b p 30400 ^ x.ampK)

theorem amplified : ∀ᶠ p in x.W.l, x.Amplified p := by
  filter_upwards [x.here, x.dial.correct, x.mixer.amps]
  exact fun _ => Amplified.mk

namespace Amplified
variable {x} {p : Priv D} (h : x.Amplified p)
include h

theorem sum_kick (v : Param) :
    ∑ i ∈ Finset.range (x.count p.n), pairsPC _ (x.kick (p, i) v) = (x.response p).V v := by
  rw [h.output.realizes, Amp.mix_apply, map_sum]; rfl

theorem amp_le : x.b p 30400 ^ x.ampK ≤ x.b p 30300 := by
  power_bound h.hb; cost [x.ampOK]

theorem response_good : (x.response p).Good (x.b p 30100) := by
  have le := h.amp_le.trans (show x.b p 30300 ≤ x.b p 30100 by power_bound h.hb; cost)
  exact { h.output.good with
    small := h.output.good.small.trans le
    left_small := h.output.good.left_small.trans le }

end Amplified
end

/-! ### Calibrating maps -/

theorem sp_of_reg {d} {a : Arr d} {g p} (h : a.Reg g g p) :
    ∃ A : Sp d ℝ, ∀ z, A z =
      (pairsPC d).symm (fderiv ℝ a.f p (0, pairsPC d z)) := by
  obtain ⟨e, he⟩ := h.invertible_red
  let t := (pairsPC d).toLinearEquiv
  let T := t.trans (e.toLinearEquiv.trans t.symm)
  have eq (z) : T z = (pairsPC d).symm (fderiv ℝ (a.red p.1) p.2 (pairsPC d z)) := by
    rw [← he]; rfl
  have br (v w) : Pairs.bracket (T v) (T w) = Pairs.bracket v w := by
    rw [bracket_pairsPC, bracket_pairsPC, eq, eq,
      (pairsPC d).apply_symm_apply, (pairsPC d).apply_symm_apply]
    exact mul_left_cancel₀ h.source.1.ne' (h.symp _ _)
  exact ⟨⟨T, br⟩, fun z => by rw [← h.fderiv_red]; exact eq z⟩

theorem rawLinear_exists (y) :
    ∃ A : Sp D.d ℝ, x.Valid y → ∀ z, A z = (pairsPC _).symm (x.rawD y (0, pairsPC _ z)) := by
  by_cases h : x.Valid y
  · obtain ⟨A, hA⟩ := sp_of_reg (h.reg (x.chip y) true)
    exact ⟨A, fun _ => hA⟩
  · exact ⟨1, fun hy => False.elim (h hy)⟩

/-- Linearization in offsets alone as a symplectic map. -/
public def rawLinear (y) := (x.rawLinear_exists y).choose

theorem Valid.rawLinear {x : Scene D} {y} (h : x.Valid y) (z) :
    x.rawLinear y z = (pairsPC _).symm (x.rawD y (0, pairsPC _ z)) :=
  (x.rawLinear_exists y).choose_spec h z

theorem Valid.norm_rawLinear {x : Scene D} {y} (h : x.Valid y) :
    ‖(x.rawLinear y).clm‖ ≤ x.b y.1 30400 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [Sp.clm_apply, h.rawLinear, LinearIsometryEquiv.norm_map]
  exact ((x.rawD y).le_of_opNorm_le (h.jac (x.chip y)) _).trans_eq
    (by rw [Prod.norm_def, norm_zero, LinearIsometryEquiv.norm_map, max_eq_right (norm_nonneg _)])

theorem runs_rawLinear : RunsSp x.selectorMode x.J x.rawLinear := by
  intro i
  have hi : RunsR x.selectorMode x.J (fun _ => (i.vec : Pairs D.d ℝ)) := by nc
  exact (x.runs_rawD.clm_apply (.pair .zero hi.pairsPC)).pairsPC_symm.congr
    (x.valid.mono fun _ h => (Valid.rawLinear h _).symm)

@[expose] public section

/-- Calibrating map at each port. -/
def matrix (y : PrivIndex D) (side : Bool) :=
  bif side then (x.rawLinear y)⁻¹ * (x.M y)⁻¹ else (x.M y)⁻¹

theorem runs_matrix (side) : RunsSp (low x.k) x.J (fun y => x.matrix y side) := by
  have le : Below x.selectorMode (low x.k) := by unfold selectorMode low; rw [Below]; cost
  cases side
  · exact x.mixer.runs_M.inv
  · exact (x.runs_rawLinear.inv.mono le).mul x.mixer.runs_M.inv

/-- Forward raw derivative with calibration at both ports. -/
theorem Valid.rawD {x : Scene D} {y} (h : x.Valid y) (p : Param) {z w : Pairs D.d ℝ}
    (change : bif x.fwd then w = z + x.kick y p else z = w + x.kick y p) :
    x.rawD y (p, pairsPC _ (x.matrix y true z)) = pairsPC _ (x.matrix y false w) := by
  have hw : w = z + x.M y (x.direct y p) := by
    revert change
    unfold kick Scene.signed
    cases x.fwd
    · rw [Bool.cond_false, Bool.cond_false, neg_apply, map_neg]
      intro eq
      rw [eq, add_assoc, neg_add_cancel, add_zero]
    · exact id
  apply (pairsPC _).symm.injective
  rw [(pairsPC _).symm_apply_apply]
  have split (u : PC D.d) : (p, u) = (p, 0) + (0, u) := by vector
  rw [split, map_add, map_add, ← direct_apply, ← h.rawLinear]
  rw [hw, matrix, matrix, Bool.cond_true, Bool.cond_false, Sp.mul_apply, Sp.apply_inv_apply,
    map_add, Sp.inv_apply_apply, add_comm]

theorem matrix_inv {y : PrivIndex D} (h : x.Amplified y.1) (hi : y.2 < x.count y.1.n) (side) :
    ‖((x.matrix y side)⁻¹).clm‖ ≤ x.b y.1 30290 := by
  have valid : x.Valid y := ⟨h.toHere, hi⟩
  have hm : ‖(x.M y).clm‖ ≤ x.b y.1 30300 := (h.output.small _ hi).trans h.amp_le
  unfold matrix
  cases side
  · rw [Bool.cond_false, inv_inv]
    power_bound h.hb [hm]
    cost
  · rw [Bool.cond_true, mul_inv_rev, inv_inv, inv_inv]
    refine (Sp.norm_clm_mul_le ..).trans ?_
    power_bound h.hb [hm, valid.norm_rawLinear]
    cost

/-! ### Quantizing for the strips -/

/-- Linear-map bound. -/
abbrev matrixBound (p : Priv D) := x.b p 30230

abbrev complexify {d} : Sp d ℝ →* Sp d ℂ := Sp.map Complex.ofRealHom

structure SmallMatrix (p : Priv D) (A : Sp D.d ℝ) : Prop where
  real : ‖A.clm‖ ≤ x.matrixBound p
  complex : ‖(complexify A).clm‖ ≤ x.matrixBound p

def codeMatrix (p : Priv D) (c : Fin x.m → ℤ) : Sp D.d ℝ :=
  word x.roots (fun i => coeff x.k p.n (c i))

structure Close (y : PrivIndex D) (side : Bool) (c : Fin x.m → ℤ) : Prop where
  digit : ∀ i, |coeff x.k y.1.n (c i)| ≤ x.b y.1 30100
  exact : x.SmallMatrix y.1 (x.matrix y side)
  rounded : x.SmallMatrix y.1 (x.codeMatrix y.1 c)
  near : ‖(x.codeMatrix y.1 c).clm - (x.matrix y side).clm‖ ≤ P y.1 (-x.k.hi 29490)

/-- Digitizing the calibrating map, for use in linear strips. -/
structure CalCode (side : Bool) where
  digit : PrivIndex D → Fin x.m → ℤ
  runs : ∀ i, Runs (low x.k) x.J (fun y => digit y i)
  close : ∀ᶠ y in x.J.l, x.Close y side (digit y)

end

theorem root_size {p} (h : x.Here p) :
    (x.b p 30240 ^ 2) ^ x.m ≤ x.matrixBound p := by
  power_bound h.hb
  cost [x.rootsOK]

theorem word_size {p} (h : x.Here p) {t}
    (small : ∀ i, |t i| ≤ x.b p 30240) : x.SmallMatrix p (word x.roots t) := by
  have two : 2 ≤ x.b p 30240 := by power_bound h.hb; cost
  constructor
  · exact (norm_word _ two small).trans (x.root_size h)
  · rw [complexify, map_word]
    refine (norm_word _ two (fun i => ?_)).trans (x.root_size h)
    rw [Complex.ofRealHom_eq_coe, Complex.norm_real]
    exact small i

theorem close {y : PrivIndex D} (h : x.Here y.1)
    {side : Bool} {c : Fin x.m → ℤ} {t}
    (small : ∀ i, |t i| ≤ x.b y.1 30290 ^ x.factorK)
    (eq : word x.roots t = x.matrix y side)
    (near : ∀ i, |coeff x.k y.1.n (c i) - t i| ≤ P y.1 (-x.k.hi 29500)) :
    x.Close y side c := by
  have budget : x.b y.1 30290 ^ x.factorK ≤ x.b y.1 30250 := by
    power_bound h.hb; cost [x.factorOK]
  have st (i) : |t i| ≤ x.b y.1 30240 :=
    ((small i).trans budget).trans (by power_bound h.hb; cost)
  have sc (i) : |coeff x.k y.1.n (c i)| ≤ x.b y.1 30240 := by
    refine (norm_le_norm_sub_add _ (t i)).trans ?_
    power_bound h.hb [near i, (small i).trans budget]
    cost
  refine ⟨fun i => (sc i).trans (by power_bound h.hb; cost), ?_,
    x.word_size h sc, ?_⟩
  · rw [← eq]; exact x.word_size h st
  · have two : 2 ≤ x.b y.1 30240 := by power_bound h.hb; cost
    rw [codeMatrix, ← eq]
    refine (norm_word_sub _ two sc st (by positivity) near).trans
      ((mul_le_mul_of_nonneg_right (x.root_size h) (by positivity)).trans ?_)
    power_bound h.hb; cost

theorem runs_denominator :
    RunsR (low x.k) x.J (fun y => (2 : ℝ) ^ bits x.k (x.J.n y)) := by
  unfold bits
  nc

theorem digitize {t} (rt : RunsR (low x.k) x.J t) :
    ∃ d, Runs (low x.k) x.J d ∧
      ∀ᶠ y in x.J.l, |coeff x.k y.1.n (d y) - t y| ≤ P y.1 (-x.k.hi 29500) := by
  obtain ⟨d, rd, h⟩ := (rt.real_mul x.runs_denominator).intNear
  refine ⟨d, rd, h.mono (fun y hy => ?_)⟩
  have pos : (0 : ℝ) < 2 ^ bits x.k y.1.n := by positivity
  rw [coeff, div_sub' pos.ne', mul_comm _ (t y), abs_div, abs_of_pos pos]
  refine (div_le_div₀ zero_le_one (hy.trans (by est)) (by positivity)
    (le_pow_ceil _ _)).trans ?_
  rw [P, Real.rpow_neg (by positivity), one_div]

theorem has_calCode (side) : Nonempty (x.CalCode side) := by
  have two : ∀ᶠ y in x.J.l, 2 ≤ x.b y.1 30290 := by
    refine x.valid.mono (fun _ h => ?_)
    power_bound h.1.hb; cost
  obtain ⟨t, rt, small, eq⟩ := x.factor two (x.runs_matrix side)
    (((x.extW.tendsto.eventually x.amplified).and x.valid).mono
      fun _ h => x.matrix_inv h.1 h.2.2 side)
  choose d rd near using fun i => x.digitize (rt.apply i)
  refine ⟨fun y i => d i y, rd, ?_⟩
  filter_upwards [x.valid, small, eventually_all.mpr near] with y h hs hn
  exact x.close h.1 hs (eq y) hn

public def calCode (side) : x.CalCode side := Classical.choice (x.has_calCode side)

@[expose] public section

/-- Rounded calibration. -/
def matrixQ (y : PrivIndex D) (side : Bool) :=
  x.codeMatrix y.1 ((x.calCode side).digit y)

theorem action (y : PrivIndex D) (side) :
    CE.action x.roots x.k y.1.n ((x.calCode side).digit y) =
      Lift.linear (complexify (x.matrixQ y side)) := by
  rw [matrixQ, codeMatrix, complexify, map_word]; rfl

theorem runs_matrixQ (side) : RunsSp (low x.k) x.J (fun y => x.matrixQ y side) := by
  refine runs_word _ (RunsR.pi (fun i => ?_))
  exact (RunsR.real_intCast ((x.calCode side).runs i)).div x.runs_denominator
    ((Guarded.const zero_lt_one).mono (Eventually.of_forall fun _ =>
      (one_le_pow₀ one_le_two).trans (le_abs_self _)))

/-- Readiness of a private input for summary geometry, before deck condition. -/
structure Ready (p : Priv D) : Prop extends x.Amplified p where
  calCodes (i) : i < x.count p.n → ∀ side, x.Close (p, i) side ((x.calCode side).digit (p, i))

theorem ready : ∀ᶠ p in x.W.l, x.Ready p := by
  have h := Loop.eventually_priv.mp (eventually_all.mpr fun s => (x.calCode s).close)
  exact (x.amplified.and h).mono fun _ h => ⟨h.1, h.2⟩

structure Row (y : PrivIndex D) : Prop extends x.Ready y.1 where
  index : y.2 < x.count y.1.n

theorem row : ∀ᶠ y in x.J.l, x.Row y :=
  ((x.extW.tendsto.eventually x.ready).and x.valid).mono fun _ h => ⟨h.1, h.2.2⟩

namespace Row
variable {x} {y : PrivIndex D} (h : x.Row y)
include h

theorem valid : x.Valid y := ⟨h.toHere, h.index⟩

theorem matrix (side) : x.SmallMatrix y.1 (x.matrix y side) :=
  (h.calCodes _ h.index side).exact

theorem matrixQ (side) : x.SmallMatrix y.1 (x.matrixQ y side) :=
  (h.calCodes _ h.index side).rounded

theorem near (side) :
    ‖(x.matrixQ y side).clm - (x.matrix y side).clm‖ ≤ P y.1 (-x.k.hi 29490) :=
  (h.calCodes _ h.index side).near

end Row
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

/-!
## Port placements and corrected placements

These are lifts ("cot" convention) of the form
`center * linear`, with zero clock and yaw change at the center.
We will use corrected placements in defining call summaries, for
exact matching and exact calibration. For programming use
rounded data. We show the resulting change of placement (formalized
as discrepancy of readouts) is small by explicit polynomial formulas.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

open Filter Metric NC Two Final
open scoped FastNormed FastCore

variable {D : Dim} {d : ℕ}

@[expose] public section

/-- Placement at a call, given center and matrix. -/
def port (c : PC d) (A : Sp d ℝ) :=
  placeAt c * Lift.linear (complexify A)

theorem port_good (c : PC d) (A : Sp d ℝ) : (port c A).Good :=
  (Lift.Good.center ((pairsPC _).symm c)).mul (.linear A)

def portMap (s : Param → ℝ) (c : PC d) (A : Sp d ℝ) :=
  (port c A).arr s

variable (x : Scene D) (y : PrivIndex D) (side : Bool)

/-- Corrected placement. -/
def gate := port (x.center y side) (x.matrix y side)

def rounded := (x.options y (x.chip y)).point side

/-- Rounded placement. -/
def dock := port (x.rounded y side) (x.matrixQ y side)

theorem gate_good : (x.gate y side).Good := port_good ..
theorem dock_good : (x.dock y side).Good := port_good ..

def gateMap := (x.gate y side).arr (x.l.s y.1.n)
def dockMap := (x.dock y side).arr (x.l.s y.1.n)

end

/-! ### Port calculation -/

section
variable (s : Param → ℝ) (c : PC d) (A : Sp d ℝ)

theorem real_port :
    (port c A).realPart = Lift.center ((pairsPC _).symm c) * Lift.linear A :=
  Lift.realPart_eq
    ((Lift.Rel.center _ ((pairsPC _).symm c)).mul (Lift.Rel.linear _ A))

public theorem port_f (z) :
    (portMap s c A).f z = pairsPC _ (A ((pairsPC _).symm z.2)) + c := by
  rw [portMap, Lift.arr_f, real_port, Lift.f_mul, Equiv.Perm.mul_apply,
    Lift.f_center, Lift.f_linear, LinearIsometryEquiv.map_add,
    (pairsPC _).apply_symm_apply]

abbrev pq := Pairs.pqCLM d ℝ

def phase (z : Pairs d ℝ) :=
  (2 : ℝ)⁻¹ * (pq z z - pq (A z) (A z)) - pq ((pairsPC _).symm c) (A z)

theorem cot_port (z : Pairs d ℝ) :
    (port c A).realPart.cot z = phase c A z := by
  rw [real_port, Lift.cot_mul, Lift.cot_center, Lift.cot, Lift.f_linear, Lift.k_linear,
    zero_add, Rat.smul_def]
  push_cast
  rw [phase, one_div]
  rfl

theorem port_K (z) :
    (portMap s c A).K z = -(s z.1 * phase c A ((pairsPC _).symm z.2)) := by
  rw [portMap, Lift.arr_K, cot_port]

theorem port_yaw (z) (hs : DifferentiableAt ℝ s z.1) (t) :
    (portMap s c A).yaw t z = fderiv ℝ s z.1 ej * phase c A ((pairsPC _).symm z.2) := by
  rw [portMap, (port_good c A).yaw_arr hs, cot_port]

theorem sp_zero {d} (A : Sp d ℝ) : A 0 = 0 := A.clm.map_zero

public theorem port_center (p : Param) (hs : DifferentiableAt ℝ s p) (t) :
    (portMap s c A).yaw t (p, 0) = 0 ∧ (portMap s c A).clock t (p, 0) = 0 := by
  have h : phase c A 0 = 0 := by
    unfold phase
    rw [sp_zero]
    vector
  rw [Arr.clock, port_yaw _ _ _ _ hs, port_K]
  rw [show (p, (0 : PC d)).2 = 0 from rfl, LinearIsometryEquiv.map_zero, h]
  constructor <;> vector

end

/-! ### Analytic estimates -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {r M : ℝ} {z : X}

theorem symm {f : X → PC d} (h : ABound r f z M) (hM : 0 ≤ M) :
    ABound r (fun y => (pairsPC d).symm (f y)) z M := by
  apply ABound.pi hM
  rintro (i | i)
  · exact h.fst.apply i
  · exact h.snd.apply i

theorem norm_pq : ‖(pq : Pairs d ℝ →L[ℝ] _)‖ ≤ d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (Pairs.norm_pq_le v)

theorem apply_one {Z : X → Pairs d ℝ} (h : ABound r Z z 1)
    {A : Pairs d ℝ →L[ℝ] Pairs d ℝ} (hA : ‖A‖ ≤ M) :
    ABound r (fun y => A (Z y)) z M :=
  (h.clm A).mono ((mul_one _).le.trans hA)

theorem phase_diff
    {A B : Sp d ℝ} {a b : PC d} {ε}
    {Z : X → Pairs d ℝ} (h : ABound r Z z 1)
    (hd : (d : ℝ) ≤ M)
    (hb : ‖b‖ ≤ M) (hA : ‖A.clm‖ ≤ M) (hB : ‖B.clm‖ ≤ M)
    (hab : ‖a - b‖ ≤ ε) (hAB : ‖A.clm - B.clm‖ ≤ ε) :
    ABound r (fun y => phase a A (Z y) - phase b B (Z y)) z (6 * M * M * ε) := by
  have hu : ABound r (fun y => A (Z y)) z M := apply_one h hA
  have hv : ABound r (fun y => B (Z y)) z M := apply_one h hB
  have huv : ABound r (fun y => A (Z y) - B (Z y)) z ε := apply_one h hAB
  have hc : ABound r (fun _ => (pairsPC _).symm b) z M :=
    symm ((ABound.const _).mono hb) ((norm_nonneg _).trans hb)
  have hdiff : ABound r (fun _ => (pairsPC _).symm (a - b)) z ε :=
    symm ((ABound.const _).mono hab) ((norm_nonneg _).trans hab)
  refine ((((ABound.const ((2 : ℝ)⁻¹)).mul ((huv.bilin pq hu).add
    (hv.bilin pq huv))).add ((hdiff.bilin pq hu).add (hc.bilin pq huv))).neg.mono ?_).congr ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    have ineq := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_pq.trans hd) ((norm_nonneg _).trans hb))
      ((norm_nonneg _).trans hab)
    est [ineq]
  · intro y _
    dsimp only [phase]
    rw [LinearIsometryEquiv.map_sub (pairsPC _).symm]
    vector

end

variable {x : Scene D} {p : Priv D}

public theorem Here.parameter (h : x.Here p) {r}
    (small : r ≤ x.r p 40000) :
    ABound r (fun z => z.1 - x.l.ref) (x.origin p) (x.l.rad / 2) := by
  have shift := (@ABound.sub_center (Loc D.d) _ _ (x.origin p) r).fst
  refine ((shift.add (ABound.const (x.a p - x.l.ref))).mono ?_).congr
    (fun z _ => (sub_add_sub_cancel z.1 (x.a p) _).symm)
  rw [← dist_eq_norm]
  refine (add_le_add small h.dist_a).trans ?_
  power_bound h.hb [] [h.rad]
  · positivity
  · cost

public theorem ab_snd (x : Scene D) (p) {r} :
    ABound r Prod.snd (x.origin p) r :=
  (@ABound.sub_center (Loc D.d) _ _ (x.origin p) r).snd.congr (fun z _ => (sub_zero z.2).symm)

namespace Here
variable (h : x.Here p)
include h

public theorem inner_param {r} (small : r ≤ x.r p 40000)
    {z : Loc D.d} (hz : z ∈ ball (x.origin p) r) :
    dist z.1 x.l.ref ≤ x.l.rad / 2 :=
  (dist_eq_norm ..).le.trans ((h.parameter small).bound z hz)

theorem reg {z : Loc D.d} (hz : z ∈ ball (x.origin p) (x.r p 40000))
    (a A) :
    (portMap (x.l.s p.n) a A).Reg (x.g p) (x.g p) z :=
  (port_good a A).reg_arr (h.calm.good (h.inner_param le_rfl hz))

theorem discrepancy
    {A B : Sp D.d ℝ} {a b : PC D.d} {M ε}
    (hd : (D.d : ℝ) ≤ M)
    (hb : ‖b‖ ≤ M) (hA : ‖A.clm‖ ≤ M) (hB : ‖B.clm‖ ≤ M)
    (hab : ‖a - b‖ ≤ ε) (hAB : ‖A.clm - B.clm‖ ≤ ε) :
    ABound (x.r p 40000)
      (fun z => readout (x.g p) (portMap (x.l.s p.n) a A) z -
        readout (x.g p) (portMap (x.l.s p.n) b B) z)
      (x.origin p) (max (ε + ε) (6 * M * M * ε)) := by
  have hp := h.parameter le_rfl
  have hs := h.calm.scale_comp hp
  have hj := h.calm.sj_comp hp
  have hz := symm ((x.ab_snd p).mono (show x.r p 40000 ≤ 1 by power_bound h.hb; cost))
    zero_le_one
  have hphase := phase_diff hz hd hb hA hB hab hAB
  have hf := (Bridge.ab_pairsPC (apply_one hz hAB)).add ((ABound.const _).mono hab)
  refine (hf.prodMk ((ab_pair (hs.mul hphase).neg (hj.mul hphase)).mono (one_mul _).le)).congr ?_
  intro z hz
  have diff := h.calm.scale_diff (h.inner_param le_rfl hz)
  dsimp only [readout, sj]
  rw [port_f, port_f, port_K, port_K, port_yaw _ _ _ _ diff, port_yaw _ _ _ _ diff,
    sub_apply, LinearIsometryEquiv.map_sub, Sp.clm_apply, Sp.clm_apply]
  vector

theorem base :
    ABound (x.r p 40000) (readout (x.g p) (portMap (x.l.s p.n) 0 1)) (x.origin p)
      (x.r p 40000) := by
  have zero : ABound (x.r p 40000) (fun _ => (0 : ℝ)) (x.origin p) (x.r p 40000) :=
    ABound.zero.mono (by positivity)
  refine (ab_pair (x.ab_snd p) (ab_pair zero zero)).congr ?_
  intro z hz
  have diff := h.calm.scale_diff (h.inner_param le_rfl hz)
  dsimp only [readout]
  rw [port_f, port_K, port_yaw _ _ _ _ diff]
  simp [phase, LinearIsometryEquiv.map_zero]

end Here

public section

variable (x) (y : PrivIndex D) (side : Bool)

theorem gate_f (z) :
    (x.gateMap y side).f z =
      pairsPC _ (x.matrix y side ((pairsPC _).symm z.2)) + x.center y side :=
  port_f ..

theorem gate_eval :
    (x.gateMap y side).eval (x.origin y.1) = x.mark y side := by
  refine Prod.ext rfl ?_
  rw [Arr.snd_eval, gate_f]
  change pairsPC _ (x.matrix y side ((pairsPC _).symm 0)) + x.center y side = x.center y side
  rw [LinearIsometryEquiv.map_zero, sp_zero, LinearIsometryEquiv.map_zero, zero_add]

theorem gate_inverse_f (z) :
    (x.gateMap y side)⁻¹.f z =
      pairsPC _ ((x.matrix y side)⁻¹ ((pairsPC _).symm (z.2 - x.center y side))) := by
  have e := congrArg Prod.snd (Arr.eval_eval_inv (x.gateMap y side) z)
  rw [Arr.snd_eval, gate_f, Arr.snd_eval] at e
  rw [← e, add_sub_cancel_right, (pairsPC _).symm_apply_apply, Sp.inv_apply_apply,
    (pairsPC _).apply_symm_apply]

namespace Row
variable {x y} (h : x.Row y)
include h

theorem gate_center :
    (x.gateMap y side).yaw (x.g y.1) (x.origin y.1) = 0 ∧
    (x.gateMap y side).clock (x.g y.1) (x.origin y.1) = 0 :=
  port_center _ _ _ _ (h.calm.scale_diff (h.toHere.inner.trans (by est [x.good.rad]))) _

theorem center_bound : ‖x.center y side‖ ≤ x.matrixBound y.1 :=
  (h.valid.point (x.chip y) side).trans (by power_bound h.hb; cost)

theorem near_center :
    ‖x.rounded y side - x.center y side‖ ≤ P y.1 (-x.k.hi 29490) := by
  rw [← dist_eq_norm]
  exact (h.valid.near_point (x.chip y) side).trans (by power_bound h.hb; cost)

theorem gate_control :
    Controlled (x.g y.1) (x.gateMap y side) id (x.origin y.1)
      (x.r y.1 40000) (x.b y.1 30220) := by
  let M := x.matrixBound y.1
  have one : ‖(1 : Sp D.d ℝ).clm‖ ≤ M :=
    Sp.norm_clm_one_le.trans (by power_bound h.hb; cost)
  have hd : (D.d : ℝ) ≤ M := h.dim.trans (by power_bound h.hb; cost)
  have dif := h.toHere.discrepancy hd (b := 0) (by rw [norm_zero]; positivity)
    (h.matrix side).real one (ε := M + M) (a := x.center y side)
    (by rw [sub_zero]; exact (h.center_bound side).trans (le_add_of_nonneg_right (by positivity)))
    ((norm_sub_le ..).trans (add_le_add (h.matrix side).real one))
  refine ⟨fun _ hz => h.toHere.reg hz _ _, ((dif.add h.toHere.base).mono ?_).congr
    (fun _ _ => (sub_add_cancel _ _).symm)⟩
  power_bound h.hb; cost

theorem dock_diff :
    ABound (x.r y.1 40000)
      (fun z => readout (x.g y.1) (x.dockMap y side) z -
        readout (x.g y.1) (x.gateMap y side) z)
      (x.origin y.1) (P y.1 (-x.k.hi 29480)) := by
  have hd : (D.d : ℝ) ≤ x.matrixBound y.1 := h.dim.trans (by power_bound h.hb; cost)
  refine (h.toHere.discrepancy hd (h.center_bound side)
    (h.matrixQ side).real (h.matrix side).real (h.near_center side) (h.near side)).mono ?_
  power_bound h.hb; cost

theorem dock_reg {z} (hz : z ∈ ball (x.origin y.1) (x.r y.1 40000)) :
    (x.dockMap y side).Reg (x.g y.1) (x.g y.1) z :=
  h.toHere.reg hz _ _

theorem gate_inverse :
    Controlled (x.g y.1) (x.gateMap y side)⁻¹ id (x.mark y side)
      (x.r y.1 30220) (x.b y.1 30220) := by
  let A := x.gateMap y side
  let R := x.r y.1 30220
  let z := x.mark y side
  let T := (x.matrix y side)⁻¹
  have shift : ABound R (fun w => w - z) z R := ABound.sub_center
  have hf : ABound R A⁻¹.f z (x.r y.1 30225) := by
    refine ((Bridge.ab_pairsPC ((symm shift.snd (by positivity)).clm T.clm)).mono ?_).congr
      (fun w _ => x.gate_inverse_f y side w)
    power_bound h.hb [(x.matrix y side).norm_clm_inv_le, (h.matrix side).real, h.dim]
    · positivity
    · cost
  have he : ABound R (fun w => A⁻¹.eval w - x.origin y.1) z (x.r y.1 30225) :=
    (ab_pair (shift.fst.mono (by power_bound h.hb; cost)) hf).congr
      (fun w _ => Prod.ext rfl (sub_zero _))
  have hb := (h.gate_control side).comp he (by power_bound h.hb; cost)
  refine ⟨fun w hw => ?_, ?_⟩
  · have hi := (hb.regular w hw).inv
    change A⁻¹.Reg _ _ (A.eval (A⁻¹.eval w)) at hi
    rwa [Arr.eval_eval_inv] at hi
  · refine ab_pair (hf.mono (by power_bound h.hb; cost)) ?_
    refine ab_pair hb.K_bound.neg (hb.yaw_bound.neg.congr ?_)
    intro w hw
    have hy := (hb.regular w hw).yaw_inv
    dsimp only [Function.comp, id_eq] at hy
    rwa [Arr.eval_eval_inv] at hy

end Row

/-! ### Computation -/

theorem runs_center :
    RunsR (low x.k) x.J (fun y => x.center y side) :=
  RunsR.switch (x := fun y chip => x.point y chip side) (fun _ => (x.runs_point _ side).up)
    x.runs_chip

theorem runs_gate :
    RunsLift (low x.k) x.J (fun y => x.gate y side) :=
  (RunsLift.center (Pairs.runs_castVec (x.runs_center side).pairsPC_symm)).mul
    (.linear (x.runs_matrix side).ofReal)

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

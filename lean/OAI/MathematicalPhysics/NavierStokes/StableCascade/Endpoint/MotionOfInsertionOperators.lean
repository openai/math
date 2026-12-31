module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Endpoint.BetweenCellAndMaterialCoordinates
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Motion of insertion operators

Paper IV §CA.5 "The two endpoint operators". The Heisenberg calculation
of instantaneous change of an insertion of a fixed material test v,
under the packet evolution. We treat both ends together.

* First half: abstract operator calculation. A normed algebra; actions
  L and U of cell velocities, compatible w.r.t. brackets.
* Second half: concrete realization using states (packet, report).
  L is Lie derivative; U is L again (receiver) or a potential pairing
  against the packet (source).

An insertion of v is g = U(read v), pulling v to cell coordinates.
Transport over a tiny time step acts by P. Look at the defect

    g' P - P g

of inserting after the step versus before. The change in pulling v
cancels the advective part of the generator. So in the end it's the
commutator with heat that drives changes — as in the manuscript's
formal conjugation argument for receivers. With the sum of squares
form of the diffusion, the change can itself be described by
two-letter insertions (so we can track it in the same way).
See "Defect calculation" below and `Station.compare`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Endpoint

open Analysis.AsymptoticField HarmonicTransfer MaterialKernel Observer ChronologicalExpansion Filter
open Set Metric
open SensingAperture hiding buffer Sol center
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]
section
variable {A : Type} [NormedRing A] [NormedAlgebra 𝓡 A]

namespace Run

/-! ## Algebra -/

/-- Defect between g and g' across transport P. -/
def defect (p g g' : A) := g' * p - p * g

/-- Anticommutator. -/
def chord : A →ₗ[𝓡] A →ₗ[𝓡] A :=
  (LinearMap.mul 𝓡 _).flip + LinearMap.mul 𝓡 _

lemma chord_eq (x y : A) : chord x y = y * x + x * y := rfl

section
variable (p x x' y y' g g' d h : A)

private lemma defect_chord :
    defect p (chord x y) (chord x' y') =
      (y' * defect p x x' + defect p y y' * x) +
      (x' * defect p y y' + defect p x x' * y) := by
  simp only [defect, chord_eq, add_mul, mul_add, add_sub_add_comm, mul_sub, sub_mul, mul_assoc,
    sub_add_sub_cancel]

private lemma square : ⁅g, x * x⁆ = chord x ⁅g, x⁆ := by
  simp only [chord_eq, Ring.lie_def, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]

private lemma chord_sub :
    chord x y - chord x' y' = chord x (y - y') + chord (x - x') y' := by
  rw [map_sub, LinearMap.map_sub₂, sub_add_sub_cancel]

omit [Scale] [NormedAlgebra 𝓡 A] in
private lemma linearize :
    defect p g g' - ⁅g, h⁆ =
      (g' - g - ⁅g, d⁆) + (g' - g) * (p - 1) + ⁅g, p - 1 - (h - d)⁆ := by
  simp only [defect, Ring.lie_def, sub_mul, mul_sub, mul_one, one_mul]
  abel

omit [Scale] [NormedAlgebra 𝓡 A] in
private lemma shift :
    defect p (g + h) g' = (defect p g g' - h) - (p - 1) * h := by
  rw [sub_mul, one_mul, sub_sub_sub_cancel_right, defect, mul_add, defect, sub_sub]

end

private lemma chord_bound [IsUltrametricDist A] (x y : A) :
    ‖chord x y‖ ≤ ‖x‖ * ‖y‖ := by rw [chord_eq]; trop []

omit [Scale] [NormedAlgebra 𝓡 A] in
private lemma comm_bound [IsUltrametricDist A] (x y : A) :
    ‖⁅x, y⁆‖ ≤ ‖x‖ * ‖y‖ := by rw [Ring.lie_def]; trop []

attribute [local trop_rule] chord_bound comm_bound

/-! ## Insertion operations -/

variable [Params] {C : SimultaneousObservation.Params}

abbrev Action (A : Type) [NormedRing A] [NormedAlgebra 𝓡 A] :=
  Flame →ₗ[𝓡] A

def Cheap (L : Action A) :=
  ∀ ⦃x R⦄, Gas x → Price weight x R → ‖L x‖ ≤ SensingAperture.V 0.0001 * R

lemma Cheap.congr {L : Action A} (h : Cheap L) {x y} (hx : Gas x) (hy : Gas y)
    (he : EqOn x y buffer) : L x = L y := by
  have p : Price weight (x - y) 0 := fun _ hu => by
    rw [Pi.sub_apply, he (tight_subset_buffer hu), sub_self, dm_zero]
  simpa only [map_sub, mul_zero, norm_le_zero_iff, sub_eq_zero] using h (hx.sub hy) p

/-- Cell actions respecting [U,L]. For the source (`tx` true)
we only have this identity under divergence constraints. -/
structure Compatible (tx : Prop) (L U : Action A) : Prop where
  base : Cheap L
  cheap : Cheap U
  comm {x y} : Gas x → Gas y → (tx → FreePair x) → (tx → FreePair y) →
    ⁅U x, L y⁆ = U (bracket x y)

section
variable (d : Run C) (z : AsymptoticVector3) (L U : Action A) (t t' : 𝓡)

def lap := ∑ i, L (d.B z t i) * L (d.B z t i)

/-- First-order increment model for one step: heat minus drift. -/
def gen := (t' - t) • d.r.γ • d.lap z L t - L (d.D z t t')

/-- P transports over one tiny step. -/
structure RideOp (P : A) : Prop where
  start : t ∈ times
  stop : t' ∈ times
  tiny : ‖t' - t‖ ≤ SensingAperture.V (-600)
  error : ‖P - 1 - d.gen z L t t'‖ ≤ SensingAperture.V (-1099)

/-- Material insertion. -/
def ins : Velocity →ₗ[𝓡] A :=
  U.comp (d.readLin z t)

/-- Double insertion. -/
def two : Velocity →ₗ[𝓡] Velocity →ₗ[𝓡] A :=
  chord.compl₁₂ (d.ins z L t) (d.ins z U t)

lemma two_eq (v w) :
    d.two z L U t v w = chord (d.ins z L t v) (d.ins z U t w) := rfl

/-- Rate driven by heat, in terms of the noise fields b. -/
def rate (v : Velocity) :=
  d.r.γ • ∑ i, d.two z L U t (b d.m t i) (br v (b d.m t i))

end

namespace Station

variable [FarApart] {d : Run C} {z : AsymptoticVector3} {tx : Prop} {L U : Action A}
  {t t' : 𝓡} {v w : Velocity} {M N : ℝ}
  (h : d.Station z)
include h

section
variable (ht : t ∈ times)
include ht

lemma ins_eq (U : Action A) (hv : BallJet z grain v N) :
    d.ins z U t v = U (d.read z t v) :=
  congrArg U (h.read_eq ht hv)

lemma bound_ins (s : Cheap U) (hv : BallJet z grain v N) :
    ‖d.ins z U t v‖ ≤ SensingAperture.V 0.6668 * N := by
  rw [h.ins_eq ht U hv]
  trop [s (h.gas ht hv) (h.price_read ht hv), hv.nonneg]

private lemma budget_B (s : Cheap U) (i) :
    ‖U (d.B z t i)‖ ≤ SensingAperture.V 0.669 :=
  (s (d.gas_B z t i) (h.price_B ht i)).trans (by trop [])

private lemma ins_B (s : Cheap U) (i) :
    ‖U (d.B z t i) - d.ins z U t (b d.m t i)‖ ≤ SensingAperture.V 0.669 * weight := by
  have jb := (h.test_b ht i).toGrain
  rw [h.ins_eq ht U jb, ← map_sub]
  exact (s ((d.gas_B z t i).sub (h.gas ht jb)) (h.B_diff ht i)).trans (by trop [])

variable [IsUltrametricDist A] (cp : Compatible tx L U)
include cp

lemma bound_two (hv : BallJet z grain v M) (hw : BallJet z grain w N) :
    ‖d.two z L U t v w‖ ≤ SensingAperture.V 1.334 * M * N := by
  rw [two_eq]
  trop [hv.nonneg, hw.nonneg, h.bound_ins ht cp.base hv,
    h.bound_ins ht cp.cheap hw]

lemma bound_rate (hv : BallJet z (wide a) v N) :
    ‖d.rate z L U t v‖ ≤ SensingAperture.V (-0.65) * N := by
  unfold rate
  rw [Finset.smul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [hv.nonneg])
    fun i _ => ?_
  trop [hv.nonneg, h.anchor.gamma, h.bound_two ht cp (h.test_b ht i).toGrain
    (h.test_br ht hv i).toGrain]

omit [IsUltrametricDist A] in
/-- Lie property in material coordinates. -/
lemma comm_ins (hv : BallJet z (wide a) v M) (hw : BallJet z (wide a) w N)
    (sv : tx → Sol a z v) (sw : tx → Sol a z w) :
    ⁅d.ins z U t v, d.ins z L t w⁆ = d.ins z U t (br v w) := by
  have j := hv.toGrain
  have k := hw.toGrain
  have b := j.bracket k
  have gv := h.gas ht j
  have gw := h.gas ht k
  rw [h.ins_eq ht _ j, h.ins_eq ht _ k, cp.comm gv gw
    (fun e => h.free ht hv (sv e)) (fun e => h.free ht hw (sw e)), h.ins_eq ht _ b]
  exact cp.cheap.congr (gas_bracket gv gw) (h.gas ht b) (h.read_br ht j k)

end

/-!
## Defect calculation

Let D be drift increment; Δ = ∑ L(Bi)²; τ the tiny time increment.
Ignoring errors, linearize about P = 1:

    P = 1 + τ γ Δ - L(D)

    g' P - P g = (g'-g - [g,L(D)]) + τ γ [g,Δ] .

* `drift_cmp`: the first parenthesis cancels by the chart
  connection (`transport`).
* `lap_cmp`: commutator with the square gives anticommutator
  between L(Bi) and [g,L(Bi)]. By compatibility these are single
  insertions, up to small errors:

      L(read bi)    and    U(read [v,bi]).

  Thus the cost here is just for **two** insertions despite Δ
  being of second order. Important when discarding errors as well:
  the discrepancy in using [v,bi] here is of size roughly `weight`
  times a *single* insertion cost for v, by `bracket_B`.

At leading order (including variation in weighted norm), this tells
us the defect is τ times the double-insertion `rate`, costing
roughly τ γ (1/H)² for a unit test. Allowing τ its maximum size
in this budget, our errors gain about a V(-1) factor on top.
-/

variable {P : A} (r : d.RideOp z L t t' P)
include r

private lemma drift_bound (cheap : Cheap L) : ‖L (d.D z t t')‖ ≤ SensingAperture.V (-590) :=
  (cheap (h.gas_D r.start r.stop) (h.price_D r.start r.stop)).trans (by trop [r.tiny])

private lemma ride_bound [IsUltrametricDist A]
    (cheap : Cheap L) : ‖P - 1‖ ≤ SensingAperture.V (-590) := by
  have b : ‖d.lap z L t‖ ≤ SensingAperture.V 1.34 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop []) fun i _ =>
      by trop [h.budget_B r.start cheap i]
  have e := r.error
  unfold gen at e
  trop [b, e, h.anchor.gamma, h.drift_bound r cheap, r.tiny]

variable (cp : Compatible tx L U)
  (hv : BallJet z (wide a) v M) (sv : tx → Sol a z v)
include cp hv sv

local notation "g" => d.ins z U t v
local notation "g'" => d.ins z U t' v

private lemma drift_cmp : ‖g' - g - ⁅g, L (d.D z t t')⁆‖ ≤ SensingAperture.V (-1190) * M := by
  have j := hv.toGrain
  have gv := h.gas r.start j
  have gd := h.gas_D r.start r.stop
  rw [h.ins_eq r.stop _ j, h.ins_eq r.start _ j, cp.comm gv gd
    (fun e => h.free r.start hv (sv e)) (fun _ => h.free_D r.start r.stop),
    ← map_sub, ← map_sub]
  exact (cp.cheap (((h.gas r.stop j).sub gv).sub (gas_bracket gv gd))
    (h.transport r.start r.stop j)).trans (by trop [j.nonneg, r.tiny])

omit r in
private lemma noise_cmp (ht : t ∈ times) (i) :
    ‖⁅g, L (d.B z t i)⁆ - d.ins z U t (br v (b d.m t i))‖ ≤ SensingAperture.V 0.669 * weight * M := by
  have gv := h.gas ht hv.toGrain
  have gb := d.gas_B z t i
  have j := (h.test_br ht hv i).toGrain
  rw [h.ins_eq ht _ hv.toGrain,
    cp.comm gv gb (fun e => h.free ht hv (sv e)) (fun _ => d.free_B z t i),
    h.ins_eq ht _ j, ← map_sub]
  exact (cp.cheap ((gas_bracket gv gb).sub (h.gas ht j)) (h.bracket_B ht hv i)).trans
    (by trop [hv.nonneg])

variable [IsUltrametricDist A]

private lemma lap_cmp :
    ‖⁅g, (t' - t) • d.r.γ • d.lap z L t⁆ - (t' - t) • d.rate z L U t v‖ ≤
      SensingAperture.V (-601.68) * M := by
  have hm := hv.nonneg
  have e :
      ⁅g, (t' - t) • d.r.γ • d.lap z L t⁆ =
        (t' - t) • d.r.γ • ∑ i, ⁅g, L (d.B z t i) * L (d.B z t i)⁆ := by
    simp only [lap, Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [e, rate, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib,
    Finset.smul_sum, Finset.smul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [hm]) fun i _ => ?_
  rw [square, two_eq, chord_sub]
  trop [hm, h.anchor.gamma, r.tiny, h.noise_cmp cp hv sv r.start i,
    h.budget_B r.start cp.base i, h.ins_B r.start cp.base i,
    h.bound_ins r.start cp.cheap (h.test_br r.start hv i).toGrain]

private lemma defect_cmp : ‖defect P g g' -
    (t' - t) • d.rate z L U t v‖ ≤ SensingAperture.V (-601.68) * M := by
  -- Through the commutator with heat. First discrepancy resolves
  -- into chart drift error + product of two increments + action of
  -- generator error; second discrepancy estimated by lap_cmp.
  rw [← sub_add_sub_cancel _ ⁅g, (t' - t) • d.r.γ • d.lap z L t⁆, linearize P g g' (L (d.D z t t'))]
  have hm := hv.nonneg
  have drift := h.drift_cmp r cp hv sv
  have bg := h.bound_ins r.start cp.cheap hv.toGrain
  have lip : ‖g' - g‖ ≤ SensingAperture.V (-580) *
    M := by trop [drift, hm, bg, h.drift_bound r cp.base]
  have e := r.error
  unfold gen at e
  trop [hm, drift, bg, lip, h.ride_bound r cp.base, e, h.lap_cmp r cp hv sv]

/-- Main Heisenberg comparison at a tiny step. The before-step insertion,
corrected by heat, nearly intertwines with the after-step insertion. -/
lemma compare : ‖defect P (g + (t' - t) • d.rate z L U t v) g'‖ ≤
    SensingAperture.V (-601.68) * M := by
  rw [shift]
  trop [h.defect_cmp r cp hv sv, h.bound_rate r.start cp hv,
    h.ride_bound r cp.base, r.tiny, hv.nonneg]

private lemma defect_bound : ‖defect P g g'‖ ≤ SensingAperture.V (-600.65) * M := by
  trop [h.defect_cmp r cp hv sv, h.bound_rate r.start cp hv, r.tiny, hv.nonneg]

/-- Step error for two-word measurement. Need only a small bound,
not identification of a rate. -/
lemma defect_two (self : Compatible tx L L) (hw : BallJet z (wide a) w N)
    (sw : tx → Sol a z w) :
    ‖defect P (d.two z L U t v w) (d.two z L U t' v w)‖ ≤ SensingAperture.V (-599.98) * M * N := by
  rw [two_eq, two_eq, defect_chord]
  have j := hv.toGrain
  have k := hw.toGrain
  trop [h.defect_bound r cp hw sw, h.defect_bound r self hv sv,
    h.bound_ins r.start cp.base j, h.bound_ins r.stop cp.base j,
    h.bound_ins r.start cp.cheap k, h.bound_ins r.stop cp.cheap k,
    hv.nonneg, hw.nonneg]

end Station
end Run
end

variable [Params]


/-- A lit packet with a pair of scalars. -/
def State : Type := litSpace × Pair
  deriving AddCommGroup, Module 𝓡

namespace State

def packet : State →ₗ[𝓡] Flame :=
  litSpace.subtype.comp (LinearMap.fst ..)

def report : State →ₗ[𝓡] Pair := LinearMap.snd ..

lemma ext {x y : State} (hp : packet x = packet y) (hr : report x = report y) : x = y :=
  Prod.ext (Subtype.ext hp) hr

lemma lit (x : State) : Lit (packet x) := x.1.2

instance : Norm State :=
  ⟨fun x => max (price weight (packet x)) (dm weight (report x))⟩

lemma le {x : State} {M} (hp : Price weight (packet x) M) (hr : dm weight (report x) ≤ M) :
    ‖x‖ ≤ M := max_le hp.price_le hr

lemma cost (x : State) : Price weight (packet x) ‖x‖ :=
  (x.lit.best _).mono (le_max_left ..)

lemma dm_le (x : State) : dm weight (report x) ≤ ‖x‖ := le_max_right ..

lemma ultra (x y : State) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  le ((x.cost.mono (le_max_left ..)).add (y.cost.mono (le_max_right ..)))
    (dm_add_le (x.dm_le.trans (le_max_left ..)) (y.dm_le.trans (le_max_right ..)))

lemma neg (x : State) : ‖-x‖ ≤ ‖x‖ :=
  le x.cost.neg (by rw [map_neg, dm_neg]; exact x.dm_le)

instance : NormedAddCommGroup State := AddGroupNorm.toNormedAddCommGroup {
  toFun := norm
  map_zero' := le_antisymm (le (Price.zero le_rfl) (by rw [map_zero, dm_zero])) (cost 0).nonneg
  add_le' x y := (ultra x y).trans (max_le (le_add_of_nonneg_right y.cost.nonneg)
    (le_add_of_nonneg_left x.cost.nonneg))
  neg' x := le_antisymm (neg x) (by simpa only [neg_neg] using neg (-x))
  eq_zero_of_map_eq_zero' x h := ext
    ((x.cost.mono h.le).eq_zero (Real.exp_pos _) x.lit)
    ((dm_le_zero_iff (Real.exp_pos _)).mp (x.dm_le.trans h.le))
}

open IsUltrametricDist in
instance : IsUltrametricDist State :=
  isUltrametricDist_of_forall_norm_add_le_max_norm ultra

instance : NormedSpace 𝓡 State where
  norm_smul_le c x := le (x.cost.smul c) (by
    rw [map_smul, dm_smul]
    exact mul_le_mul_of_nonneg_left x.dm_le (norm_nonneg _))

/-- Algebra of bounded operators. Type wrapper for performance. -/
def Op := State →L[𝓡] State
  deriving NormedRing, NormedAlgebra 𝓡, IsUltrametricDist

instance : Module Op State :=
  inferInstanceAs (Module (State →L[𝓡] State) State)

instance : IsScalarTower 𝓡 Op State := ⟨fun _ _ _ => rfl⟩

lemma Op.ext {f g : Op} (e : ∀ x : State, f • x = g • x) : f = g :=
  ContinuousLinearMap.ext e

lemma Op.opNorm_le_bound (f : Op) {M : ℝ} (hm : 0 ≤ M) (h : ∀ x : State, ‖f • x‖ ≤ M * ‖x‖) :
    ‖f‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound f hm h

lemma Op.bound (f : Op) (x : State) : ‖f • x‖ ≤ ‖f‖ * ‖x‖ :=
  ContinuousLinearMap.le_opNorm f x

variable {T : Flame → Flame} {M : ℝ}

def block (ht : Torch T) : State →ₗ[𝓡] State :=
  (ht.linearMap.comp (LinearMap.fst ..)).prod 0

lemma block_le (ht : Torch T) (bt : Watt weight T M) (x : State) :
    ‖block ht x‖ ≤ M * ‖x‖ :=
  have b := bt x.lit x.cost
  le b ((dm_zero weight).trans_le b.nonneg)

/-- Lift packet operator T to diagonal action [T 0; 0 0]. -/
def diagonal (ht : Torch T) (bt : Watt weight T M) : Op :=
  (block ht).mkContinuous M (block_le ht bt)

lemma diagonal_le (ht : Torch T) (bt : Watt weight T M) :
    ‖diagonal ht bt‖ ≤ M :=
  (diagonal ht bt).opNorm_le_bound bt.nonneg (block_le ht bt)

/-! ## Lie action -/

open Run

-- `burn`, `send` linear on gas; project to gas to make total linear maps.
-- For the concrete Op equalities, care with rw: reflexivity checks
-- involving Op may unfold *a lot*. Hence `rewrite` in a few places.

/-- Lie derivative. -/
def L : Action Op where
  toFun u := diagonal (Torch.burn (gasProject_gas u))
    (Watt.burn (Real.exp_pos _) (gasProject_gas u) ((gasProject_gas u).best _))
  map_add' u v := Op.ext fun x => by
    refine State.ext ?_ (add_zero (0 : Pair)).symm
    change burn (gasProject (u + v)) (packet x) = _
    rewrite [map_add]
    exact burn_add_left (gasProject_gas u) (gasProject_gas v) x.lit
  map_smul' c u := Op.ext fun x => by
    refine State.ext ?_ (show c • (0 : Pair) = 0 from smul_zero c).symm
    change burn (gasProject (c • u)) (packet x) = _
    rewrite [map_smul]
    exact burn_smul_left _ _ c

lemma packet_L {u} (hu : Gas u) (x : State) : packet (L u • x) = burn u (packet x) :=
  congrArg (fun z => burn z (packet x)) (gasProject_eq hu)

lemma report_L (u) (x : State) : report (L u • x) = 0 := rfl

variable [FarApart]

lemma cheap_L : Cheap L := by
  intro u R hu bu
  refine (diagonal_le _ (M := R) ?_).trans (by trop [bu.nonneg])
  rw [gasProject_eq hu]
  exact Watt.burn (Real.exp_pos _) hu bu

lemma compatible_L (tx) : Compatible tx L L := by
  refine ⟨cheap_L, cheap_L, fun hu hv _ _ => Op.ext fun x => ?_⟩
  rw [Ring.lie_def, sub_smul, mul_smul, mul_smul]
  apply ext
  · rw [map_sub, packet_L hu, packet_L hv, packet_L hv, packet_L hu,
      packet_L (gas_bracket hu hv)]
    exact burn_comm hu hv x.lit
  · rw [map_sub, report_L, report_L, report_L, sub_self]

/-! ## Source action -/

def transmit (u : Flame) : State →ₗ[𝓡] State where
  toFun x := (0, send (gasProject u) (packet x))
  map_add' x y := State.ext (add_zero (0 : Flame)).symm (send_add (gasProject_gas u) x.lit y.lit)
  map_smul' c x := State.ext (show c • (0 : Flame) = 0 from smul_zero c).symm
    (send_smul (gasProject_gas u) x.lit c)

lemma transmit_le (u) (x : State) :
    ‖transmit u x‖ ≤ Q 1 * price weight (gasProject u) * ‖x‖ :=
  have h := send_bound (Real.exp_pos _) (gasProject_gas u) x.lit
    ((gasProject_gas u).best _) x.cost
  le (Price.zero ((dm_nonneg ..).trans h)) h

/-- Off-diagonal sending operator. -/
def sending : Action Op where
  toFun u := (transmit u).mkContinuous _ (transmit_le u)
  map_add' u v := Op.ext fun x => State.ext (add_zero (0 : Flame)).symm <| by
    change send (gasProject (u + v)) (packet x) = _
    rw [map_add]
    exact send_add_left (gasProject_gas u) (gasProject_gas v) x.lit
  map_smul' c u := Op.ext fun x => State.ext (show c • (0 : Flame) = 0 from smul_zero c).symm <| by
    change send (gasProject (c • u)) (packet x) = _
    rw [map_smul]
    exact send_smul_left (gasProject_gas u) x.lit c

lemma packet_sending (u) (x : State) : packet (sending u • x) = 0 := rfl

lemma report_sending {u} (hu : Gas u) (x : State) :
    report (sending u • x) = send u (packet x) :=
  congrArg (fun z => send z (packet x)) (gasProject_eq hu)

lemma cheap_sending : Cheap sending := by
  intro u R hu bu
  refine (sending u).opNorm_le_bound (by trop [bu.nonneg]) fun x =>
    (transmit_le u x).trans ?_
  rw [gasProject_eq hu]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg (by trop []) bu.price_le (by trop []) bu.nonneg)
    (norm_nonneg x)

/-- After sending, packet silent. -/
lemma silent (u v) : L u * sending v = 0 := by
  refine Op.ext fun x => ?_
  rewrite [mul_smul, zero_smul]
  -- L ignores the report, so this reduces to applying L to zero.
  exact show (L u) • (0 : State) = 0 from smul_zero _

open Classical in
/-- Insertion action at a receiver or emitter. -/
def U (tx : Prop) : Action Op := if tx then sending else L

lemma receiving {tx} (h : ¬tx) : U tx = L := ite_eq_right h

lemma emitting {tx : Prop} (h : tx) : U tx = sending := ite_eq_left h

lemma compatible (tx) : Compatible tx L (U tx) := by
  by_cases h : tx
  · rw [emitting h]
    refine ⟨cheap_L, cheap_sending, fun hu hv su sv => ?_⟩
    rewrite [Ring.lie_def, silent, sub_zero]
    refine Op.ext fun x => ?_
    rewrite [mul_smul]
    apply ext
    · rw [packet_sending, packet_sending]
    rw [report_sending hu, packet_L hv, report_sending (gas_bracket hu hv),
      send_burn x.lit hu hv (su h) (sv h)]
  · rw [receiving h]
    exact compatible_L tx

end State

/-! ## Transport in the concrete representation -/

namespace Run
open Deletion State

variable {C : SimultaneousObservation.Params} (d : Run C) (z : AsymptoticVector3) (t t' : 𝓡)

private lemma lap_packet (x : State) :
    d.r.γ • packet (d.lap z L t • x) =
      melt (noise d.c d.l d.r.γ z t) (packet x) := by
  rewrite [lap, Finset.sum_smul, map_sum]
  refine Eq.trans (congrArg (_ • ·) ?_) (noise_laplacian x.lit _ _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, packet_L (gas_B ..), packet_L (gas_B ..)]
  rfl

private lemma gen_packet (hd : Gas (d.D z t t')) (x : State) :
    packet (d.gen z L t t' • x) =
      sear (d.D z t t') ((t' - t) • noise d.c d.l d.r.γ z t) (packet x) := by
  rw [gen, sub_smul, smul_assoc, smul_assoc, map_sub, map_smul, map_smul,
    lap_packet, packet_L hd, sear, melt_smul_left]

private lemma gen_report (x : State) : report (d.gen z L t t' • x) = 0 := by
  simp only [gen, sub_smul, smul_assoc, map_sub, report_L, sub_zero, map_smul, lap,
    Finset.sum_smul, map_sum, mul_smul, Finset.sum_const_zero, smul_zero]

variable [FarApart]

private lemma change_weight {T} (h : Watt gauge T (SensingAperture.V 100 * ‖t' - t‖ ^ 2)) :
    Watt weight T (SensingAperture.V 101 * ‖t' - t‖ ^ 2) := by
  intro X R hx bx
  have p := bx.reweight (Real.exp_pos _) gauge
  rw [abs_of_pos (show 0 < gauge from Real.exp_pos _)] at p
  exact ((h hx p).mono_weight (by trop [])).mono (by trop [bx.nonneg])

/-- What a raw packet step does at state level. The report travels unchanged. -/
def Carries (T : Flame → Flame) (x y : State) :=
  packet y = T (packet x) ∧ report y = report x

/-- Lift a raw packet step (with second order error relative to the
drift-diffusion generator) to a state transport operator. -/
lemma Station.op_of_ride {d : Run C} {z t t' T} (h : d.Station z)
    (st : Step t t') (tiny : ‖t' - t‖ ≤ stepSize a) (r : Ride d.c d.l d.r.γ z t t' T) :
    ∃ P, d.RideOp z L t t' P ∧ ∀ x, Carries T x (P • x) := by
  let A := (t' - t) • noise d.c d.l d.r.γ z t
  have gd := h.gas_D st.1 st.2.1
  -- Lift just the error as diagonal action, then add back generator + identity.
  have ht := (r.toTorch.minus Torch.id).minus (Torch.sear gd A)
  have bt := change_weight t t' r.error
  refine ⟨diagonal ht bt + d.gen z L t t' + 1, ⟨st.1, st.2.1, tiny, ?_⟩, fun x => ?_⟩
  · rewrite [add_sub_cancel_right, add_sub_cancel_right]
    exact (diagonal_le ht bt).trans (by trop [tiny])
  rewrite [add_smul, add_smul, one_smul]
  constructor
  · rewrite [map_add, map_add, gen_packet _ _ _ _ gd]
    let y := sear (d.D z t t') A (packet x)
    change T (packet x) - packet x - y + y + packet x = _
    rw [sub_add_cancel, sub_add_cancel]
  · rewrite [map_add, map_add, gen_report, add_zero]
    exact zero_add (report x)

end Run
end StableCascade.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Chain
import OAI.MathematicalPhysics.NewtonianGravity.One.Clear
import OAI.MathematicalPhysics.NewtonianGravity.One.ModeNC
import OAI.MathematicalPhysics.NewtonianGravity.IndexNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Det
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
set_option maxSynthPendingDepth 3

/-!
## Mode dominance

To adjoin a limit weight in the frame tests, subtract from the
second column a multiple of the first annihilating the leading
coefficient, then transport it (the resulting column) by the normalized remainder operator.
At finite words, this normalization of the second test row doesn't
affect the tests. At the limit the two rows are multiples of the two
model rows; the coefficient on the second one is nonzero by the leading minor.

Compactness now gives openness of the frame condition.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter Set Topology
open scoped FastNormed FastBox FastBoxCLM

variable {p P : ℕ} {A : Type}

local notation "Row" => SiteRow (Fin p)

/-- Equivalence after replacing the second row. -/
private lemma test_iff {l : Leg p} {m t} {R T T' : Row} {a b : ℝ}
    (ha : a ≠ 0) (e : T = a • T' + b • R) :
    l.GoodTest m t R T' ↔ l.GoodTest m t R T := by
  constructor
  · intro h; rw [e]; exact h.row ha b
  · intro h
    have h' := h.row (inv_ne_zero ha) (-(a⁻¹ * b))
    rw [e, smul_add, inv_smul_smul₀ ha, smul_smul, neg_smul, add_neg_cancel_right] at h'
    exact h'

namespace HalfModes

variable [NeZero p] (M : HalfModes p P A)

def mix (B : RowEnd p) : ℝ :=
  (M.coeff 0 (B.col 0))⁻¹ * M.coeff 0 (B.col 1)

def residual (B : RowEnd p) : Row :=
  B.col 1 - M.mix B • B.col 0

def Pass (m : Mass (SplitIx p)) (B : RowEnd p) (w : Weight p) : Prop :=
  ∀ a i, (M.route i).GoodTest m (M.dur m a i)
    (M.pre m a i.castSucc (M.combine w (B.col 0)))
    (M.pre m a i.castSucc (w.2 (M.residual B)))

variable {M} {B : RowEnd p} (h : RowEnd.Leading (M.base.inverse * B))
include h

lemma first_pos : 0 < M.coeff 0 (B.col 0) :=
  h.positive

lemma coeff_residual_ne : M.coeff 1 (M.residual B) ≠ 0 := by
  have h2 : M.coeff 0 (B.col 0) * M.coeff 1 (B.col 1) -
      M.coeff 1 (B.col 0) * M.coeff 0 (B.col 1) ≠ 0 := h.two_ne
  rw [residual, map_sub, map_smul, smul_eq_mul, mix]
  intro he
  apply h2
  rw [sub_eq_zero.mp he, ← mul_assoc, mul_inv_cancel_left₀ (first_pos h).ne',
    mul_comm, sub_self]

lemma continuousAt_residual : ContinuousAt M.residual B := by
  have hc (i) : ContinuousAt (fun X : RowEnd p => M.coeff 0 (X.col i)) B :=
    ((M.coeff 0).continuous.comp (RowEnd.continuous_col i)).continuousAt
  exact (RowEnd.continuous_col 1).continuousAt.sub
    ((((hc 0).inv₀ (first_pos h).ne').mul (hc 1)).smul (RowEnd.continuous_col 0).continuousAt)

lemma second_eq (w) :
    M.combine w (B.col 1) =
      w.1 • w.2 (M.residual B) + M.mix B • M.combine w (B.col 0) := by
  rw [add_comm]
  exact M.combine_decomp (first_pos h).ne' w _

lemma pass_iff (m) {w : Weight p} (hw : w.1 ≠ 0) :
    M.Pass m B w ↔ ∀ a, M.Tests m a (M.combine w * B) := by
  refine forall_congr' fun a => forall_congr' fun i => ?_
  rw [RowEnd.col_mul, RowEnd.col_mul, second_eq h, map_add, map_smul, map_smul]
  exact test_iff hw rfl

variable {m : Mass (SplitIx p)}

lemma pass_limit (hv : M.Valid m) (hm : m.Pos) :
    M.Pass m B M.limit := by
  intro a i
  have he : M.limit.2 (M.residual B) = M.coeff 1 (M.residual B) • M.base.col 1 := rfl
  rw [M.combine_limit, he, map_smul, map_smul]
  exact (hv.tests a i).smul hm (first_pos h) (coeff_residual_ne h)

lemma pass_weight_iff (hv : M.Valid m) (n χ) :
    M.Pass m B (M.weight n χ) ↔ ∀ a, M.Tests m a (M.cycle n χ * B) := by
  have hn : (M.weight n χ).1 ≠ 0 := pow_ne_zero n (hv.rate_pos 1).ne'
  rw [pass_iff h m hn, hv.combine_weight]

omit h in
lemma Frame.pass (hf : M.Frame m B) (hv : M.Valid m) (hm : m.Pos) :
    ∀ w ∈ M.weights, M.Pass m B w := by
  rintro w (rfl | ⟨⟨n, v⟩, rfl⟩)
  · exact pass_limit hf.leading hv hm
  · exact (pass_weight_iff hf.leading hv ..).mpr (hf.tests v)

lemma frame_of_pass (hv : M.Valid m) (tests : ∀ w ∈ M.weights, M.Pass m B w) :
    M.Frame m B :=
  ⟨h, fun {n} v =>
    (pass_weight_iff h hv ..).mp (tests _ (Or.inr ⟨⟨n, v⟩, rfl⟩))⟩

variable [Finite A]

lemma eventually_pass (hm : m.Pos) {w} (hw : M.Pass m B w) :
    ∀ᶠ z in 𝓝 (B, w), M.Pass m z.1 z.2 := by
  have hc : Continuous (fun z : RowEnd p × Weight p =>
      M.combine z.2 (z.1.col 0)) :=
    (M.continuous_combine.comp continuous_snd).clm_apply
      ((RowEnd.continuous_col _).comp continuous_fst)
  have ht : ContinuousAt (fun z => z.2.2 (M.residual z.1)) (B, w) :=
    continuousAt_snd.snd.clm_apply
      ((continuousAt_residual h).comp (x := (B, w)) (f := Prod.fst) continuousAt_fst)
  refine eventually_all.mpr fun a => eventually_all.mpr fun i => ?_
  have hg := (M.pre m a i.castSucc).continuous
  exact (hw a i).eventually hm tendsto_const_nhds tendsto_const_nhds
    ((hg.comp hc).tendsto _) ((hg.tendsto _).comp ht)

omit h in
public lemma Valid.isOpen_frame [Nonempty A] (hv : M.Valid m) (hm : m.Pos) (hp : 2 ≤ p) :
    IsOpen {B | M.Frame m B} := by
  refine isOpen_iff_mem_nhds.mpr fun B (hf : M.Frame m B) => ?_
  have hl : ∀ᶠ C in 𝓝 B, RowEnd.Leading (M.base.inverse * C) :=
    (RowEnd.isOpen_leading.preimage (continuous_const.mul continuous_id')).mem_nhds hf.leading
  have he : ∀ᶠ C in 𝓝 B, ∀ w ∈ M.weights, M.Pass m C w :=
    (hv.weights_compact hp).eventually_forall_of_forall_eventually
      (fun w hw => eventually_pass hf.leading hm (hf.pass hv hm w hw))
  exact (hl.and he).mono (fun _ ⟨l, t⟩ => frame_of_pass l hv t)

end HalfModes

namespace Layout.Kit

variable {r : ℕ} [NeZero p] (K : Kit p r)

lemma residual_arc {y v} (h : K.plan.frame y v) (u) (s) :
    (K.mode s).residual (orient s * K.arc y v u) =
      K.rest s (y + u • v) := by
  simp only [HalfModes.residual, HalfModes.mix, RowEnd.col_mul,
    K.arc_zero h, K.arc_one h, rest_eq]
  rfl

namespace Slot

variable {K} (q : K.Slot)

lemma test_physical {m} (hm : K.Accept m) {x y}
    (h : q.out.GoodTest m (q.dur m) (q.before m x) (q.before m y)) :
    q.leg.GoodTest m (q.time m) (q.tip m .future x).1 (q.tip m .future y).1 := by
  cases hs : q.side
  · rw [← hs, q.tip_near, q.tip_near]
    simp only [leg, time, hs, ite_true, orient, one_apply_eq_self]
    exact h
  · rw [show Side.future = q.side.flip by rw [hs]; rfl, q.tip_far, q.tip_far]
    simp only [leg, time, hs, q.after_eq]
    exact h.reverse_step hm.pos q.gain_pos

/-- At any slot the normalized test passes, for every compactified
weight (in particular at the periodic comparison configuration). -/
lemma test {y v} (h : K.plan.frame y v) {u : ℝ} (hu : |u| ≤ 1)
    {w} (hw : w ∈ q.half.weights) :
    q.leg.GoodTest K.m (q.time K.m)
      (q.full K.m .future w K.first).1
      (q.tail K.m .future w (y + u • v)).1 := by
  have hg := (K.frame_arc h q.side hu).pass (K.valid q.side) K.pos w hw q.letter q.phase
  rw [K.residual_arc h, RowEnd.col_mul, K.arc_zero h] at hg
  rw [q.full_eq, q.tail_eq]
  exact q.test_physical K.accept hg

end Slot
end Layout.Kit
end OAI.MathematicalPhysics.NewtonianGravity.One

/-!
## Computing the blueprint

Weights, operators at both tips of a slot and schedules. With
mass and prefix input, evaluating the normalized tail takes no
division by small variable factors: we use explicit powers and
a product along the prefix (which has polynomial length).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

open Filter Metric Set Topology NC
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {p r : ℕ} [NeZero p]

local notation "Row" => SiteRow (Fin p)

variable (K : Kit p r) {α : Type} {C : Ctx α}

local notation "R" => RunsR NC.Mode.nc C
local notation "D" => Runs NC.Mode.nc C

omit [NeZero p] in
lemma nc_orient (s) : NCConst (orient (p := p) s) := by
  cases s
  · rw [orient]; nc
  · exact RowEnd.nc_rev p

namespace Slot
variable {K} (q : K.Slot)

lemma nc_dur : NCAt q.dur K.m :=
  ((K.regular q.side).nc_dur q.letter).apply q.phase

lemma nc_gain : NCConst q.gainOut :=
  (K.regular q.side).nc_gain q.letter

lemma nc_time : NCAt q.time K.m := by
  unfold time
  by_cases h : q.side = .future
  · simp only [ite_eq_left h]; exact q.nc_dur
  · simp only [ite_eq_right h]
    exact q.nc_dur.div (.const (by unfold Gain.time; nc [q.nc_gain])) q.gain_pos.time_pos.ne'

lemma nc_before : NCAt q.before K.m :=
  (K.regular q.side).nc_pre K.pos q.letter q.phase.castSucc

lemma nc_after : NCAt q.after K.m :=
  (K.regular q.side).nc_pre K.pos q.letter q.phase.succ

lemma nc_row (s) : NCAt (fun m => q.row m s) K.m := by
  refine (NCAt.const (nc_orient q.side)).clm_mul ?_
  by_cases h : s = q.side
  · simp only [ite_eq_left h]; exact q.nc_before
  · simp only [ite_eq_right h]; exact q.nc_after

lemma nc_split : NCAt (fun m => q.out.splitVS m (q.dur m)) K.m := by
  refine .clm fun x hx => ?_
  simp only [← q.out.splitV_oneDim]
  exact (q.out.nc_splitV NCAt.id q.nc_dur (SiteRow.nc_oneDim (.const hx))
    K.pos (q.dur_pos K.accept)).ofLp_pi.apply 0

lemma nc_end : NCAt (fun m => q.out.endVS (q.dur m)) K.m := by
  refine .clm fun x hx => ?_
  simp only [← q.out.endV_oneDim]
  exact (q.out.nc_endV q.nc_dur (SiteRow.nc_oneDim (.const hx))
    (q.dur_pos K.accept)).ofLp_pi.apply 0

lemma nc_vel (s) : NCAt (fun m => q.vel m s) K.m := by
  have hq : NCConst (q.side.time 1) := by
    cases q.side <;> rw [Side.time] <;> nc
  refine .smul (.const hq) (.clm_comp ?_ q.nc_before)
  by_cases h : s = q.side
  · simp only [ite_eq_left h]; exact q.nc_split
  · simp only [ite_eq_right h]
    exact .smul (.const (by nc [q.nc_gain])) q.nc_end

lemma nc_tip (s) : NCAt (fun m => q.tip m s) K.m :=
  (q.nc_row s).clm_prod (q.nc_vel s)

end Slot

/-! ### Constant data -/

lemma nc_base (s) : NCConst (K.mode s).base := (K.regular s).nc_base

lemma nc_base_inv (s) : NCConst (K.mode s).base.inverse := (K.nc_base s).inverse

lemma nc_coeff (s i) : NCConst ((K.mode s).coeff i) := by
  unfold HalfModes.coeff
  nc [K.nc_base_inv s]

lemma nc_channel (s i) : NCConst ((K.mode s).channel i) := by
  unfold HalfModes.channel
  nc [K.nc_coeff s i, K.nc_base s]

lemma nc_first : NCConst K.first := K.seed.nc

lemma nc_firstOut (s) : NCConst (K.firstOut s) :=
  fun _ C => (nc_orient s C).clm_apply (K.nc_first C)

lemma nc_main (s) : NCConst (K.main s) := by
  simp only [main]
  nc [K.nc_coeff s 0, K.nc_firstOut s, nc_orient (p := p) s]

lemma nc_rest (s) : NCConst (K.rest s) := by
  unfold rest
  nc [K.nc_main s, K.nc_firstOut s, nc_orient (p := p) s]

lemma nc_chi (s a) : NCConst ((K.mode s).chi a) := by
  unfold HalfModes.chi Gain.multiplier
  nc [(K.regular s).nc_gain a]

section
variable {y v : SiteRow (Fin p)} (h : K.plan.frame y v)
include h

lemma nc_z {u} (hu : NCConst u) : NCConst (K.plan.z y v u) := by
  rw [K.z_eq]
  split
  · have hc := (K.chosen h).1
    unfold arc
    nc [hc.nc, hc.nc']
  · nc

lemma nc_frame : NCConst y ∧ NCConst v ∧
    NCConst (K.plan.z y v 0) ∧ NCConst (K.plan.z y v 1) := by
  refine ⟨?_, ?_, K.nc_z h (by nc), K.nc_z h (by nc)⟩
  · rw [← (K.chosen h).2.1]; nc [(K.chosen h).1.nc]
  · rw [← (K.chosen h).2.2]; nc [(K.chosen h).1.nc']

end

/-! ### Evaluating normalized weights -/

lemma nc_rate (s) : NCConst (K.mode s).rate := (K.regular s).nc_rate

lemma runs_slow (s) {n : α → ℕ} (hn : D n) (hp : C.Poly n) :
    R (fun a => (K.mode s).slow (n a)) := by
  refine .pi fun i => ?_
  unfold HalfModes.slow
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]; nc
  · simp only [ite_eq_right hi]; nc [K.nc_rate s]

lemma runs_fast (s) {n : α → ℕ} (hn : D n) (hp : C.Poly n)
    {χ : α → ℝ} (hc : R χ) :
    R (fun a => (K.mode s).fast (n a) (χ a)) := by
  refine .pi fun i => ?_
  simp only [HalfModes.fast, div_eq_mul_inv, ← inv_pow]
  nc [K.nc_rate s]

lemma runs_weight_formula (s) {n : α → ℕ} (hn : D n) (hp : C.Poly n)
    {χ : α → ℝ} (hc : R χ) :
    R (fun a => (K.mode s).weight (n a) (χ a)) := by
  unfold HalfModes.weight
  nc [K.nc_rate s, K.nc_base s, K.nc_base_inv s,
    K.runs_slow s hn hp, K.runs_fast s hn hp hc]

lemma runs_half_weight (s) {w : α → Song r} {b n : α → ℕ}
    (hw : Song.Known .nc C w b) (hn : D n)
    (hle : ∀ᶠ a in C.l, n a / 2 ≤ b a) :
    R (fun a => (K.mode s).weight (n a) (K.multiplier (w a).tape s (n a))) := by
  have hp : C.Poly (fun a => b a * 2 + 1) := by nc [hw.poly_depth]
  have hpn : C.Poly n := hp.mono (hle.mono fun a ha => by omega)
  refine K.runs_weight_formula s hn hpn ?_
  unfold multiplier HalfModes.prodChi
  refine RunsR.prod_fin hn hpn ?_
  intro β C' p' ext i hi
  have ht := (hw.lift ext).tape (s := fun _ => s) (i := fun a => (i a).val / 2)
    (by nc) (by nc)
    ((ext.tendsto.eventually hle).mono fun a ha =>
      (Nat.div_le_div_right (i a).isLt.le).trans ha)
  exact RunsR.switch (x := fun _ => (K.mode s).chi) (fun j => K.nc_chi s j C') ht

lemma runs_phase {i : α → ℕ} (hi : D i) :
    D (fun a => K.phase (i a)) := by unfold phase; nc

lemma runs_leg {e : α → Edge} (he : D e) :
    D (fun a => K.plan.leg (e a)) := by
  have h : D (fun a => K.slot (fun _ _ => 0) (e a)) :=
    he.edge_side.pair (Runs.pair (by nc) (K.runs_phase he.edge_i))
  exact h.finite Slot.leg

lemma runs_site {i : α → ℤ} (hi : D i) :
    D (fun a => K.plan.site (i a)) :=
  (K.runs_leg hi.edge).finite Leg.src

section
variable {w : α → Song r} {b : α → ℕ} {e : α → Edge}
  (hw : Song.Known .nc C w b)
  (he : Runs .nc C e)
  (hle : ∀ᶠ a in C.l, (e a).i / K.T.K ≤ b a)

include hw he hle

lemma runs_slot : D (fun a => K.slot (w a).tape (e a)) :=
  he.edge_side.pair ((hw.tape he.edge_side (by nc) hle).pair (K.runs_phase he.edge_i))

lemma runs_weight : R (fun a => K.weight (w a).tape (e a)) := by
  let n := fun a => (e a).i / K.T.P
  have hle' : ∀ᶠ a in C.l, n a / 2 ≤ b a := hle.mono fun a ha => by
    dsimp only [n]
    rwa [Nat.div_div_eq_div_mul, Nat.mul_comm]
  exact RunsR.switch
    (x := fun a s => (K.mode s).weight (n a) (K.multiplier (w a).tape s (n a)))
    (fun s => K.runs_half_weight s hw (by unfold n; nc) hle') he.edge_side

end

/-! ### Putting it together -/

lemma runs_combine (s) {w : α → HalfModes.Weight p} (hw : R w) :
    R (fun a => (K.mode s).combine (w a)) :=
  (K.nc_channel s 0 C).add (hw.fst.smul hw.snd)

lemma runs_switch_ball {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F] [Finite I] [Encode I]
    {x : E} (f : I → E → F) (hf : ∀ i, NCAt (f i) x) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {α : Type} {C : Ctx α} {u : α → E} {v : α → I},
        Runs .nc C v → RunsR .nc C u →
        (∀ᶠ a in C.l, u a ∈ closedBall x δ) →
        RunsR .nc C (fun a => f (v a) (u a)) := by
  choose s hs h using fun i => (hf i).nc
  obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.mp (iInter_mem.mpr hs)
  refine ⟨δ, hδ, ?_⟩
  intro α C u v hv hu he
  exact RunsR.switch (x := fun a i => f i (u a))
    (fun i => h i hu (he.mono fun _ ha => mem_iInter.mp (hb ha) i)) hv

public lemma predictable : K.plan.Predictable K.m K.T where
  first := K.nc_first
  main := K.nc_main
  frame hf := K.nc_frame hf
  leg he := K.runs_leg he
  site hi := K.runs_site hi
  h hc hp := RunsR.pow_nat (by nc) hc hp
  compute := by
    obtain ⟨δ, hδ, h⟩ := runs_switch_ball (x := K.m)
      (fun i : K.Slot × Side => fun m => (i.1.time m, i.1.tip m i.2))
      (fun i => i.1.nc_time.pair (i.1.nc_tip i.2))
    refine ⟨δ, hδ, ?_⟩
    intro α C m w b e s hm hb hw he hs hle
    have ht := h ((K.runs_slot hw he hle).pair hs) hm hb
    dsimp only at ht
    have hz := K.runs_weight hw he hle
    have hr := RunsR.switch (x := fun _ => K.rest) (fun i => K.nc_rest i C) he.edge_side
    have ho := RunsR.switch (x := fun _ => orient (p := p)) (fun i => nc_orient i C) he.edge_side
    have hf := RunsR.switch
      (x := fun a i => (K.mode i).combine (K.weight (w a).tape (e a)))
      (fun i => K.runs_combine i hz) he.edge_side
    simp only [K.plan_time, K.plan_tail, K.plan_full, Slot.tail, Slot.full,
      Slot.half, slot_side]
    exact ⟨ht.fst, ht.snd.clm_comp (hz.snd.clm_mul hr),
      ht.snd.clm_comp (hf.clm_mul ho)⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

/-!
## Estimates using compactness

Compactified tests persist at nearby masses. We obtain bounds
including margins and mass stability, uniformly in schedules.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

open Filter Set Topology Metric

open scoped FastNormed FastBox FastBoxCLM

variable {p r : ℕ} [NeZero p]

local notation "Row" => SiteRow (Fin p)

open HalfModes (Weight)

variable (K : Kit p r)

local notation "M" => Mass (SplitIx p)

/-! ### Regularity -/

structure Smooth (m : M) : Prop where
  time (q : K.Slot) : ContDiffAt ℝ 1 q.time m
  tip (q : K.Slot) (s) : ContDiffAt ℝ 1 (fun ν => q.tip ν s) m

lemma smooth : K.Smooth K.m :=
  ⟨fun q => q.nc_time.analyticAt.contDiffAt, fun q s => (q.nc_tip s).analyticAt.contDiffAt⟩

lemma eventually_smooth : ∀ᶠ m in 𝓝 K.m, K.Smooth m := by
  have ht := eventually_all.mpr fun q => (K.smooth.time q).eventually (by decide)
  have hr := eventually_all.mpr fun q => eventually_all.mpr fun s =>
    (K.smooth.tip q s).eventually (by decide)
  exact (ht.and hr).mono fun _ h => ⟨h.1, h.2⟩

lemma eventually_accept : ∀ᶠ m in 𝓝 K.m, K.Accept m := by
  have hp : ∀ᶠ m in 𝓝 K.m, m.Pos := Mass.isOpen_pos.mem_nhds K.pos
  exact (hp.and (eventually_all.mpr fun s => (K.regular s).valid)).mono fun _ h => ⟨h.1, h.2⟩

local notation "Input" => (M × Weight p)

namespace Slot
variable {K} (q : K.Slot) (s : Side)

def start (z : Input) := q.full z.1 s z.2 K.first

lemma compact : IsCompact q.half.weights :=
  (K.valid q.side).weights_compact K.hp

variable {z : Mass (SplitIx p) × HalfModes.Weight p} (hz : K.Smooth z.1)
include hz

lemma cd_tip : ContDiffAt ℝ 1 (fun a => q.tip a.1 s) z :=
  (hz.tip q s).comp z contDiffAt_fst

lemma cd_time : ContDiffAt ℝ 1 (fun a => q.time a.1) z :=
  (hz.time q).comp z contDiffAt_fst

lemma cd_tail : ContDiffAt ℝ 1 (fun a => q.tail a.1 s a.2) z :=
  (q.cd_tip s hz).clm_comp (contDiffAt_snd.snd.clm_comp contDiffAt_const)

lemma cd_full : ContDiffAt ℝ 1 (fun a => q.full a.1 s a.2) z :=
  (q.cd_tip s hz).clm_comp ((contDiffAt_const.add
    (contDiffAt_snd.fst.smul contDiffAt_snd.snd)).clm_comp contDiffAt_const)

lemma cd_start : ContDiffAt ℝ 1 (q.start s) z :=
  (q.cd_full s hz).clm_apply contDiffAt_const

end Slot

/-! ### Persistent tests, sample compacta -/

omit [NeZero p] in
def checks (l : Leg p) (m : M) (a : TestData p) : Prop :=
  l.GoodTest m a.1 a.2.1 a.2.2

namespace Slot
variable {K} (q : K.Slot)

def cloud : Set (Weight p × ℝ) := q.half.weights ×ˢ Icc (-1) 1

lemma compact_cloud : IsCompact q.cloud := q.compact.prod isCompact_Icc

def sample (y v : Row) (a : M × Weight p × ℝ) : TestData p :=
  (q.time a.1, (q.start .future (a.1, a.2.1)).1,
    (q.tail a.1 .future a.2.1 (y + a.2.2 • v)).1)

lemma continuousAt_sample (y v) {a : M × Weight p × ℝ} (ha : K.Smooth a.1) :
    ContinuousAt (q.sample y v) a := by
  have hc : ContinuousAt (fun z => (z.1, z.2.1)) a :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  refine ((ha.time q).continuousAt.comp continuousAt_fst).prodMk (.prodMk ?_ ?_)
  · exact ((q.cd_start .future ha).continuousAt.comp hc).fst
  · exact (((q.cd_tail .future ha).continuousAt.comp hc).clm_apply
      (continuousAt_const.add (continuousAt_snd.snd.smul continuousAt_const))).fst

lemma check {y v} (h : K.plan.frame y v) {w} (hw : w ∈ q.cloud) :
    checks q.leg K.m (q.sample y v (K.m, w)) :=
  q.test h (abs_le.mpr hw.2) hw.1

lemma persists {y v} (h : K.plan.frame y v) :
    ∀ᶠ m in 𝓝 K.m, ∀ w ∈ q.cloud, checks q.leg m (q.sample y v (m, w)) := by
  refine q.compact_cloud.eventually_forall_of_forall_eventually fun w hw => ?_
  have c := q.continuousAt_sample y v (a := (K.m, w)) K.smooth
  exact (q.check h hw).eventually K.pos continuousAt_fst c.fst c.snd.fst c.snd.snd

end Slot

/-- Persistence for the compactified test family on one pose path. -/
structure Ready (y v : Row) (m : M) : Prop where
  accept : K.Accept m
  smooth : K.Smooth m
  pass (q : K.Slot) : ∀ w ∈ q.cloud, checks q.leg m (q.sample y v (m, w))

lemma ready_ball {y v} (h : K.plan.frame y v) :
    ∃ ε, 0 < ε ∧ ∀ m ∈ closedBall K.m ε, K.Ready y v m := by
  have he : ∀ᶠ m in 𝓝 K.m, K.Ready y v m :=
    (K.eventually_accept.and (K.eventually_smooth.and
      (eventually_all.mpr fun q : K.Slot => q.persists h))).mono fun _ g =>
        ⟨g.1, g.2.1, g.2.2⟩
  exact nhds_basis_closedBall.eventually_iff.mp he

public lemma clears {y v} (h : K.plan.frame y v) : Clears K.plan K.m y v := by
  let W (q : K.Slot) := (fun w => q.sample y v (K.m, w)) '' q.cloud
  refine ⟨fun l => ⋃ q : {q : K.Slot // q.leg = l}, W q, ?_, ?_, ?_⟩
  · intro l
    refine isCompact_iUnion fun q => q.val.compact_cloud.image ?_
    exact continuous_iff_continuousAt.mpr fun _ =>
      (q.val.continuousAt_sample y v K.smooth).comp (continuousAt_const.prodMk continuousAt_id)
  · intro l a ha
    obtain ⟨⟨q, rfl⟩, w, hw, rfl⟩ := mem_iUnion.mp ha
    exact q.check h hw
  · intro u hu t e
    rw [K.plan_leg t, testData, K.plan_time, K.plan_R, K.plan_tail]
    exact mem_iUnion.mpr ⟨⟨K.slot t e, rfl⟩, (K.weight t e, u),
      ⟨K.weight_mem t e, abs_le.mp hu⟩, rfl⟩

/-! ### Collinear end clearances -/

lemma kinetic_pos {m : Mass (StationIx p)} {i x y}
    (h : VisitTest m i x y) (hm : m.Pos) :
    0 < SiteRow.kinetic m x := by
  rw [SiteRow.kinetic_eq]
  apply div_pos _ zero_lt_two
  have hv : SiteRow.vel m (some 0) x ≠ 0 :=
    right_ne_zero_of_mul (by rw [SiteRow.mul_vel hm, SiteRow.mom_some]; exact h.mom_ne _)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hm j).le (sq_nonneg _))
    ⟨some 0, Finset.mem_univ _, mul_pos (hm _) (sq_pos_of_ne_zero hv)⟩

omit [NeZero p] in
lemma sign_src (l : Leg p) : Train.sign l.src = l.sign := by
  rcases l with ⟨i, _ | _⟩
  · exact neg_neg 1
  · rfl

omit [NeZero p] in
lemma sign_dst (l : Leg p) : -(Train.sign l.dst) = l.sign := by
  rcases l with ⟨i, _ | _⟩ <;> exact neg_neg _

def Bright (m : M) (i : StationIx p) (s : Side) (r : TipRow p) : Prop :=
  0 < SiteRow.kinetic (Y.joined m i) r.1 ∧
  0 < s.time 1 * Train.sign i * r.2

lemma bright_both {l : Leg p} {m g t r r' T} (h : Across l m g t r r')
    (hm : m.Pos) (hg : g.Pos) (htest : l.GoodTest m t r.1 T) :
    Bright m l.src .future r ∧ Bright m l.dst .past r' := by
  refine ⟨⟨kinetic_pos htest.src (Y.joined_pos hm _), ?_⟩, ?_, ?_⟩
  · rw [Side.time, one_mul, sign_src, h.split]
    exact htest.splitVS_pos hm
  · rw [← h.step, Leg.stepS_apply, SiteRow.kinetic_scale]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hg.2)) (kinetic_pos htest.dst (Y.joined_pos hm _))
  · rw [Side.time, neg_one_mul, sign_dst, h.arrival, mul_left_comm]
    exact mul_pos (inv_pos.mpr hg.2) htest.endVS_pos

def Slot.station {K : Kit p r} (q : K.Slot) : Side → StationIx p
  | .future => q.leg.src
  | .past => q.leg.dst

lemma station (t e s) :
    (K.slot t e).station s = K.plan.site (e.enc s) := by
  cases s
  · exact K.src e
  · exact K.dst e

lemma Ready.bright {K : Kit p r} {y v m} (h : K.Ready y v m)
    (q : K.Slot) {w} (hw : w ∈ q.half.weights) (s) :
    Bright m (q.station s) s (q.start s (m, w)) := by
  have ha : Across q.leg m q.gain (q.time m)
      (q.start .future (m, w)) (q.start .past (m, w)) := by
    simp only [Slot.start, Slot.full_eq]
    exact q.across h.accept _
  have ht := h.pass q (w, 0) ⟨hw, neg_nonpos.mpr zero_le_one, zero_le_one⟩
  dsimp only [Slot.sample, checks] at ht
  obtain ⟨h1, h2⟩ := bright_both ha h.accept.pos q.gain_positive ht
  cases s
  · exact h1
  · exact h2

/-! ### Uniform bounds -/

section
variable {E F : Type*} {S : Set E} [NormedAddCommGroup F]

lemma bound [TopologicalSpace E] (hs : IsCompact S) {f : E → F} (hf : ContinuousOn f S) :
    ∀ᶠ C in atTop, ∀ z ∈ S, ‖f z‖ ≤ C := by
  obtain ⟨c, hc⟩ := hs.exists_bound_of_continuousOn hf
  exact (eventually_ge_atTop c).mono fun _ h z hz => (hc z hz).trans h

lemma lower [TopologicalSpace E] (hs : IsCompact S) {f : E → ℝ} (hf : ContinuousOn f S)
    (hp : ∀ z ∈ S, 0 < f z) :
    ∀ᶠ C in atTop, ∀ z ∈ S, C⁻¹ ≤ f z := by
  filter_upwards [bound hs (hf.inv₀ (fun z hz => (hp z hz).ne')),
    eventually_gt_atTop 0] with C h hC z hz
  exact (inv_le_comm₀ hC (hp z hz)).mpr ((le_abs_self _).trans (h z hz))

variable [NormedAddCommGroup E]

structure BoundLip (S : Set E) (f : E → F) (C : ℝ) : Prop where
  size {z} : z ∈ S → ‖f z‖ ≤ C
  lip {z z'} : z ∈ S → z' ∈ S → dist (f z) (f z') ≤ C * dist z z'

lemma boundLip [NormedSpace ℝ E] [NormedSpace ℝ F] (hs : IsCompact S)
    {f : E → F} (hf : ∀ z ∈ S, ContDiffAt ℝ 1 f z) :
    ∀ᶠ C in atTop, BoundLip S f C := by
  have hl : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨c, t, ht, h⟩ := (hf z hz).exists_lipschitzOnWith
    exact ⟨c, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  have hc : ContinuousOn f S := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  obtain ⟨c, h⟩ := hl.exists_lipschitzOnWith_of_compact hs
  exact ((bound hs hc).and (eventually_ge_atTop c.val)).mono fun _ hb =>
    ⟨hb.1 _, fun hz hz' =>
      (h.dist_le_mul _ hz _ hz').trans (mul_le_mul_of_nonneg_right hb.2 dist_nonneg)⟩

lemma BoundLip.fst {G : Type*} [NormedAddCommGroup G] {U : Set (E × G)}
    {f : E × G → F} {C} (h : BoundLip U f C)
    {x y w} (hx : (x, w) ∈ U) (hy : (y, w) ∈ U) :
    dist (f (x, w)) (f (y, w)) ≤ C * dist x y := by
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using h.lip hx hy

end

namespace Slot
variable {K} (q : K.Slot)

def domain (ε : ℝ) : Set Input :=
  closedBall K.m ε ×ˢ q.half.weights

lemma compact_domain (ε) : IsCompact (q.domain ε) :=
  (isCompact_closedBall ..).prod q.compact

variable (s : Side)

def energy (z : Input) :=
  SiteRow.kinetic (Y.joined z.1 (q.station s)) (q.start s z).1

def speed (z : Input) :=
  s.time 1 * Train.sign (q.station s) * (q.start s z).2

def slopeOp (z : Input) :=
  (q.start s z).2⁻¹ • (ContinuousLinearMap.snd ℝ _ _).comp (q.full z.1 s z.2)

def error (z : Input) :=
  q.tip z.1 s (z.2.2 (K.firstOut q.side))

structure Bounds (ε C : ℝ) : Prop where
  full : BoundLip (q.domain ε) (fun z => q.full z.1 s z.2) C
  tail : BoundLip (q.domain ε) (fun z => q.tail z.1 s z.2) C
  time : BoundLip (q.domain ε) (fun z => q.time z.1) C
  clear : ∀ z ∈ q.domain ε, Blueprint.Clear z.1 (q.station s) s C (q.start s z)
  slope : ∀ z ∈ q.domain ε, ‖q.slopeOp s z‖ ≤ C
  error : ∀ z ∈ q.domain ε, ‖K.second⁻¹ • q.error s z‖ ≤ C

variable {ε : ℝ} {y v : SiteRow (Fin p)} (H : ∀ m ∈ closedBall K.m ε, K.Ready y v m)
include H

lemma clear_bound :
    ∀ᶠ C in atTop, ∀ z ∈ q.domain ε,
      Blueprint.Clear z.1 (q.station s) s C (q.start s z) := by
  have hd := q.compact_domain ε
  have hr : ContinuousOn (q.start s) (q.domain ε) :=
    fun z hz => (q.cd_start s (H _ hz.1).smooth).continuousAt.continuousWithinAt
  have hs : ContinuousOn (q.speed s) (q.domain ε) :=
    continuousOn_const.mul hr.snd
  have he : ContinuousOn (q.energy s) (q.domain ε) := by
    intro z hz
    have hp := Y.joined_pos (H _ hz.1).accept.pos (q.station s)
    exact (SiteRow.cd_kinetic (Y.cd_joined _ contDiffAt_fst)
      (q.cd_start s (H _ hz.1).smooth).fst hp).continuousAt.continuousWithinAt
  have le := lower hd he fun z hz => ((H _ hz.1).bright q hz.2 s).1
  have ls := lower hd hs fun z hz => ((H _ hz.1).bright q hz.2 s).2
  exact ((bound hd hr).and (le.and ls)).mono fun _ ⟨b, c, d⟩ z hz =>
    ⟨b z hz, c z hz, d z hz⟩

lemma continuous_slope : ContinuousOn (q.slopeOp s) (q.domain ε) := by
  intro z hz
  have h := H _ hz.1
  have hn := right_ne_zero_of_mul (h.bright q hz.2 s).2.ne'
  apply ContinuousAt.continuousWithinAt
  exact ((q.cd_start s h.smooth).continuousAt.snd.inv₀ hn).smul
    (continuousAt_const.clm_comp (q.cd_full s h.smooth).continuousAt)

lemma continuous_error : ContinuousOn (q.error s) (q.domain ε) :=
  fun _ hz => ((q.cd_tip s (H _ hz.1).smooth).continuousAt.clm_apply
    (continuousAt_snd.snd.clm_apply continuousAt_const)).continuousWithinAt

lemma bounds :
    ∀ᶠ C in atTop, q.Bounds s ε C := by
  have hd := q.compact_domain ε
  have hf := boundLip hd (fun z hz => q.cd_full s (H _ hz.1).smooth)
  have hr := boundLip hd (fun z hz => q.cd_tail s (H _ hz.1).smooth)
  have ht := boundLip hd (fun z hz => q.cd_time (H _ hz.1).smooth)
  have hs := bound hd (q.continuous_slope s H)
  have he := bound hd ((q.continuous_error s H).const_smul K.second⁻¹)
  filter_upwards [hf, hr, ht, q.clear_bound s H, hs, he] with _ f r t c a b
  exact ⟨f, r, t, c, a, b⟩

end Slot

/-! ### Passing the bounds back to legs of the song -/

structure Envelope (ε C : ℝ) : Prop where
  radius : 0 < ε
  large : K.second⁻¹ ≤ C
  accept : ∀ m ∈ closedBall K.m ε, K.Accept m
  bounds (q : K.Slot) (s) : q.Bounds s ε C

/-- Using just one frame path suffices here since we only want estimates on
operators, collinear rows, etc. (independent of pose path). -/
lemma envelope : ∃ ε C, K.Envelope ε C := by
  obtain ⟨_, _, h⟩ := K.has_frame
  obtain ⟨ε, hε, H⟩ := K.ready_ball h
  have he : ∀ᶠ C in atTop, ∀ (q : K.Slot) (s), q.Bounds s ε C :=
    eventually_all.mpr fun q => eventually_all.mpr fun s => q.bounds s H
  obtain ⟨C, hb, hc⟩ := (he.and (eventually_ge_atTop K.second⁻¹)).exists
  exact ⟨ε, C, hε, hc, fun m hm => (H m hm).accept, hb⟩

lemma domain {m ε} (hm : m ∈ closedBall K.m ε) (t e) :
    (m, K.weight t e) ∈ (K.slot t e).domain ε :=
  ⟨hm, K.weight_mem ..⟩

namespace Envelope
variable {K} {ε C : ℝ} (h : K.Envelope ε C)
include h

lemma center : K.m ∈ closedBall K.m ε := mem_closedBall_self h.radius.le

lemma coherent {m} (hm : m ∈ closedBall K.m ε) : K.plan.Coherent m K.T C where
  time_pos t e := (K.slot t e).time_pos (h.accept _ hm)
  full t e s := by
    rw [K.plan_full]
    exact (h.bounds (K.slot t e) s).full.size (z := (m, K.weight t e)) (K.domain hm t e)
  tail t e s := by
    rw [K.plan_tail]
    exact (h.bounds (K.slot t e) s).tail.size (z := (m, K.weight t e)) (K.domain hm t e)
  decomp := K.decomp m
  clear t e s := by
    rw [← K.station t, K.plan_R]
    exact (h.bounds (K.slot t e) s).clear (m, K.weight t e) (K.domain hm t e)
  transfer d _ hw := K.transfer (h.accept _ hm) hw
  tip d _ hw := K.tip (h.accept _ hm) hw

lemma periodic (e : Edge) (a s) :
    Blueprint.Clear K.m (K.plan.site (e.enc s)) s C
      (K.plan.periodic e.side a e.i s) := by
  let t : Tape r := fun _ _ => a
  let q := K.slot t e
  rw [← K.station t]
  change Blueprint.Clear _ _ _ _ (K.plan.periodic e.side (t e.side (e.i / K.T.K)) e.i s)
  rw [K.plan_periodic]
  exact (h.bounds q s).clear (K.m, q.half.limit) ⟨h.center, q.half.limit_mem⟩

lemma close (t e s) :
    dist (K.plan.R K.m t e s)
        (K.plan.periodic e.side (t e.side (e.i / K.T.K)) e.i s) ≤ C * K.rate ^ e.i := by
  rw [K.plan_R, K.plan_periodic, dist_eq_norm_sub, Slot.full_diff,
    K.weight_fst, norm_smul, Real.norm_of_nonneg (K.decay_pos _).le]
  let r := ‖(K.slot t e).error s (K.m, K.weight t e)‖
  have herr := (h.bounds (K.slot t e) s).error _ (K.domain h.center t e)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr K.second_pos).le] at herr
  calc
    K.decay e * r ≤ (K.second⁻¹ * K.rate ^ e.i) * r :=
      mul_le_mul_of_nonneg_right (K.decay_le _) (norm_nonneg _)
    _ = (K.second⁻¹ * r) * K.rate ^ e.i := mul_right_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right herr (pow_nonneg K.rate_pos.le _)

lemma slope (t e s) : ‖K.plan.slope K.m t e s‖ ≤ C := by
  rw [Blueprint.slope, K.plan_R, K.plan_full]
  exact (h.bounds (K.slot t e) s).slope (K.m, K.weight t e) (K.domain h.center t e)

lemma uniform : K.plan.Uniform K.m K.T C ε where
  coef := (inv_pos.mpr K.second_pos).trans_le h.large
  radius := h.radius
  decay e := ⟨(K.decay_pos e).le, (K.decay_le e).trans
    (mul_le_mul_of_nonneg_right h.large (pow_nonneg K.rate_pos.le _))⟩
  coherent := h.coherent
  lip_time hx hy t e :=
    (h.bounds (K.slot t e) .future).time.fst (K.domain hx t e) (K.domain hy t e)
  lip_full hx hy t e s :=
    (h.bounds (K.slot t e) s).full.fst (K.domain hx t e) (K.domain hy t e)
  lip_tail hx hy t e s :=
    (h.bounds (K.slot t e) s).tail.fst (K.domain hx t e) (K.domain hy t e)
  slope := h.slope
  close := h.close
  clear := h.periodic

end Envelope

public lemma valid_plan : K.plan.Valid K.m K.T K.σ where
  src := K.src
  dst := K.dst
  site := K.site_periodic
  periodic := K.periodic_eq
  rate := ⟨K.rate_pos, K.rate_lt⟩
  width := K.width
  uniform := by
    obtain ⟨ε, C, h⟩ := K.envelope
    exact ⟨C, ε, h.uniform⟩
  agree := K.agree
  slopes f := K.slopes (fun s _ => K.T.pal.start s) f
  frames := K.frames
  affine _ := K.affine _ _

end OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

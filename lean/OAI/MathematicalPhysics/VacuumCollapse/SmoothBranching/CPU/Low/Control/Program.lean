module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Watch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Calibration by tokens

Assemble the calibration equations: the nominal equation, and the
equations for the solo tokens in the deck. Show the rescaled
columns give a full rank system as tested by the sensors.

Most importantly, nominal printing only needs to use dark emissions
with the cost determined by their smallness in these equations. For
earlier sensor slots, the program comes with a discount; we can
read *much* further back in time without a loss that grows with
the delay, while still obtaining enough column rank at that scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.UPar

open Ultra Ultra.Budget Param Cal Weyl Gram
open scoped Matrix.Norms.Elementwise

section

/-! ## Equations -/

variable [Device] [Playback] [Tables]

/-- Token equation weight (relative to the nominal equation). -/
def marker : Hy (ℤ → ℝ) :=
  fun i => cal.h (cal.yearOfStack i) ^ (1 + 2*q0)

/-- Lane multiplier. -/
def laneWeight : Hy (ℤ → Lane → ℝ) :=
  fun i l => if l.2 = none then 1 else rebate i l / marker i

/-- Scaled column. -/
def column : Hy (ℤ → Lane → Score →ₗ[ℝ] WOp TT Unit) :=
  fun i l => laneWeight i l •
    ((LinearMap.fst ..).smulRight (send0 i l) +
      marker i • (send1 i l).comp ((LinearMap.fst ..).comp (bounce i)))

/-- Target contribution, including the desired return. -/
def target : Hy (ℤ → Score →ₗ[ℝ] EndW) :=
  fun i => (LinearMap.fst ..).smulRight (recv0 i) +
    marker i • ((recv1 i).comp (bounce i) +
      (LinearMap.mulLeft ℝ (recv0 i)).comp
        ((returnEcho (plate i) i).comp (LinearMap.snd ..)))

/-- Calibration problem. -/
def job : Hy (ℤ → Problem Tag) :=
  fun i => ⟨fun t l => column i l (solo i t), fun t => target i (solo i t)⟩

section
variable [UIdx] (i : ℤ) (l : Lane) (X : Score)

omit [Playback] [Tables] in
lemma marker_pos : 0 < marker i := Real.rpow_pos_of_pos (cal.h_pos _) _

lemma column_apply :
    column i l X = laneWeight i l •
      (X.1 • send0 i l + marker i • send1 i l (bounce i X).1) := rfl

lemma column_dark (g : l.2 ≠ none) :
    column i l X = laneWeight i l • (X.1 • send0 i l) +
      send1 i l (rebate i l • (bounce i X).1) := by
  rw [column_apply, laneWeight, ite_eq_right g, smul_add, smul_smul _ (marker i), map_smul,
    div_mul_cancel₀ _ (marker_pos i).ne']

lemma target_apply :
    target i X = X.1 • recv0 i +
      marker i • (recv1 i (bounce i X) + recv0 i * returnEcho (plate i) i X.2) := rfl

omit [Tables] in
lemma bounce_line :
    bounce i X = line (plate i) X.2 :=
  congrArg (wake _) (pass_direct ..).symm

end

variable [Scale] {i : Hy ℤ} {l : Hy Lane} {X : Hy Score}

omit [Playback] [Tables] in
lemma price_marker (hi : AliveStack i) : ExactCost (1 + 2*q0) (marker i) := by
  have e := hi.same_rpow (a := 1 + 2*q0) (by upar)
  exact ⟨.of_forall (marker_pos i), e.1.mono level_le_sub, e.2.mono level_le_sub⟩

omit [Tables] in
lemma price_lane (hi : AliveStack i) (l : Hy Lane) :
    Cost (tab i l - (1+2*q0)) (laneWeight i l) := by
  have := hi.ok.fact
  by_cases e : Ev (l.2 = none)
  · exact ((Cost.const 1).mono (by upar [tab_plain i e])).of_eq (e.mono fun e => ite_eq_left e)
  · exact ((price_rebate i l).div (price_marker hi)).cost.of_eq
      ((ev_not.mpr e).mono fun n => ite_eq_right n)

omit [Tables] in
lemma Balanced.cost_nom (h : Balanced i X) : Cost 0 X.1 :=
  .of_real_one (h.nominal.mono level_le_sub)

variable [DeviceOK] [RatesOk] [WakeOk] [Meter] [TablesOk]

lemma Balanced.price_target (h : Balanced i X) (hi : AliveStack i) :
    Pack boxIn (-5) (target i X) := by
  simp only [target_apply]
  have := hi.ok.fact
  have r := recv_base hi
  have pr : Pack boxIn (-3)
      (recv1 i (bounce i X) + recv0 i * returnEcho (plate i) i X.2) :=
    ((h.scouted hi).recv hi).relax.add (r.mul (h.returned hi)).relax
  exact (r.smul h.cost_nom).relax.add (pr.smul (price_marker hi).cost).mono

variable {U V : Hy (Matrix TT TT ℝ)}

lemma Balanced.column_depth (h : Balanced i X) (hi : AliveStack i)
    (hl : Ev (l ∈ active)) : Ev ((column i l X).depth ≤ boxIn) := by
  obtain ⟨_,_,_,_,_,tr⟩ := TablesOk.send hi
  have d : Ev (colDepth ≤ boxIn) := by upar
  filter_upwards [(tr _ hl).depth0, ((h.scouted hi).send hi hl).depth,d]
    with _ g₀ g₁ d
  rw [column_apply]
  exact ((WOp.depth_smul ..).trans (WOp.depth_add_le
    ((WOp.depth_smul ..).trans g₀) ((WOp.depth_smul ..).trans g₁))).trans d

lemma Balanced.column_error (h : Balanced i X) (hi : AliveStack i)
    (hl : Ev (l ∈ active)) (tr : Transmission i l U) :
    Cost (q0/2) (column i l X - report i l X • axis U l) := by
  have := hi.ok.fact
  have s := h.scouted hi
  by_cases e : Ev (l.2 = none)
  · refine Cost.of_eq (.add
      ((h.cost_nom.smul (.of_bound (tr.nom e))).mono (by upar))
      (((price_marker hi).cost.smul (s.send hi hl).cost).mono
        (by upar [tab_plain i e]))) ?_
    filter_upwards [e] with _ e
    rw [column_apply,report,ite_eq_left e,laneWeight,ite_eq_left e,one_smul,
      smul_sub, add_sub_right_comm]
  · have g := ev_not.mpr e
    refine Cost.of_eq (.add
      (((price_lane hi l).smul (h.cost_nom.smul (.of_bound (tr.dark g)))).mono
        (by upar [tab_nonneg hi hl]))
      ((Cost.of_bound (tr.sensor g (s.rebated hl (by upar)))).mono (by upar))) ?_
    filter_upwards [g] with _ g
    rw [column_dark i l X g,report,ite_eq_right g,add_sub_assoc]

/-! ## Axis detector

A scalar linear readout from the column. Using it instead of
`report` for the rank test ensures we never need any additional
linearity hypothesis on sensing.
-/

def entry (j : TT) : WOp TT Unit →ₗ[ℝ] ℝ where
  toFun X := X.coeff 0 j ()
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def detect (V : Matrix TT TT ℝ) (l : Lane) : WOp TT Unit →ₗ[ℝ] ℝ :=
  ∑ j, V l.a j • entry j

def pins : Hy (Matrix TT TT ℝ → ℤ → Tag → Lane → ℝ) :=
  fun V i t l => detect V l (column i l (solo i t))

section
omit [Device] [Playback] [Tables] [DeviceOK] [RatesOk] [WakeOk] [Meter] [TablesOk]

omit [Scale] in
lemma entry_axis (U : Matrix TT TT ℝ) (l : Lane) (j : TT) :
    entry j (axis U l) = U j l.a := by simp [axis,entry,WOp.coeff_C]

omit [Scale] in
lemma detect_axis {U V : Matrix TT TT ℝ} (e : V * U = 1) (l : Lane) :
    detect V l (axis U l) = 1 := by
  simp only [detect, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    entry_axis, ← Matrix.mul_apply, e, Matrix.one_apply_eq]

omit [Scale] in
lemma matrix_lim (h : Lim ‖U‖) (j k : Hy TT) : Lim (U j k) :=
  Budget.Bound.trans
    (.of_abs_le (.of_forall ((Matrix.norm_entry_le_entrywise_sup_norm U).trans
      (le_abs_self _)))) h

variable {a : Hy ℝ} {Y : Hy (WOp TT Unit)}

lemma cost_entry (h : Cost a Y) (j : Hy TT) : Cost a (entry j Y) := by
  apply h.of_norm_le
  refine .of_forall ?_
  intro
  change ‖Y.coeff 0 j ()‖ ≤ ‖Y‖
  exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (WOp.norm_coeff_le ..)

lemma cost_detect (hv : Lim ‖V‖) (h : Cost a Y) (l : Hy Lane) :
    Cost a (detect V l Y) := by
  simp only [detect,LinearMap.sum_apply, LinearMap.smul_apply,smul_eq_mul]
  exact .sum (.const _) fun j _ =>
    (Cost.of_real_one ((matrix_lim hv _ j).mono level_le_sub)).mul_left (cost_entry h j)

lemma cost_positive (h : Cost a Y) :
    Cost a (Y - WOp.C (Y.coeff 0)) := by
  refine h.sub (h.of_norm_le (.of_forall ?_))
  intro
  rw [WOp.norm_C]
  apply WOp.norm_coeff_le

lemma cost_positive_err {r : Hy ℝ} (h : Cost a (Y - r • axis U l)) :
    Cost a (Y - WOp.C (Y.coeff 0)) := by
  refine (cost_positive h).of_eq (.of_forall ?_)
  intro
  simp only [axis,WOp.coeff_sub,WOp.coeff_smul,WOp.coeff_C,ite_true,map_sub,map_smul,
    sub_sub_sub_cancel_right]

end

variable [MeterOk]

omit [MeterOk] in
lemma Balanced.detect_close (h : Balanced i X) (hi : AliveStack i)
    (hl : Ev (l ∈ active)) (tr : Transmission i l U)
    (hv : Lim ‖V‖) (inv : Ev (V * U = 1)) :
    Control.detect V l (column i l X) - report i l X ≺[level YY] 1 := by
  apply tiny_cost hi.ok (a := q0/2)
  apply Cost.real
  refine (cost_detect hv (h.column_error hi hl tr) l).of_eq ?_
  exact inv.mono fun e => by rw [map_sub,map_smul,detect_axis e,smul_eq_mul,mul_one]

omit [Scale] [DeviceOK] [RatesOk] [WakeOk] [Meter] [TablesOk] [MeterOk] in
lemma detect_mix [UIdx] (V : Matrix TT TT ℝ) (i : ℤ) (l : Lane) (x : Tag → ℝ) :
    detect V l (column i l (mix i x)) = Gram.mix deck (pins V i) x l := by
  simp [mix,pins,Gram.mix]

section
open scoped RealArith Ultra.Grow
variable (hi : AliveStack i) (hu : Lim ‖U‖) (hv : Lim ‖V‖)
    (inv : Ev (V * U = 1))
    (tr : ∀ l : Hy Lane, Ev (l ∈ active) → Transmission i l U)

include hi hu hv inv tr

lemma fan_rank :
    Onto (level YY) (deck ×ˢ Finset.univ) active (fan U Lane.a (pins V i)) := by
  refine fan_test ((std_deck'.map fun s => (s.card : ℝ)).level_bound)
    (matrix_lim hu) ⟨V,inv.mono mul_eq_one_comm.mp,matrix_lim hv⟩ ?_ ?_
  · intro t l ht hl
    have b := balanced_solo i ht
    have g := b.report_lim hi hl
    unfold Lim at g
    unfold pins
    ugrow [b.detect_close hi hl (tr l hl) hv inv,g]
  · intro j x hx test t ht
    have b := balanced_mix i x hx
    have g := b.detect hi (a := j) ?_ ht
    · have e : Ev (coord i t (mix i x) = x t) := ht.mono fun h =>
        by rw [coord_mix,ite_eq_left h]
      ugrow [g,e]
    · intro l hl e
      have u := test l hl e
      simp only [← detect_mix] at u
      ugrow [b.detect_close hi hl (tr l hl) hv inv,u]

lemma full_rank :
    Onto (level YY) (deck ×ˢ Finset.univ) active (job i).entries := by
  apply (fan_rank hi hu hv inv tr).perturb
  intro t l ht hl
  have b := balanced_solo i (ht.mono fun h => (Finset.mem_product.mp h).1)
  have g := cost_entry (b.column_error hi hl (tr l hl)) t.2
  simp only [map_sub,map_smul,entry_axis,smul_eq_mul] at g
  change entry t.2 (column i l (solo i t.1)) -
    U t.2 l.a * detect V l (column i l (solo i t.1)) ≺[level YY] 1
  have e : Ev (entry t.2 (column i l (solo i t.1)) -
      U t.2 l.a * detect V l (column i l (solo i t.1)) =
      (entry t.2 (column i l (solo i t.1)) - report i l (solo i t.1) * U t.2 l.a)
        - U t.2 l.a * (detect V l (column i l (solo i t.1)) - report i l (solo i t.1))) :=
    .of_forall (by intro; rarith)
  have m := matrix_lim hu t.2 l.a
  unfold Lim at m
  ugrow [tiny_cost hi.ok g.real,b.detect_close hi hl (tr l hl) hv inv,e,m]

end

lemma job_good (hi : AliveStack i) : Good deck (job i) := by
  obtain ⟨U,V,hu,hv,inv,tr⟩ := TablesOk.send hi
  exact {
    rank := full_rank hi hu hv inv tr
    depth _ _ ht hl := (balanced_solo i ht).column_depth hi hl
    positive _ l ht hl := cost_positive_err ((balanced_solo i ht).column_error hi hl (tr l hl))
    size _ ht := ((balanced_solo i ht).price_target hi).depth
    cost _ ht := ((balanced_solo i ht).price_target hi).cost }

/-! ## Printing -/

variable [Solver]

def raw : Hy (ℤ → Lane → WOp Unit TT) :=
  fun i => Solver.solve deck (job i)

/-- Player program: solve the equations and undo the lane scaling. -/
@[instance_reducible] def makeProgram : Program where
  row := fun i l => laneWeight i l • raw i l

attribute [local instance] makeProgram

section
omit [Scale] [DeviceOK] [RatesOk] [WakeOk] [Meter] [TablesOk] [MeterOk]

lemma row_apply [UIdx] (i : ℤ) (l : Lane) :
    row i l = laneWeight i l • raw i l := rfl

/-- Residual on a score. -/
def residual : Hy (ℤ → Score →ₗ[ℝ] EndW) :=
  fun i => (∑ l ∈ active, (rightMul (raw i l)).comp (column i l)) - target i

lemma residual_apply [UIdx] (i : ℤ) (X : Score) :
    residual i X =
      (∑ l ∈ active, column i l X * raw i l) - target i X := by
  simp [residual,LinearMap.sum_apply,rightMul_apply]

lemma residual_debt [UIdx] (i : ℤ) (X : Score) :
    residual i X = X.1 • nominalDebt i + marker i • defect i X.2 := by
  have e (l : Lane) : column i l X * raw i l =
      X.1 • (send0 i l * row i l) + marker i • (send1 i l (bounce i X).1 * row i l) := by
    rw [column_apply,WOp.smul_mul, ← WOp.mul_smul, ← row_apply, WOp.add_mul,
      WOp.smul_mul, WOp.smul_mul]
  simp only [residual_apply,target_apply,nominalDebt,defect_apply,debt_apply,e,bounce_line,
    Finset.sum_add_distrib, ← Finset.smul_sum, ← sub_add_eq_sub_sub, smul_sub,
    add_sub_add_comm]

end

variable [SolverOk]

lemma raw_solve (hi : AliveStack i) : Solves deck (job i) (raw i) :=
  SolverOk.solve hi.ok std_deck (job_good hi)

lemma residual_solo (hi : AliveStack i) (t : Hy Tag) (ht : Ev (t ∈ deck)) :
    Cost (10000*A) (residual i (solo i t)) := by
  simp only [residual_apply]
  exact (raw_solve hi).error t ht

lemma nominal_tuned (hi : AliveStack i) :
    Cost (1000*A) (nominalDebt i) := by
  have := hi.ok.fact
  have h := residual_solo hi none (.of_forall nominal_mem)
  simp only [residual_debt, solo, Option.elim, map_zero, one_smul, smul_zero, add_zero] at h
  exact h.mono (by upar)

lemma token_tuned (hi : AliveStack i) (x : Hy Cue)
    (g : Ev (InRange i (0,x))) (h : ∀ k : Hy ℤ, Cost 0 (x k)) :
    Cost (1000*A) (defect i x) := by
  have := hi.ok.fact
  have c (t : Hy Tag) (ht : Ev (t ∈ deck)) : Cost (-1) (coord i t (0,x)) := by
    rcases tag_cases t with e|⟨c,u,d,e⟩
    · exact .of_zero (e.mono fun e => by rw [e]; rfl)
    · have hd : Ev (some (c,u,d) ∈ deck) := filter_all _ => by rw [← ¡e]; exact ¡ht
      exact ((Cost.of_real (coord_crude hi (0,x) hd (h _))).mono (by upar)).of_eq
        (e.mono fun e => by rw [e])
  have v : Cost (-1 + 10000*A) (residual i (mix i (fun t => coord i t (0,x)))) := by
    simp only [mix,map_sum,map_smul]
    exact .sum std_deck' fun t ht => (c t ht).smul (residual_solo hi t ht)
  refine (((price_marker hi).inv.cost.smul v).mono (by upar)).of_eq ?_
  filter_upwards [g] with _ g
  rw [g.resume,residual_debt]
  simp only [zero_smul,zero_add, inv_smul_smul₀ (marker_pos i).ne']

omit [Scale] in
theorem makeTuned : Tuned where
  nominal := nominal_tuned
  tokens := token_tuned
  row_pack hi l hl := by
    have := hi.ok.fact
    have s := raw_solve hi
    have p : Pack _ _ _ := ⟨s.depth l hl,s.cost l hl⟩
    exact (p.smul (price_lane hi l)).mono (by upar)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Low.Control.makeProgram SmoothBranching.CPU.Low.Control.makeTuned

end

/-! ## Extending calibration

Adjust for a full pure echo across the whole tape. This echo satisfies
calibration by the Ward identity (pure response law); thus we can
subtract it to get rid of the last glint missing from the deck.
The remaining discrepancy after using the equations will then be
affordable on either side. This argument replaces separate
one-sided pure pulse calibrations.
-/

variable [Device] [Playback]

/-- Echo across all stacks. -/
def drift : Hy (Plate → ℝ → EndW → Cue) :=
  fun z s X k => echo z s (edge k) X

section

variable [UIdx] (z : Plate) (s : ℝ) (X : EndW)

lemma drift_travel (u : ℝ) :
    drift z s X = fun k => travel z u (edge k) (echo z s u X) :=
  (funext fun _ => travel_echo ..).symm

lemma pass_drift (p : ℤ) :
    pass z (drift z s X) p = echo z s (cal.time p) X :=
  pass_carried z p (WOp.glint invHalf X) s

lemma line_drift (u : ℝ) :
    line z (drift z s X) = shadow z u (echo z s u X) := by
  rw [drift_travel z s X u]
  exact congrArg (wake _) (funext fun p => pass_carried ..)

lemma return_drift (i : ℤ) :
    returnEcho z i (drift z s X) = echo z s (origin i) X :=
  echo_echo ..

end

variable [Scale] {i k p : Hy ℤ} {x y : Hy Cue} {a s : Hy ℝ} {z : Hy Plate} {X : Hy EndW}

lemma drift_silent [WakeOk] (hz : AlivePlate z) (s : Hy ℝ) (X : Hy EndW) :
    Ev ((line z (drift z s X)).1 = 0) := by
  filter_upwards [WakeOk.pure hz s (echo z s s X) (.of_forall (glint_echo ..))] with _ e
  rwa [line_drift z s X s]

omit [Scale] in
lemma drift_short (z : Hy Plate) (s : Hy ℝ) (X : Hy EndW) :
    Short (pass z (drift z s X)) := by
  refine short_pass z (fun k => ?_)
  have e : Ev ((drift z s X k).depth ≤ invHalf + 1) := depth_echo z s (edge k) X
  upar [e]

omit [Playback] in
lemma Funded.sub (hx : Funded a x) (hy : Funded a y) : Funded a (x-y) where
  pack k := (hx.pack k).sub (hy.pack k)
  alive {k} h := by
    by_cases e : Ev (x k = 0)
    · apply hy.alive
      filter_upwards [e,h] with _ e h g
      exact h (by rw [Pi.sub_apply, e,g,sub_self])
    · exact hx.alive (ev_not.mpr e)

omit [Playback] [Scale] in
lemma hi_mono [UIdx] : Monotone hi :=
  monotone_int_of_le_succ fun i => (hi_lo i).trans (lo_hi _)

omit [Playback] [Scale] in
lemma lo_mono [UIdx] : Monotone lo :=
  monotone_int_of_le_succ fun i => (lo_hi i).trans (hi_lo i)

variable [DeviceOK] [RatesOk]

/-- Against a full echo, a budgeted cue can have at most unit
growth rate to the future (and bounded cost loss in the past). -/
lemma versus_drift (hx : Funded 0 x) (hz : AlivePlate z) (hX : Cost 0 X)
    (e : Ev (a ≤ -1 ∧ a ≤ stamp z s - stamp z (cal.time p))) :
    Cost a (pass z (x - drift z s X) p) := by
  have := hz.ok.fact
  simp only [map_sub, Pi.sub_apply,pass_drift]
  exact ((hx.tape hz p).cost.mono (by upar [e])).sub (pack_echo hz hX (by upar [e])).cost

lemma fringe_left (hi : AliveStack i) (g : Ev (p ∈ pages k)) (l : Ev (k < first i)) :
    Ev (stamp (plate i) (cal.time p) ≤ stamp (plate i) (edge i) ∧
      3000 * (A:ℝ) ≤ bill i (cal.time p)) := by
  have hz := plate_alive hi
  have a : Ev (p < Low.hi (first i)) :=
    filter_all _ => (mem_pages.mp ¡g).2.trans_le (hi_mono (Int.add_one_le_iff.mpr ¡l))
  unfold bill
  upar [stamp_before_hi hz ((first_slot i).alive hi) a, first_stamp hz hi]

lemma fringe_right (hi : AliveStack i) (g : Ev (p ∈ pages k)) (r : Ev (i < k)) :
    Ev (stamp (plate i) (edge i) + 0.97 * stackUnit ≤ stamp (plate i) (cal.time p)) := by
  have hz := plate_alive hi
  have a : Ev (lo (i+1) ≤ p) :=
    filter_all _ => (lo_mono (Int.add_one_le_iff.mpr ¡r)).trans (mem_pages.mp ¡g).1
  upar [stamp_after_lo hz (succ_alive hi) a, stamp_succ hz hi]

lemma quiet_tail [WakeOk] (hi : AliveStack i) (hx : Funded 0 x) (hX : Cost 0 X)
    (g : ∀ k : Hy ℤ, Slot i k → Ev (x k = drift (plate i) (edge i) X k)) :
    Scouted i (1500*A) (line (plate i) (x - drift (plate i) (edge i) X)) := by
  refine scout_wake hi ?_ (a := 2000*A) ?_ (by upar)
  · simp only [map_sub]
    exact short_sub (hx.short _) (drift_short _ _ _)
  intro p
  by_cases e : Ev (pass (plate i) (x - drift (plate i) (edge i) X) p = 0)
  · exact .inl (.of_zero e)
  obtain ⟨k,m,d⟩ := pass_witness (ev_not.mpr e)
  by_cases l : Ev (first i ≤ k)
  · have r : Ev (i < k) := by
      by_contra h
      have t : Slot i k :=
        slot_iff.mpr ⟨l, (ev_not.mpr h).mono le_of_not_gt⟩
      exact (ev_not.mp d) ((g k t).mono sub_eq_zero.mpr)
    right
    apply versus_drift hx (plate_alive hi) hX
    upar [fringe_right hi m r]
  · left
    apply versus_drift hx (plate_alive hi) hX
    upar [fringe_left hi m ((ev_not.mpr l).mono lt_of_not_ge)]

/-- Apart from a global echo, a cue here is just a deck cue. -/
lemma strip_echo (hi : AliveStack i) (hx : Funded 0 x) :
    ∃ y : Hy Cue, Funded 0 y ∧ Ev (InRange i (0,y)) ∧
      (∀ k : Hy ℤ, Slot i k →
        Ev ((x-y) k = drift (plate i) (edge i) (x i) k)) := by
  let y : Hy Cue := fun k =>
    if k ∈ scope i then x k - drift (plate i) (edge i) (x i) k else 0
  have po : Funded 0 y := by
    constructor
    · intro k
      by_cases e : Ev (k ∈ scope i)
      · have g := stamp_edge_le (plate_alive hi) (Slot.hi e)
        have p : Pack (invHalf+1) 0 (drift (plate i) (edge i) (x i) k) :=
          pack_echo (plate_alive hi) (hx.pack i).cost (by upar [g])
        exact ((hx.pack k).sub p.wider).of_eq (e.mono fun e => ite_eq_left e)
      · exact .of_zero ((ev_not.mpr e).mono fun e => ite_eq_right e)
    · intro k g
      exact Slot.alive (g.mono fun n => of_not_not (fun h => n (ite_eq_right h))) hi
  refine ⟨y,po,?_,fun k e => ?_⟩
  · have d : Ev (∀ k, (y k).depth ≤ rowDepth) := ev_forall.mpr fun k => (po.pack k).depth
    filter_upwards [d,self_slot i] with _ d e
    refine inRange i (fun k g => ite_eq_right g) d ?_
    simp [y,e,drift,WOp.glint_glint]
  · filter_upwards [e] with _ e
    rw [Pi.sub_apply]
    simp [y,e]

variable [WakeOk] [Program] [Tables] [Meter] [TablesOk]

lemma echo_calibration (hi : AliveStack i) (h : Cost 0 X) :
    Cost (1000*A) (defect i (drift (plate i) (edge i) X)) := by
  let Z : Hy EndW := echo (plate i) (edge i) (origin i) X
  have hz := plate_alive hi
  have g : Glint Z := .of_forall (glint_echo ..)
  have b : Cost (-10) Z :=
    (pack_echo hz h (by upar [stamp_flight hz hi, stamp_write hz hi])).cost
  refine (Cost.of_bound ((TablesOk.recv hi).pure g b)).neg.of_eq ?_
  filter_upwards [drift_silent hz (edge i) X] with _ e
  rw [defect_apply,debt_apply,e,return_drift,line_drift (plate i) _ _ (origin i)]
  change _ - recv1 i (shadow (plate i) (origin i) Z) - recv0 i * Z = _
  simp [plate,sub_eq_add_neg,add_comm]

variable [Tuned]

lemma tail_calibration (hi : AliveStack i) (hx : Funded 0 x) (hX : Cost 0 X)
    (g : ∀ k : Hy ℤ, Slot i k → Ev (x k = drift (plate i) (edge i) X k)) :
    Cost (1000*A) (defect i x) := by
  have := hi.ok.fact
  apply (echo_calibration hi hX).of_diff
  simp only [← map_sub]
  simp only [defect_apply]
  refine (((quiet_tail hi hx hX g).debt hi).cost.mono (by upar)).of_eq ?_
  filter_upwards [g (parent i) (parent_slot i)] with _ e
  rw [returnEcho_apply, Pi.sub_apply, e, sub_self, map_zero,mul_zero,sub_zero]

lemma Funded.calibrate (h : Funded 0 x) (hi : AliveStack i) :
    Cost (1000*A) (defect i x) := by
  obtain ⟨y,p,r,g⟩ := strip_echo hi h
  apply (Tuned.tokens hi y r (fun k => (p.pack k).cost)).of_diff
  simp only [← map_sub]
  exact tail_calibration hi (h.sub p) (h.pack i).cost g

/-- Calibration at the anchor station. -/
lemma Funded.anchor (h : Funded 1 x) (hi : AliveStack i)
    (hz : AlivePlate z) (e : Ev (cal.Adj z (plate i))) :
    Cost (900*A) (debt i (line z x) - recv0 i * returnEcho z i x) := by
  have := hi.ok.fact
  have ho := plate_alive hi
  have h0 := h.mono (b := 0) (by upar)
  have g := h0.calibrate hi
  simp only [defect_apply] at g
  have close : Scouted i (1000*A) (line z x - line (plate i) x) :=
    scout_uniform hi fun _ n => (h.agree hz ho e (n.alive (start_alive hi))).lower
  refine Cost.tri ?_ ((g.mono (by upar)).tri ?_)
  · simp only [← map_sub]
    exact (close.debt hi).cost.mono (by upar)
  · apply Cost.symm
    simp only [← mul_sub]
    exact ((recv_base hi).mul (h0.return_close hz ho e hi (a := 1000*A))).cost.mono (by upar)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

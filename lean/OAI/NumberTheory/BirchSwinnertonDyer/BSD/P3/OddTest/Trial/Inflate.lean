module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Road
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti.Prophecy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}


namespace Trial

open Wide

variable (T : Trial C) (i : T.I) (e : T.E)

/-- Inflation place at two. -/
abbrev atTwo : Place ℚ := .finite twoPrime

lemma atTwo_mem : atTwo ∈ T.region := T.two

abbrev seat := T.D.ribbon (dot i)
abbrev bed := T.D.ribbon e.a.val

lemma seat_valid : (T.seat i).Valid C := T.D.valid (T.vx_valid i)

lemma bed_valid : (T.bed e).Valid C := T.D.valid e.a.valid

lemma leaves : (T.bed e).leaves = {e.lf.val} := by
  change e.a.val.face.erase e.a.val.root = _
  rw [e.face,e.root,Finset.erase_insert]
  exact Finset.mem_singleton.not.mpr (different e.ne)

/-- Inflate at the leaf by one plus its mass. -/
def reset (x : ℝ) := (T.bed e).width x + if x = e.lf.val then 1 + e.u.mass else 0

lemma le_reset : (T.bed e).width ≤ T.reset e :=
  fun _ => le_add_of_nonneg_right (by split <;> linarith [e.u.mass_nonneg])

lemma reset_off (x : ℝ) (h : x ∉ (T.bed e).leaves) : T.reset e x = (T.bed e).width x := by
  rw [leaves,Finset.mem_singleton] at h
  simp [reset,h]

abbrev stage := (T.bed e).reset atTwo (T.reset e)

lemma base_le : (T.bed e).base ≤ (T.stage e).base :=
  (T.bed e).le_reset _ (T.le_reset e)

lemma stage_valid : (T.stage e).Valid C :=
  (T.bed_valid e).reset _ _ (fun x hx =>
    T.reset_off e x fun h => hx ((T.bed e).mem_leaves.mp h).1)

lemma stage_root : (T.stage e).base (T.stage e).star.root = C.R.ref :=
  (T.bed e).reset_of_eq _ _ (T.reset_off e _ fun h => ((T.bed e).mem_leaves.mp h).2 rfl)

lemma stage_fat : (T.stage e).Fat := by
  intro x h
  have := Finset.mem_singleton.mp ((T.leaves e) ▸ (show x ∈ (T.bed e).leaves from h))
  subst x
  rw [stage,Ribbon.width_reset,reset,ite_eq_left rfl]
  change e.u.mass < C.R.ref.width + _
  rw [C.R.width_ref]
  linarith [C.R.b_pos]

abbrev inlay := Betti.star (T.bed e) e.c
abbrev term := Betti.star (T.stage e) e.c

lemma inflate : Ribbon.Reset (T.inlay e) (T.term e) atTwo :=
  .reset _ _ _ (T.reset_off e)

lemma inlay_valid : (T.inlay e).Valid C := (T.bed_valid e).tag _

lemma term_valid : (T.term e).Valid C := (T.stage_valid e).tag _

abbrev sys := (T.term e).wide C

abbrev toll (_T : Trial C) (e : _T.E) := e.u.shiftFee arch

abbrev scale := 3 * Real.log 2 + T.P.K.badBound

lemma scale_nonneg : 0 ≤ T.scale :=
  add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) T.P.K.badBound_nonneg

structure Budget where
  pole : Pole (Place ℚ)
  supported : Supported T.region pole
  fit : Betti.Fit C (T.stage e) e.c pole
  arch_nonneg : 0 ≤ pole arch
  rate : ∀ v ∈ T.region, v ≠ arch → pole v = e.u.height * T.scale

  low : Pole (Place ℚ)
  bump : Bump arch low pole
  below : (T.sys e).Low low

theorem hasBudget : Nonempty (T.Budget e) := by
  classical
  have f : T.region.Finite := Set.finite_coe_iff.mp (show Finite (Common.SPlace ℚ T.S) from inferInstance)
  let a : Pole (Place ℚ) := Finsupp.ofSupportFinite
    (fun v => if v ∈ T.region then e.u.height * T.scale else 0)
    (f.subset fun v h => by_contra fun n => h (ite_eq_right n))
  let d := max 0 ((T.sys e).ceil + (T.stage e).bonus - deg a + a arch)
  let b := a.update arch d
  obtain ⟨l,low,bump⟩ := (T.sys e).lower b arch
  refine ⟨⟨b,fun v hv => ?_,⟨T.stage_valid e,T.stage_root e,T.stage_fat e,?_⟩,
    ?_,fun v hv ne => ?_,l,bump,low⟩⟩
  · have ne : v ≠ arch := by rintro rfl; exact hv T.arch_mem
    exact (update_of_ne _ _ ne).trans (ite_eq_right hv)
  · change (T.sys e).ceil + _ ≤ _
    rw [deg_update]
    have h : _ ≤ d := le_max_right ..
    linarith
  · exact (update_self_apply a arch d).symm ▸ (le_max_left ..)
  · exact (update_of_ne _ _ ne).trans (ite_eq_left hv)

def budget : T.Budget e := (T.hasBudget e).some

abbrev pole := (T.budget e).pole

abbrev detect : ℝ := -((T.budget e).low arch)

lemma budget_high : (T.sys e).High (T.pole e) := (T.budget e).fit.high

lemma pole_nonneg (v) (hv : v ∈ T.region) : 0 ≤ T.pole e v := by
  rcases eq_or_ne v arch with rfl | h
  · exact (T.budget e).arch_nonneg
  rw [(T.budget e).rate v hv h]
  exact mul_nonneg e.valid.height_nonneg T.scale_nonneg

/-! ## Finite stages and propagation estimates -/

open Real Filter

open Classical in
def α := if T.Fast e then (1 : ℝ) else min 1 (exp e.u.lo) / 3

lemma α_fast (h : T.Fast e) : T.α e = 1 := ite_eq_left h

lemma α_le : T.α e ≤ 1 := by
  unfold α; split
  · exact le_rfl
  · linarith [min_le_left 1 (exp e.u.lo)]

lemma α_pos : 0 < T.α e := by unfold α; split <;> positivity

lemma reaches_eventually : ∀ᶠ d in atTop,
    T.detect e ≤ T.α e * d ∧ 2 * (T.α e * d) ≤ (T.toll e).edge d := by
  have h : 0 < exp e.u.lo - 2 * T.α e := by
    unfold α; split
    · rename_i he
      linarith [he.2]
    · linarith [min_le_right 1 (exp e.u.lo), exp_pos e.u.lo]
  refine ((tendsto_id.const_mul_atTop (T.α_pos e)).eventually (eventually_ge_atTop _)).and ?_
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_id.const_mul_atTop h).eventually (eventually_ge_atTop (e.u.overhead arch))]
    with d pos hi
  change _ ≤ _ * d at hi
  change _ ≤ -(e.u.shiftFee arch (-d))
  linarith [e.u.shiftFee_nonpos_le arch (neg_nonpos.mpr pos)]

namespace Round

variable {T} (R : T.Round)

abbrev Index := ↥R.list

def Ready (d : ℝ) : Prop :=
  C.R.b ≤ d ∧ ∀ e : R.Index,
    T.detect e ≤ T.α e * d ∧ 2 * (T.α e * d) ≤ (T.toll e).edge d

lemma startExists : ∃ k : ℕ, ∀ n, R.Ready (2 ^ (k + n)) := by
  have h : ∀ᶠ d in atTop, R.Ready d :=
    (eventually_ge_atTop _).and (eventually_all.mpr fun e => T.reaches_eventually e)
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually h)
  exact ⟨k,fun n => hk _ (Nat.le_add_right ..)⟩

def stop (n : ℕ) : ℝ := 2 ^ (R.startExists.choose + n)

lemma stop_mono : Monotone R.stop := fun _ _ h =>
  pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left h _)

lemma stop_nonneg (n) : 0 ≤ R.stop n := by unfold stop; positivity

lemma stop_ready (n) : R.Ready (R.stop n) := R.startExists.choose_spec n

lemma stop_lim : Tendsto R.stop atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
    (show Tendsto (fun n => R.startExists.choose + n) atTop atTop from
      tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id)

abbrev script : Script T.I R.Index where
  start := C.R.b
  head e := - (T.pole e arch)
  detect e := T.detect e
  root e := e.val.rt
  leaf e := e.val.lf
  toll e := T.toll e
  head_root e := (neg_nonpos.mpr (T.budget e).arch_nonneg).trans C.R.b_pos.le
  head_leaf e := (neg_nonpos.mpr (T.budget e).arch_nonneg).trans
    (neg_nonneg.mpr (Spoke.shiftFee_nonpos _ _ (neg_nonpos.mpr C.R.b_pos.le)))
  fast := {e | T.Fast e}
  cover i := by
    obtain ⟨e,h,rt,f⟩ := R.fast i
    exact ⟨⟨e,h⟩,f,rt⟩
  stop := R.stop
  stop_mono := R.stop_mono
  stop_high k := (R.stop_lim.eventually (eventually_ge_atTop k)).exists
  range e n := T.α e * R.stop n
  range_mono e _ _ h := mul_le_mul_of_nonneg_left (R.stop_mono h) (T.α_pos _).le
  range_high e k := ((R.stop_lim.const_mul_atTop (T.α_pos e)).eventually (eventually_ge_atTop k)).exists
  reaches e n := ((R.stop_ready n).2 e).1
  range_le e n := mul_le_of_le_one_left (R.stop_nonneg n) (T.α_le e)
  range_edge e n := by
    apply le_trans _ ((R.stop_ready n).2 e).2
    exact le_mul_of_one_le_left (mul_nonneg (T.α_pos e).le (R.stop_nonneg n)) (by norm_num)
  range_fast {e} h n := by rw [T.α_fast e h,one_mul]
  stop_quick {e} h n := by
    have d := ((R.stop_ready n).2 e).2
    rw [T.α_fast e h,one_mul] at d
    rw [stop,← Nat.add_assoc,pow_succ,mul_comm]
    exact d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Round

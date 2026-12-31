module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Low row execution (Cl)

At a print (printing the rows for a given writing stack),
run calibration on the given date information. This includes
setting up scores, computing table columns on their playback
(using single-kick queries), calling the low Gram solver. Also
provides supporting calendar and flight computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

noncomputable section

section
open scoped FilterAll Ultra.UPar

open Ultra Ultra.Budget Param Cal Weyl Gram Feas
open scoped Matrix.Norms.Elementwise

local notation "P" => plan Precision.low

/-! ## Calendar -/

section
variable [Session] {W : Work} {i k p : Var ℤ}

abbrev Delta (W : Work) (a b : Var ℝ) := Comp P W (a - b)

lemma Delta.symm {a b : Var ℝ} (h : Delta W a b) : Delta W b a :=
  h.neg.congr (.of_all (neg_sub ..))

lemma Delta.trans {a b c : Var ℝ} (h : Delta W a b) (g : Delta W b c) : Delta W a c :=
  (h.add g).congr (.of_all (sub_add_sub_cancel ..))

lemma cycle_flag {s : Var ℝ} (h : Delta W i s) (g : Delta W k s) :
    Feas.Flag P W (i < k) :=
  ((h.trans g.symm).zsub_exact.lt .zero).congr (.of_all (sub_neg.trans Int.cast_lt))

/-- A computable stack in the token search range (or as far in
the future). -/
structure Located (W : Work) (i k : Var ℤ) : Prop where
  delta : Delta W k i
  short : Here W (i - laneN ≤ k ∧ k ≤ i + laneN)

lemma Located.mono (h : Located W i k) {U} (e : U ⊒[model] W) : Located U i k :=
  ⟨h.delta.mono e, h.short.mono e⟩

lemma locate_dest : Located W i (dest i) := by
  have d : Ev (m ≤ laneN) := by upar
  have s : Std TicketLvl m := by upar
  exact ⟨(Comp.nat_std s).congr (here_all by simp [dest]), here_all by
    have := (¡d)
    unfold dest
    omega⟩

variable [Device] [DeviceOK]

section
variable [PeriodExec]

omit [DeviceOK] in
lemma cycle_to_time (h : Delta W p (cal.write i)) : Delta W (cal.time p) (start i) :=
  (h.mul PeriodExec.period).congr (.of_all (sub_mul ..))

lemma time_to_cycle (h : Delta W (cal.time p) (start i)) : Delta W p (cal.write i) :=
  (h.div PeriodExec.period fun _ =>
    ((same_left std_cal_P (.of_forall cal.P_pos) 1).2.trans
      (.of_ev_eq (.of_forall (mul_one _)))).mono
        (level_le_sub.trans Precision.low.sub_le)).congr
    (.of_all ((congrArg (· / cal.P) (sub_mul ..).symm).trans
      (mul_div_cancel_right₀ _ cal.P_pos.ne')))

lemma to_edge (h : PrintHere W i) : Delta W (edge i) (start i) :=
  cycle_to_time (.symm h.write)

end

omit [Session] [DeviceOK] in
lemma macro_le [UIdx] {i j : ℤ} (h : j ≤ i + cal.macroStacks) :
    cal.macroOfStack j ≤ cal.macroOfStack i + 1 := by
  refine (cal.macroOfStack_monotone h).trans ?_
  simp [Calendar.macroOfStack, Int.add_ediv_of_dvd_right]
  exact (Int.ediv_self (Int.natCast_pos.mpr cal.macroStacks_pos).ne').le

structure Keys (W : Work) (i k : Var ℤ) : Prop where
  edge : Delta W (edge k) (start i)
  next : Delta W (Low.edge (k+1)) (start i)
  lo : Delta W (lo k) (cal.write i)
  hi : Delta W (hi k) (cal.write i)
  lo' : Delta W (Low.lo (k+1)) (cal.write i)
  hi' : Delta W (Low.hi (k+1)) (cal.write i)

lemma Located.neighbor (h : Located W i k) (g : PrintHere W i)
    {j : Var ℤ} (d : Delta W j k) (e : Here W (k - 1 ≤ j ∧ j ≤ k + 1)) :
    Delta W (cal.stackCycle j) (cal.write i) ∧ Comp P W (E := ℝ) (fringes j) := by
  have q : Ev (laneN + 1 ≤ groups * m) := by upar
  have s : Here W (|cal.macroOfStack j - cal.macroOfStack i| ≤ 1) :=
    here_all by
      have m : laneN + 1 ≤ cal.macroStacks := (¡q)
      have := (¿h.short)
      have := (¿e)
      dsimp only at *
      have := macro_le (i := i) (j := j) (by omega)
      have := macro_le (i := j) (j := i) (by omega)
      exact abs_le.mpr (by omega)
  have dj := d.trans h.delta
  have y := (g.plate_stack s dj).year
  refine ⟨Delta.trans (g.stack_delta s dj) (.symm g.write),
    y.stackCycles.smaller_nat (y.safe_stackCycles.nsqrt.div (.const 2)).run ?_⟩
  exact .of_all ((Nat.div_le_self ..).trans (Nat.sqrt_le_self _))

section
variable [PeriodExec]

lemma Located.keys (h : Located W i k) (g : PrintHere W i) : Keys W i k := by
  obtain ⟨_, b⟩ := h.neighbor g (j := k - 1)
    (Comp.one.neg.congr (here_all by dsimp only; push_cast; ring)) (here_all by omega)
  obtain ⟨x, y⟩ := h.neighbor g (j := k)
    (Comp.zero.congr (here_all (sub_self _).symm)) (here_all by omega)
  obtain ⟨f, v⟩ := h.neighbor g (j := k + 1)
    (Comp.one.congr (here_all by simp)) (here_all by omega)
  refine ⟨cycle_to_time x, cycle_to_time f, (x.sub b).congr ?_, (x.add y).congr ?_,
    (f.sub y).congr ?_, (f.add v).congr ?_⟩ <;>
    exact .of_all (by intro _ _; simp [lo, hi]; ring)

lemma to_origin (g : PrintHere W i) : Delta W (origin i) (start i) :=
  (locate_dest.keys g).edge

lemma dates_run (h : PrintHere W i) : DatesReady W i := by
  have f := locate_dest.keys h
  refine ⟨to_edge h, cycle_to_time (.trans ?_ (.symm h.write)), f.edge,
    fun l e => cycle_to_time (h.readBeg (std_lane e)), f.lo, f.hi'⟩
  have c : Comp P W (E := ℝ) 3 := Comp.ofNat
  exact ((c.mul (Comp.nat_std (std_cal_r.mono YY_le_TicketLvl))).mul
    h.year.slip).congr (here_all by simp [Calendar.check])

end

/-! ## Price of transportation at low precision -/

omit [Device] [DeviceOK] in
lemma Located.diff (h : Located W i k) [Point] (a : Active W) :
    Ev (-(laneN : ℝ) ≤ (k:ℝ)-i ∧ (k:ℝ)-i ≤ laneN) := by
  filter_upwards [h.short.ev a] with _ e
  exact_mod_cast (show -(laneN:ℤ) ≤ k-i ∧ k-i ≤ laneN by omega)

omit [Device] [DeviceOK] in
lemma Located.lim (h : Located W i k) [Point] (a : Active W) :
    Lim ((k:ℝ)-i) :=
  sandwich (Std.level_bound (by upar)) (Std.level_bound (by upar)) (h.diff a)

lemma Located.alive (h : Located W i k) (g : PrintHere W i) [Point] (a : Active W) :
    AliveStack k :=
  shift_alive (g.alive a) (h.lim a)

variable [Playback] [RatesOk]

lemma Located.stamp_diff (h : Located W i k) (g : PrintHere W i)
    [Point] (a : Active W) :
    Ev (-(laneN : ℝ) ≤ stamp (plate i) (edge k) - stamp (plate i) (edge i) ∧
        stamp (plate i) (edge k) - stamp (plate i) (edge i) ≤ laneN) := by
  have hz := plate_alive (g.alive a)
  have e := stamp_small hz (shift_gap (g.alive a) (h.lim a))
  simp only [stamp_sub, stamp_mul] at e
  have pos : Ev (0 ≤ stamp (plate i) stackSpan) := by upar [stamp_span hz]
  obtain ⟨c, d⟩ := ev_and.mp (h.diff a)
  upar [stamp_span hz, cross c pos, cross d pos, e]

omit [DeviceOK] in
lemma exp_moderate [Point] {z : Hy Plate} (hz : AlivePlate z) {d : Hy ℝ}
    (h : Ev (-2 * laneN ≤ stamp z d ∧ stamp z d ≤ 2 * laneN)) :
    Real.exp ‖d • (rates z).speed‖ ≲[(plan .low).poly] 1 := by
  refine Precision.low.moderate_iff.mpr ⟨-2 * laneN, by upar, ?_⟩
  have e : Ev (stamp z |d| ≤ 2 * laneN) := by
    filter_upwards [h] with _ h
    rcases abs_choice d with r | r
    · rw [r]; exact h.2
    rw [r, ← neg_one_mul, stamp_mul, neg_one_mul, neg_le]
    simpa using h.1
  refine Bound.trans (.of_le (.of_forall (Real.exp_pos _).le) ?_)
    (hz.ok.rpow_le (a := -stamp z |d|) (by upar [e]))
  filter_upwards [stamp_exp hz.ok z |d|, RatesOk.valid hz] with _ g v
  rw [← g, Real.exp_le_exp, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg v.κ_pos.le).mpr fun i => ?_)
    (abs_nonneg _)
  rw [Real.norm_of_nonneg (v.speed_pos i).le, ← v.κ_mul_weight]
  exact mul_le_of_le_one_right v.κ_pos.le (v.weight_le_one i)

variable [RatesExec] [PeriodExec]

section
variable (h : Located W i k) (g : PrintHere W i)
    (d : Delta W p (cal.write i)) (hp : Here W (p ∈ pages k))
include h g d hp

lemma page_move {Z : Var EndW} (hx : CompW P W Z) :
    CompW P W ((rates (plate i)).move (cal.time p - edge k) Z) := by
  refine hx.move (RatesExec.run g.plate)
    ((cycle_to_time d).trans (h.keys g).edge.symm) fun a => ?_
  have hz := plate_alive (g.alive a)
  have hk := h.alive g a
  refine exp_moderate hz ?_
  simp only [stamp_sub]
  upar [stamp_pages hz hk (hp.ev a), stamp_succ hz hk]

lemma page_assign : CompW P W (assign (plate i) k p) := by
  have K := h.keys g
  have s : Std ReaderLvl shiftOrder := by upar
  have hw : CompW P W notch := .letter (s.map (fun n => Mono.long n))
  refine CompW.sub (.ite (cycle_flag d K.lo) .zero
    (.ite (cycle_flag d K.hi) (page_move h g d hp hw) .one))
    (.ite (cycle_flag d K.lo') .zero (.ite (cycle_flag d K.hi')
      (hw.move (RatesExec.run g.plate) ((cycle_to_time d).trans K.next.symm) (fun a => ?_))
      .one))
  have hz := plate_alive (g.alive a)
  have hk := h.alive g a
  refine exp_moderate hz ?_
  simp only [stamp_sub]
  upar [stamp_pages hz hk (hp.ev a), stamp_succ hz hk]

end

end

/-! ## Tokens -/

section
open scoped Ultra.Grow
variable [Session] {W : Work} {i k p : Var ℤ}

lemma eq_flag (h : Delta W k i) : Feas.Flag P W (k = i) :=
  (h.zsub_exact.eq .zero).congr (.of_all (sub_eq_zero.trans Int.cast_inj))

lemma inv_giant {n : Hy ℕ} (s : Std TicketLvl n) (h : Ev (1 ≤ n)) :
    Comp P W ((n : ℝ)⁻¹) :=
  (Comp.nat_std s).inv (fun _ =>
    .of_le (.of_forall zero_le_one) (h.mono fun h => by exact_mod_cast h))

lemma tail : Comp P W tailRate :=
  inv_giant (by upar) (by upar)

lemma locate {c : Hy ℤ} (h : Ev (0 ≤ c ∧ c ≤ laneN))
    (e : Here W (k = i - c)) : Located W i k := by
  have n : Std TicketLvl laneN := by upar
  have s : Std TicketLvl c :=
    .of_mem_finite (n.map (fun n => Set.Icc (0:ℤ) n)) (.of_forall (Set.finite_Icc ..)) h
  exact ⟨(Comp.int_std s).neg.congr (here_all by
    dsimp only; rw [¿e]; simp), here_all by have := (¿e); have := (¡h); omega⟩

lemma locate_point {l : Hy Lane} (e : Ev (l ∈ active)) : Located W i (point i l) :=
  locate (e.mono fun h => ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (offset_lane h)⟩)
    (.of_all rfl)

variable [Device] {b : Hy Bool} {s : Hy ℕ}

lemma locate_parent (g : WriteHere W i b s) : Located W i (parent i) := by
  have a : Ev (m ≤ laneN) := by upar
  refine locate (c := s % (m : ℤ)) (a.mono fun h =>
    ⟨Int.emod_nonneg _ m_int_pos.ne', (Int.emod_lt_of_pos _ m_int_pos).le.trans
      (Int.ofNat_le.mpr h)⟩) ?_
  exact here_all by
    dsimp only
    rw [← ¿g.slot, Int.toNat_of_nonneg (Int.emod_nonneg _
      (Int.natCast_pos.mpr cal.macroStacks_pos).ne'), Int.emod_emod_of_dvd, parent]
    change _ ∣ ((groups*m : ℕ) : ℤ)
    rw [Nat.cast_mul]
    exact dvd_mul_left ..

lemma marker_size (g : PrintHere W i) [Point] (a : Active W) :
    marker i ≐[(P).poly] 1 := by
  ugrow [(price_marker (g.alive a)).same, Precision.low.sub_le,
    Precision.low.hh_rpow (a := 1+2*q0) (by upar)]

variable [DeviceOK]

lemma marker_run (g : PrintHere W i) : Comp P W (marker i) := by
  have q : Comp P W q0 := inv_giant (by upar) (by upar)
  refine g.year.wavelength.rpow (.add .one (.mul .ofNat q))
    (.of_all (cal.h_pos _)) (fun a => ?_) (fun a => (marker_size g a).1)
  ugrow [(g.alive a).2.2, level_le_sub, Precision.low.sub_le, Precision.low.hh_same]

variable [Playback] [RatesOk]

lemma discount_size (g : PrintHere W i) (h : Located W i k)
    [Point] (a : Active W) :
    discount i (edge k) ≐[(P).poly] 1 := by
  have s := Precision.low.sub_le
  have e := discount_eq session_ok i (edge k)
  have d := h.stamp_diff g a
  constructor
  · refine Bound.trans (.of_ev_eq e) (.trans ((session_ok.rpow_le ?_).mono s)
      (Precision.low.hh_rpow (a := -(laneN : ℝ)) (by upar)).1)
    unfold bill; upar [d]
  · refine (Precision.low.hh_rpow (a := laneN) (by upar)).2.trans
      (((session_ok.rpow_le ?_).mono s).trans (.of_ev_eq (e.mono Eq.symm)))
    unfold bill; upar [d]

variable [RatesExec] [PeriodExec]

lemma discount_run (g : PrintHere W i) (h : Located W i k) :
    Comp P W (discount i (edge k)) :=
  ((tail.mul (RatesExec.run g.plate).κ).mul
    ((h.keys g).edge.trans (to_edge g).symm)).exp (fun a => (discount_size g h a).1)

lemma lane_run (g : PrintHere W i) {l : Hy Lane} (e : Ev (l ∈ active)) :
    Comp P W (laneWeight i l) := by
  by_cases b : Ev (l.2 = none)
  · exact Comp.one.congr (here_all (ite_eq_left ¡b).symm)
  · exact ((discount_run g (locate_point e)).div (marker_run g) fun a =>
      (marker_size g a).2).congr (here_all (ite_eq_right ¡(ev_not.mpr b)).symm)

lemma amp_run (g : PrintHere W i) (h : Located W i k) {u : Hy Mono}
    (s : Std ReaderLvl u) : Comp P W (amp i k u) := by
  have r := RatesExec.run g.plate
  have n : Comp P W (net i u) :=
    tail.sub ((r.weight_rate (fun a => ((pace_same (g.plate.alive a)).2.mono
      (level_le_sub.trans Precision.low.sub_le)))).gain (s.mono (P).early.le))
  have j := h.keys g
  have x : Comp P W (rise i k u) :=
    .ite (eq_flag h.delta) .zero (.max .zero ((n.mul r.κ).mul (j.next.trans j.edge.symm)))
  refine (x.neg.exp ?_).div (discount_run g h) fun a => (discount_size g h a).2
  exact fun _ => .of_le (.of_forall (Real.exp_pos _).le)
    (.of_forall (by intro; unfold rise; split <;> simp))

structure Token (W : Work) (i k : Var ℤ) (X : Var Score) : Prop where
  loc : Located W i k
  nom : Comp P W X.1
  word : CompW P W (X.2 k)
  depth : Here W ((X.2 k).depth ≤ rowDepth)
  other : Here W (∀ j, j ≠ k → X.2 j = 0)

lemma token (g : PrintHere W i) (t : Hy Tag) (e : Ev (t ∈ deck)) :
    ∃ k : Var ℤ, Token W i k (solo i t) := by
  rcases tag_cases t with h|⟨c, u, d, h⟩
  · refine ⟨dest i, locate_dest, Comp.one.congr ?_, CompW.zero.congr ?_, ?_, ?_⟩ <;>
      exact here_all by simp [¡h, solo]
  have a : Ev ((0 ≤ c ∧ c ≤ laneN) ∧ u.depth ≤ rowDepth) :=
    filter_all _ => by
      have g := (¡e)
      rw [¡h, token_mem 0, mem_scope] at g
      omega
  obtain ⟨c₀, r⟩ := ev_and.mp a
  have l : Located W i (i-c) := locate c₀ (.of_all rfl)
  have su : Std ReaderLvl u := .of_mono_depth (by upar) r
  refine ⟨i-c, l, Comp.zero.congr (here_all by simp [¡h, solo]),
    (CompW.single su ((amp_run g l su).smul (.color d))).congr
      (here_all by simp [¡h, solo]), ?_, ?_⟩
  · exact here_all by simp [¡h, solo]; exact (WOp.depth_single ..).trans ¡r
  · exact here_all by intro j hj; simp [¡h, solo, hj]

lemma Token.returned {X : Var Score} (h : Token W i k X) (g : WriteHere W i b s) :
    CompW P W (returnEcho (plate i) i X.2) := by
  have l := locate_parent g
  have G := g.toPrintHere
  have x : CompW P W (X.2 (parent i)) :=
    (CompW.ite (eq_flag (l.delta.trans h.loc.delta.symm)) h.word .zero).congr
      (here_all by dsimp only; split; rename_i e; rw [e]; exact ((¿h.other) _ ‹_›).symm)
  refine (x.glint invHalf).move (RatesExec.run G.plate)
    ((to_origin G).trans (l.keys G).edge.symm) fun a => ?_
  have hi := G.alive a
  have hz := plate_alive hi
  refine exp_moderate hz ?_
  simp only [stamp_sub]
  upar [l.stamp_diff G a, stamp_flight hz hi, stamp_write hz hi]

end

/-! ## Reading a playback through queries

Use linearity of a table readout. Only single pages at a time are
passed through the station in the algorithm. -/

section
variable [Session] {W : Work} {i k p : Var ℤ} {X : Var Score}
variable {M N : Type} [Fintype M] [Fintype N]

lemma Token.mono (h : Token W i k X) {U} (e : U ⊒[model] W) : Token U i k X :=
  ⟨h.loc.mono e, h.nom.mono e, h.word.mono e, h.depth.mono e, h.other.mono e⟩

variable [Device] [Playback]

/-- Run a readout on any one-page kick. It's not necessary for this
page by itself to have subpower growth. We can apply a polynomial
scale factor first and divide it back out. -/
lemma query_run [KickExec] {b : Hy Bool} {s : Hy ℕ}
    (g : WriteHere W i b s)
    (F : Var (Pair →ₗ[ℝ] WOp M N))
    (r : ∀ v : Var Pair, PairExec W (start i) (plate i) v → CompW P W (F v))
    (d : ValidTime W (start i) (cal.time p))
    {Z : Var EndW} (hz : CompW P W Z)
    (w : Here W (Z.depth ≤ senseDepth)) :
    CompW P W (F (kick (plate i) p Z)) := by
  have h : Modest P W ‖Z‖ := modest_iff.mpr (fun a => hz.bound_norm a)
  obtain ⟨n, sn, e⟩ := h
  have q : QueryOk W i p ((P).step n • Z) := by
    refine ⟨d, here_all (WOp.depth_smul ..).trans ¿w, fun a => ?_, hz.smul (.step sn)⟩
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [e.ev a, (P).huge.pos] with _ en pos
    rw [abs_norm] at en
    rw [Plan.step, norm_smul]
    rwa [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  refine ((r _ (KickExec.run g p _ q)).smul (.base_pow sn)).congr (.of fun _ => ?_)
  filter_upwards [(P).huge.pos] with _ pos
  rw [map_smul, map_smul, smul_smul, Plan.step, mul_inv_cancel₀ (by positivity), one_smul]
  rfl

def fragment : Hy (ℤ → Score → ℤ → ℤ → EndW) :=
  fun i X k p => (rates (plate i)).move (cal.time p - edge k) (X.2 k) * assign (plate i) k p

omit [Session] in
lemma sum_kick [UIdx] (i k : ℤ) (X : Score) (h : ∀ j, j ≠ k → X.2 j = 0) :
    ∑ p ∈ pages k, kick (plate i) p (fragment i X k p) = bounce i X := by
  simp only [kick_apply, ← map_sum]
  refine congrArg (wake (plate i)) ?_
  funext p
  change _ = ∑ j ∈ trio p, fragment i X j p
  rw [Finset.sum_apply, Finset.sum_eq_single k (f := fun j => fragment i X j p)]
  · refine Finset.sum_eq_single p ?_ ?_ |>.trans (Pi.single_eq_same ..)
    · exact fun _ _ e => Pi.single_eq_of_ne e.symm _
    · intro e; simp [fragment, assign_zero _ e]
  · intro j _ e; simp [fragment, h _ e]
  · intro e; simp [fragment, assign_zero _ (mt trio_of_mem e)]

variable [DeviceOK] [RatesOk] [RatesExec] [PeriodExec] [KickExec]
variable {b : Hy Bool} {s : Hy ℕ}

omit [Session] [Playback] [DeviceOK] [RatesOk] [RatesExec] [PeriodExec] [KickExec] in
lemma page_set [UIdx] (k : ℤ) :
    Finset.Icc (lo k) (hi (k+1) - 1) = pages k := by
  ext
  rw [Finset.mem_Icc, mem_pages]
  omega

lemma Token.played (h : Token W i k X) (g : WriteHere W i b s)
    (F : Var (Pair →ₗ[ℝ] WOp M N))
    (r : ∀ {U}, U ⊒[model] W → ∀ v : Var Pair, PairExec U (start i) (plate i) v →
      CompW P U (F v)) :
    CompW P W (F (bounce i X)) := by
  have K := h.loc.keys g.toPrintHere
  have d : Delta W (↑(hi (k+1) - 1 : ℤ)) (cal.write i) :=
    (K.hi'.sub .one).congr (here_all by dsimp only; push_cast; ring)
  refine (CompW.sum_int_Icc_rel K.lo d
    (fun p => F (kick (plate i) p (fragment i X k p))) ?_).congr
    (here_all by dsimp only; rw [page_set, ← map_sum, sum_kick _ _ _ ¿h.other])
  intro U e p dp hp
  simp only [page_set] at hp
  have G := (g.mono e).toPrintHere
  have H := h.mono e
  refine query_run (g.mono e) F (r e) ⟨fun a => ?_, cycle_to_time dp⟩
    ((page_move H.loc G dp hp H.word).mul (page_assign H.loc G dp hp)) ?_
  · have hi := G.alive a
    exact ((start_near hi).symm.trans (shift_near hi (H.loc.lim a))).trans
      (pages_near (H.loc.alive G a) (hp.ev a))
  · exact here_all (WOp.depth_mul_le ..).trans
      (Nat.add_le_add (by simpa using (¿H.depth)) (depth_assign ..))

variable [Tables] [TablesExec] [WakeOk] [Meter] [TablesOk] [MeterOk]

lemma ready (g : WriteHere W i b s) : Ready W deck (job i) := by
  have G := g.toPrintHere
  have z := TablesExec.ready g
  have m := marker_run G
  refine ⟨fun a => job_good (G.alive a), ?_, ?_⟩
  · intro t l e d
    obtain ⟨k, h⟩ := token G t e
    have send := h.played g ((send1 i l).comp (LinearMap.fst ..))
      (fun r v hv => (TablesExec.ready (g.mono r)).send l d _ hv.field)
    exact (((z.nom_send l d).smul h.nom).add (send.smul m)).smul (lane_run G d)
  · intro t e
    obtain ⟨k, h⟩ := token G t e
    have recv := h.played g (recv1 i) (fun r => (TablesExec.ready (g.mono r)).recv)
    exact (z.nom_recv.smul h.nom).add
      ((recv.add (z.nom_recv.mul (h.returned g))).smul m)

end

variable [Device] [DeviceOK] [PeriodExec]

public theorem makeDatesExec : DatesExec where
  ready := dates_run

variable [Playback] [RatesOk] [RatesExec]

public theorem makeFlightExec : FlightExec where
  run g _ hp d := page_assign locate_dest g (time_to_cycle d) hp

attribute [local instance] makeProgram

variable [KickExec] [Tables] [TablesExec] [WakeOk] [Meter] [TablesOk] [MeterOk]
variable [Solver] [SolverOk]

public theorem makeProgramExec : ProgramExec where
  run g l h := (SolverOk.run std_deck (ready g) l h).smul (lane_run g.toPrintHere h)

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Low.Control.makeDatesExec
  SmoothBranching.CPU.Low.Control.makeFlightExec SmoothBranching.CPU.Low.Control.makeProgramExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Reading at a slice

Using the past and future weights separately to estimate playback.
In particular, the discounted tape criterion controls readings on
every band of a write, with discount applied at the slot for a sensor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

public section
noncomputable section

open scoped Ultra.UPar

open Ultra Ultra.Budget Param Cal Weyl
open scoped Matrix.Norms.Elementwise

/-! ## Views -/

section
open scoped FilterAll RealArith

variable [Device] [Scale]

/-- At the indicated slice both parts of the playback are controlled. -/
structure View (k n : Hy ℕ) (t a : Hy ℝ) (v : Hy Pair) : Prop where
  fld : FldJet k t a v.1
  ind : Jet n 0 a v.2 t
  depth : Ev ((v.2 t).depth ≤ ellDepth)

abbrev ReadView := View kReader kReader

variable {k n k' n' : Hy ℕ} {t a b : Hy ℝ} {v w : Hy Pair}

namespace View

lemma of_obs (h : Observed k t a v) : View k (kReader+1) t a v :=
  ⟨h.fld,h.ind,h.depth⟩

lemma read (h : ReadView t a v) : PairRead t a v :=
  ⟨h.fld,h.ind,h.depth⟩

lemma lower (h : View k n t a v) (hk : Ev (k' ≤ k) := by upar)
    (hn : Ev (n' ≤ n) := by upar) : View k' n' t a v :=
  ⟨fun x hx e => (h.fld x hx e).of_le hk, h.ind.of_le hn, h.depth⟩

lemma of_eq (h : View k n t a v) (e : Ev (w = v)) : View k n t a w :=
  ⟨fun x hx g => (h.fld x hx g).congr (e.mono fun e => by rw [e]),
    h.ind.congr (e.mono fun e => by rw [e]),
    filter_all _ => by rw [¡e]; exact ¡h.depth⟩

variable [Fact Scale.Ok]

lemma mono (h : View k n t a v) (e : Ev (b ≤ a) := by upar) : View k n t b v :=
  ⟨fun x hx g => (h.fld x hx g).mono_cost e, h.ind.mono_cost e, h.depth⟩

lemma add (h : View k n t a v) (g : View k n t a w) : View k n t a (v+w) :=
  ⟨fun x hx e => (h.fld x hx e).add (g.fld x hx e), h.ind.add g.ind,
    filter_all _ => WOp.depth_add_le ¡h.depth ¡g.depth⟩

lemma sub (h : View k n t a v) (g : View k n t a w) : View k n t a (v-w) :=
  ⟨fun x hx e => (h.fld x hx e).sub (g.fld x hx e), h.ind.sub g.ind,
    filter_all _ => WOp.depth_sub_le ¡h.depth ¡g.depth⟩

lemma zero : View k n t a 0 :=
  ⟨fun _ _ _ => Jet.zero, Jet.zero, .of_forall (by simp)⟩

lemma smul (h : View k n t a v) {r : Hy ℝ} (hr : Cost b r) :
    View k n t (b+a) (r • v) :=
  ⟨fun x hx e => (h.fld x hx e).const_smul_cost hr.real,
    h.ind.const_smul_cost hr.real,
    h.depth.mono fun d => (WOp.depth_smul ..).trans d⟩

lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {f : Hy (I → Pair)}
    (hs : Cost (E := ℝ) 0 ↑s.card) (h : ∀ i : Hy I, Ev (i ∈ s) → View k n t a (f i)) :
    View k n t a (∑ i ∈ s, f i) where
  fld x hx e := by
    simp only [Prod.fst_sum]
    simpa only [add_zero, ← Finset.sum_apply] using
      Jet.sum (f := fun i => (f i).1) (fun i g => (h i g).fld x hx e) hs.real
  ind := by
    simp only [Prod.snd_sum]
    simpa only [add_zero, ← Finset.sum_apply] using
      Jet.sum (f := fun i => (f i).2) (fun i g => (h i g).ind) hs.real
  depth := by
    simp only [Prod.snd_sum, Finset.sum_apply]
    have e : Ev (∀ i ∈ s, ((f i).2 t).depth ≤ ellDepth) :=
      ev_forall.mpr fun i => ev_imp.mpr fun g => (h i g).depth
    exact e.mono WOp.depth_sum_le

/-- Recover readings on ghosts by giving up one order. -/
lemma on_ghost [DeviceOK]
    (hv : ∀ u : Hy ℝ, Lim (u-t) → View (k+1) (n+1) u a v ∧ Ghost u v)
    (sa : Std YY a := by upar) (sb : Std YY b := by upar)
    (sk : Std YY k := by upar) (sn : Std YY n := by upar) :
    View k n t b v where
  fld x hx e := by
    have g (y : Hy (V 4)) (m : Mic 0 x y) :
        View (k+1) (n+1) (y 0) a v ∧ Ghost (y 0) v :=
      hv _ (((Mic.of_eq (p := 0) e).symm.trans m.time).lim)
    exact jet_negl sk (.const 0) sa
      (fun y m => (g y m).1.fld _ (hx.mic m) (.of_forall rfl))
      (fun y m => (g y m).2.1 _ (hx.mic m) (.of_forall rfl)) sb
  ind := jet_negl sn (.const 0) sa (fun u m => (hv u m.lim).1.ind)
    (fun u m => (hv u m.lim).2.2) sb
  depth := (hv t ((Mic.refl (p := 0) t).lim)).1.depth

end View

/-! ## Playback slope estimates -/

variable [Playback] {z z' : Hy Plate} {p : Hy ℤ} {f : Hy Cue} {r : Hy ℝ}

/-- Stamp price for one page at a chosen slope. -/
@[expose] def toll : Hy (Plate → ℝ → ℝ → ℤ → ℝ) :=
  fun z t r p => r * (stamp z (cal.time p) - stamp z t)

lemma wake_one (hz : AlivePlate z) (ht : Alive t) (hs : Short f)
    (hr : WakeAt k r) (h : ∀ p : Hy ℤ, Cost (a - toll z t r p) (f p)) :
    View k (kReader+1) t a (wake z f) := by
  have := hz.ok.fact
  let g : Hy Cue := ((hh ^ a)⁻¹ : ℝ) • f
  have sg : Short g := fun p =>
    (hs p).mono fun d => (WOp.depth_smul ..).trans d
  have e : View k (kReader+1) t 0 (wake z g) := by
    refine .of_obs (hr z t 0 g hz ht (.const _) sg fun p => ?_)
    have c : Cost (-(toll z t r p)) (g p) :=
      ((ExactCost.base a).inv.cost.smul (h p)).mono (by upar)
    refine c.bound.trans (.of_ev_eq ?_)
    filter_upwards [stamp_scale hz.ok z r (cal.time p - t)] with _ eq
    rw [eq, stamp_sub, Real.rpow_zero, one_mul]
    rfl
  refine (e.smul (ExactCost.base a).cost).mono.of_eq ?_
  filter_upwards [hz.ok.pos] with _ h
  dsimp [g]
  rw [map_smul, smul_inv_smul₀ (Real.rpow_pos_of_pos h _).ne']

variable [WakeOk]

lemma wake_flat (hz : AlivePlate z) (ht : Alive t) (hs : Short f)
    (h : ∀ p : Hy ℤ, Cost a (f p)) :
    View health (kReader+1) t a (wake z f) :=
  wake_one hz ht hs WakeOk.flat fun p => by simpa [toll] using h p

/-- Criterion with different slopes towards past and future.
`c` can be taken to be the larger toll. -/
lemma wake_split (hz : AlivePlate z) (ht : Alive t) (hs : Short f)
    (hr : WakeAt k r)
    (h : ∀ (p : Hy ℤ) (c : Hy ℝ), Ev (toll z t (-q0) p ≤ c ∧ toll z t r p ≤ c) →
      Cost (a-c) (f p))
    (hk : Ev (k ≤ health) := by upar) (pr : Ev (0 ≤ r) := by upar) :
    View k (kReader+1) t a (wake z f) := by
  have := hz.ok.fact
  let test : Hy (ℤ → Prop) := fun p => stamp z (cal.time p) ≤ stamp z t
  classical
  let g : Hy Cue := fun p => if test p then f p else 0
  let j : Hy Cue := fun p => if test p then 0 else f p
  have sg : Short g := fun p => (hs p).mono fun d => by dsimp [g]; split <;> simp [d]
  have sj : Short j := fun p => (hs p).mono fun d => by dsimp [j]; split <;> simp [d]
  refine ((wake_one hz ht sg WakeOk.past (a := a) ?_).lower hk).add
    (wake_one hz ht sj hr ?_) |>.of_eq ?_
  · intro p
    by_cases e : Ev (test p)
    · refine (h p _ ?_).of_eq (e.mono fun e => ite_eq_left e)
      have l : Ev (-(α^9) ≤ -q0 ∧ -(α^9) ≤ 0) := by upar
      filter_upwards [e, l, pr] with _ e ⟨l,g⟩ pr
      exact ⟨mul_le_mul_of_nonpos_right l (sub_nonpos.mpr e),
        mul_le_mul_of_nonpos_right (g.trans pr) (sub_nonpos.mpr e)⟩
    · exact .of_zero ((ev_not.mpr e).mono fun e => ite_eq_right e)
  · intro p
    by_cases e : Ev (test p)
    · exact .of_zero (e.mono fun e => ite_eq_left e)
    · refine (h p _ ?_).of_eq ((ev_not.mpr e).mono fun e => ite_eq_right e)
      filter_upwards [ev_not.mpr e, show Ev (-q0 ≤ r) by upar [pr]] with _ e l
      exact ⟨mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (le_of_not_ge e)), le_rfl⟩
  · refine .of_forall ?_
    intro
    rw [← map_add]
    congr 1
    funext p
    dsimp [g,j]
    split <;> simp

/-! ## Finite pages -/

section
omit [Playback] [WakeOk]

/-- Pages on a half-open (right inclusive) time interval. -/
@[expose] def clip : Hy (ℝ → ℝ → Finset ℤ) :=
  fun s t => Finset.Ioc (cal.cycle s) (cal.cycle t)

omit [Scale] in
lemma mem_clip [UIdx] (s t : ℝ) (p : ℤ) :
    p ∈ clip s t ↔ s < cal.time p ∧ cal.time p ≤ t := by
  rw [clip, Finset.mem_Ioc, cal.cycle_lt_iff, cal.le_cycle_iff]

lemma card_clip [DeviceOK] {s : Hy ℝ} (h : t-s ≲[sub] 1) :
    Cost (E := ℝ) 0 (clip s t).card := by
  have e : Ev (cal.P * (clip s t).card ≤ |t-s| + cal.P) := by
    refine .of_forall ?_
    intro
    rcases le_or_gt (cal.cycle s) (cal.cycle t) with a|a
    · rw [clip,Int.card_Ioc, ← Int.cast_natCast,
        Int.toNat_of_nonneg (sub_nonneg.mpr a), Int.cast_sub, mul_comm, sub_mul]
      change cal.time (cal.cycle t) - cal.time (cal.cycle s) ≤ _
      have g := cal.lt_time_add_one s
      rw [cal.time_add_one] at g
      rarith [g, cal.time_le t, le_abs_self (t-s)]
    · rw [clip, Finset.Ioc_eq_empty_of_le a.le]
      simpa using add_nonneg (abs_nonneg (t-s)) cal.P_pos.le
  apply Cost.of_real_one
  have sp := std_cal_P
  exact ((same_left sp (.of_forall cal.P_pos) ↑(clip s t).card).2.mono level_le_sub).trans
    ((Budget.Bound.of_le (.of_forall (mul_nonneg cal.P_pos.le (Nat.cast_nonneg _))) e).trans
      (h.abs.add (sp.level_bound.mono level_le_sub)))

end

omit [Device] [Scale] [WakeOk] in
lemma wake_cut [UIdx] (z : Plate) (s : Finset ℤ) (f : Cue) :
    wake z f =
      (∑ p ∈ s, kick z p (f p)) + wake z (fun p => if p ∈ s then 0 else f p) := by
  simp only [kick_apply, ← map_sum, ← map_add]
  congr 1
  funext p
  rw [Pi.add_apply, Finset.sum_apply]
  simp [Pi.single_apply]
  split <;> simp

omit [Device] [Scale] [WakeOk] in
lemma wake_finite [UIdx] (z : Plate) (s : Finset ℤ) (f : Cue)
    (h : ∀ p, f p ≠ 0 → p ∈ s) :
    wake z f = ∑ p ∈ s, kick z p (f p) := by
  rw [wake_cut z s f, show (fun p => if p ∈ s then 0 else f p) = 0 from ?_, map_zero, add_zero]
  funext p
  split
  · rfl
  · exact not_ne_iff.mp (mt (h p) ‹_›)

lemma kick_flat (hz : AlivePlate z) (ht : Alive t) (p : Hy ℤ)
    {X : Hy EndW} (h : Pack senseDepth a X) :
    View health (kReader+1) t a (kick z p X) := by
  have g (j : Hy ℤ) : Pack senseDepth a ((Pi.single p X : Cue) j) := by
    by_cases e : Ev (j = p)
    · exact h.of_eq (e.mono fun e => by simp [e])
    · exact .of_zero ((ev_not.mpr e).mono fun e => Pi.single_eq_of_ne e _)
  exact wake_flat hz ht (fun j => (g j).depth) (fun j => (g j).cost)

/-! ## Coherence

At any slice nearby plates see essentially the same playback.
Here and below we can ask for a high but fixed target cost;
thus a single (rather large) window suffices to localize.
-/

abbrev LowView := View healthLo kReader

variable [DeviceOK]

lemma kick_close (hz : AlivePlate z) (hz' : AlivePlate z')
    (e : Ev (cal.Adj z z')) (ht : Alive t) (n : NearTime t (cal.time p))
    {X : Hy EndW} (h : Pack senseDepth 0 X) :
    LowView t (1000*A) (kick z p X - kick z' p X) := by
  have := ht.ok.fact
  apply View.on_ghost (a := 0)
  intro u g
  have m := NearTime.of_lim ht.ok g
  have hu := m.alive ht
  exact ⟨((kick_flat hz hu p h).sub (kick_flat hz' hu p h)).lower,
    WakeOk.close hz hz' e p u (time_alive.mp (n.alive ht))
      (n.symm.trans m) X h.depth h.cost.bound_one⟩

@[expose] def plaza : Hy (ℝ → Finset ℤ) :=
  fun t => clip (t - giant 2001 * L) (t + giant 2001 * L)

omit [Playback] [WakeOk] in
lemma card_plaza (ok : Scale.Ok) (t : Hy ℝ) :
    Cost (E := ℝ) 0 (plaza t).card := by
  apply card_clip
  have d := ((show Std YY (giant 2001 : Hy ℝ) by upar).level_bound.mono level_le_sub).mul_left
    ok.L_sub.1
  exact Budget.Bound.trans (.of_ev_eq (by upar)) (d.add d)

omit [Playback] [WakeOk] [DeviceOK] in
lemma near_plaza (e : Ev (p ∈ plaza t)) : NearTime t (cal.time p) := by
  have d : giant 2001 * L ≲[level YY] L :=
    (show Std YY (giant 2001 : Hy ℝ) by upar).level_bound.mul_left .rfl
  exact sandwich d.neg d (e.mono fun e =>
    ⟨by rarith [((mem_clip ..).mp e).1], by rarith [((mem_clip ..).mp e).2]⟩)

variable [RatesOk]

omit [WakeOk] [DeviceOK] in
lemma stamp_plaza (hz : AlivePlate z) (e : Ev (p ∉ plaza t)) :
    Ev (stamp z (cal.time p) + giant 1399 ≤ stamp z t) ∨
    Ev (stamp z t + giant 1399 ≤ stamp z (cal.time p)) := by
  have g : Ev (stamp z (giant 2001 * L) = giant 2001 * (rates z).κ) :=
    filter_all _ => (stamp_mul ..).trans (congrArg _ ¡(stamp_L hz.ok z))
  by_cases l : Ev (giant 2001 * L ≤ t - cal.time p)
  · left
    have j := stamp_le hz l
    simp only [stamp_sub] at j
    upar [g,j,pace_window hz]
  · right
    have r : Ev (giant 2001 * L ≤ cal.time p - t) := by
      filter_upwards [e,ev_not.mpr l] with _ e l
      by_contra! n
      exact e ((mem_clip ..).mpr ⟨by rarith [lt_of_not_ge l], by rarith [n]⟩)
    have j := stamp_le hz r
    simp only [stamp_sub] at j
    upar [g,j,pace_window hz]

omit [DeviceOK] in
lemma view_plaza (hz : AlivePlate z) (ht : Alive t)
    (hf : ∀ p : Hy ℤ, Pack senseDepth 0 (f p)) :
    LowView t (1000*A) (wake z (fun p => if p ∈ plaza t then 0 else f p)) := by
  have := ht.ok.fact
  refine (wake_split hz ht ?_ WakeOk.slope ?_).lower
  · intro p
    filter_upwards [(hf p).depth]
    intro _ d
    split
    · simp
    · exact d
  · intro p c d
    by_cases e : Ev (p ∈ plaza t)
    · exact .of_zero (e.mono fun e => ite_eq_left e)
    · refine ((hf p).cost.mono ?_).of_eq ((ev_not.mpr e).mono fun n => ite_eq_right n)
      unfold toll at d
      rcases stamp_plaza hz (ev_not.mpr e) with g|g <;> upar [d,g]

lemma wake_close (hz : AlivePlate z) (hz' : AlivePlate z')
    (e : Ev (cal.Adj z z')) (ht : Alive t)
    (hf : ∀ p : Hy ℤ, Pack senseDepth 0 (f p)) :
    LowView t (1000*A) (wake z f - wake z' f) := by
  have := ht.ok.fact
  refine ((View.sum (card_plaza ht.ok t)
    (f := fun p => kick z p (f p) - kick z' p (f p))
    (fun p d => kick_close hz hz' e ht (near_plaza d) (hf p))).add
    ((view_plaza hz ht hf).sub (view_plaza hz' ht hf))).of_eq ?_
  refine .of_forall ?_
  intro
  rw [wake_cut z (plaza t) f,wake_cut z' (plaza t) f,Finset.sum_sub_distrib,add_sub_add_comm]

/-- Playback of the directly assigned cue. -/
@[expose] def line : Hy (Plate → Cue →ₗ[ℝ] Pair) := fun z => (wake z).comp (pass z)

variable {x : Hy Cue}

lemma Funded.view (h : Funded a x) (hz : AlivePlate z) (ht : Alive t) :
    View health (kReader+1) t (a-q0/100) (line z x) :=
  wake_flat hz ht (h.short z) (fun p => (h.tape hz p).cost)

omit [Device] [Playback] [Scale] [DeviceOK] [WakeOk] [RatesOk] in
lemma short_sub {f g : Hy Cue} (hf : Short f) (hg : Short g) : Short (f-g) :=
  fun p => filter_all _ => WOp.depth_sub_le ¡(hf p) ¡(hg p)

lemma Funded.agree (h : Funded 1 x) (hz : AlivePlate z) (hz' : AlivePlate z')
    (e : Ev (cal.Adj z z')) (ht : Alive t) :
    LowView t (1000*A) (line z x - line z' x) := by
  have := ht.ok.fact
  have h₀ := h.mono (b := 0) (by upar)
  refine ((wake_close hz hz' e ht (fun p => (h.tape hz p).mono)).add
    (wake_flat hz' ht (short_sub (h.short z) (h.short z'))
      (fun p => h₀.close hz hz' e p)).lower).of_eq ?_
  exact .of_forall (by simp [line])

/-! ## Reading at a job -/

/-- Bill at the sensor's slot. -/
@[expose] def tab : Hy (ℤ → Lane → ℝ) :=
  fun i l => bill i (edge (point i l))

/-- Controlled on the bands for reading, with a discount at the sensor slot. -/
structure Scouted (i : Hy ℤ) (a : Hy ℝ) (v : Hy Pair) : Prop where
  now (t : Hy ℝ) : Ev (t ∈ shortBand i) → ReadView t a v
  ear {l : Hy Lane} : Ev (l ∈ active) → ∀ t : Hy ℝ,
    Ev (t ∈ earBand i l) → ReadView t (a - tab i l) v

variable {i : Hy ℤ} {l : Hy Lane}

section

omit [WakeOk] [DeviceOK]

lemma tab_nonneg (hi : AliveStack i) (e : Ev (l ∈ active)) :
    Ev (0 ≤ tab i l) :=
  (point_slot i e).bill_nonneg hi

omit [RatesOk]

lemma tab_plain (i : Hy ℤ) (e : Ev (l.2 = none)) : Ev (tab i l = 0) := by
  filter_upwards [e] with _ e
  simp [tab,bill,point,Lane.offset,e]

lemma Scouted.here (h : Scouted i a v) : ReadsHere i a v :=
  fun _ e => (h.now _ e).read

lemma Scouted.read (h : Scouted i a v) (e : Ev (l ∈ active)) :
    Reads i l (a - tab i l) v.1 :=
  fun _ g => (h.ear e _ g).fld

variable [Fact Scale.Ok]

lemma Scouted.mono (h : Scouted i a v) (e : Ev (b ≤ a)) : Scouted i b v where
  now _ g := (h.now _ g).mono e
  ear hl _ g := (h.ear hl _ g).mono (by upar [e])

lemma price_rebate (i : Hy ℤ) (l : Hy Lane) :
    ExactCost (tab i l) (rebate i l) :=
  price_discount _ _

lemma Scouted.rebated (h : Scouted i a v) (e : Ev (l ∈ active))
    (g : Ev (b ≤ a)) : Reads i l b (rebate i l • v.1) :=
  fun _ d => ((h.ear e _ d).smul (price_rebate i l).cost).mono (by upar [g]) |>.fld

end

omit [WakeOk] in
lemma scout_uniform (hi : AliveStack i)
    (h : ∀ t : Hy ℝ, NearTime (start i) t → ReadView t a v) :
    Scouted i a v := by
  have := hi.ok.fact
  exact ⟨fun _ e => h _ ((dates hi).short _ e),
    fun g _ e => (h _ ((dates hi).wide g _ e)).mono (by upar [tab_nonneg hi g])⟩

/-- Criterion for scouting: each page can either afford the
discount there, or be in the steeply discounted future of all
band times. -/
@[expose] def Budgeted (i : Hy ℤ) (a : Hy ℝ) (f : Hy Cue) : Prop :=
  ∀ p : Hy ℤ, Cost (a - bill i (cal.time p)) (f p) ∨
    Cost (a - B * (stamp (plate i) (cal.time p) - stamp (plate i) (edge i) -
      0.52 * stackUnit)) (f p)

lemma scout_wake (hi : AliveStack i) (sf : Short f) (h : Budgeted i a f)
    (loss : Ev (b ≤ a - q0/100)) :
    Scouted i b (wake (plate i) f) := by
  have hz := plate_alive hi
  have := hi.ok.fact
  constructor
  · intro t e
    have ht := ((dates hi).short t e).alive (start_alive hi)
    have s := stamp_dwell hz hi e
    refine (wake_split hz ht sf WakeOk.steep ?_).lower
    intro p c d
    unfold toll at d
    rcases h p with g|g
    · exact g.mono (by unfold bill; upar [s,d,loss])
    · exact g.mono (by upar [s,d,loss])
  · intro l hl t e
    have ht := ((dates hi).wide hl t e).alive (start_alive hi)
    have s := stamp_read hz hi hl e
    refine (wake_split hz ht sf WakeOk.steep ?_).lower
    intro p c d
    unfold toll at d
    rcases h p with g|g
    · exact g.mono (by unfold tab bill point; upar [s,d,loss])
    · exact g.mono (by upar [s,d,loss, tab_nonneg hi hl])

lemma Balanced.scouted {X : Hy Score} (h : Balanced i X) (hi : AliveStack i) :
    Scouted i (-(q0/4)) (bounce i X) := by
  refine scout_wake hi h.short (a := -(q0/100)) ?_ (by upar)
  intro p
  left
  have := hi.ok.fact
  exact (((price_discount i (cal.time p)).inv.cost.smul
    ((h.budget hi p).mono level_le_sub)).mono (by upar)).of_eq
    (.of_forall (inv_smul_smul₀ (discount_pos ..).ne' _).symm)

/-! ## Read maps

Use control at cost zero to infer control at arbitrary cost.
-/

omit [DeviceOK] [WakeOk] [RatesOk]

variable [Tables] [Meter] [TablesOk]

lemma recv_base (hi : AliveStack i) : Pack colDepth 0 (recv0 i) := by
  have := hi.ok.fact
  have r := TablesOk.recv hi
  exact ⟨r.depth0,(Cost.const _).of_diff ((Cost.of_bound r.nom).mono (by upar))⟩

lemma Scouted.recv (h : Scouted i a v) (hi : AliveStack i) :
    Pack colDepth (a-2) (recv1 i v) := by
  have := hi.ok.fact
  let u : Hy Pair := ((hh ^ a)⁻¹ : ℝ) • v
  have g : ReadsHere i 0 u :=
    fun t e => ((h.now t e).smul (ExactCost.base a).inv.cost).mono.read
  have p : Pack colDepth (-2) (recv1 i u) :=
    ⟨(TablesOk.recv hi).depth1 g,(TablesOk.recv hi).cost g⟩
  refine (p.smul (ExactCost.base a).cost).mono.of_eq ?_
  filter_upwards [hi.ok.pos] with _ p
  dsimp only [u]
  rw [map_smul, smul_inv_smul₀ (Real.rpow_pos_of_pos p _).ne']

lemma Scouted.send (h : Scouted i a v) (hi : AliveStack i) (hl : Ev (l ∈ active)) :
    Pack colDepth (a - tab i l - 1 - q0) (send1 i l v.1) := by
  have := hi.ok.fact
  let c : Hy ℝ := a - tab i l
  let u : Hy Pair := ((hh ^ c)⁻¹ : ℝ) • v
  have g : Reads i l 0 u.1 :=
    fun t e => ((h.ear hl t e).smul (ExactCost.base c).inv.cost).mono.fld
  obtain ⟨_,_,_,_,_,r⟩ := TablesOk.send hi
  have p : Pack colDepth (-1 - q0) (send1 i l u.1) :=
    ⟨(r _ hl).depth1 g,(r _ hl).cost g⟩
  refine (p.smul (ExactCost.base c).cost).mono.of_eq ?_
  filter_upwards [hi.ok.pos] with _ p
  dsimp [u]
  rw [map_smul, smul_inv_smul₀ (Real.rpow_pos_of_pos p _).ne']

end

/-! ## Calibration criterion

We isolate the finite-deck calibration before working on extensions.
-/

lemma std_active : Std YY active := by
  unfold active
  upar

@[expose] def rightMul (X : WOp Unit TT) : WOp TT Unit →ₗ[ℝ] EndW where
  toFun Y := Y * X
  map_add' _ _ := WOp.add_mul ..
  map_smul' _ _ := WOp.smul_mul ..

lemma rightMul_apply (X : WOp Unit TT) (Y : WOp TT Unit) :
    rightMul X Y = Y * X := rfl

variable [Program] [Tables]

@[expose] def nominalDebt : Hy (ℤ → EndW) :=
  fun i => (∑ l ∈ active, send0 i l * row i l) - recv0 i

/-- The linearized debt from programming. -/
@[expose] def debt : Hy (ℤ → Pair →ₗ[ℝ] EndW) :=
  fun i =>
    (∑ l ∈ active, (rightMul (row i l)).comp
      ((send1 i l).comp (LinearMap.fst ..))) - recv1 i

lemma debt_apply [UIdx] (i : ℤ) (v : Pair) :
    debt i v = (∑ l ∈ active, send1 i l v.1 * row i l) - recv1 i v := by
  simp [debt,LinearMap.sum_apply,rightMul_apply]

variable [Device] [Playback]

/-- The defect on an arbitrary cue. -/
@[expose] def defect : Hy (ℤ → Cue →ₗ[ℝ] EndW) :=
  fun i => (debt i).comp (line (plate i)) -
    (LinearMap.mulLeft ℝ (recv0 i)).comp (returnEcho (plate i) i)

lemma defect_apply [UIdx] (i : ℤ) (x : Cue) :
    defect i x = debt i (line (plate i) x) - recv0 i * returnEcho (plate i) i x := rfl

/-- Deck calibrated: nominal debt tiny, and defect tiny on
all the perturbation tokens in range. Also keep the discount on
the printed rows. -/
class Tuned : Prop where
  nominal [Scale] {i : Hy ℤ} : AliveStack i → Cost (1000*A) (nominalDebt i)
  tokens [Scale] {i : Hy ℤ} : AliveStack i → ∀ x : Hy Cue,
    Ev (InRange i (0,x)) → (∀ k : Hy ℤ, Cost 0 (x k)) →
      Cost (1000*A) (defect i x)
  row_pack [Scale] {i : Hy ℤ} : AliveStack i → ∀ l : Hy Lane, Ev (l ∈ active) →
    Pack Gram.boxOut (tab i l - 9) (row i l)

variable [Tuned]

lemma makeProgramOk [RatesOk] : ProgramOk where
  depth h := (Pack.wider (e := rowDepth) (Tuned.row_pack h.1 _ h.2)).depth
  cost h := by
    have := h.1.ok.fact
    exact (Tuned.row_pack h.1 _ h.2).cost.mono (by upar [tab_nonneg h.1 h.2])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Low.Control.makeProgramOk

lemma Scouted.debt [Scale] [Meter] [TablesOk] {i : Hy ℤ} {a : Hy ℝ} {v : Hy Pair}
    (h : Scouted i a v) (hi : AliveStack i) :
    Pack (colDepth + Gram.boxOut) (a-11) (debt i v) := by
  have := hi.ok.fact
  simp only [debt_apply]
  refine Pack.sub (.sum std_active fun l e => ?_) (h.recv hi).relax
  exact ((h.send hi e).mul (Tuned.row_pack hi l e)).mono

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

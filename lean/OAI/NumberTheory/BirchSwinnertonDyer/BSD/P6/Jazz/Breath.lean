module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Pace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Fare


@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open P2 P4 P4.Snake P4.Time Cable Real Filter

variable (e : Epoch) (t : Theme)

/-- Positive fraction of the depth reserved for the phase. -/
def gap : ℝ := t.δ / 4

lemma gap_pos : 0 < gap t := div_pos t.pos (by norm_num)
lemma gap_one : gap t ≤ 1 := by unfold gap; linarith [t.interval.trans t.fast]

def rate (d : ℕ) : ℝ := gap t * d

lemma rate_nonneg (d) : 0 ≤ rate t d := mul_nonneg (gap_pos t).le (by positivity)

lemma rate_le (d) : rate t d ≤ (d : ℝ) :=
  mul_le_of_le_one_left (by positivity) (gap_one t)

lemma rate_mono : Monotone (rate t) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (gap_pos t).le

/-- Static cutoff before applying the phase. -/
def surge (d : ℕ) : ℕ := d + ⌈rate t d⌉₊

lemma le_surge (d) : d ≤ surge t d := Nat.le_add_right ..

lemma surge_le (d) : surge t d ≤ d*2 := by
  rw [Nat.mul_two]; exact Nat.add_le_add_left (Nat.ceil_le.mpr (rate_le t d)) _

lemma surge_room (d) : rate t d ≤ (surge t d : ℝ) - d := by
  rw [surge,Nat.cast_add,add_sub_cancel_left]; exact Nat.le_ceil _

/-- A crescendo of log cutoffs, sufficient for all switches. -/
def Crescendo (q : ℝ → ℝ) : Prop :=
  ∀ a : Edge ℝ, Live t.all a → (t.clock a).CanSwitch (q a.1) (q a.2)

lemma crescendo : ∃ q, Crescendo t q := by
  obtain ⟨q,-,h⟩ := Dawn.wait_long_enough t.all atTop (fun _ _ => True)
    (fun x u y => (t.clock (x,y)).CanSwitch u)
    (fun _ _ => eventually_true _) (fun _ _ _ _ _ => (t.clock_valid _).switch_eventually)
  exact ⟨q, fun _ a => h _ a.tail _ a.head a.lt⟩

lemma Crescendo.localize {t : Theme} {q q' : ℝ → ℝ} (h : Crescendo t q)
    (h' : Set.EqOn q' q t.all) : Crescendo t q' := by
  intro a l
  rw [h' l.tail,h' l.head]
  exact h a l

variable (a : Edge ℝ)

lemma timing : (t.clock a).seam.times ⊆ Set.Icc t.δ t.τ := by
  rintro r ⟨_,h⟩
  rw [t.clock_seam] at h
  exact t.support _ _ _ h

lemma envelope : Envelope (t.clock a).seam (t.clock a).height (1/2) where
  nonneg := (t.clock_valid a).height_nonneg
  thickness z := by rw [t.clock_seam]; exact (t.clock_valid a).le_height 1 _
  span := ⟨_,_,t.interval,by linarith [t.pos,t.fast],timing ..⟩

lemma cost_closed {v} (hv : v ∉ e.station.S) : (t.clock a).cost e.V v = 0 := by
  cases v with
  | infinite => exact False.elim (hv (infinite_mem_opens ..))
  | finite p =>
    have hp : p ∉ e.S := mt (finite_mem_opens _).mpr hv
    apply Spoke.cost_good _ (e.entry p hp)
    refine le_trans (b := 1) ?_ (le_trans ?_ (e.hs p hp).le)
    · apply (((t.clock_valid a).span_lt_iff 1 zero_lt_one).mpr ?_).le
      exact ⟨t.δ,t.τ,by linarith [t.pos,t.fast],fun _ => t.support _ _⟩
    · nlinarith [T₀_large]

lemma eventually_pace (nz : t.clock a ≠ 0) :
    ∀ᶠ c in atTop, e.station.Pace t.δ c ((t.clock a).primaryFee e.V) := by
  have l : t.δ ≤ (t.clock a).lo :=
    le_csInf (Spoke.times_nonempty.mpr nz)
      (by rintro r ⟨_,p⟩; exact (t.support a.1 a.2 _ p).1)
  have h : ∀ᶠ c in atTop, ∀ v ∈ e.station.S,
      (t.clock a).overhead v + (t.clock a).cost e.V v ≤ c :=
    (eventually_all_finset _).mpr (fun _ _ => eventually_ge_atTop _)
  filter_upwards [h,eventually_ge_atTop (exp (t.clock a).hi)] with c cheap speed
  constructor
  · exact (exp_pos _).le.trans speed
  · intro v hv; exact le_of_eq (by rw [Spoke.primaryFee_at_zero,cost_closed e t a hv])
  · intro v hv x hx
    rw [Spoke.primaryFee_apply]
    refine (add_le_add ((t.clock a).shiftFee_nonpos_le v hx) le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add (mul_le_mul_of_nonpos_right (exp_le_exp.mpr l) hx) (cheap v hv)
  · intro v hv x hx
    rw [Spoke.primaryFee_apply]
    refine (add_le_add ((t.clock a).shiftFee_nonneg_le v hx) le_rfl).trans ?_
    rw [add_assoc,add_comm 1,mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right speed hx) (cheap v hv)


lemma live_all {α : Type*} {l : Filter α} {p : Edge ℝ → α → Prop}
    (h : ∀ a, Live t.all a → ∀ᶠ x in l, p a x) :
    ∀ᶠ x in l, ∀ a, Live t.all a → p a x := by
  have h : ∀ᶠ x in l, ∀ i ∈ t.all, ∀ j ∈ t.all, i < j → p (i,j) x := by
    rw [eventually_all_finset]
    intro i hi
    rw [eventually_all_finset]
    intro j hj
    rw [eventually_imp_distrib_left]
    intro lt
    exact h _ ⟨hi,hj,lt⟩
  exact h.mono fun _ f _ a => f _ a.tail _ a.head a.lt

def minimum : ℕ := 1 + e.station.S.card * 4

/-- Depth floor, override ratios, and sufficient bounds for all payments.
`bonus` is reserved for strictification. -/
structure Breath (bonus : ℝ → ℝ) where
  z : ℕ
  start : 0 < z
  c : ℝ
  pos : 0 < c
  boost : ℝ → ℕ
  margin : 2000000 * c + exp t.δ + 1 ≤ rate t z
  tall (x) : x ∈ t.all → minimum e ≤ boost x
  height {a : Edge ℝ} : Live t.all a → (t.clock a).height ≤ c
  small {a : Edge ℝ} : Live t.all a → bonus a.2 ≤ c
  step {a : Edge ℝ} : Live t.all a → c * (1 + boost a.1) ≤ boost a.2
  pace {a : Edge ℝ} : Live t.all a → t.clock a ≠ 0 →
    e.station.Pace t.δ c ((t.clock a).primaryFee e.V)

lemma breathe (bonus : ℝ → ℝ) (k : ℕ) :
    ∃ r : Breath e t bonus, k ≤ r.z := by
  have h : ∀ᶠ c in atTop, ∀ a : Edge ℝ, Live t.all a →
      (t.clock a).height ≤ c ∧ bonus a.2 ≤ c ∧
      (t.clock a ≠ 0 → e.station.Pace t.δ c ((t.clock a).primaryFee e.V)) := by
    apply live_all
    intro a _
    apply (eventually_ge_atTop _).and
    apply (eventually_ge_atTop _).and
    rw [eventually_imp_distrib_left]
    exact eventually_pace e t a
  obtain ⟨c,p,h⟩ := ((eventually_gt_atTop 0).and h).exists
  have high : Tendsto (rate t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (gap_pos _)
  obtain ⟨z,l,m⟩ := ((eventually_gt_atTop k).and
    (high.eventually (eventually_ge_atTop (2000000*c + exp t.δ + 1)))).exists
  obtain ⟨b,u,s⟩ := Dawn.wait_long_enough t.all atTop
    (fun _ x => minimum e ≤ x)
    (fun _ x _ y => c * (1 + x) ≤ (y : ℝ))
    (fun _ _ => eventually_ge_atTop _)
    (fun _ _ _ _ _ _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))
  exact ⟨⟨z,Nat.zero_le k |>.trans_lt l, c,p,b,m,u,fun a => (h _ a).1,
    fun a => (h _ a).2.1,fun a => s _ a.tail _ a.head a.lt, fun a => (h _ a).2.2⟩, l.le⟩



namespace Breath

variable {e t a} {bonus : ℝ → ℝ} (r : Breath e t bonus)

def high (x : ℝ) (n : ℕ) : ℕ := r.boost x * n

variable {d n g : ℕ}

lemma hike {x : ℝ} (hx : x ∈ t.all) (h : r.z ≤ n) (hn : d ≤ n+1) :
    r.z + e.station.S.card * surge t d ≤ r.high x n := by
  have l : surge t d ≤ 4 * n := (surge_le _ _).trans
    (by have := r.start; omega)
  refine le_trans (Nat.add_le_add h (Nat.mul_le_mul_left _ l))
    (le_trans ?_ (Nat.mul_le_mul_right n (r.tall _ hx)))
  rw [minimum,Nat.add_mul,one_mul,Nat.mul_assoc]

lemma slack (h : r.z ≤ d) (h' : d ≤ g+1) :
    d + 1 + rate t d + 2*r.c ≤ exp t.δ * g := by
  have h' : (d : ℝ) ≤ g + 1 := by exact_mod_cast h'
  have room := r.margin.trans (rate_mono _ h)
  unfold rate gap at room ⊢
  linarith only [room,r.pos,
    mul_le_mul_of_nonneg_right (add_one_le_exp t.δ) (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left h' (exp_pos t.δ).le, exp_pos t.δ]

lemma square (l : Live t.all a) (nz : t.clock a ≠ 0)
    (h : r.z ≤ d) (hn : 0 < n) (m : Finset Bool) :
    ((t.clock a).primaryFee e.V).pay (e.station.pole d (r.high a.1 n) m) ≤
      e.station.pole (surge t d) (r.high a.2 n) m := by
  apply (r.pace l nz).pole
  · rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),surge,Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (rate_nonneg t d), r.slack h (Nat.le_succ d),r.pos]
  · unfold high
    rw [Nat.cast_mul,Nat.cast_mul]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (r.step l) (Nat.cast_nonneg n))
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) r.pos.le

lemma payment (l : Live t.all a) (nz : t.clock a ≠ 0)
    (h : r.z ≤ d) (h' : d ≤ g+1) (hn : n ≤ d+1) :
    ((t.clock a).primaryFee e.V).pay (e.station.low g) +
      Finsupp.single e.station.z (rate t d + bonus a.2) ≤ e.station.low n := by
  classical
  intro v
  rw [Finsupp.add_apply,Wide.Fee.pay_apply,Finsupp.single_apply,Station.low,Station.low]
  by_cases hv : v ∈ e.station.S
  · rw [e.station.diag_mem _ hv,e.station.diag_mem _ hv]
    apply le_trans (add_le_add ((r.pace l nz).low v hv _ (neg_nonpos.mpr (Nat.cast_nonneg g)))
      (d := rate t d + r.c) ?_)
    · have : (n : ℝ) ≤ d + 1 := by exact_mod_cast hn
      linarith [r.slack h h']
    · split
      · exact add_le_add le_rfl (r.small l)
      · exact add_nonneg (rate_nonneg ..) r.pos.le
  · have ne : e.station.z ≠ v := by
      rintro rfl
      exact hv (infinite_mem_opens ..)
    rw [ite_eq_right ne,add_zero,e.station.diag_out _ hv,e.station.diag_out _ hv]
    exact (r.pace l nz).closed v hv

/-- Precision `f ≤ d` can sustain the edge phase at the nominal fee. -/
lemma funding (l : Live t.all a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ≥ r.z, ∀ f : ℝ, f ≤ d →
      (t.clock a).height * (1000000 + ε * (f+1)) ≤ rate t d := by
  let ε := (gap t / 4) / r.c
  have p : 0 < ε := div_pos (div_pos (gap_pos _) (by norm_num)) r.pos
  refine ⟨ε,p,fun d h f hf => ?_⟩
  have one : (1 : ℝ) ≤ d := by exact_mod_cast r.start.trans_le h
  have m : (f+1) ≤ 2*d := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left m p.le)) (envelope _ _).nonneg) ?_
  apply le_trans (mul_le_mul_of_nonneg_right (r.height l) (by positivity))
  have ce : r.c * ε = gap t / 4 := mul_div_cancel₀ _ r.pos.ne'
  rw [mul_add,← mul_assoc r.c ε,ce]
  have room := r.margin.trans (rate_mono t h)
  unfold rate at room ⊢
  linarith [exp_pos t.δ]

end Breath

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

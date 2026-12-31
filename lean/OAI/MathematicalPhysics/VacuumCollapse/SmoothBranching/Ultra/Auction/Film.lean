module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Poly

/-!
# Linearizing growth inequalities

The LP wants exact inequalities in order to multiply by hyperreal scalars.
A weak inequality in some error budget has *some* loss in that budget, but a
strict inequality wins against *any* loss in that budget. For a finite system
we can use one loss variable per budget, common to all its weak inequalities;
for strict inequalities we can win by any standard factor times that loss.

Here we implement this idea via a filter of "frames". The loss variables are
sequences indexed by frames; LP input inequalities hold eventually in the
frame filter, and so a contradiction certificate only needs these eventual
facts individually.

Two giant variables will be inserted into the slot hierarchy via this
construction: the loss variable for the base budget and an even higher
standard (in each frame) factor. These are higher than all the finite slots,
lower than all the infinite slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Film

set_option autoImplicit false

open Ultra Ultra.Grow Real

noncomputable section

/-- A frame specifies a finite list of prospective losses to dominate. -/
public def Frame := List Seq

public def Later (p : Frame → Prop) : Prop :=
  ∃ l : List Seq, ∀ l' : List Seq, l ⊆ l' → p l'

public theorem all (p : Frame → Prop) (h : ∀ f, p f) : Later p := ⟨[], fun l _ => h l⟩

public theorem combine (p q : Frame → Prop) (h : Later p) (g : Later q) :
    Later fun f => p f ∧ q f := by
  obtain ⟨l,h⟩ := h
  obtain ⟨m,g⟩ := g
  exact ⟨l ++ m, fun k r => ⟨h k fun _ t => r (List.mem_append_left _ t),
    g k fun _ t => r (List.mem_append_right _ t)⟩⟩

public theorem refute (p : Frame → Prop) (h : Later p) (k : ∀ f, p f → False) : False :=
  let ⟨l,h⟩ := h
  k l (h l (fun _ t => t))

theorem mono {p q : Frame → Prop} (h : Later p) (k : ∀ f, p f → q f) : Later q :=
  let ⟨l,h⟩ := h
  ⟨l, fun l' r => k _ (h l' r)⟩

/-- A valid additive loss: its exponential lies within the budget. -/
def Valid (b : Budget) (x : Seq) := b.ok (exp (x inferInstance))

lemma valid_max {b : Budget} {x y : Seq} (h : Valid b x) (g : Valid b y) :
    Valid b (fun i => max (x i) (y i)) :=
  b.down (.of_forall (by simp [← exp_monotone.map_max])) (b.max_ok h g)

lemma valid_of_le {b : Budget} {x y : Seq} (h : Le (tol b) x y) :
    Valid b (fun i => x i - y i) := by
  obtain ⟨C,hC,_,h⟩ := h
  refine b.down ?_ hC
  filter_upwards [h] with i hi
  rw [abs_of_pos (exp_pos _), exp_sub]
  rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)] at hi
  exact ((div_le_iff₀ (exp_pos _)).mpr hi).trans (le_abs_self _)

lemma le_of_valid {b : Budget} {x y z : Seq} (hz : Valid b z)
    (h : Ev (x inferInstance ≤ z inferInstance + y inferInstance)) : Le (tol b) x y := by
  refine ⟨_,hz,.of_forall (exp_pos _),?_⟩
  filter_upwards [h] with i hi
  rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), ← exp_add]
  exact exp_monotone hi

lemma valid_scale {b : Budget} {x : Seq} (h : Valid b x) (n : ℕ) :
    Valid b (fun i => n * x i) := by
  induction n with
  | zero => simp [Valid]; exact b.const _
  | succ n ih =>
    simp only [Valid, Nat.cast_succ, add_mul, one_mul, exp_add]
    exact b.mul ih h

open Classical in
def peak (b : Budget) : List Seq → Seq
  | [] => Two
  | x :: l => if Valid b x then fun i => max (x i) (peak b l i) else peak b l

lemma peak_valid (b : Budget) (l : List Seq) : Valid b (peak b l) := by
  induction l with
  | nil => exact b.const (exp 2)
  | cons x l ih =>
    rw [peak]
    split
    · exact valid_max (by assumption) ih
    · exact ih

lemma peak_ge (b : Budget) (i : UIdx) (x : Seq) (h : Valid b x) :
    ∀ (l : List Seq), x ∈ l → x i ≤ peak b l i
  | [], h => by cases h
  | y::l, hm => by
    rw [peak]
    rcases List.mem_cons.mp hm with e|m
    · subst y; rw [ite_eq_left h]; exact le_max_left _ _
    · have t := peak_ge b i x h l m
      split
      · exact t.trans (le_max_right _ _)
      · exact t

lemma peak_mono {a b : Budget} (g : a ≤ b) (l : List Seq) (i : UIdx) :
    peak a l i ≤ peak b l i := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [peak]
    by_cases h : Valid a x
    · rw [ite_eq_left h, ite_eq_left (show Valid b x from g h)]
      exact max_le_max le_rfl ih
    rw [ite_eq_right h]
    split
    · exact ih.trans (le_max_right _ _)
    exact ih

/-- The eventual maximum of any prescribed finite set of valid losses. -/
public def loss (b : Budget) (f : Frame) : Seq := peak b f

local notation "low" => loss Budget.base

lemma loss_ge {b : Budget} {x : Seq} (h : Valid b x) :
    Later fun f => ∀ i, x i ≤ loss b f i :=
  ⟨[x], fun _ g i => peak_ge _ i x h _ (g (List.mem_singleton.mpr rfl))⟩

lemma low_ge (c : ℝ) : Later fun f => ∀ i, c ≤ low f i :=
  loss_ge (x := fun _ => c) (Budget.base.const _)

lemma exists_high (f : Frame) :
    ∃ n : ℕ, 2 ≤ n ∧ Ev ((2 : ℝ) ≤ low f inferInstance → low f inferInstance ^ cap ≤ n) := by
  have h : exp (low f inferInstance) ≲ 1 := peak_valid Budget.base f
  obtain ⟨C, hC⟩ := bound_one_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (C^cap)
  refine ⟨n+2, Nat.le_add_left .., ?_⟩
  filter_upwards [hC] with i hi h₂
  have hb := (le_add_of_nonneg_right zero_le_one).trans
    ((add_one_le_exp _).trans ((le_abs_self _).trans hi))
  exact (pow_le_pow_left₀ (zero_le_two.trans h₂) hb _).trans
    (hn.le.trans (Nat.cast_le.mpr (Nat.le_add_right ..)))

public def high (f : Frame) : Seq := nat (exists_high f).choose

/-- Scale conditions for the slots adjacent to the film variables. Only
adjacent slots need gap proofs. -/
@[expose] public def FinSlot (x : Seq) : Prop := Large x ∧ @x ≲ 1
@[expose] public def InfSlot (x : Seq) : Prop := ∀ c : ℝ, Ev (c ≤ x inferInstance)

public theorem fin_seed : FinSlot Two := ⟨large_two, .const _⟩

public theorem gap_low (x : Seq) (h : FinSlot x) :
    Later fun f => BigOver (low f) x := by
  obtain ⟨C,hC⟩ := bound_one_iff.mp h.2
  refine mono (low_ge (C^cap)) fun f hf => ?_
  filter_upwards [h.1,hC] with i hi gi
  exact ⟨hi, (pow_le_pow_left₀ (zero_le_two.trans hi) ((le_abs_self _).trans gi) _).trans (hf i)⟩

public theorem gap_frame : Later fun f => BigOver (high f) (low f) := by
  refine mono (low_ge 2) fun f hf => ?_
  filter_upwards [(exists_high f).choose_spec.2] with i h
  exact ⟨hf i,h (hf i)⟩

public theorem gap_high (x : Seq) (h : InfSlot x) :
    Later fun f => BigOver x (high f) := by
  refine all _ fun f => ?_
  have hk : (2:ℝ) ≤ (exists_high f).choose := by
    exact_mod_cast (exists_high f).choose_spec.1
  exact (h (((exists_high f).choose : ℝ)^cap)).mono fun g => ⟨hk,g⟩

/-! ## LP constraints -/

local notation:65 x:66 " -ₛ " y:66 => plus x (neg y)

public theorem loss_mono (b c : Budget) (h : b ≤ c) :
    Later fun f => Claim Tag.weak (loss c f -ₛ loss b f) :=
  all _ fun f => Ev.of_forall (show (0:ℝ) ≤ _ + -_ from
    sub_nonneg.mpr (peak_mono h f _))

public theorem charge (b : Budget) (x y : Seq) (h : Le (tol b) x y) :
    Later fun f => Claim Tag.weak (plus (y -ₛ x) (loss b f)) :=
  mono (loss_ge (valid_of_le h)) fun f hf =>
    Ev.of_forall (show 0 ≤ y inferInstance + -(x inferInstance) + loss b f inferInstance from by
      linarith only [hf inferInstance])

public theorem profit_raw (b : Budget) (x y : Seq) (h : ¬Le (tol b) x y) :
    Claim Tag.strict (x -ₛ y) := by
  have hv : Valid b nil := b.const (exp 0)
  have h' := mt (le_of_valid hv (x := x) (y := y)) h
  filter_upwards [ev_not.mpr h'] with i hi
  exact sub_pos.mpr (by simpa [nil] using not_le.mp hi)

public theorem profit (b : Budget) (x y : Seq) (h : ¬Le (tol b) x y) :
    Later fun f => Claim Tag.strict ((x -ₛ y) -ₛ times (high f) (loss b f)) := by
  refine all _ fun f => ?_
  have hv : Valid b (times (high f) (loss b f)) := valid_scale (peak_valid b f) _
  have h' := mt (le_of_valid hv (x := x) (y := y)) h
  filter_upwards [ev_not.mpr h'] with i hi
  change 0 < x i + -(y i) + -(times (high f) (loss b f) i)
  linarith only [not_le.mp hi]

/-! A second, optional way of adding magnitude bounds: as inequalities on
the values themselves rather than on the logs. Used for better interaction
with addition and with the exact algebra of user expressions. -/

local notation "cover " x:arg z:arg =>
  ((Later fun f => Claim Tag.weak (times (low f) z -ₛ x)) ∧
   (Later fun f => Claim Tag.weak (plus (times (low f) z) x)))

local notation "beat " x:arg z:arg =>
  ((Later fun f => Claim Tag.strict (z -ₛ times (high f) x)) ∧
   (Later fun f => Claim Tag.strict (plus z (times (high f) x))))

public theorem cover_base (x y : Seq) (h : @x ≲[Budget.base] @y) :
    (P y → cover x y) ∧ (N y → cover x (neg y)) := by
  have cover_z (z : Seq) (hz : Ev (|y inferInstance| = z inferInstance)) : cover x z := by
    obtain ⟨c,-,hxy⟩ := Budget.bound_base.mp h
    have g : Later (fun f => Ev (|x inferInstance| ≤ low f inferInstance * z inferInstance)) := by
      refine mono (low_ge c) fun f hf => ?_
      filter_upwards [hxy, hz] with i hx hz
      rw [← hz]
      exact hx.trans (mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _))
    refine ⟨mono g fun _ h => ?_, mono g fun _ h => ?_⟩
    · exact h.mono fun h => sub_nonneg.mpr ((le_abs_self _).trans h)
    · exact h.mono fun h => neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans h)
  exact ⟨fun g => cover_z _ (Ev.mono g abs_of_nonneg), fun g => cover_z _ (Ev.mono g abs_of_nonpos)⟩

public theorem beat_all (b : Budget) (x y : Seq) (h : @x ≺[b] @y) :
    (P y → beat x y) ∧ (N y → beat x (neg y)) := by
  have beat_z (z : Seq) (hz : Ev (|y inferInstance| = z inferInstance)) : beat x z := by
    have g (f : Frame) : Ev (|high f inferInstance * x inferInstance| < z inferInstance) := by
      let k : ℝ := (exists_high f).choose
      have hk : 0 < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) (exists_high f).choose_spec.1)
      filter_upwards [h.strict.lt_mul (inv_pos.mpr hk), hz] with i hi e
      change |k * _| < _
      rw [abs_mul, abs_of_pos hk, ← e]
      exact (lt_inv_mul_iff₀ hk).mp hi
    refine ⟨all _ fun f => ?_, all _ fun f => ?_⟩
    · exact (g f).mono fun h => sub_pos.mpr ((le_abs_self _).trans_lt h)
    · exact (g f).mono fun h => neg_lt_iff_pos_add.mp ((neg_le_abs _).trans_lt h)
  exact ⟨fun g => beat_z _ (Ev.mono g abs_of_nonneg), fun g => beat_z _ (Ev.mono g abs_of_nonpos)⟩

/-! Standard quantities fit below the lower film slot. -/

@[expose] public def Fixed (x : Seq) : Prop := ∃ c : ℝ, Ev (x inferInstance = c)

public lemma fixed_const (x : Seq) (c : ℝ) (h : x = fun _ => c) : Fixed x := by
  subst x; exact ⟨_, Ev.of_forall rfl⟩

public lemma Fixed.unary {x : Seq} (h : Fixed x) (f : ℝ → ℝ) : Fixed fun i => f (x i) :=
  let ⟨_,g⟩ := h
  ⟨_, g.mono (congrArg f)⟩

public lemma Fixed.binary {x y : Seq} (h : Fixed x) (g : Fixed y) (f : ℝ → ℝ → ℝ) :
    Fixed fun i => f (x i) (y i) :=
  let ⟨_,h⟩ := h
  let ⟨_,g⟩ := g
  ⟨_, (h.and g).mono fun p => congrArg₂ f p.1 p.2⟩

public lemma fixed_eq (x y : Seq) (h : EE x y) : (Fixed x → Fixed y) ∧ (Fixed y → Fixed x) := by
  constructor <;> rintro ⟨c,g⟩
  · exact ⟨c, (g.and h).mono fun p => p.2.symm.trans p.1⟩
  · exact ⟨c, (g.and h).mono fun p => p.2.trans p.1⟩

public lemma fits (x : Seq) (h : Fixed x) :
    (Later fun f => Claim .weak (low f -ₛ x)) ∧ (Later fun f => Claim .weak (plus (low f) x)) := by
  obtain ⟨c,h⟩ := h
  refine ⟨mono (low_ge c) fun f hf => ?_, mono (low_ge (-c)) fun f hf => ?_⟩
  · filter_upwards [h] with i hi
    exact sub_nonneg.mpr (hi.le.trans (hf i))
  · filter_upwards [h] with i hi
    exact neg_le_iff_add_nonneg.mp ((neg_le_neg hi.ge).trans (hf i))

/-- Tighten a strict inequality between fixed quantities. -/
public theorem tighten (x y : Seq) (h : ¬ Le Tolerance.exact x y) (hx : Fixed x) (hy : Fixed y) :
    Later fun f => Claim .weak (times (low f) (x -ₛ y) -ₛ one) := by
  obtain ⟨c,hc⟩ := hx
  obtain ⟨d,hd⟩ := hy
  refine mono (low_ge (1/(c-d))) fun f hf => ?_
  have t : Ev (y inferInstance < x inferInstance) := notEL x y h
  filter_upwards [hc, hd, t] with i hx hy ht
  change 0 ≤ low f i * (x i - y i) - 1
  refine sub_nonneg.mpr ((div_le_iff₀ (sub_pos.mpr ht)).mp ?_)
  rw [hx, hy]
  exact hf i

public theorem loss_not_le (b c : Budget) (h : ¬ b ≤ c) :
    Later fun f => Claim .strict (loss b f -ₛ times (high f) (loss c f)) := by
  obtain ⟨x,h⟩ := not_forall.mp (show ¬∀ x : Seq, b.ok @x → c.ok @x from h)
  obtain ⟨hb,hc⟩ := Classical.not_imp.mp h
  have h₁ := ofBudget b x one (b.bound_one.mpr hb)
  have h₂ := ofNotBudget c x one (mt c.bound_one.mp hc)
  obtain ⟨g,k⟩ := h₁ h₂.1
  refine mono (combine _ _ (charge _ _ _ k) (profit _ _ _ (h₂.2 g))) fun f p => ?_
  filter_upwards [p.1,p.2] with i p q
  change 0 ≤ (v one i - v x i) + loss b f i at p
  change 0 < (v x i - v one i) - times (high f) (loss c f) i at q
  change 0 < loss b f i - times (high f) (loss c f) i
  linarith only [p,q]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Film

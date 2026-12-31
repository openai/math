module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# The reflecting-boundary slot arithmetic tactic
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra Ultra.Grow Ultra.Auction Ultra.Auction.Film

namespace Market

noncomputable section

/-! ## Slot towers

Include a slot, its log and its iterated log among the LP coefficients.
Here we derive the necessary gap estimates for this. -/

open Real

private def threshold : ℕ := (2^256)^8

private lemma log_two_lower : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr zero_lt_two)
  rw [log_inv] at h
  linarith

private lemma two_threshold : (2:ℝ) ≤ threshold := by
  exact_mod_cast (show 2 ≤ threshold from by decide)

private lemma tiny_log {x : ℝ} (hx : threshold ≤ x) :
    log (x^cap) ≤ x / 2 := by
  have hx₀ := zero_lt_two.trans_le (two_threshold.trans hx)
  have h1 := log_le_sub_one_of_pos (sqrt_pos_of_pos hx₀)
  rw [log_sqrt hx₀.le] at h1
  have h2 : 4 * cap ≤ √x := by
    rw [le_sqrt (by positivity) hx₀.le]
    exact le_trans (by exact_mod_cast (show (4 * cap)^2 ≤ threshold by decide)) hx
  have hs := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg x)
  rw [mul_self_sqrt hx₀.le] at hs
  rw [log_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (show log x ≤ 2 * √x by linarith only [h1])
    (Nat.cast_nonneg cap))
  linarith only [hs]

private lemma big_gap {x : ℝ} (h : threshold ≤ log x) (p : 0 < x) :
    2 ≤ log x ∧ log x ^ cap ≤ x := by
  have h₂ := two_threshold.trans h
  have q := zero_lt_two.trans_le h₂
  refine ⟨h₂, (log_le_log_iff (pow_pos q _) p).mp ?_⟩
  exact (tiny_log h).trans (half_le_self q.le)

private def hop (n : ℕ) := 2 ^ n

private lemma rises (n : ℕ) : n ≤ hop n := n.lt_two_pow_self.le

private lemma hop_mono : Monotone hop :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) h

private lemma hop_pos (n : ℕ) : (0:ℝ) < (hop n : ℝ) :=
  Nat.cast_pos.mpr (Nat.two_pow_pos n)

private lemma log_hop (n : ℕ) : n / 2 ≤ log (hop n) := by
  simpa only [hop, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_one_div]
    using mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg n)

private lemma pow_le_hop {n : ℕ} (h : threshold ≤ n) :
    (n:ℝ)^cap ≤ hop n :=
  let h' := (Nat.cast_le (α := ℝ)).mpr h
  let p := (zero_lt_two.trans_le two_threshold).trans_le h'
  (log_le_log_iff (pow_pos p _) (hop_pos n)).mp ((tiny_log h').trans (log_hop n))

private lemma twice (n : ℕ) : (n:ℝ) * 2 ≤ hop n := by
  have : n * 2 ≤ hop n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [hop, pow_succ]
      exact Nat.mul_le_mul_right _ n.lt_two_pow_self
  exact_mod_cast this

private lemma log_twice (n : ℕ) {x : ℝ} (h : (hop (hop n) : ℝ) ≤ x) :
    (n:ℝ) ≤ log x := by
  apply le_trans _ ((log_hop _).trans (log_le_log (hop_pos _) h))
  exact (le_div_iff₀ zero_lt_two).mpr (twice _)

private def pad (n : ℕ) := hop^[6] n

private lemma grows (n k : ℕ) : n ≤ hop^[k] n := by
  induction k with
  | zero => exact le_rfl
  | succ _ h => rw [Function.iterate_succ_apply']; exact h.trans (rises _)

private lemma pad_ge (n : ℕ) : n ≤ pad n := grows n 6

private lemma pad_large {n : ℕ} (h : 1 ≤ n) :
    threshold ≤ pad n ∧ (2:ℝ)^cap ≤ pad n := by
  have h4 := hop_mono.iterate 4 h
  have h5 : threshold ≤ hop (hop^[4] n) := by
    rw [threshold, ← pow_mul]
    have h4' : 256 * 8 ≤ hop^[4] n := le_trans (by decide) h4
    exact hop_mono h4'
  refine ⟨h5.trans (rises _), le_trans ?_ (pow_le_hop h5)⟩
  exact pow_le_pow_left₀ zero_le_two (two_threshold.trans (Nat.cast_le.mpr h5)) _

private lemma reach {n : ℕ} (h : 1 ≤ n) {x : ℝ} (hx : (Slot.step n : ℝ) ≤ x * 2) :
    (pad n : ℝ)^cap ≤ log (log x) ∧ threshold ≤ log (log x) := by
  let i := hop (pad n)
  let j := hop (hop (hop (hop i)))
  have h12 : hop j ≤ Slot.step n :=
    ((Slot.step_spec n).tower 12 (by decide)).le
  have hj : (j:ℝ) ≤ x := le_of_mul_le_mul_right
    ((twice j).trans ((Nat.cast_le.mpr h12).trans hx)) zero_lt_two
  have bound := log_twice i <| log_twice _ hj
  have hp := (pad_large h).1
  exact ⟨(pow_le_hop hp).trans bound, (Nat.cast_le.mpr (hp.trans (rises _))).trans bound⟩

public theorem looseLink (x : Seq) (n : ℕ) (l : 2 ≤ n)
    (h : Ev ((Slot.step n : ℝ) ≤ x inferInstance * 2)) :
    BigOver (v (v x)) (fun _ => n) :=
  h.mono fun g => ⟨show (2:ℝ) ≤ n by exact_mod_cast l,
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (pad_ge n)) _).trans
      (reach (by omega) g).1⟩

private lemma span {n : ℕ} (h : 1 ≤ n) {x : ℝ} (hx : (Slot.step n : ℝ) ≤ x) :
    (pad n : ℝ)^cap ≤ log (log x) ∧ threshold ≤ log (log x) :=
  reach h <| hx.trans (by
    have : 0 ≤ x := (Nat.cast_nonneg _).trans hx
    rw [mul_two]; exact le_add_of_nonneg_right this)

variable [Request]

public def anchor : Seq := fun _ => pad Request.k

public theorem anchor_gap : BigOver anchor Two :=
  Ev.of_forall ⟨le_rfl, (pad_large Request.pos).2⟩

public theorem anchor_finite : FinSlot anchor := ⟨big_large _ _ anchor_gap, .const _⟩

/-- A slot high enough to include its log and iterated log as slots. -/
@[expose] public def Rung (x : Seq) : Prop :=
  Ev ((Slot.step Request.k : ℝ) ≤ x inferInstance)

private lemma two_step : (2:ℝ) ≤ Slot.step Request.k := by
  exact_mod_cast Nat.succ_le_of_lt ((show 1 ≤ Request.k from Request.pos).trans_lt
    (Slot.lt_step _))

variable (x : Seq)

private lemma conditions (h : Rung x) :
    Ev (0 < x inferInstance ∧ 0 < log (x inferInstance) ∧
        threshold ≤ log (x inferInstance) ∧ threshold ≤ log (log (x inferInstance))) := by
  filter_upwards [h] with i hi
  have p := (one_lt_two.trans_le two_step).trans_le hi
  have q := log_pos p
  have t := (span Request.pos hi).2
  exact ⟨zero_lt_one.trans p, q, t.trans <| (log_le_sub_one_of_pos q).trans
    (sub_le_self _ zero_le_one), t⟩

public theorem gap_base (h : Rung x) : BigOver (v (v x)) anchor :=
  (anchor_finite.1.and h).mono fun p => ⟨p.1, (span Request.pos p.2).1⟩

public theorem gap_one (h : Rung x) : BigOver x (v x) :=
  (conditions x h).mono fun p => big_gap p.2.2.1 p.1

public theorem gap_two (h : Rung x) : BigOver (v x) (v (v x)) :=
  (conditions x h).mono fun p => big_gap p.2.2.2 p.2.1

public theorem rung_fin (h : Rung x) (g : Fixed x) : FinSlot x := by
  refine ⟨big_large _ _ (gap_one x h), ?_⟩
  obtain ⟨c,g⟩ := g
  exact bound_one_iff.mpr ⟨|c|, g.mono fun e => le_of_eq (congrArg _ e)⟩

omit [Request] in
private theorem log_inf (h : InfSlot x) : InfSlot (v x) :=
  fun c => (h (exp c)).mono fun g => (le_log_iff_exp_le ((exp_pos _).trans_le g)).mpr g

omit [Request] in
public theorem loglog_inf (h : InfSlot x) : InfSlot (v (v x)) :=
  log_inf _ (log_inf _ h)

/-- Canonical LP chip for slot `q`. -/
@[expose] public def chip (f : UIdx → ℚ → ℕ) (q : ℚ) : Seq :=
  fun i => f i q

private theorem link (f : UIdx → ℚ → ℕ) (q : ℚ) (h : Rung (chip f q))
    (g : Ev ((Slot.step (f inferInstance q) : ℝ) ≤ x inferInstance)) :
    BigOver (v (v x)) (chip f q) := by
  filter_upwards [h,g] with i hi gi
  have p := two_step.trans hi
  have t : 1 ≤ f i q := Nat.one_le_cast.mp (one_le_two.trans p)
  exact ⟨p, (pow_le_pow_left₀ (zero_le_two.trans p)
    (Nat.cast_le.mpr (pad_ge _)) _).trans (span t gi).1⟩

section
variable (r : ℚ → Prop) (f : UIdx → ℚ → ℕ) (sp : ∀ i, Slot.Spaced r (f i))
include sp

public theorem rung (q : ℚ) (hq : r q) : Rung (chip f q) :=
  Ev.of_forall (Nat.cast_le.mpr ((sp _).start hq))

public theorem gap (p q : ℚ) (hp : r p) (hq : r q) (lt : p < q) :
    BigOver (v (v (chip f q))) (chip f p) :=
  link _ _ _ (rung r f sp _ hp) (Ev.of_forall (Nat.cast_le.mpr ((sp _).gap hp hq lt)))

end

/-! ## Specific palettes -/

omit [Request] in
public theorem fixed_chip (f : ℚ → ℕ) (q : ℚ) :
    Fixed (chip (fun _ => f) q) := ⟨_, Ev.of_forall rfl⟩

variable [Design]

public theorem design_sp : Slot.Spaced Slot.Coarse c := Design.spaced

public theorem point_sp [Moment] : Slot.Spaced Slot.Valid S := Moment.full.toSpaced

public theorem agree (ms : UIdx → Moment) (q : ℚ) (hq : Slot.Coarse q) :
    chip (fun _ => c) q = chip (fun i => @S _ _ (ms i)) q :=
  funext fun i => congrArg _ (@S_eq_c _ _ _ (ms i) hq).symm

variable [Scene]

@[expose] public def palette : UIdx → ℚ → ℕ := fun _ => S

public theorem scene_sp (i : UIdx) : Slot.Spaced Slot.Valid (palette i) :=
  @point_sp _ _ (@Scene.moment _ _ _ i)

public theorem fixed_coarse (q : ℚ) (hq : Slot.Coarse q) :
    Fixed (chip palette q) := by
  change Fixed (chip (fun i => @S _ _ (@Scene.moment _ _ _ i)) q)
  rw [← agree _ q hq]
  exact fixed_chip c q

omit [Request] [Design] [Scene] in
private theorem valid_top : Slot.Valid 1000 := by decide

public theorem inf_fine (sp : Sparse) (q : ℚ) (hq : Slot.Valid q) (lt : 200 < q) :
    InfSlot (chip palette q) := by
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact (Sparse.infinite hq lt n).mono fun g => hn.le.trans (Nat.cast_le.mpr g)

/-- Bounded fine-slot regime. -/
public def Quiet : Prop := Nat.cast (S 1000) ≲ 1

public theorem casesFalse : (Quiet → False) → (Sparse → False) → False :=
  fun f g => scene_cases.elim f g

omit [Scene] in
public theorem block_quiet [Block] : @Quiet _ _ Block.scene :=
  Bound.const (s 1000)

omit [Request] [Design] [Scene] in
private theorem bounded_nat (f : Hy ℕ) (n : ℕ) (h : Ev (f ≤ n)) :
    Fixed (fun _ => f) := by
  induction n with
  | zero => exact ⟨(0:ℕ), h.mono fun g => congrArg _ (Nat.eq_zero_of_le_zero g)⟩
  | succ n ih =>
    by_cases g : Ev (f = n+1)
    · exact ⟨_, g.mono fun e => congrArg _ e⟩
    exact ih ((h.and (ev_not.mpr g)).mono fun p => Nat.le_of_lt_succ (lt_of_le_of_ne p.1 p.2))

public theorem quiet_fixed (h : Quiet) (q : ℚ) (hq : Slot.Valid q) :
    Fixed (chip palette q) := by
  obtain ⟨C,h⟩ := bound_one_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine bounded_nat (S q) n ?_
  filter_upwards [h] with i hi
  apply le_trans _ (Nat.cast_le.mp (((le_abs_self _).trans hi).trans hn.le))
  rcases hq.2.1.lt_or_eq with g|rfl
  · exact (Slot.lt_step _).le.trans (S_step hq valid_top g)
  exact le_rfl

/-- The final slot: minus log d. -/
@[expose] public def dark : Seq := fun _ => -log d

public theorem dark_inf : InfSlot dark := log_infinite

public theorem dark_rung : Rung dark := dark_inf _

public theorem dark_gap (q : ℚ) (hq : Slot.Valid q) (lt : q < 1000) :
    BigOver (v (v dark)) (chip palette q) := by
  refine link _ _ _ (rung _ _ scene_sp q hq) ?_
  filter_upwards [log_large 1] with i hi
  rw [pow_one] at hi
  exact (Nat.cast_le.mpr (S_step hq valid_top lt)).trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hi)

public theorem dark_top : BigOver dark (chip palette 1000) := by
  filter_upwards [log_large cap, rung _ _ scene_sp _ valid_top] with i hi h
  have h₂ := two_step.trans h
  exact ⟨h₂, (pow_le_pow_left₀ (zero_le_two.trans h₂)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) _).trans hi⟩

public theorem dark_eq : v (fun _ => d) = neg dark :=
  funext fun _ => (neg_neg _).symm

public theorem dark_eq2 : v (v (fun _ => d)) = v dark :=
  funext fun _ => (log_neg_eq_log _).symm

public theorem dark_eq3 : v (neg (v (fun _ => d))) = v dark := rfl

local notation "tangent " n:arg z:arg =>
  times (pow dark n) (plus (v z) (neg (times (nat n) (v dark))))

/-- Upper-bound logs by the tangent bound based at a large power of
the final slot. Used particularly on logs-of-logs, e.g. when `|log x|`
is at most polynomial-sized in that slot. -/
public theorem log_upper (n : ℕ) (z : Seq) (hz : NZ z) :
    (P z → Le Tolerance.exact (tangent n z) z) ∧
    (N z → Le Tolerance.exact (tangent n z) (neg z)) := by
  have h : Ev ((tangent n z) inferInstance ≤ |z inferInstance|) := by
    filter_upwards [hz, dark_inf 1] with i hz hd
    have p := pow_pos (zero_lt_one.trans_le hd) n
    have u := log_le_sub_one_of_pos (div_pos (abs_pos.mpr hz) p)
    rw [log_div (abs_ne_zero.mpr hz) p.ne', log_abs, log_pow] at u
    exact (le_div_iff₀' p).mp (u.trans (sub_le_self _ zero_le_one))
  exact ⟨fun p => (h.and p).mono fun g => g.1.trans_eq (abs_of_nonneg g.2),
    fun p => (h.and p).mono fun g => g.1.trans_eq (abs_of_nonpos g.2)⟩

end

/-! ## Extra solver facts -/

public theorem slot_pos [Request] (x y : Seq) (eq : x = y) (r : Rung y) :
    P x ∧ NZ x := by
  subst x
  have h := big_large _ _ (gap_one _ r)
  exact ⟨Ev.mono h fun g => zero_le_two.trans g,
    Ev.mono h fun g => (zero_lt_two.trans_le g).ne'⟩

public theorem slot_fixed (x y : Seq) (eq : x = y) (h : Fixed y) : Fixed x :=
  eq.symm ▸ h

public theorem k_rule [Request] (x : Seq) (eq : x = fun _ => (Request.k : ℝ)) :
    P x ∧ NZ x ∧ EL x anchor ∧ EL (v x) anchor := by
  subst x
  have h : (0:ℝ) < Request.k := Nat.cast_pos.mpr Request.pos
  have g : (Request.k:ℝ) ≤ pad Request.k := Nat.cast_le.mpr (pad_ge _)
  exact ⟨Ev.of_forall h.le, Ev.of_forall h.ne', Ev.of_forall g,
    Ev.of_forall ((Real.log_le_sub_one_of_pos h).trans
      ((sub_le_self _ zero_le_one).trans g))⟩

public theorem d_rule [Request] [Design] (ms : UIdx → Moment) (x : Seq)
    (eq : x = fun i => @d _ _ (ms i)) :
    P x ∧ NZ x ∧ N (v x) ∧ NZ (v x) := by
  subst x
  have p := fun i => @d_pos _ _ (ms i)
  have n := fun i => Real.log_neg (p i) (@d_lt_one _ _ (ms i))
  exact ⟨Ev.of_forall (p _).le, Ev.of_forall (p _).ne',
    Ev.of_forall (n _).le, Ev.of_forall (n _).ne⟩

public theorem refl_seq (x : Seq) : x = x := rfl

public theorem log_seq (x y : Seq) : x = y → v x = v y := congrArg _

/-! ## Slot numbers

Internally use canonical, constructor-headed representatives. Equality with
input syntax can use definitional reduction (including of scientific notation).
-/

@[expose] public def key (i d : ℕ) (ok : (i.gcd d.succ).beq 1 = true) : ℚ where
  num := i
  den := d.succ
  den_nz := Nat.succ_ne_zero d
  reduced := Nat.eq_of_beq_eq_true ok

private lemma key_top (m n : ℕ) (p : ℕ) (nz : p ≠ 0) (h : p < (2^m)^n * 2) :
    p.log2 ≤ m*n := by
  refine Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr ?_)
  rw [pow_succ, pow_mul]; exact h

public theorem key_valid (q : ℚ)
    (h : (decide (0 ≤ q) && decide (q ≤ 1000) &&
      q.den.blt ((((Nat.pow 2 256).pow 256)).mul 2)) = true) :
    Slot.Valid q := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, key_top 256 256 _ q.den_nz (Nat.blt_eq.mp h.2)⟩

public theorem key_coarse (q : ℚ) (v : Slot.Valid q)
    (h : decide (q ≤ 200) = true) :
    Slot.Coarse q := ⟨v, of_decide_eq_true h⟩

public theorem key_after (q : ℚ) (h : decide (200 < q) = true) : 200 < q :=
  of_decide_eq_true h

public theorem key_before (q : ℚ) (h : decide (q < 1000) = true) : q < 1000 :=
  of_decide_eq_true h

public theorem key_lt (p q : ℚ) (h : decide (p < q) = true) : p < q :=
  of_decide_eq_true h

meta section

open Lean Meta

private def tru := mkConst ``Grow.rflTrue

/-- The canonical representation. Input should be a nonnegative rat. -/
public def keyExpr (q : Rat) : Expr :=
  call ``key #[num q.num.toNat, num (q.den-1), tru]

/-- Proof of validity for `keyExpr q`. Requires a valid q. -/
public def validProof (q : Rat) : Expr := call ``key_valid #[keyExpr q,tru]

/-- Proof of coarse status for `keyExpr q`. Requires a coarse q. -/
public def coarseProof (q : Rat) : Expr := call ``key_coarse #[keyExpr q,validProof q,tru]

/-- Proof for a strict inequality of valid keys. -/
public def ltProof (p q : Rat) : Expr := call ``key_lt #[keyExpr p,keyExpr q,tru]

private abbrev ReadKey := StateT Nat Option

private partial def rat? (e : Expr) : ReadKey Rat := do
  guard ((← get) < 32)
  modify (· + 1)
  let q ← parse (Build.head e)
  guard (q.num.natAbs.log2 ≤ 70000 && q.den.log2 ≤ 70000)
  return q
where
  parse (e : Expr) : ReadKey Rat := do
    match_expr (meta := false) e with
    | OfNat.ofNat _ n _ => return ← n.rawNatLit?.map (fun i => (i : Rat))
    | OfScientific.ofScientific _ _ n b d =>
      let i ← n.rawNatLit?
      let j ← d.rawNatLit?
      guard (j ≤ 256)
      if b.isConstOf ``Bool.true then return OfScientific.ofScientific i true j
      guard (b.isConstOf ``Bool.false)
      return OfScientific.ofScientific i false j
    | HAdd.hAdd _ _ _ _ x y => return (← rat? x) + (← rat? y)
    | HSub.hSub _ _ _ _ x y => return (← rat? x) - (← rat? y)
    | HMul.hMul _ _ _ _ x y => return (← rat? x) * (← rat? y)
    | HDiv.hDiv _ _ _ _ x y => return (← rat? x) / (← rat? y)
    | HPow.hPow _ _ _ _ x n =>
      let k ← n.nat?
      let q ← rat? x
      guard (k ≤ 256 && k * (q.num.natAbs.log2 + q.den.log2) ≤ 150000)
      return q ^ k
    | Inv.inv _ _ x => return (← rat? x)⁻¹
    | Neg.neg _ _ x => return -(← rat? x)
    | _ => failure

/-- Try to parse a rational literal for a valid slot. On success input
is definitionally equal (all transparency) to `keyExpr` of the result. -/
public def readKey? (e : Expr) : MetaM (Option Rat) := do
  if e.hasLooseBVars then return none
  let some q := (rat? e).run' 0 | return none
  if q < 0 || q > 1000 || q.den.log2 > 65536 then return none
  unless ← withTransparency .all (fitsDefEq e (keyExpr q)) do return none
  return some q

/-! ## Backend

Some public building blocks for other tactics. As in the rest of Price,
caller responsible for expression hygiene, correct types and solver syntax.
-/

/-- A parsed token (or other occurrence) equal to a palette entry. -/
public structure Hit where
  /-- Valid rational key -/
  q : Rat
  /-- Proof that `keyExpr q` is in scope -/
  scope : Expr
  /-- LP atom (typically `Token.atom`) to specialize -/
  atom : Expr
  /-- Proof of exact equality `atom = chip palette (keyExpr q)` -/
  eq : Expr

structure Deck where
  req : Expr
  r : Expr
  palette : Expr
  sp : Expr
  hits : Array Hit

def Deck.args (d : Deck) : Array Expr := #[d.req,d.r,d.palette,d.sp]

/-- Fixed or infinite status. -/
inductive Status where
  | fixed (pf : Expr)
  | inf (pf : Expr)

/-- Work state, building slots from low to high. -/
public structure Book where
  req : Expr
  problem : Problem
  slots : Slots := {}
  last : Option Hit := none

public def Book.infinite (b : Book) := !b.slots.infinite.isEmpty

public def log (x : Expr) := call ``v #[x]

public def Book.rule (b : Book) (n : Name) (args : Array Expr) : MetaM Book := do
  let t := resultType (← getConstInfo n).type args
  return { b with problem := b.problem.addRule ⟨t,call n args,0⟩ }

/-- Add an LP rewrite rule x → y (proof of x = y), and optionally
rule(s) rewriting also under v up to the given depth. Don't make cycles! -/
public def Book.alias (b : Book) (x y pf : Expr) (logs : Nat) : Book :=
  if x == y then b
  else
    let b := { b with slots.aliases := b.slots.aliases.insert x (y,pf) }
    match logs with
    | 0 => b
    | n+1 => b.alias (log x) (log y) (call ``log_seq #[x,y,pf]) n

public def triple (req x rungProof gapProof : Expr) : Array (Expr × Expr) :=
  #[(log (log x), gapProof),
    (log x, call ``gap_two #[req,x,rungProof]),
    (x, call ``gap_one #[req,x,rungProof])]

public def refl (x : Expr) := call ``refl_seq #[x]

public def same (x y : Expr) : MetaM Bool :=
  if x == y then pure true
  else if x.hasLooseBVars || y.hasLooseBVars then pure false
  else fitsDefEq x y

/-- Start with anchor and request size facts. -/
public def start (p : Problem) (req : Expr) : MetaM Book := do
  let x := call ``anchor #[req]
  let mut b : Book := { req, problem := p, slots := {
    finite := #[(x,call ``anchor_gap #[req])]
    top := call ``anchor_finite #[req] }}
  for t in p.tokens do
    if t.body.isAppOfArity ``Request.k 1 then
      if ← same t.body.appArg! req then
        b ← b.rule ``k_rule #[req,t.atom,refl t.atom]
  return b

/-- Lay out a palette in the slot hierarchy (finite and infinite).
Fixed hits must form an initial segment. -/
def fill (d : Deck) (status : Rat → Status) (b : Book) : MetaM Book := do
  let mut b := b
  for h in d.hits.mergeSort (fun h g => h.q ≤ g.q) do
    let q := keyExpr h.q
    let x := call ``chip #[d.palette,q]
    let rungProof := call ``rung (d.args ++ #[q,h.scope])
    b := b.alias h.atom x h.eq 2
    b ← b.rule ``slot_pos #[d.req,h.atom,x,h.eq,rungProof]
    let s := status h.q
    if let .fixed pf := s then b ← b.rule ``slot_fixed #[h.atom,x,h.eq,pf]
    if b.last.any (fun g => g.q == h.q) then continue
    let gapProof := match b.last with
      | none => call ``gap_base #[d.req,x,rungProof]
      | some g => call ``gap (d.args ++ #[keyExpr g.q,q,g.scope,h.scope,ltProof g.q h.q])
    b := { b with last := some h }
    match s with
    | .fixed pf =>
      b := { b with slots := { b.slots with
        finite := b.slots.finite ++ triple d.req x rungProof gapProof
        top := call ``rung_fin #[d.req,x,rungProof,pf] }}
    | .inf pf =>
      let proof := if b.infinite then gapProof else call ``loglog_inf #[x,pf]
      b := { b with slots.infinite := b.slots.infinite ++ triple d.req x rungProof proof }
  return b

public def Book.finish (b : Book) : MetaM Expr := b.problem.finish b.slots

def static (b : Book) (r values spaced : Expr) (hits : Array Hit) : MetaM Expr := do
  let deck : Deck := ⟨b.req,r,wrap values,wrap spaced,hits⟩
  let b ← fill deck (fun q => .fixed (call ``fixed_chip #[values,keyExpr q])) b
  b.finish

/-- Helper for backends using a spaced *static* palette. Also recognizes
the `Request.k` token. Arguments

* `req : Request`
* `r : ℚ → Prop`
* `values : ℚ → ℕ`
* `spaced` proof of `Slot.Spaced r values`
* hits relative to scope `r`, palette `(fun _ => values)`.

Proof fields must be correct; hit atoms should be opaque LP atoms
(not involving synthetic chip atoms).
-/
public def solveStatic (p : Problem) (req r values spaced : Expr) (hits : Array Hit) :
    MetaM Expr := do
  static (← start p req) r values spaced hits

/-! ## Scene -/

def inDark (args : Array Expr) (b : Book) (ds : Array Expr) : Book := Id.run do
  if ds.isEmpty then return b
  let x := call ``dark args
  let mut b := b
  for d in ds do
    let y := log d
    b := b.alias y (call ``neg #[x]) (call ``dark_eq args) 0
    b := b.alias (log y) (log x) (call ``dark_eq2 args) 1
    b := b.alias (log (call ``neg #[y])) (log x) (call ``dark_eq3 args) 1
  let proof ← do
    if b.infinite then
      if let some h := b.last then
        if h.q == 1000 then
          -- Stop with only the dark slot; its logs need not
          -- dominate the very final slot.
          pure none
        else
          let q := keyExpr h.q
          pure (some (call ``dark_gap (args ++ #[q,h.scope,call ``key_before #[q,tru]])))
      else unreachable!
    else pure (some (call ``loglog_inf #[x,call ``dark_inf args]))
  let extra := match proof with
    | none => #[(x,call ``dark_top args)]
    | some pf => triple b.req x (call ``dark_rung args) pf
  return { b with slots.infinite := b.slots.infinite ++ extra }

def solveScene (b : Book) (design scene : Expr) (hits : Array Hit) (ds : Array Expr) :
    MetaM Expr := do
  let args := #[b.req,design,scene]
  let b ←
    if ds.isEmpty then pure b
    else b.problem.logs.foldlM (fun b z => b.rule ``log_upper (args ++ #[num 8,z])) b
  let deck : Deck := ⟨b.req,mkConst ``Slot.Valid,call ``palette args,call ``scene_sp args,hits⟩
  let solve (s : Rat → Status) : MetaM Expr := do
    (inDark args (← fill deck s b) ds).finish
  let coarse (q : Rat) : Status :=
    .fixed (call ``fixed_coarse (args ++ #[keyExpr q,coarseProof q]))
  unless hits.any (fun h => 200 < h.q) do return ← solve coarse
  let quiet (h : Expr) : MetaM Expr :=
    solve fun q => .fixed (call ``quiet_fixed (args ++ #[h,keyExpr q,validProof q]))
  let sparse (h : Expr) : MetaM Expr :=
    solve fun q => if q ≤ 200 then coarse q else
      .inf (call ``inf_fine (args ++
        #[h,keyExpr q,validProof q,call ``key_after #[keyExpr q,tru]]))
  if scene.isAppOfArity ``Block.scene 3 then
    return ← quiet (call ``block_quiet scene.getAppArgs)
  let S := call ``Sparse args
  if let some h ← synthInstance? S then return ← sparse h
  let p ← withLocalDeclD `h (call ``Quiet args) fun h => do mkLambdaFVars #[h] (← quiet h)
  let q ← withLocalDeclD `h S fun h => do mkLambdaFVars #[h] (← sparse h)
  return call ``casesFalse (args ++ #[p,q])

def scale (e : Expr) :=
  e.isAppOfArity ``d 3 || e.isAppOfArity ``Block.scale 4

def slot (e : Expr) :=
  e.isAppOfArity ``S 4 || e.isAppOfArity ``s 4

def spatial (e : Expr) := scale e || slot e

def designSlot (e : Expr) := e.isAppOfArity ``c 3 -- Request Design q

def coarseHits (p : Problem) (args : Array Expr) : MetaM (Array Hit) := do
  let mut hits := #[]
  for t in p.tokens do
    if designSlot t.body then
      let some q ← readKey? t.body.appArg! | continue
      if q ≤ 200 && (← same t.body.appFn! (call ``c args)) then
        hits := hits.push ⟨q,coarseProof q,t.atom,refl t.atom⟩
  return hits

-- In Scene mode, moment is internal (body with loose bvar 0), from scene.
-- Otherwise moment itself is fixed.

def withMoments (b : Book) (design moment : Expr) (scene? : Option Expr)
    (cs : Array Hit) : MetaM Expr := do
  let mut b := b
  let ms := wrap moment
  let mut hits := cs.map fun h =>
    { h with
      scope := validProof h.q
      eq := call ``agree #[b.req,design,ms,keyExpr h.q,h.scope] }
  let mut ds := #[]
  let args := #[b.req,design,moment]
  let values := call ``S args
  for t in b.problem.tokens do
    let e := t.body
    if slot e then
      let some q ← readKey? e.appArg! | continue
      if ← same (wrap e.appFn!) (wrap values) then
        hits := hits.push ⟨q,validProof q,t.atom,refl t.atom⟩
    else if scale e then
      if ← same (wrap e) (wrap (call ``d args)) then
        ds := ds.push t.atom
        b ← b.rule ``d_rule #[b.req,design,ms,t.atom,refl t.atom]
  if let some scene := scene? then return ← solveScene b design scene hits ds
  static b (mkConst ``Slot.Valid) values (call ``point_sp args) hits

public def backend : Backend := fun p => do
  let hasMoment := p.tokens.any (fun t => spatial t.body)
  let hasDesign := hasMoment || p.tokens.any (fun t => designSlot t.body)
  unless hasDesign || p.tokens.any (fun t => t.body.isAppOf ``Request.k) do return ← p.finish
  let some req ← synthInstance? (mkConst ``Request) | p.finish
  let b ← start p req
  unless hasDesign do return ← b.finish
  let some design ← synthInstance? (call ``Design #[req]) | b.finish
  let args := #[req,design]
  let cs ← coarseHits p args
  if hasMoment then
    let s? ← synthInstance? (call ``Scene args)
    let internal := p.tokens.any (fun t => spatial t.body && t.body.hasLooseBVars)
    unless internal && s?.isSome do
      if let some moment ← synthInstance? (call ``Moment args) then
        return ← withMoments b design moment none cs
    if let some scene := s? then
      let moment := call ``Scene.moment (args ++ #[scene,.bvar 0])
      return ← withMoments b design moment (some scene) cs
  static b (mkConst ``Slot.Coarse) (call ``c args) (call ``design_sp args) cs

end
end Market

public meta section

def priceOptions : Auction.Options where
  backend := Market.backend
  unfold n := n == ``h || n == ``M || n == ``m
  rigid n := n == ``c || n == ``s || n == ``S

/-- Like `aprice`, with automatic scale and slot handling. -/
scoped elab &"price" "[" hs:term,* "]" : tactic => evalWith priceOptions hs.getElems

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

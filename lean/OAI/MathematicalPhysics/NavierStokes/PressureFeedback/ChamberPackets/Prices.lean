module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Setup
public import OAI.Analysis.AsymptoticField.Growth
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback.ChamberPackets
noncomputable section

open Filter Set Analysis.AsymptoticField

namespace Note

/-! ## Finite price indices -/

private def priority : Note → ℚ
  | .L | .V => 0
  | .low q | .a q | .small q | .big q | .x q => q

private def decode (j : ℕ) (q : ℚ) : Note :=
  match j with
  | 0 => .L
  | 1 => .low q
  | 2 => .a q
  | 3 => .small q
  | 4 => .V
  | 5 => .big q
  | _ => .x q

lemma finite_lit : Set.Finite {q | lit q} := by
  let N : ℕ := 10 ^ 100
  refine ((finite_Icc (-(N : ℤ)) N).image2 (fun (i : ℤ) j => (i : ℚ) / (j : ℕ))
    (finite_Iic N)).subset ?_
  intro q h
  obtain ⟨hn, hd⟩ := of_decide_eq_true (show lit q from h)
  have : q.num ∈ Icc (-(N : ℤ)) N := ⟨by omega, by omega⟩
  exact ⟨_, this, _, hd, q.num_div_den⟩

lemma finite_valid : Set.Finite {n : Note | n.valid} := by
  refine ((finite_Iic 6).image2 decode finite_lit).subset ?_
  intro n h
  change n.valid = true at h
  have hp : lit n.priority := by
    cases n with
    | L | V => decide
    | big => exact h
    | _ => exact (Bool.and_eq_true_iff.mp h).1
  exact ⟨n.key, by cases n <;> unfold key <;> simp, n.priority, hp, by cases n <;> rfl⟩

/-! ## Exponents in the power tiers -/

private def Power (m : Note) : Bool := decide (0 < m.key ∧ m.key < 6)

private def rate (p : Params) : Note → ℝ
  | .low q => p.S q
  | .a q => p.B q
  | .small q => p.B 1000 * p.S q
  | .big q => p.B 1000 * p.B q
  | _ => p.B 1000

private lemma rate_pos (p : Params) (m : Note) : 0 < rate p m := by
  cases m <;> first
    | exact p.B_pos _
    | exact p.S_pos _
    | exact mul_pos (p.B_pos _) (p.S_pos _)
    | exact mul_pos (p.B_pos _) (p.B_pos _)

/-- The basic separation estimate: each B large, and much larger than an earlier B. -/
private lemma ramp {P : Prop} {r s : ℚ} (C : ℝ) (h : P → r < s) :
    ∀ᶠ p in separated, C ≤ p.B r ∧ (P → p.B r ^ 3 ≤ p.B s) := by
  have hl : Earlier r (fun _ => C) := fun _ _ _ => rfl
  apply (hl.eventually_lt_B.mono (fun _ h => h.le)).and
  by_cases hp : P
  · have hh : Earlier s (fun p => p.B r ^ 3) := by
      intro a b hab
      simp only [Params.B, Params.K, hab r (h hp)]
    exact hh.eventually_lt_B.mono fun _ hi _ => hi.le
  · exact .of_forall fun _ hi => (hp hi).elim

/-- Same tier: separation because the indices are ordered. -/
private lemma rate_same {m n : Note} (hm : m.Power) (hk : m.key = n.key)
    (hi : m.index < n.index) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ p in separated, rate p m * C ≤ rate p n := by
  cases m <;> cases hm <;> cases n <;> cases hk
  case V.refl.V.refl => exact absurd hi (lt_irrefl _)
  all_goals
    simp only [index, neg_lt_neg_iff] at hi
    filter_upwards [ramp (P := True) C (fun _ => hi)] with p h
    simp only [rate, Params.S]
    trop [h.1, h.2 trivial, hC, p.B_pos 1000]

private lemma priority_lt {m : Note} (hm : m.valid) (h : m.key ≤ 4) :
    m.priority < 1000 := by
  cases m with
  | L | V => decide
  | big | x => contradiction
  | _ => exact of_decide_eq_true (Bool.and_eq_true_iff.mp hm).2

/-- Different tiers: compare using B(1000), B(priority) bounds separately on each side.
E.g., jumping from `a q` to `small r`:
B(q) · C · B(r) ≤ max{B(q), B(r)} ^ 3 ≤ B(1000). -/
private lemma rate_cross {m n : Note} (hm : m.Power) (hn : n.Power)
    (vm : m.valid) (vn : n.valid) (hk : m.key < n.key) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ p in separated, rate p m * C ≤ rate p n := by
  filter_upwards [ramp C (priority_lt vm), ramp C (priority_lt vn)] with p h₁ h₂
  cases m <;> cases hm <;> cases n <;> cases hn <;> try contradiction
  all_goals
    simp +decide only [priority, key, true_implies, IsEmpty.forall_iff, and_true] at h₁ h₂
    simp only [rate, Params.S]
    trop [h₁, h₂, hC]

private lemma rate_higher {m n : Note} (hm : m.Power) (hn : n.Power)
    (vm : m.valid) (vn : n.valid) (h : m.before n) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ p in separated, rate p m * C ≤ rate p n := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hk | ⟨hk, hi⟩
  · exact rate_cross hm hn vm vn hk C hC
  · exact rate_same hm hk hi C hC

/-! ## At sufficiently large scale -/

section
variable [Scale] {a b : ℝ}

private lemma compound (a b i) : scalePower (a * b) i = scalePower a i ^ b :=
  Real.rpow_mul (Scale.pos i).le _ _

private lemma compound_div (ha : 0 < a) (b i) :
    scalePower a i ^ (b / a) = scalePower b i := by
  rw [← compound, mul_div_cancel₀ _ ha.ne']

private lemma log_pow (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Ev i, Real.log (scalePower a i) ^ c ≤ scalePower b i := by
  filter_upwards [(scalePower_tendsto ha).eventually
    (isLittleO_log_rpow_rpow_atTop c (div_pos hb ha)).eventuallyLE] with i h
  rw [compound_div ha, Real.norm_of_nonneg (scalePower_pos b i).le] at h
  exact (le_abs_self _).trans h

private lemma exp_dom (a) (hb : 0 < b) :
    Ev i, scalePower a i ≤ Real.exp (scalePower b i) := by
  filter_upwards [(scalePower_tendsto hb).eventually
    (isLittleO_rpow_exp_atTop (a / b)).eventuallyLE] with i h
  rw [compound_div hb, Real.norm_of_nonneg (scalePower_pos a i).le,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  exact h

private lemma exp_pow (hab : a < b) (c : ℝ) :
    Ev i, Real.exp (scalePower a i) ^ c ≤ Real.exp (scalePower b i) := by
  filter_upwards [holds_le_scalePower (sub_pos.mpr hab) c] with i h
  rw [← Real.exp_mul, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left h (scalePower_pos _ _).le).trans ?_
  rw [← scalePower_add_apply, add_sub_cancel]

variable [p : Params] {m : Note}

private lemma pow_eq (hm : m.Power) (i) :
    (bills i).cost m = scalePower (rate p m) i := by
  cases m <;> cases hm <;> rfl

private lemma x_eq (q : ℚ) (i) :
    (bills i).cost (.x q) = Real.exp (scalePower (p.B 700 * q) i) := by
  rw [compound]; rfl

end

private lemma trichotomy (m : Note) : m = .L ∨ m.Power ∨ ∃ q, m = .x q := by
  cases m
  case L => exact .inl rfl
  case x => exact .inr (.inr ⟨_, rfl⟩)
  all_goals exact .inr (.inl rfl)

private lemma positive {q : ℚ} (h : (Note.x q).valid) (p : Params) :
    0 < p.B 700 * q :=
  mul_pos (p.B_pos _) (Rat.cast_pos.mpr
    (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2))

lemma tendsto_cost [p : Params] [Scale] {m : Note} (hm : m.valid) :
    Tendsto (fun i => (bills i).cost m) ultra atTop := by
  rcases trichotomy m with rfl | h | ⟨q, rfl⟩
  · exact Real.tendsto_log_atTop.comp (scalePower_tendsto (p.B_pos 1000))
  · simp_rw [pow_eq h]
    exact scalePower_tendsto (rate_pos p m)
  · simp_rw [x_eq]
    exact Real.tendsto_exp_atTop.comp (scalePower_tendsto (positive hm p))

private lemma higher_pow {m n : Note} (vm : m.valid) (vn : n.valid)
    (h : m.before n) (hn : n.Power) (c : ℝ) (hc : 1 ≤ c) :
    Provided (fun p => p.cost m ^ c ≤ p.cost n) := by
  rcases trichotomy m with rfl | hm | ⟨q, rfl⟩
  · filter_upwards with p scale
    simp_rw [pow_eq hn]
    exact log_pow (p.B_pos 1000) (rate_pos p n) c
  · filter_upwards [rate_higher hm hn vm vn h c hc] with p h scale
    simp_rw [pow_eq hm, pow_eq hn, ← compound]
    exact holds_of_all (scalePower_mono h)
  · cases n <;> cases hn <;> cases h

set_option backward.isDefEq.respectTransparency false in
lemma higher {m n : Note} (vm : m.valid) (vn : n.valid)
    (h : m.before n) (c : ℝ) (hc : 1 ≤ c) :
    Provided (fun p => p.cost m ^ c ≤ p.cost n) := by
  rcases trichotomy n with rfl | hn | ⟨q, rfl⟩
  · cases m <;> cases h
  · exact higher_pow vm vn h hn c hc
  filter_upwards with p scale
  simp_rw [x_eq]
  rcases trichotomy m with rfl | hm | ⟨r, rfl⟩
  · filter_upwards [log_pow (p.B_pos 1000) zero_lt_one c, exp_dom 1 (positive vn p)] with
      i h₁ h₂ using h₁.trans h₂
  · simp_rw [pow_eq hm, ← compound]
    exact exp_dom _ (positive vn p)
  · have hr : r < q := by simpa [before, key, index] using h
    simp_rw [x_eq]
    exact exp_pow (mul_lt_mul_of_pos_left (Rat.cast_lt.mpr hr) (p.B_pos _)) c

end Note

lemma polynomial_le_x [Scale] [p : Params] {q : ℚ} (hq : 0 < q) (a) :
    Ev i, scalePower a i ≤ (bills i).x q := by
  change Ev i, scalePower a i ≤ (bills i).cost (.x q)
  simp_rw [Note.x_eq]
  exact Note.exp_dom a (mul_pos (p.B_pos _) (Rat.cast_pos.mpr hq))

/-! ## Uniform pricing -/

namespace Provided
variable {P Q : CostBounds → Prop}

lemma pure (h : ∀ p, P p) : Provided P :=
  .of_forall fun _ _ => holds_of_all fun _ => h _

lemma mp (h : Provided P) (g : Provided fun p => P p → Q p) : Provided Q := by
  filter_upwards [h, g] with e h g scale
  exact (@h scale).mp g

lemma mono (h : Provided P) (f : ∀ p, P p → Q p) : Provided Q :=
  mp h (pure f)

lemma and (h : Provided P) (g : Provided Q) : Provided (fun p => P p ∧ Q p) :=
  mp g (mono h (fun _ => And.intro))

lemma finite {ι : Type*} {P : ι → CostBounds → Prop} {s : Set ι} (hs : s.Finite)
    (h : ∀ i ∈ s, Provided (P i)) : Provided (fun p => ∀ i ∈ s, P i p) := by
  filter_upwards [(eventually_all_finite hs).2 h] with e h scale
  exact (eventually_all_finite hs).2 fun i hi => h i hi

end Provided

lemma separated_grid (c : ℝ) (hc : 1 ≤ c) : Provided (fun p =>
    (∀ m : Note, m.valid → 2 ^ c ≤ p.cost m) ∧
    (∀ m : Note, m.valid → ∀ n : Note, n.valid → m.before n → p.cost m ^ c ≤ p.cost n)) := by
  apply Provided.and
  · refine Provided.finite Note.finite_valid fun m hm => ?_
    filter_upwards with e scale
    exact (Note.tendsto_cost hm).eventually (eventually_ge_atTop _)
  · refine Provided.finite Note.finite_valid fun m hm => ?_
    refine Provided.finite Note.finite_valid fun n hn => ?_
    by_cases h : m.before n
    · exact Provided.mono (Note.higher hm hn h c hc) fun _ h _ => h
    · exact Provided.pure fun _ g => (h g).elim

/-- The separation requirements are met in the asymptotic regime. -/
theorem provided_ready : Provided CostBounds.Ready := by
  let c : ℕ := 10 ^ 30
  have hc : 1 ≤ (c : ℝ) := Nat.one_le_cast.mpr (by decide)
  filter_upwards [separated_grid _ hc] with e h scale
  filter_upwards [@h scale] with i h
  exact
    { log_V := rfl
      x_eq := fun _ => rfl
      high := fun n vn => (Real.rpow_natCast _ c).symm.trans_le (h.1 n vn)
      higher := fun m n vm vn hmn =>
        (Real.rpow_natCast _ c).symm.trans_le (h.2 m vm n vn hmn) }

end


open Trop

lemma same_cost (p : CostBounds) (m n : Note) (h : m = n) : p.cost m = p.cost n :=
  congrArg p.cost h

open Lean Meta

meta section

namespace Spend

private def yesProof : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def yes (e : Expr) : MetaM Bool := withTransparency .all do
  return (← whnf e).isConstOf ``Bool.true

/-- A ready bank encountered and notes collected there (valid, in order). -/
private structure Group where
  p : Expr
  ready : Expr
  notes : List Expr

/-- Given valid `n`, try to insert, also emitting separation facts.
The `same_cost` fact makes explicit (where needed)
the identification of prices when `n` is really a note we had already. -/
private def step (g : Group) (n : Expr) : MetaM (List Expr × Array Expr) :=
  go [] g.notes
where
  before a b := yes (mkApp2 (mkConst ``Note.before) a b)
  high := mkApp4 (mkConst ``CostBounds.Ready.high) g.p g.ready n yesProof
  higher a b :=
    mkApp7 (mkConst ``CostBounds.Ready.higher) g.p g.ready a b yesProof yesProof yesProof
  insert (left right : List Expr) : List Expr × Array Expr := Id.run do
    let mut facts := #[high]
    if let m :: _ := left then facts := facts.push (higher m n)
    if let m :: _ := right then facts := facts.push (higher n m)
    return (left.reverse ++ (n :: right), facts)
  go (left : List Expr) : List Expr → MetaM (List Expr × Array Expr)
    | [] => return insert left []
    | m :: tail => do
      if ← before m n then return ← go (m :: left) tail
      if ← before n m then return insert left (m :: tail)
      if ← withTransparency .all (isDefEq m n) then
        return (g.notes, #[mkApp4 (mkConst ``same_cost) g.p m n (← mkEqRefl m)])
      return (g.notes, #[high])

private def find (p : Expr) (groups : List Group) :
    MetaM (Option (Group × List Group)) := go [] groups
where
  go (acc : List Group) : List Group → MetaM (Option (Group × List Group))
    | [] => do
      let .some inst ← trySynthInstance (mkApp (mkConst ``CostBounds.Ready) p) | return none
      return some (⟨p, inst, []⟩, groups)
    | g :: tail => do
      if ← withReducible (isDefEq g.p p) then return some (g, acc ++ tail)
      go (g :: acc) tail

/-- `proveWith` callback; state local to a proof. -/
private def extra (r : IO.Ref (List Group)) (x : Expr) : MetaM (Array Expr) := do
  let_expr CostBounds.cost p n := x | Pay.extra x
  unless ← yes (mkApp (mkConst ``Note.valid) n) do return #[]
  let some (g, rest) ← find p (← r.get) | return #[]
  let (notes, facts) ← step g n
  r.set ({ g with notes } :: rest)
  return facts

def prove (goal : Expr) (facts : Array Expr) : MetaM Expr := do
  proveWith goal facts (extra (← IO.mkRef [])) `pay

open Lean.Elab.Tactic in
elab &"spend" args:(tropArgs)? : tactic =>
  closeMainGoalUsing `spend fun goal _ => do
    prove goal (← elabFacts args)

end Spend
end

/-! ## Ceiling conventions -/

namespace CostBounds

private lemma ceil_bounds {x : ℝ} (h : 1 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < 2 * x :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans h)).trans_le
    (by rw [two_mul]; exact add_le_add le_rfl h)⟩

variable (p : CostBounds) [p.Ready]

@[trop_rule pay]
lemma T_bounds :
    Trigger p.T (p.S ^ 500 ≤ p.T ∧ (p.T : ℝ) < 2 * p.S ^ 500) :=
  ceil_bounds (by spend [])

lemma T_pos : 0 < p.T :=
  Nat.cast_pos (α := ℝ) |>.mp (by spend [])

@[trop_rule pay]
lemma M_bounds :
    Trigger p.M (p.S ^ (1.22 : ℝ) ≤ p.M ∧ (p.M : ℝ) < 2 * p.S ^ (1.22 : ℝ)) :=
  ceil_bounds (by spend [])

lemma M_pos : 0 < p.M :=
  Nat.cast_pos (α := ℝ) |>.mp (by spend [])

@[trop_rule pay]
lemma N_bounds :
    Trigger p.N (p.S ^ (1.18 : ℝ) ≤ p.N ∧ (p.N : ℝ) < 2 * p.S ^ (1.18 : ℝ)) :=
  ceil_bounds (by spend [])

lemma N_pos : 0 < p.N :=
  Nat.cast_pos (α := ℝ) |>.mp (by spend [])

@[trop_rule pay]
lemma I_bounds :
    Trigger p.I (p.S ^ (1.123 : ℝ) ≤ p.I ∧ (p.I : ℝ) < 2 * p.S ^ (1.123 : ℝ)) :=
  ceil_bounds (by spend [])

lemma I_pos : 0 < p.I :=
  Nat.cast_pos (α := ℝ) |>.mp (by spend [])

lemma S_pos : 0 < p.S := by spend []
lemma V_pos : 0 < p.V := by spend []
lemma G_pos : 0 < p.G := by spend []
lemma κ_pos : 0 < p.κ := by spend []
lemma ν_pos : 0 < p.ν := by spend []
lemma L_pos : 0 < p.L := by spend []

end CostBounds

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes

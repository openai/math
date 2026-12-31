module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
public import Mathlib.Data.EReal.Operations

/-!
# Valuations, and a tropical decision procedure for them

An alternative (functional) presentation of the price calculus with `valZ`.
As well as supporting valuation-theoretic arguments, this perspective allows
particularly effective *automation*. Extended-real linear programming coupled
to a propositional rule engine works very well for the bookkeeping that is
pervasive in the arguments up to small error.

See also the front-end `zprice` tactic and its docs for usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

public section

variable {A B C : Type} [Prices A] [Prices B] [Prices C] {x : A} {y : B} {z : C}
variable {p : ℝ}

/-- Valuation; can take either infinity. -/
def valZ (x : A) : EReal := ⨆ p : {p // Price p x}, (p.val : EReal)

theorem price_iff_valZ : Price p x ↔ (p:EReal) ≤ valZ x := by
  constructor
  · intro h
    exact le_iSup (fun p : {p // Price p x} => (p.val : EReal)) ⟨p,h⟩
  · intro h
    refine Price.close fun q hq => ?_
    obtain ⟨⟨s,g⟩,hs⟩ := lt_iSup_iff.mp ((EReal.coe_lt_coe hq).trans_le h)
    exact g.mono (EReal.coe_lt_coe_iff.mp hs).le

theorem high_iff_valZ : High p x ↔ (p:EReal) < valZ x := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact (EReal.coe_lt_coe hq).trans_le (price_iff_valZ.mp h)
  · intro h
    obtain ⟨q,hq,g⟩ := EReal.exists_between_coe_real h
    exact ⟨q,EReal.coe_lt_coe_iff.mp hq,price_iff_valZ.mpr g.le⟩

theorem low_iff_valZ : Low p x ↔ valZ x ≤ (p:EReal) :=
  (not_congr high_iff_valZ).trans not_lt

theorem exactPrice_iff_valZ : ExactPrice p x ↔ valZ x = (p:EReal) := by
  rw [le_antisymm_iff, ← price_iff_valZ, ← low_iff_valZ]
  exact ⟨fun h => ⟨h.low,h.price⟩, fun h => ⟨h.2,h.1⟩⟩

theorem le_valZ {a : EReal} :
    a ≤ valZ x ↔ ∀ p : ℝ, (p:EReal) ≤ a → Price p x := by
  refine ⟨fun h _ g => price_iff_valZ.mpr (g.trans h), fun h => le_of_not_gt fun g => ?_⟩
  obtain ⟨p,g₁,g₂⟩ := EReal.exists_between_coe_real g
  exact g₁.not_ge (price_iff_valZ.mp (h p g₂.le))

theorem valZ_le_valZ : valZ x ≤ valZ y ↔ ∀ p, Price p x → Price p y := by
  simp only [le_valZ (x:=y), ← price_iff_valZ]

theorem valZ_eq_valZ : valZ x = valZ y ↔ ∀ p, Price p x ↔ Price p y := by
  rw [le_antisymm_iff, valZ_le_valZ, valZ_le_valZ, ← forall_and]
  simp only [iff_iff_implies_and_implies]

theorem min_le_valZ :
    min (valZ x) (valZ y) ≤ valZ z ↔ ∀ p, Price p x → Price p y → Price p z := by
  rw [le_valZ]
  simp only [le_min_iff, ← price_iff_valZ, and_imp]

private theorem allocate (p : ℝ) (a b : EReal) (h : (p:EReal) ≤ a+b) :
    ∃ q r : ℝ, (q:EReal) ≤ a ∧ (r:EReal) ≤ b ∧ p ≤ q+r := by
  induction a with
  | bot => exact ((EReal.bot_lt_coe p).not_ge (by rwa [EReal.bot_add] at h)).elim
  | coe a =>
    induction b with
    | bot => exact ((EReal.bot_lt_coe p).not_ge (by rwa [EReal.add_bot] at h)).elim
    | coe b => exact ⟨a,b,le_rfl,le_rfl,EReal.coe_le_coe_iff.mp h⟩
    | top => exact ⟨a,p-a,le_rfl,le_top,(add_sub_cancel a p).ge⟩
  | top =>
    have hb : ⊥ < b := (EReal.bot_lt_add_iff.mp ((EReal.bot_lt_coe p).trans_le h)).2
    obtain ⟨r,-,hr⟩ := EReal.exists_between_coe_real hb
    exact ⟨p-r,r,le_top,hr.le,(sub_add_cancel p r).ge⟩

theorem sum_le_valZ :
    valZ x + valZ y ≤ valZ z ↔ ∀ p q, Price p x → Price q y → Price (p+q) z := by
  constructor
  · intro h p q hx hy
    apply price_iff_valZ.mpr
    exact (add_le_add (price_iff_valZ.mp hx) (price_iff_valZ.mp hy)).trans h
  · intro h
    refine le_valZ.mpr fun p hp => ?_
    obtain ⟨q,r,hq,hr,g⟩ := allocate _ _ _ hp
    exact (h q r (price_iff_valZ.mpr hq) (price_iff_valZ.mpr hr)).mono g

theorem bot_lt_valZ [PriceFinite A] (x : A) : ⊥ < valZ x :=
  let ⟨_,h⟩ := exists_price x
  (EReal.bot_lt_coe _).trans_le (price_iff_valZ.mp h)

theorem valZ_top_iff [AddCommGroup A] [PriceGroup A] : valZ x = ⊤ ↔ x = 0 := by
  rw [← top_le_iff, le_valZ]
  refine ⟨fun h => zero_of_price fun p => h p le_top, ?_⟩
  rintro rfl _ _; exact .zero

/-
The discrete side of the decision procedure.

For each EReal-valued node we propagate two *marks*: it is known not to be
negative infinity; it is known not to be positive infinity. With both, its
value is a real variable in the LP. For example:

* A relation `x ≤ y` leads to some deterministic mark propagation, and with
  x marked on the lower side and y on the higher, we get an LP relation.
* A relation `min x y ≤ z` only leads to branching if z is marked on the higher
  side; i.e., when it is actually a constraint.

This choice helps enormously with branching weight and latency in what are
typically very sparse expressions.
-/

namespace ZPrice

open Ultra Ultra.Grow Ultra.Auction

@[expose] def L (x : EReal) := ⊥ < x
@[expose] def H (x : EReal) := x < ⊤
@[expose] def Edge (x y : EReal) := x ≤ y

@[expose] def Guard (x : EReal) (p : Prop) := H x → p

def Covers (x : EReal) (a : Seq) := L x → H x → ∀ i, (a i : EReal) = x

def atom (x : EReal) : Seq := fun _ => x.toReal

theorem coversAtom (x : EReal) : Covers x (atom x) :=
  fun l h _ => EReal.coe_toReal (ne_of_lt h) (ne_of_gt l)

theorem coversReal (p : ℝ) (a : Seq) : (fun _ => p) = a → Covers p a := by
  rintro rfl _ _ _; rfl

theorem realMarks (p : ℝ) : L p ∧ H p := ⟨EReal.bot_lt_coe _,EReal.coe_lt_top _⟩

theorem botMarks : H ⊥ ∧ (L ⊥ → False) := ⟨bot_lt_top, lt_irrefl _⟩
theorem topMarks : L ⊤ ∧ (H ⊤ → False) := ⟨bot_lt_top, lt_irrefl _⟩
theorem marks (x : EReal) : L x ∨ H x := by
  rcases (bot_le (a := x)).lt_or_eq with h|rfl
  · exact .inl h
  · exact .inr bot_lt_top

section

variable (x y : EReal) (a b : Seq) (ha : Covers x a) (hb : Covers y b)

include ha hb

theorem leRules (h : x ≤ y) :
    (L x → L y) ∧ (H y → H x) ∧ (L x → H y → Claim .weak (plus b (neg a))) := by
  refine ⟨fun l => lt_of_lt_of_le l h, fun t => lt_of_le_of_lt h t, fun l t => ?_⟩
  refine Ev.of_forall (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp ?_))
  rwa [ha l (lt_of_le_of_lt h t), hb (lt_of_lt_of_le l h) t]

theorem edgeRules :
    Edge x y →
      (L x → L y) ∧ (H y → H x) ∧ (L x → H y → Claim .weak (plus b (neg a))) :=
  leRules _ _ _ _ ha hb

theorem ltRules (h : x < y) :
    L y ∧ H x ∧ (L x → H y → Claim .strict (plus b (neg a))) := by
  refine ⟨lt_of_le_of_lt bot_le h,lt_of_lt_of_le h le_top, fun l t => ?_⟩
  refine Ev.of_forall (sub_pos.mpr (EReal.coe_lt_coe_iff.mp ?_))
  rwa [ha l (lt_trans h t), hb (lt_trans l h) t]

theorem eqRules (h : x = y) :
    (L x → L y) ∧ (H y → H x) ∧ (L y → L x) ∧ (H x → H y) ∧
      (L x → H y → Claim .zero (plus b (neg a))) := by
  subst y
  refine ⟨id,id,id,id,fun l t => ?_⟩
  refine Ev.of_forall (sub_eq_zero.mpr (EReal.coe_eq_coe_iff.mp ?_))
  rw [ha l t, hb l t]

end

theorem forkRules (x y z : EReal) (h : min x y ≤ z) :
    (L x → L y → L z) ∧ (H z → Edge x z ∨ Edge y z) :=
  ⟨fun l m => (lt_min l m).trans_le h, fun _ => min_le_iff.mp h⟩

-- A cost-saving device: no LP variable needed for most compound terms.
-- Instead give a valid expression on the stratum with both marks.

theorem addRules (x y : EReal) :
    (L x → L y → L (x+y)) ∧ (L (x+y) → L x ∧ L y) ∧
    (H x → H y → H (x+y)) ∧
    (H (x+y) → (L y → H x) ∧ (L x → H y)) := by
  refine ⟨fun l r => EReal.bot_lt_add_iff.mpr ⟨l,r⟩, EReal.bot_lt_add_iff.mp,
    fun h g => EReal.add_lt_top (ne_of_lt h) (ne_of_lt g), fun h => ⟨?_,?_⟩⟩
  · intro l
    apply lt_top_iff_ne_top.mpr
    rintro rfl
    exact (ne_of_lt h) (EReal.top_add_of_ne_bot (ne_of_gt l))
  · intro l
    apply lt_top_iff_ne_top.mpr
    rintro rfl
    exact (ne_of_lt h) (EReal.add_top_of_ne_bot (ne_of_gt l))

theorem coversAdd (x y : EReal) (a b : Seq) (ha : Covers x a) (hb : Covers y b) :
    Covers (x+y) (plus a b) := by
  intro l h i
  obtain ⟨lx,ly⟩ := (addRules _ _).2.1 l
  obtain ⟨hx,hy⟩ := (addRules _ _).2.2.2 h
  exact (EReal.coe_add _ _).trans (congrArg₂ (·+·) (ha lx (hx ly) _) (hb ly (hy lx) _))

theorem negRules (x : EReal) :
    (L x → H (-x)) ∧ (H x → L (-x)) ∧ (L (-x) → H x) ∧ (H (-x) → L x) :=
  ⟨EReal.neg_lt_neg_iff.mpr, EReal.neg_lt_neg_iff.mpr,
    (@EReal.neg_lt_neg_iff ⊤ x).mp, (@EReal.neg_lt_neg_iff x ⊥).mp⟩

theorem coversNeg (x : EReal) (a : Seq) (ha : Covers x a) : Covers (-x) (neg a) :=
  fun l h _ => (EReal.coe_neg _).trans (congrArg (- ·)
    (ha ((negRules _).2.2.2 h) ((negRules _).2.2.1 l) _))

section
variable (p : ℝ) (y : EReal)

private theorem mulL : L (p * y) ↔ (L y ∨ p ≤ 0) ∧ (H y ∨ 0 ≤ p) := by
  simp [L,H,bot_lt_iff_ne_bot,EReal.mul_ne_bot, lt_top_iff_ne_top, or_comm]

private theorem mulH : H (p * y) ↔ (L y ∨ 0 ≤ p) ∧ (H y ∨ p ≤ 0) := by
  simp [L,H,lt_top_iff_ne_top,EReal.mul_ne_top, bot_lt_iff_ne_bot, or_comm]

theorem mulRules (a : Seq) : (fun _ => p) = a →
    (L y → H y → L (p*y) ∧ H (p*y)) ∧
    (P a → N a → L (p*y) ∧ H (p*y)) ∧
    (P a → (L y → L (p*y)) ∧ (H y → H (p*y)) ∧
      (NZ a → (L (p*y) → L y) ∧ (H (p*y) → H y))) ∧
    (N a → (H y → L (p*y)) ∧ (L y → H (p*y)) ∧
      (NZ a → (L (p*y) → H y) ∧ (H (p*y) → L y))) := by
  rintro rfl
  simp only [mulL, mulH, P, N, NZ, ev_const]
  refine ⟨fun l h => ⟨⟨.inl l,.inl h⟩,⟨.inl l,.inl h⟩⟩,
    fun t n => ⟨⟨.inr n,.inr t⟩,⟨.inr t,.inr n⟩⟩,
    fun t => ⟨fun l => ⟨.inl l,.inr t⟩, fun h => ⟨.inr t,.inl h⟩, fun e => ?_⟩,
    fun n => ⟨fun h => ⟨.inr n,.inl h⟩, fun l => ⟨.inl l,.inr n⟩, fun e => ?_⟩⟩
  · have g := not_le.mpr (lt_of_le_of_ne t (Ne.symm e))
    exact ⟨fun h => h.1.resolve_right g, fun h => h.2.resolve_right g⟩
  · have g := not_le.mpr (lt_of_le_of_ne n e)
    exact ⟨fun h => h.2.resolve_right g, fun h => h.1.resolve_right g⟩

theorem coversMul (a b : Seq) : (fun _ => p) = a → Covers y b → Covers (p*y) (times a b) := by
  rintro rfl hb l h i
  rcases lt_trichotomy 0 p with t|rfl|n
  · have hl := ((mulL _ _).mp l).1.resolve_right t.not_ge
    have hh := ((mulH _ _).mp h).2.resolve_right t.not_ge
    exact (EReal.coe_mul _ _).trans (congrArg _ (hb hl hh _))
  · change ((0 * b i : ℝ) : EReal) = _
    rw [zero_mul, EReal.coe_zero, zero_mul]
  · have hl := ((mulH _ _).mp h).1.resolve_right n.not_ge
    have hh := ((mulL _ _).mp l).2.resolve_right n.not_ge
    exact (EReal.coe_mul _ _).trans (congrArg _ (hb hl hh _))

end

/- Interface for sign rules (optional). The solver is about valuation
arithmetic; this isn't complete ordered-field solving! -/

theorem eqVia (x y : A) [AddCommGroup A] [PriceGroup A] :
    x = y ↔ valZ x = valZ y ∧ valZ (x-y) = ⊤ := by
  simp only [valZ_top_iff, sub_eq_zero]
  exact ⟨fun h => ⟨congrArg _ h,h⟩, And.right⟩

theorem eqIff (x y : A) [AddCommGroup A] [PriceGroup A] :
    x = y ↔ valZ (x-y) = ⊤ :=
  (valZ_top_iff.trans sub_eq_zero).symm

theorem eqZero (x : A) [AddCommGroup A] [PriceGroup A] :
    x = 0 ↔ valZ x = ⊤ := valZ_top_iff.symm

theorem zeroEq (x : A) [AddCommGroup A] [PriceGroup A] :
    0 = x ↔ valZ x = ⊤ := eq_comm.trans valZ_top_iff.symm

section
variable [Zoom]

@[expose] def Up (x : K) := 0 ≤ x
@[expose] def Dn (x : K) := x ≤ 0

theorem kSplit (x : K) :
    (Up x ∨ Dn x) ∧
    (Up x → Dn x → valZ x = ⊤) ∧
    (valZ x < ⊤ ∨ (Up x ∧ Dn x)) := by
  refine ⟨le_total .., fun h g => valZ_top_iff.mpr (le_antisymm g h), ?_⟩
  by_cases hx : x = 0
  · subst x; exact .inr ⟨le_refl _,le_refl _⟩
  · exact .inl (lt_top_iff_ne_top.mpr (mt valZ_top_iff.mp hx))

theorem upNot (x : K) : ¬ Up x → Dn x ∧ H (valZ x) :=
  fun h => ⟨le_of_not_ge h,
    lt_top_iff_ne_top.mpr (mt valZ_top_iff.mp (lt_of_not_ge h).ne)⟩

theorem dnNot (x : K) : ¬ Dn x → Up x ∧ H (valZ x) :=
  fun h => ⟨le_of_not_ge h,
    lt_top_iff_ne_top.mpr (mt valZ_top_iff.mp (lt_of_not_ge h).ne')⟩

theorem kLe (x y : K) : x ≤ y ↔ Up (y-x) := sub_nonneg.symm
theorem kLt (x y : K) : x < y ↔ ¬Dn (y-x) := by rw [Dn, not_le, sub_pos]

theorem kLtPos (x : K) : 0 < x ↔ ¬Dn x := not_le.symm
theorem kLtNeg (x : K) : x < 0 ↔ ¬Up x := not_le.symm

end

theorem compose (a b c : Prop) (f : a → b) (g : b → c) : a → c :=
  fun h => g (f h)

theorem guardMap (a b c : Prop) (f : b → c) : (a → b) → (a → c) :=
  fun h x => f (h x)

theorem notLE (x y : EReal) : ¬ x ≤ y → y < x := not_le.mp
theorem notLT (x y : EReal) : ¬ x < y → y ≤ x := not_lt.mp
theorem notEQ (x y : EReal) : ¬ x = y → x < y ∨ y < x := lt_or_gt_of_ne
theorem notTop (x : EReal) : ¬ x = ⊤ → H x := lt_top_iff_ne_top.mpr

theorem minRules (x y : EReal) :
    Edge (min x y) x ∧ Edge (min x y) y ∧
    (H (min x y) → Edge x (min x y) ∨ Edge y (min x y)) ∧
    (L x → L y → L (min x y)) :=
  ⟨min_le_left _ _, min_le_right _ _, fun _ => min_le_iff.mp le_rfl, fun l m => lt_min l m⟩

theorem maxRules (x y : EReal) :
    Edge x (max x y) ∧ Edge y (max x y) ∧
    (L (max x y) → Edge (max x y) x ∨ Edge (max x y) y) ∧
    (H x → H y → H (max x y)) :=
  ⟨le_max_left _ _, le_max_right _ _, fun _ => le_max_iff.mp le_rfl, fun h g => max_lt h g⟩

-- Template expressions (avoid elaborating new instances).

theorem constants :
    (⊥:EReal) ≤ ⊤ ∧ (0:ℝ) < 1 ∧ ∀ n : ℕ, (n:ℝ) ≤ n :=
  ⟨bot_le, zero_lt_one, fun _ => le_rfl⟩

theorem mkSub (x y : EReal) : x-y = x + -y := rfl

theorem priceFinite (a : Type) [Prices a] [PriceFinite a] (x : a) :
    L (valZ x) := bot_lt_valZ _

end ZPrice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

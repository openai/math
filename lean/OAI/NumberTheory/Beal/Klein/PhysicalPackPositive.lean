module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

open Multiset

/-! ### Digit lemmas -/

private def digit (B x k : ℕ) := x / B ^ k % B

private lemma digit_sum {B : ℕ} (k : ℕ) (s : Multiset ℕ) (hb : s.card < B) :
    digit B ((s.map (B ^ ·)).sum) k = s.count k := by
  have split (t : Multiset ℕ) : ∃ n u, t = replicate n 0 + map Nat.succ u := by
    induction t using Multiset.induction with
    | empty => exact ⟨0, 0, by simp⟩
    | cons i _ ih =>
      obtain ⟨n,u,rfl⟩ := ih
      cases i with
      | zero => exact ⟨n+1,u,by simp [replicate_succ]⟩
      | succ i => exact ⟨n,i ::ₘ u,by simp⟩
  unfold digit
  induction k generalizing s <;> obtain ⟨n,u,rfl⟩ := split s <;>
    simp only [card_add, card_replicate, card_map, map_add, map_replicate, pow_zero, map_map,
      Function.comp_def, pow_succ', sum_add, sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one,
      sum_map_mul_left, count_add] at *
  case zero =>
    simp [Nat.mod_eq_of_lt (show n < B by omega)]
  case succ k ih =>
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show n < B by omega),
      zero_add, ih u (by omega), count_map_eq_count' _ _ Nat.succ_injective]
    simp [mem_replicate]

private lemma digit_below {B x k : ℕ} (h : x < B ^ k) : digit B x k = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

private lemma digit_region {B x k l u : ℕ} (hB : 0 < B)
    (hl : x % (B ^ l) = 0) (hu : x < B ^ u) (h : digit B x k ≠ 0) :
    l ≤ k ∧ k < u := by
  constructor
  · by_contra! hkl
    apply h
    have : x % (B ^ (k+1)) = 0 :=
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow B hkl).trans (Nat.dvd_of_mod_eq_zero hl))
    unfold digit
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, this, Nat.zero_div]
  · by_contra! hku
    exact h (digit_below (hu.trans_le (Nat.pow_le_pow_right hB hku)))

@[expose] public section

/-- Test for coordinatewise inequality of digits. The fuel tree must be deep
enough to cover all nonzero digits (at least in case of a strict inequality). -/
def digitLE (B : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun x y => x ≤ y && y < B) (fun n recFn x y =>
    x == y || x == 0 ||
    let D := B ^ (2 ^ n)
    recFn (x % D) (y % D) && recFn (x / D) (y / D))

end

private lemma digitLE_ok {B n x y : ℕ}
    (h : digitLE B n x y = true) (k : ℕ) : digit B x k ≤ digit B y k := by
  unfold digitLE at h
  induction n generalizing x y k with
  | zero =>
    simp at h
    obtain ⟨hxy,hy⟩ := h
    cases k with
    | zero => simpa [digit, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (hxy.trans_lt hy)] using hxy
    | succ k =>
      have hx : x < B ^ k.succ :=
        (hxy.trans_lt hy).trans_le (Nat.le_self_pow (by omega) _)
      rw [digit_below hx]
      exact Nat.zero_le _
  | succ n ih =>
    simp at h
    rcases h with (rfl|rfl)|⟨ha,hb⟩
    · exact le_rfl
    · simp [digit]
    · rcases lt_or_ge k (2 ^ n) with hk|hk
      · have aux (t : ℕ) : digit B (t % B ^ (2 ^ n)) k = digit B t k := by
          unfold digit
          rw [← Nat.mod_mul_right_div_self, ← pow_succ,
            Nat.mod_mod_of_dvd _ (pow_dvd_pow B hk), pow_succ, Nat.mod_mul_right_div_self]
        simpa only [aux] using ih ha k
      · simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hk]
          using ih hb (k - 2 ^ n)

/-! ### Unsigned polynomials -/

@[expose] public section

/-- Positive-coefficient semiring syntax. The separate zero case allows
smart constructors. -/
inductive P
| zero
| var (i : ℕ)
| num (k : ℕ)
| add (p q : P)
| mul (p q : P)

/-- Evaluation in a commutative semiring. -/
def P.eval {R : Type} [CommSemiring R] (f : ℕ → R) : P → R :=
  P.rec 0 f Nat.cast (fun _ _ a b => a + b) (fun _ _ a b => a * b)

/-- Evaluation in naturals (specialized for speed). -/
def P.val (f : ℕ → ℕ) : P → ℕ :=
  P.rec 0 f id (fun _ _ => Nat.add) (fun _ _ => Nat.mul)

/-- Weighted-degree packing in base B. -/
def P.pack (p : P) (B : ℕ) (w : ℕ → ℕ) : ℕ := p.val (fun i => B ^ w i)

end

private theorem P.val_eq (p : P) (f : ℕ → ℕ) : p.val f = p.eval f := by rfl

private abbrev Mono := Multiset ℕ

private def P.terms : P → Multiset Mono
  | .zero => 0
  | .var i => {{i}}
  | .num k => replicate k 0
  | .add p q => p.terms + q.terms
  | .mul p q => p.terms.bind fun m => q.terms.map (m + ·)

private lemma P.expand {R : Type} [CommSemiring R] (p : P) (f : ℕ → R) :
    p.eval f = (p.terms.map (fun m => (m.map f).prod)).sum := by
  unfold eval
  induction p <;> simp [terms, *, map_bind, sum_bind, sum_map_mul_left, sum_map_mul_right]

private lemma P.mass (p : P) : p.val (fun _ => 1) = p.terms.card := by
  simp [val_eq, expand]

private def wt (w : ℕ → ℕ) (m : Mono) := (m.map w).sum

private lemma P.digit_pack {B : ℕ} (p : P) (h : p.terms.card < B) (w : ℕ → ℕ) (k : ℕ) :
    digit B (p.pack B w) k = (p.terms.map (wt w)).count k := by
  have prod (m : Mono) : (m.map (fun i => B ^ w i)).prod = B ^ wt w m := by
    induction m using Multiset.induction <;> simp_all [wt, pow_add]
  rw [← digit_sum (B := B) _ _ (by simpa)]
  simp [pack, val_eq, expand, prod]

/-! ### Packing steps -/

@[expose] public section

/-- A sequence of steps gives
1. a linear form on exponents (packing weight, `encoding`), and
2. a system of linear constraints (`Band`s) on exponents.

Subject to the constraints, we can decode exponents from the weight,
successively through all the variables.

Steps:

* `place` encodes one exponent, radix `n+1`. Requires that conditioned
  on previous exponents, it is determined by its residue mod `n+1`. (So for
  n = 0 we can omit it altogether.) Specifically, check that `c * exponent +
  linear form in previous exponents` lies in `[ℓ, ℓ+c*(n+1))` for some ℓ.
* `slot` encodes a whole run of `n` exponents together, radix `n+1`, provided
  their sum is at most one.
* After the last step, all remaining exponents must be zero.

All checks are implemented as weighted-degree bounds.
-/
inductive Step
| place (n : ℕ) (c : ℕ) (taps : List ℕ)
| slot (n : ℕ)

def Step.len : Step → ℕ
  | .place .. => 1
  | .slot n => n

def Step.base : Step → ℕ
  | .place n .. | .slot n => n+1

def Step.code (s : Step) (k i : ℕ) : ℕ :=
  match s with
  | .place n .. => if k = i then (if n = 0 then 0 else 1) else 0
  | .slot n => if k ≤ i ∧ i < k+n then i-k+1 else 0

def encoding : List Step → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | s :: ss, k, i => s.code k i + s.base * encoding ss (k+s.len) i

structure Band where
  w : ℕ → ℕ
  width : ℕ
  floating : Bool

def Band.lower (b : Band) (ℓ : ℕ) := if b.floating then ℓ else 0

/-- Guess lower bound by taking just enough to fit the highest nonzero digit;
intended for B a power of two. Verified by explicit digit range check. -/
def Band.guess (b : Band) (p : P) (B : ℕ) :=
  (p.pack B b.w).log2 / B.log2 + 1 - b.width

def Band.check (p : P) (B : ℕ) (b : Band) : Bool :=
  let x := p.pack B b.w
  let ℓ := b.lower (b.guess p B)
  x % B ^ ℓ == 0 && x < B ^ (ℓ+b.width)

def last (k : ℕ) : Band := ⟨fun i => if k ≤ i then 1 else 0, 1, false⟩

def Step.band (s : Step) (k : ℕ) : Band :=
  match s with
  | .place n c taps =>
    ⟨fun i => (if i < k then taps.getD i 0 else 0) + (if k = i then c else 0), c*(n+1), true⟩
  | .slot n =>
    ⟨fun i => if k ≤ i ∧ i < k+n then 1 else 0, 2, false⟩

def verify (p : P) (B : ℕ) : List Step → ℕ → Bool
  | [], k => (last k).check p B
  | s :: ss, k => (s.band k).check p B && verify p B ss (k+s.len)

end

private def Band.fits (b : Band) (ℓ : ℕ) (m : Mono) : Prop :=
  b.lower ℓ ≤ wt b.w m ∧ wt b.w m < b.lower ℓ + b.width

private theorem Band.ok {b : Band} {p : P} {B : ℕ} (hb : p.terms.card < B)
    (h : b.check p B = true) {m : Mono} (hm : m ∈ p.terms) : b.fits (b.guess p B) m := by
  simp [check] at h
  apply digit_region (by omega) h.1 h.2
  rw [p.digit_pack hb]
  exact count_pos.mpr (mem_map_of_mem _ hm) |>.ne'

private def Agree (k : ℕ) (x y : Mono) : Prop := ∀ i < k, x.count i = y.count i

private lemma wt_if (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) (m : Mono) :
    wt (fun i => if p i then f i else 0) m = wt f (m.filter p) := by
  induction m using Multiset.induction with
  | empty => simp [wt]
  | cons i _ ih =>
    by_cases h : p i <;> simp_all [wt]

private lemma last_tail {ℓ k : ℕ} {x : Mono} (h : (last k).fits ℓ x)
    (i : ℕ) (hi : k ≤ i) : x.count i = 0 := by
  simp only [Band.fits, Band.lower, last, wt_if] at h
  simp [wt] at h
  exact count_eq_zero.mpr fun hx => (h i hx).not_ge hi

private lemma slot_info {ℓ n k : ℕ} {x : Mono} (h : ((Step.slot n).band k).fits ℓ x) :
    let r := wt ((Step.slot n).code k) x
    r ≤ n ∧ ∀ i, k ≤ i → i < k+n → (x.count i = 1 ∧ r = i-k+1 ∨ x.count i = 0 ∧ r ≠ i-k+1) := by
  simp only [Band.fits, Band.lower, Step.band, wt_if] at h
  simp [wt] at h
  unfold Step.code
  simp only [wt_if]
  generalize hs : x.filter (fun i => k ≤ i ∧ i < k+n) = s at *
  have aux (i : ℕ) (h₁ : k ≤ i) (h₂ : i < k+n) : x.count i = s.count i := by
    simp [← hs, h₁, h₂]
  rcases Nat.eq_zero_or_pos s.card with hz|hp
  · obtain rfl := card_eq_zero.mp hz
    simpa [wt] using aux
  · obtain ⟨j,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    have hj : k ≤ j ∧ j < k+n := (mem_filter.mp (show j ∈ _ by rw [hs]; simp)).2
    simp only [wt, map_singleton, sum_singleton]
    refine ⟨by omega, fun i h₁ h₂ => ?_⟩
    rw [aux i h₁ h₂, count_singleton]
    split <;> omega

private lemma place_width {n c ℓ k : ℕ} {taps : List ℕ} {x y : Mono}
    (prev : Agree k x y)
    (hx : ((Step.place n c taps).band k).fits ℓ x)
    (hy : ((Step.place n c taps).band k).fits ℓ y) :
    x.count k ≤ y.count k + n := by
  have add (f g : ℕ → ℕ) (m : Mono) :
      wt (fun i => f i + g i) m = wt f m + wt g m := by simp [wt]
  have same : x.filter (· < k) = y.filter (· < k) := by
    ext i; rw [count_filter,count_filter]
    split
    · exact prev _ ‹_›
    · rfl
  simp only [Step.band, Band.fits, add, wt_if, filter_eq, same] at hx hy
  simp only [wt, map_replicate, sum_replicate, smul_eq_mul] at hx hy
  by_contra! bad
  have := Nat.mul_le_mul_right c (show y.count k + (n+1) ≤ x.count k by omega)
  rw [add_mul, mul_comm (n+1)] at this
  omega

private lemma radix_inj {a b r t n : ℕ}
    (h : a + (n+1)*r = b + (n+1)*t)
    (h₁ : a ≤ b+n) (h₂ : b ≤ a+n) : a = b ∧ r = t := by
  have : r = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hrt | hrt <;>
      have := Nat.mul_le_mul_left (n+1) hrt <;>
      rw [Nat.mul_succ] at this <;> omega
  subst r; omega

private lemma Step.recover {s : Step} {ℓ k r t : ℕ} {x y : Mono} (prev : Agree k x y)
    (hx : (s.band k).fits ℓ x) (hy : (s.band k).fits ℓ y)
    (h : wt (s.code k) x + s.base*r = wt (s.code k) y + s.base*t) :
    Agree (k+s.len) x y ∧ r = t := by
  cases s with
  | place n c taps =>
    have wx := place_width prev hx hy
    have wy := place_width (fun i hi => (prev i hi).symm) hy hx
    unfold code at h
    simp only [wt_if, filter_eq] at h
    have hp : x.count k = y.count k ∧ r = t := by
      by_cases hn : n = 0
      · subst n
        simp [wt, base] at h
        omega
      · simp [wt, base, hn] at h
        exact radix_inj h wx wy
    refine ⟨fun i hi => ?_, hp.2⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
    · exact prev i lt
    · exact hp.1
  | slot n =>
    obtain ⟨bx, fx⟩ := slot_info hx
    obtain ⟨by', fy⟩ := slot_info hy
    simp only [base] at h
    obtain ⟨hw,hrt⟩ := radix_inj h (by omega) (by omega)
    refine ⟨fun i hi => ?_, hrt⟩
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · specialize fx i ge hi
      specialize fy i ge hi
      omega

private lemma encoding_inj {p : P} {B : ℕ} (hb : p.terms.card < B)
    {ss : List Step} {k : ℕ} (hv : verify p B ss k = true)
    {x y : Mono} (hx : x ∈ p.terms) (hy : y ∈ p.terms) (prev : Agree k x y)
    (h : wt (encoding ss k) x = wt (encoding ss k) y) : x = y := by
  induction ss generalizing k with
  | nil =>
    simp [verify] at hv
    ext i
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · rw [last_tail (Band.ok hb hv hx) i ge, last_tail (Band.ok hb hv hy) i ge]
  | cons s ss ih =>
    simp only [verify, Bool.and_eq_true] at hv
    have form (m : Mono) :
        wt (encoding (s :: ss) k) m = wt (s.code k) m +
          s.base * wt (encoding ss (k+s.len)) m := by
      rw [show encoding (s :: ss) k =
        (fun i => s.code k i + s.base * encoding ss (k+s.len) i)
          from funext fun i => by rw [encoding]]
      simp [wt, sum_map_mul_left]
    rw [form, form] at h
    obtain ⟨prev', h'⟩ := Step.recover prev (Band.ok hb hv.1 hx) (Band.ok hb hv.1 hy) h
    exact ih hv.2 prev' h'

/-! ### Soundness of the comparison -/

@[expose] public section

/-- Packing plan. Base should be a sufficiently large power of two (often 2^32). -/
structure Plan where
  steps : List Step
  base : ℕ := 2 ^ 32

/-- Check equality (mode none) or inequality (mode some fuel). -/
def P.check (plan : Plan) (mode : Option ℕ) (p q : P) : Bool :=
  let s := P.add p q
  let B := plan.base
  s.val (fun _ => 1) < B && verify s B plan.steps 0 &&
    let x := p.pack B (encoding plan.steps 0)
    let y := q.pack B (encoding plan.steps 0)
    mode.elim (x == y) (fun fuel => digitLE B fuel x y)

end

private lemma check_ok {plan : Plan} {mode : Option ℕ} {p q : P}
    (h : P.check plan mode p q = true) :
    p.terms ≤ q.terms ∧ (mode = none → p.terms = q.terms) := by
  simp only [P.check, Bool.and_eq_true, decide_eq_true_eq, P.mass] at h
  obtain ⟨⟨hb,hv⟩,hc⟩ := h
  let B := plan.base
  let w := encoding plan.steps 0
  let S := {m | m ∈ (P.add p q).terms}
  let g := Function.invFunOn (wt w) S
  have inj : Set.InjOn (wt w) S := fun _ hx _ hy =>
    encoding_inj hb hv hx hy (fun _ lt => (Nat.not_lt_zero _ lt).elim)

  have undo (r : P) (hr : ∀ m ∈ r.terms, m ∈ S) :
      (r.terms.map (wt w)).map g = r.terms := by
    rw [map_map]
    exact (map_congr rfl (g := id)
      (fun m hm => inj.leftInvOn_invFunOn (hr m hm))).trans (map_id _)
  rw [← undo p (fun m hm => by simp [S, P.terms, hm]),
    ← undo q (fun m hm => by simp [S, P.terms, hm])]
  rw [P.terms, card_add] at hb
  have hp : p.terms.card < B := by unfold B; omega
  have hq : q.terms.card < B := by unfold B; omega
  cases mode with
  | none =>
    have eqv : p.pack B w = q.pack B w := eq_of_beq hc
    have eqm : p.terms.map (wt w) = q.terms.map (wt w) := by
      ext
      rw [← p.digit_pack hp, ← q.digit_pack hq, eqv]
    rw [eqm]
    exact ⟨le_rfl, fun _ => rfl⟩
  | some fuel =>
    refine ⟨map_le_map (le_iff_count.mpr (fun k => ?_)), by simp⟩
    rw [← p.digit_pack hp, ← q.digit_pack hq]
    exact digitLE_ok (n := fuel) hc _

public theorem P.equal (f : ℕ → ℝ) {plan : Plan} {p q : P}
    (h : P.check plan none p q = true) : p.eval f = q.eval f := by
  rw [p.expand, q.expand, (check_ok h).2 rfl]

public theorem P.le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {plan : Plan} {fuel : ℕ} {p q : P}
    (h : P.check plan (some fuel) p q = true) : p.eval f ≤ q.eval f := by
  obtain ⟨t, ht⟩ := exists_add_of_le (check_ok h).1
  rw [p.expand, q.expand, ht, map_add, sum_add]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  simp only [mem_map, forall_exists_index, and_imp]
  rintro _ m _ rfl
  apply prod_nonneg
  simp [hf]

end OAI.NumberTheory.Beal.Klein.Pack

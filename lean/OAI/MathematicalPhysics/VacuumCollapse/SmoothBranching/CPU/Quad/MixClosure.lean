module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.KernelAPI

/-!
# Algebra through quartic mixing

Closure lemma shared by several estimates (bounds, stability,
computability, leading comparison, actual approximation) in Cn and Cs,
for both the principal kernel and full gate expansion.

A binary relation indexed by slot sets, used e.g. to compare leading
terms. If it respects addition and graded multiplication, we can
propagate it through any `mix`, and thus through the quartic kernel.

Also, the rescaling lemmas (e.g., `mix_transform`) we will need
for actual physical application of WKB through a mix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Cc Finset

/-- Closure criterion on relations, using grades to track which inputs
are used. `W` indexes a family (e.g., hypernumbers). -/
structure MixClosure {α W K : Type*} [DecidableEq α] [CommSemiring K]
    (R : Finset α → (W → K) → (W → K) → Prop) : Prop where
  zero {S} : R S (fun _ => 0) (fun _ => 0)
  one : R ∅ (fun _ => 1) (fun _ => 1)
  add {S x x' y y'} : R S x x' → R S y y' →
    R S (fun i => x i + y i) (fun i => x' i + y' i)
  mul {S U x x' y y'} : Disjoint S U → R S x x' → R U y y' →
    R (S ∪ U) (fun i => x i * y i) (fun i => x' i * y' i)

namespace MixClosure

variable {α W : Type*} [DecidableEq α] {I J : Type*} {S : Finset α}

section

variable {K : Type*} [CommSemiring K]
  {R : Finset α → (W → K) → (W → K) → Prop} (h : MixClosure R)

include h

theorem coeff_mul {x x' y y'} (hx : R ∅ x x') (hy : R S y y') :
    R S (fun i => x i * y i) (fun i => x' i * y' i) := by
  simpa only [empty_union] using h.mul (by simp) hx hy

theorem sum {s : Finset I} {x y : W → I → K}
    (hx : ∀ j ∈ s, R S (fun i => x i j) (fun i => y i j)) :
    R S (fun i => ∑ j ∈ s, x i j) (fun i => ∑ j ∈ s, y i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact h.zero
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact h.add (hx _ (mem_insert_self ..)) (ih fun k hk => hx _ (mem_insert_of_mem hk))

theorem parts_prod {n : ℕ} {p : Fin n → Finset α} (hp : IsPart S p)
    {x y : W → Fin n → K}
    (hx : ∀ j, R (p j) (fun i => x i j) (fun i => y i j)) :
    R S (fun i => ∏ j, x i j) (fun i => ∏ j, y i j) := by
  have e : univ.biUnion p = S := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => hp.subset j h, fun h => (hp.existsUnique h).exists⟩
  rw [← e]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, biUnion_empty]
    exact h.one
  | @insert j s hj ih =>
    have hd : Disjoint (p j) (s.biUnion p) := by
      refine (disjoint_biUnion_right ..).mpr fun k hk => disjoint_left.mpr fun a ha ha' => ?_
      exact hj (((hp.existsUnique (hp.subset j ha)).unique ha' ha) ▸ hk)
    simp only [prod_insert hj, biUnion_insert]
    exact h.mul hd (hx j) ih

/-- Propagate through a mixing node. -/
theorem mix [Fintype α] [Fintype I]
    {T T' : W → Table I J K} {u v : W → Finset α → I → K} {w w' : W → Weight α K} {j : J}
    (hT : ∀ n k, R ∅ (fun i => T i n k j) (fun i => T' i n k j))
    (hu : ∀ A, A.Nonempty → A ⊂ S → ∀ k, R A (fun i => u i A k) (fun i => v i A k))
    (hw : ∀ n p, R ∅ (fun i => w i n p) (fun i => w' i n p)) :
    R S (fun i => mix (T i) (u i) S (w i) j) (fun i => mix (T' i) (v i) S (w' i) j) := by
  refine h.sum fun n hn => h.sum fun p hp => h.sum fun k _ =>
    h.coeff_mul (h.coeff_mul (hw n p) (hT n k)) ?_
  replace hp := mem_parts.mp hp
  exact h.parts_prod hp fun l => hu _ (hp.nonempty l) (hp.ssubset (mem_Icc.mp hn).1 l) _

end

section

variable {R : Finset α → (W → ℂ) → (W → ℂ) → Prop} (h : MixClosure R)

include h

/-- Propagate through the principal quartic kernel. -/
theorem kernel [Fintype α] [Fintype I]
    {T T' : W → Table (JetIx I) I ℝ} {k k' : W → α → V 4}
    {d d' : W → Finset α → ℝ} {b : W → Bool} {u v : W → α → I → ℂ}
    (hI : R ∅ (fun _ => Complex.I) (fun _ => Complex.I))
    (hb : R ∅ (fun i => if b i then 0 else 1) (fun i => if b i then 0 else 1))
    (hT : ∀ n l j, R ∅ (fun i => T i n l j) (fun i => T' i n l j))
    (hk : ∀ a j, R ∅ (fun i => k i a j) (fun i => k' i a j))
    (hd : ∀ S, 2 ≤ S.card → S.card < Fintype.card α →
      R ∅ (fun i => Complex.ofReal (d i S)⁻¹) (fun i => Complex.ofReal (d' i S)⁻¹))
    (hu : ∀ a j, R {a} (fun i => u i a j) (fun i => v i a j))
    (j : I) :
    R univ (fun i => kernel (T i) (k i) (d i) (b i) (u i) j)
      (fun i => kernel (T' i) (k' i) (d' i) (b i) (v i) j) := by
  classical
  have hF (S : Finset α) (a : Index) :
      R ∅ (fun i => fourierFactor (freq (k i) S) a)
        (fun i => fourierFactor (freq (k' i) S) a) := by
    have e (l) : R ∅ (fun i => freq (k i) S l) (fun i => freq (k' i) S l) := by
      simp only [freq, Finset.sum_apply, Complex.ofReal_sum]
      exact h.sum fun _ _ => hk _ _
    cases a with
    | val => exact h.one
    | d i => exact h.coeff_mul hI (e i)
    | dd i j =>
      simpa only [fourierFactor, Complex.I_mul_I, neg_one_mul] using
        h.coeff_mul (h.coeff_mul (h.coeff_mul hI hI) (e i)) (e j)
  let x := fun i => amp (T i) (k i) (d i) (u i)
  let y := fun i => amp (T' i) (k' i) (d' i) (v i)
  let holds (A) := ∀ j, R A (fun i => x i A j) (fun i => y i A j)
  have hs (S : Finset α) (ih : ∀ A, A.Nonempty → A ⊂ S → holds A)
      (w : W → Weight α ℂ) (hw : ∀ n p, R ∅ (fun i => w i n p) (fun i => w i n p)) (j) :
      R S (fun i => src (T i) (k i) (x i) S (w i) j)
        (fun i => src (T' i) (k' i) (y i) S (w i) j) := by
    refine h.mix (fun n l => ?_) (fun A ha ha' l =>
      h.coeff_mul (hF _ _) (ih A ha ha' l.2)) hw
    by_cases hdeg : jetDegree l = 2
    · simp only [tick, ite_eq_left hdeg]; exact hT n l j
    · simp only [tick, ite_eq_right hdeg]; exact h.zero
  refine hs _ (fun S hne hlt => ?_) (fun i => cut (b i)) (fun n p => ?_) j
  · induction S, hne using slotInduction with
    | leaf a =>
      simpa only [holds, x, y, amp_singleton] using hu a
    | step S hS ih =>
      intro j
      simp only [x, y, amp_step _ _ _ _ hS, Pi.smul_apply, Complex.real_smul]
      exact h.coeff_mul (hd _ hS (card_lt_card hlt))
        (hs S (fun A ha ha' => ih A ha ha' (ha'.trans hlt)) (fun _ => 1) (fun _ _ => h.one) j)
  · by_cases hp : hasTriple p
    · have e : (fun i => cut (b i) n p) = fun _ => 1 := by
        funext i
        cases b i <;> simp [cut, hp]
      rw [e]
      exact h.one
    · have e : (fun i => cut (b i) n p) = fun i => if b i then 0 else 1 := by
        funext i
        cases b i <;> simp [cut, hp]
      rw [e]
      exact hb

end

end MixClosure

/-! ## Exact scale changes

Use powers of wavelength to weight derivatives (and the equation).
Keep track also of a slot's carrier exponential and, in writing, powers
of T. We put these factors on the jets: below are the rules for pulling
them through the mixed source.
-/

open WJ
open scoped FastInstances

abbrev Slots := Finset (Fin 4)

/-- Power of T. Slot zero brings two factors; a triple solution has
a small divisor ~T; we reserve one at the final output. -/
def tPower (S : Slots) : ℤ :=
  (if 0 ∈ S then 2 else 0) - (if 3 ≤ S.card then 1 else 0)

theorem tPower_singleton (i : Fin 4) : tPower {i} = if i = 0 then 2 else 0 := by
  simp [tPower, eq_comm]

theorem tPower_univ : tPower univ = 1 := by
  simp [tPower]

def pole {K : Type*} [One K] (S : Slots) (T : K) : K :=
  if S.card = 3 then T else 1

open Classical in
/-- At the final mix, terms without a triple get extra T. -/
def weight {K : Type*} [One K] (S : Slots) (T : K) : Weight (Fin 4) K :=
  fun _ p => if S.card = 4 ∧ ¬hasTriple p then T else 1

theorem weight_sub {K : Type*} [One K] {S : Slots} (h : S.card < 4) (T : K) :
    weight S T = 1 := by
  funext _ _
  simp [weight, h.ne]

def factor (S : Slots) (T : ℝ) (c : Fin 4 → ℂ) : ℂ :=
  (T ^ tPower S) • ∏ i ∈ S, c i

open Classical in
private theorem sum_tPower {S : Slots} {n : ℕ} {p : Fin n → Slots}
    (hp : IsPart S p) (hn : 2 ≤ n) :
    ∑ l, tPower (p l) = tPower S + (if S.card = 3 then 1 else 0) +
      (if S.card = 4 ∧ ¬hasTriple p then 1 else 0) := by
  have hc : S.card ≤ 4 := by simpa using card_le_univ S
  have hs (l) : (p l).card < S.card := card_lt_card (hp.ssubset hn l)
  have e : ∑ l, (if 0 ∈ p l then (2 : ℤ) else 0) = if 0 ∈ S then 2 else 0 := by
    simpa using hp.sum_sum (fun i => if 0 = i then (2 : ℤ) else 0)
  simp only [tPower, sum_sub_distrib, e]
  by_cases t : hasTriple p
  · obtain ⟨l, hl⟩ := t
    have cs : S.card = 4 := by have := hs l; omega
    rw [sum_eq_single l]
    · simp [hl, cs, show hasTriple p from ⟨l, hl⟩]
    · intro j _ hj
      have : (p j).card + (p l).card ≤ S.card := calc
        _ = ∑ i ∈ {j, l}, (p i).card := (sum_pair hj).symm
        _ ≤ ∑ i, (p i).card := sum_le_sum_of_subset (subset_univ _)
        _ = _ := hp.sum_card
      exact ite_eq_right (by omega)
    · simp
  · rw [sum_eq_zero]
    · simp only [t, not_false_eq_true, and_true]
      rcases lt_or_ge S.card 3 with s | s
      · rw [ite_eq_right (not_le.mpr s), ite_eq_right s.ne, ite_eq_right (by omega : S.card ≠ 4)]
        simp
      · rcases (by omega : S.card = 3 ∨ S.card = 4) with h | h <;> simp [h]
    · intro l _
      refine ite_eq_right fun h => t ⟨l, ?_⟩
      have := hs l
      omega

theorem prod_factor {S : Slots} {n : ℕ} {p : Fin n → Slots}
    (hp : IsPart S p) (hn : 2 ≤ n)
    {T : ℝ} (hT : T ≠ 0) (c : Fin 4 → ℂ) :
    ∏ l, factor (p l) T c =
      factor S T c * (pole S T : ℝ) * weight S (T : ℂ) n p := by
  have e (s : Finset (Fin n)) :
      ∏ l ∈ s, T ^ tPower (p l) = T ^ ∑ l ∈ s, tPower (p l) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert _ _ h ih => rw [prod_insert h, ih, sum_insert h, zpow_add₀ hT]
  simp only [factor, Complex.real_smul, prod_mul_distrib, ← Complex.ofReal_prod,
    hp.prod_prod, e]
  rw [sum_tPower hp hn, zpow_add₀ hT, zpow_add₀ hT, Complex.ofReal_mul, Complex.ofReal_mul]
  simp only [apply_ite (fun i : ℤ => T ^ i), zpow_one, zpow_zero,
    apply_ite Complex.ofReal, Complex.ofReal_one, pole, weight]
  ac_rfl

variable {I J : Type*}

theorem mix_factor [Fintype I] {T : ℝ} (hT : T ≠ 0) (c : Fin 4 → ℂ)
    (L : Table I J ℂ) (v : Slots → I → ℂ) (S : Slots) :
    mix L (fun A => factor A T c • v A) S 1 =
      (factor S T c * (pole S T : ℝ)) • mix L v S (weight S (T : ℂ)) := by
  funext j
  simp only [mix, Pi.one_apply, Pi.smul_apply, smul_eq_mul, one_mul, prod_mul_distrib,
    Finset.mul_sum]
  refine sum_congr rfl fun n hn => sum_congr rfl fun p hp => sum_congr rfl fun i _ => ?_
  rw [prod_factor (mem_parts.mp hp) (mem_Icc.mp hn).1 hT]
  ac_rfl

/-- Weight a jet by wavelength. -/
def hJet (h : ℝ) (v : Jet2 (I → ℂ)) : Jet2 (I → ℂ) :=
  ((v.1.1, h • v.1.2), h ^ 2 • v.2)

theorem coords_hJet (h : ℝ) (v : Jet2 (I → ℂ)) (i : JetIx I) :
    coords (hJet h v) i = (h : ℂ) ^ Cc.order i.1 * coords v i := by
  rcases i with ⟨k, i⟩
  cases k <;> simp [coords, jetProj, Cc.order, hJet, Complex.real_smul]

/-- Weight Taylor coefficients. The `0` branch on degree >2 just
expresses that we're only using this for tables with no such terms. -/
def hTable (h : ℝ) (L : Table (JetIx I) I ℝ) : Table (JetIx I) I ℂ :=
  fun n i j => if jetDegree i ≤ 2 then
    (h : ℂ) ^ (2 - jetDegree i) * (L n i j : ℂ)
  else 0

/-- Weight linearized coefficients. -/
def hLC (h : ℝ) (l : LC I ℝ) : LC I ℂ :=
  (l.a, h • l.toComplex.b, h ^ 2 • l.toComplex.c)

variable [Fintype I]

theorem resid_hJet (h : ℝ) (l : LC I ℝ) (v : Jet2 (I → ℂ)) :
    (hLC h l).resid (hJet h v) = h ^ 2 • l.toComplex.resid v := by
  simp only [LC.resid, hLC, hJet, LC.lower, boxJet, LC.a, LC.b, LC.c, Pi.smul_apply,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_neg, smul_add, Finset.smul_sum, sq,
    smul_smul, mul_comm _ (h * h)]
  rfl

theorem mix_hJet (h : ℝ) {L : Table (JetIx I) I ℝ}
    (hL : ∀ n i, 2 < jetDegree i → L n i = 0)
    (v : Slots → Jet2 (I → ℂ)) (S : Slots) :
    mix (hTable h L) (fun A => coords (hJet h (v A))) S 1 =
      h ^ 2 • mix (fun n i j => (L n i j : ℂ)) (fun A => coords (v A)) S 1 := by
  funext j
  simp only [mix, Pi.one_apply, one_mul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow,
    Finset.mul_sum, coords_hJet, prod_mul_distrib, prod_pow_eq_pow_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  change hTable h L n i j * (h : ℂ) ^ jetDegree i = _
  rcases le_or_gt (jetDegree i) 2 with hi | hi
  · rw [hTable, ite_eq_left hi, mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]
  · simp [hTable, not_le.mpr hi, hL _ _ hi]

/-- Normalization identity. If on child slots the jets `v` are
weight-scalings times carrier factors times the jets `u`, pull the
overall factor through the mixed source. -/
theorem mix_transform (h : ℝ) {T : ℝ} (hT : T ≠ 0) (c : Fin 4 → ℂ)
    {L : Table (JetIx I) I ℝ} (hL : ∀ n i, 2 < jetDegree i → L n i = 0)
    {u v : Slots → Jet2 (I → ℂ)} (S : Slots)
    (hv : ∀ A, A.Nonempty → A ⊂ S → hJet h (v A) = factor A T c • u A) :
    h ^ 2 • mix (fun n i j => (L n i j : ℂ)) (fun A => coords (v A)) S 1 =
      (factor S T c * (pole S T : ℝ)) •
        mix (hTable h L) (fun A => coords (u A)) S (weight S (T : ℂ)) := by
  rw [← mix_hJet _ hL, ← mix_factor hT]
  exact mix_congr_input fun A ha hsub => by rw [hv _ ha hsub, coords_smul]

end

/-!
# Comparing two expansions through mixing

We need estimates on coefficients and on changes through a mix,
preserving multiplicative rates across slots. This file isolates
the common calculation for:

* comparing kicks across stations;
* comparing gate driver output to a kick;
* comparing wave equations to the physical quartet.

`PairBound b g r x y`: x and y are bounded at rate r and their difference
gains a factor g. Graded by r; e.g., multiplying multiplies rates.
-/

open Cc Ultra

variable {b : Budget} {g g' r s : Hy ℝ} {I E : Type*}

section

variable [NormedAddCommGroup E] {x y : Hy E}

/-- A paired estimate. -/
structure PairBound (b : Budget) (g r : Hy ℝ) (x y : Hy E) : Prop where
  left : ‖x‖ ≲[b] r
  right : ‖y‖ ≲[b] r
  diff : ‖x - y‖ ≲[b] g * r

theorem b_le {a : Hy ℝ} (ha : a ≲[b] r) (h : Ev (‖x‖ ≤ a)) :
    ‖x‖ ≲[b] r :=
  .trans (.of_le (.of_forall (norm_nonneg _)) h) ha

theorem b_congr (hx : ‖x‖ ≲[b] r) (h : Ev (x = y)) : ‖y‖ ≲[b] r :=
  .trans (.of_ev_eq (h.mono fun e => congrArg _ e.symm)) hx

theorem b_add (hx : ‖x‖ ≲[b] r) (hy : ‖y‖ ≲[b] r) : ‖x + y‖ ≲[b] r :=
  b_le (hx.add hy) (.of_forall (norm_add_le ..))

theorem b_neg (hx : ‖x‖ ≲[b] r) : ‖-x‖ ≲[b] r := by
  simpa only [norm_neg]

theorem b_zero : ‖(0 : E)‖ ≲[b] r := by
  simp only [norm_zero]
  exact .zero

theorem b_pi [Fintype I] {x : Hy (I → E)}
    (hx : ∀ i : I, ‖x i‖ ≲[b] r) : ‖x‖ ≲[b] r := by
  refine b_le (sum_bound Finset.univ (x := fun i => ‖x i‖) (fun i => (hx i).abs)) ?_
  refine .of_forall (le_trans ?_ (le_abs_self _))
  exact pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.mpr
    (fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem b_apply [Fintype I] {x : Hy (I → E)}
    (hx : ‖x‖ ≲[b] r) (i : Hy I) : ‖x i‖ ≲[b] r :=
  b_le hx (.of_forall (norm_le_pi_norm ..))

end

theorem b_mul [NormedRing E] {x y : Hy E} (hx : ‖x‖ ≲[b] r) (hy : ‖y‖ ≲[b] s) :
    ‖x * y‖ ≲[b] r * s :=
  b_le (hx.mul hy) (.of_forall (norm_mul_le ..))

namespace PairBound

section

variable [NormedAddCommGroup E] {x x' y y' : Hy E}

theorem of_unit (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) (h : ‖x - y‖ ≲[b] g) :
    PairBound b g 1 x y :=
  ⟨hx, hy, by simpa only [mul_one]⟩

theorem diff_unit (h : PairBound b g 1 x y) : ‖x - y‖ ≲[b] g := by
  simpa only [mul_one] using h.diff

theorem congr (h : PairBound b g r x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    PairBound b g r x' y' :=
  ⟨b_congr h.left hx, b_congr h.right hy,
    b_congr h.diff ((hx.and hy).mono fun h => congrArg₂ _ h.1 h.2)⟩

theorem mono (h : PairBound b g r x y) (hr : r ≲[b] s) : PairBound b g s x y :=
  ⟨h.left.trans hr, h.right.trans hr, h.diff.trans (.mul .rfl hr)⟩

theorem discount (h : PairBound b g r x y) (hg : g ≲[b] g') : PairBound b g' r x y :=
  ⟨h.left, h.right, h.diff.trans (hg.mul .rfl)⟩

theorem self (h : ‖x‖ ≲[b] r) : PairBound b g r x x :=
  ⟨h, h, b_congr b_zero (.of_forall (sub_self _).symm)⟩

theorem zero : PairBound (E := E) b g r 0 0 := self b_zero

theorem const (z : E) : PairBound b g 1 z z := self (.const _)

theorem symm (h : PairBound b g r x y) : PairBound b g r y x :=
  ⟨h.right, h.left, b_congr (b_neg h.diff) (.of_forall (neg_sub ..))⟩

theorem small (hg : g ≲[b] 1) (hx : ‖x‖ ≲[b] g * r) : PairBound b g r x 0 :=
  ⟨hx.trans (hg.mul_left .rfl), b_zero, by simpa only [sub_zero]⟩

theorem add (hx : PairBound b g r x x') (hy : PairBound b g r y y') :
    PairBound b g r (x + y) (x' + y') :=
  ⟨b_add hx.left hy.left, b_add hx.right hy.right,
    b_congr (b_add hx.diff hy.diff) (.of_forall (sub_add_sub_comm ..))⟩

theorem neg (h : PairBound b g r x y) : PairBound b g r (-x) (-y) :=
  ⟨b_neg h.left, b_neg h.right, b_congr h.symm.diff (.of_forall (neg_sub_neg ..).symm)⟩

theorem sub (hx : PairBound b g r x x') (hy : PairBound b g r y y') :
    PairBound b g r (x - y) (x' - y') := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem add_small (hx : PairBound b g r x x') (hg : g ≲[b] 1) (hy : ‖y‖ ≲[b] g * r) :
    PairBound b g r (x + y) x' := by
  simpa only [add_zero] using hx.add (.small hg hy)

theorem from_left (hg : g ≲[b] 1) (hx : ‖x‖ ≲[b] r) (h : ‖x - y‖ ≲[b] g * r) :
    PairBound b g r x y :=
  ⟨hx, b_congr (b_add hx (b_neg (h.trans (hg.mul_left .rfl))))
    (.of_forall (by intro; rw [neg_sub, add_sub_cancel])), h⟩

theorem from_left_unit (hg : g ≲[b] 1) (hx : ‖x‖ ≲[b] 1) (h : ‖x - y‖ ≲[b] g) :
    PairBound b g 1 x y :=
  from_left hg hx (by simpa only [mul_one])

theorem pi [Fintype I] {x y : Hy (I → E)}
    (h : ∀ i : I, PairBound b g r (x i) (y i)) : PairBound b g r x y :=
  ⟨b_pi fun i => (h i).left, b_pi fun i => (h i).right, b_pi fun i => (h i).diff⟩

theorem apply [Fintype I] {x y : Hy (I → E)}
    (h : PairBound b g r x y) (i : Hy I) : PairBound b g r (x i) (y i) :=
  ⟨b_apply h.left i, b_apply h.right i, b_apply h.diff i⟩

theorem sum {u : Finset I} {x y : Hy (I → E)}
    (h : ∀ i : I, PairBound b g r (x i) (y i)) :
    PairBound b g r (∑ i ∈ u, x i) (∑ i ∈ u, y i) := by
  refine ⟨sum_bound _ fun i => (h i).left, sum_bound _ fun i => (h i).right, ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact sum_bound _ fun i => (h i).diff

end

theorem complex {x y : Hy ℝ} (h : PairBound b g r x y) :
    PairBound b g r (Complex.ofReal x) y := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [← Complex.ofReal_sub, Complex.norm_real]
  · exact h.left
  · exact h.right
  · exact h.diff

section

variable [NormedRing E] {x x' y y' : Hy E}

theorem mul (hx : PairBound b g r x x') (hy : PairBound b g s y y') :
    PairBound b g (r * s) (x * y) (x' * y') := by
  refine ⟨b_mul hx.left hy.left, b_mul hx.right hy.right, ?_⟩
  refine b_congr (b_add ((b_mul hx.diff hy.left).trans (.of_ev_eq (.of_forall (mul_assoc ..))))
    ((b_mul hx.right hy.diff).trans (.of_ev_eq (.of_forall (mul_left_comm ..))))) ?_
  exact .of_forall (by intro; rw [sub_mul, mul_sub, sub_add_sub_cancel])

theorem unit_mul (hx : PairBound b g 1 x x') (hy : PairBound b g r y y') :
    PairBound b g r (x * y) (x' * y') := by
  simpa only [one_mul] using hx.mul hy

theorem mul_unit (hx : PairBound b g r x x') (hy : PairBound b g 1 y y') :
    PairBound b g r (x * y) (x' * y') := by
  simpa only [mul_one] using hx.mul hy

end

/-! ## Through mix and kernel -/

structure Law (r : Hy (Slots → ℝ)) : Prop where
  unit : Ev (r ∅ = 1)
  mul {S U : Slots} : Disjoint S U → Ev (r S * r U = r (S ∪ U))

variable {r : Hy (Slots → ℝ)}

theorem empty {x y : Hy ℂ} (hr : Law r) (h : PairBound b g 1 x y) : PairBound b g (r ∅) x y :=
  h.mono (.of_ev_eq (hr.unit.mono Eq.symm))

theorem closure (b : Budget) (g : Hy ℝ) (hr : Law r) :
    MixClosure (fun S (x y : UIdx → ℂ) => PairBound b g (r S) (x inferInstance) (y inferInstance)) :=
  ⟨zero, empty hr (const _), fun hx hy => add hx hy, fun h hx hy =>
    (mul hx hy).mono (.of_ev_eq (hr.mul h))⟩

variable [Fintype I]

theorem mix {J : Type*} {S : Slots} {t t' : Hy (Table I J ℂ)}
    {u v : Hy (Slots → I → ℂ)} {w w' : Hy (Weight (Fin 4) ℂ)} (hr : Law r)
    (ht : ∀ n i j, PairBound b g 1 (t n i j) (t' n i j))
    (hu : ∀ A, A.Nonempty → A ⊂ S → ∀ i, PairBound b g (r A) (u A i) (v A i))
    (hw : ∀ n p, PairBound b g 1 (w n p) (w' n p)) (j : J) :
    PairBound b g (r S) (mix t u S w j) (mix t' v S w' j) :=
  (closure b g hr).mix (T := @t) (T' := @t') (u := @u) (v := @v) (fun n i => empty hr (ht n i j))
    hu (fun n p => empty hr (hw n p))

/-- Kernel comparison on identical inputs (so we may phrase this using
the product of the actual input norms, even if very small). -/
theorem kernel {t t' : Hy (Table (JetIx I) I ℝ)} {k k' : Hy (Fin 4 → V 4)}
    {d d' : Hy (Slots → ℝ)}
    (ht : ∀ n i j, PairBound b g 1 (t n i j) (t' n i j))
    (hk : ∀ a j, PairBound b g 1 (k a j) (k' a j))
    (hd : ∀ S, 2 ≤ S.card → S.card < 4 → PairBound b g 1 (d S)⁻¹ (d' S)⁻¹)
    (w : Hy Bool) (v : Hy (Fin 4 → I → ℂ)) :
    PairBound b g (∏ i, ‖v i‖) (kernel t k d w v) (kernel t' k' d' w v) := by
  let m : Hy (Slots → ℝ) := fun S => ∏ i ∈ S, ‖v i‖
  have hr : Law m :=
    ⟨.of_forall Finset.prod_empty, fun h => .of_forall (Finset.prod_union h).symm⟩
  refine pi fun j => (closure b g hr).kernel (T := @t) (T' := @t') (k := @k) (k' := @k')
    (d := @d) (d' := @d') (b := @w) (u := @v) (v := @v) (empty hr (const _)) ?_
    (fun _ _ _ => empty hr (ht ..).complex) (fun _ _ => empty hr (hk ..).complex)
    (fun S ge lt => empty hr (hd S ge (lt.trans_le (Fintype.card_fin _).le)).complex)
    (fun a j => ?_) j
  · refine empty hr (self (b_le (a := 1) .rfl (.of_forall ?_)))
    intro
    dsimp only
    split <;> simp
  · refine self ?_
    simp only [m, Finset.prod_singleton]
    exact b_apply .rfl j

end PairBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSession
import Mathlib.Data.Fintype.Perm

/-!
# Pruning and sorting

Abstract economics and combinatorics of F.D9 Taylor terms.
Two independent tools:

* `survivor`: numerical classification. Assuming cheap uniform term
  estimates, a minimum degree cut and an improved estimate in the
  many-fragile case, identify the tuple shapes that can survive.
* `take_prizes`: if terms are negligible except for tuples enumerating
  certain labelled sets (where each permutation returns the same value),
  the Taylor sum agrees with the sum of the corresponding prizes.

Combined with the specific letter and block sets here, they give
`Scores.prediction`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser

set_option autoImplicit false
set_option genSizeOf false

section

open ZoomCalc

open Finset

/-- Which test, hence which thresholds, to use. -/
inductive Side where
  | host | fresh | bill
  deriving DecidableEq

/-- Costs distinguish these coarse kinds of Taylor directions. -/
inductive Fund where
  /-- The investment itself. -/
  | debt
  /-- A piece of response error. -/
  | error
  /-- Primary response for a star slot. -/
  | star
  /-- Primary response for a wage slot, full price. -/
  | solid
  /-- Primary response for a wage slot, vulnerable. -/
  | fragile
  deriving DecidableEq

def Fund.Play (s : Fund) : Prop := s ≠ .debt ∧ s ≠ .error

def Fund.cost (m : ℕ) : Fund → ℝ
  | .debt    => m - 1 + 0.37
  | .error   => 1.998
  | .star    => 1 + 0.254 / m
  | .solid   => 1 + 0.35 / m
  | .fragile => 1 + 0.14 / m

def Side.level (m : ℕ) : Side → ℕ
  | .host | .bill => m
  | .fresh => m - 1

def Side.limit (m : ℕ) : Side → ℝ
  | .host  => m + 0.92
  | .fresh => m + 0.244
  | .bill  => m + 0.33

variable {m n : ℕ}

lemma Side.le_level (m) (s : Side) : m - 1 ≤ s.level m := by
  cases s <;> simp only [level] <;> omega

lemma Side.level_le (m) (s : Side) : s.level m ≤ m := by
  cases s <;> simp only [level] <;> omega

lemma Side.limit_le (m) (s : Side) : s.limit m ≤ m + (0.92 : ℝ) := by
  cases s <;> norm_num [limit]

lemma Fund.le_cost (s : Fund) (hm : 40000 ≤ m) : 1 ≤ s.cost m := by
  have hm' : (40000 : ℝ) ≤ m := by exact_mod_cast hm
  cases s with
  | debt => unfold cost; linarith
  | error => unfold cost; norm_num
  | _ => exact le_add_of_nonneg_right (by positivity)

/-- Shapes that might pay out, subject also to more specific support
constraints. -/
inductive Survives (m : ℕ) (s : Side) (f : Fin n → Fund) : Prop where
  | debt (hn : n = 1) (i : Fin n) (hi : f i = .debt)
  | pair (hs : s = .host) (hn : n = 2) (i j : Fin n)
    (hi : f i = .debt) (hj : (f j).Play)
  | pure (hn : n = s.level m) (hp : ∀ i, (f i).Play) (hb : s = .bill → ∃ i, f i = .star)

def total (m : ℕ) (f : Fin n → Fund) : ℝ := ∑ i, (f i).cost m

def Many (f : Fin n → Fund) : Prop := 5 ≤ #{i | f i = .fragile}

/-! ### Debt is decisive -/

section Numeric

variable {s : Side} {f : Fin n → Fund}

lemma level_or_debt (hm : 40000 ≤ m)
    (h : m - 1 ≤ n ∨ ∃ i, f i = .debt) :
    m - (1 : ℝ) ≤ total m f := by
  rcases h with hn | ⟨i, hi⟩
  · have hnr : (m : ℝ) ≤ n + 1 := by
      exact_mod_cast (by omega : m ≤ n + 1)
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by simp; linarith
      _ ≤ _ := sum_le_sum fun i _ => (f i).le_cost hm
  · calc
      _ ≤ (f i).cost m := by rw [hi]; norm_num [Fund.cost]
      _ ≤ total m f :=
        single_le_sum (fun i _ => zero_le_one.trans ((f i).le_cost hm)) (mem_univ i)

private lemma survives_debt (hm : 40000 ≤ m)
    {i} (hi : f i = .debt) (low : total m f - 0.001 < s.limit m) :
    Survives m s f := by
  by_cases hone : n = 1
  · exact .debt hone i hi
  have hn : 2 ≤ n := by have := i.isLt; omega
  -- At most two slots.
  have hmin : n + (m - 1 + 0.37 - (1 : ℝ)) ≤ total m f := calc
    _ = ∑ j, ((1 : ℝ) + (if j = i then (f i).cost m - 1 else 0)) := by
      simp [hi, Fund.cost, sum_add_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      split
      · subst j; exact (add_sub_cancel ..).le -- 1+(x-1)
      · rw [add_zero]
        exact (f j).le_cost hm
  have hc := s.limit_le m
  have htwo : n = 2 := by
    have : n < 3 := by
      exact_mod_cast (by linarith : (n : ℝ) < 3)
    omega
  subst n
  have hs : s = .host := by
    cases s
    · rfl
    all_goals simp only [Side.limit] at low; linarith
  -- Any other slot must be cheap.
  obtain ⟨j, hji⟩ := exists_ne i
  have pair : total m f = m - 1 + 0.37 + (f j).cost m := by
    have hu : {i, j} = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [Ne.symm hji])
    rw [total, ← hu, sum_pair (Ne.symm hji), hi]
    rfl
  refine .pair hs rfl i j hi ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, Fund.cost] at pair
    have hm' : (40000 : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [pair, hc, hm', low]
  · rw [e, Fund.cost] at pair
    linarith only [pair, hc, low]

/-! ### At or above the minimum degree

One tally bound, with the unit surcharge r adjustable. For the fresh or
billing tests, the gain in the many-fragile case can absorb an arbitrarily
large number (up to m) of fragile penalties. -/

private lemma tally_slot {a : Fund} {r : ℝ} (hm : (40000 : ℝ) ≤ m)
    (nd : a ≠ .debt) (hr : r ≤ 0.34) (hs : a = .star → r ≤ 0.254) :
    1 + r / m + (if a = .error then 0.997 else 0)
      - (if a = .fragile then (r - 0.14) / m else 0)
      ≤ a.cost m := by
  cases a with
  | debt => exact (nd rfl).elim
  | error =>
    have : r / m ≤ 0.001 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < m)]
      linarith
    simp [Fund.cost]
    linarith
  | star =>
    simp [Fund.cost]
    gcongr
    exact hs rfl
  | solid =>
    simp [Fund.cost]
    gcongr; linarith
  | fragile =>
    simp [Fund.cost, sub_div]
private def count (f : Fin n → Fund) (a : Fund) : ℕ :=
  #{i | f i = a}

private lemma tally
    (hm : 40000 ≤ m) (hn : n ≤ m) (hn' : m - 1 ≤ n)
    (nd : ∀ i, f i ≠ .debt)
    (low : total m f - 0.001 < s.limit m)
    (many : s ≠ .host → Many f → total m f - 0.001 + 0.201 < s.limit m)
    (r : ℝ) (hr : 0.14 ≤ r) (hr' : r ≤ 0.34)
    (hs : ∀ i, f i = .star → r ≤ 0.254) (hh : s = .host → r = 0.14) :
    n + r + (count f .error : ℝ) * 0.997 - 0.003 < s.limit m := by
  have hm' : (40000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hm']
  have hn0 : (m : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : m ≤ n + 1)
  have hmix : n + n * (r / m) + (count f .error : ℝ) * 0.997 -
      (count f .fragile : ℝ) * ((r - 0.14) / m) ≤ total m f := by
    simpa only [sum_sub_distrib, sum_add_distrib, ← sum_filter, sum_const,
      count, total, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one] using
        sum_le_sum (s := univ) (fun i _ => tally_slot hm' (nd i) hr' (hs i))
  have ha : r - 0.001 ≤ n * (r / m) := by
    rw [← mul_div_assoc, le_div_iff₀ hm0]
    linarith only [mul_le_mul_of_nonneg_right hn0 (by linarith : 0 ≤ r), hm', hr']
  by_cases sh : s = .host
  · specialize hh sh
    subst r
    rw [sub_self, zero_div, mul_zero] at hmix
    linarith only [ha, hmix, low]
  have frag : ∀ {x : ℝ}, count f .fragile ≤ x →
      (count f .fragile : ℝ) * ((r - 0.14) / m) ≤ (x * 0.2) / m := by
    intro x hx
    rw [← mul_div_assoc]
    gcongr
    · exact le_trans (by positivity) hx
    · linarith only [hr']
  by_cases h : Many f
  · have hb : count f .fragile ≤ m :=
      le_trans (by unfold count; simpa using card_le_univ {i | f i = .fragile}) hn
    have hb' := frag (by exact_mod_cast hb : (count f .fragile : ℝ) ≤ m)
    rw [mul_div_cancel_left₀ _ hm0.ne'] at hb'
    linarith only [ha, hmix, hb', many sh h]
  · have hb : count f .fragile ≤ 4 := Nat.le_of_lt_succ (not_le.mp h)
    have hb' := frag (by exact_mod_cast hb : (count f .fragile : ℝ) ≤ 4)
    have h4 : (4 * 0.2) / (m : ℝ) ≤ 0.001 := by
      rw [div_le_iff₀ hm0]
      linarith only [hm']
    linarith only [ha, hmix, hb'.trans h4, low]

private def Side.surcharge : Side → ℝ
  | .host | .bill => 0.14
  | .fresh => 0.254

private lemma Side.margin (hm : 40000 ≤ m) (s : Side) :
    s.limit m ≤ s.level m + s.surcharge + 0.997 - 0.003 := by
  cases s <;>
    simp only [limit, level, surcharge, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] <;>
    linarith

/-- If a term is seen through the limit, it has one of the special forms.
Inputs are

* `level` (degree cutoff; only needed for non-debt)
* `low` (basic valuation estimate, so this lower bound must
  itself lie below the limit)
* `many` (fragile improvement available by freezing to an older
  base, in the cases with a sufficient LP saving).

See F.D9.
-/
lemma survivor (hm : 40000 ≤ m) (hn : n ≤ m)
    (level : (∀ i, f i ≠ .debt) → s.level m ≤ n)
    (low : total m f - 0.001 < s.limit m)
    (many : (∀ i, f i ≠ .debt) → s ≠ .host → Many f →
      total m f - 0.001 + 0.201 < s.limit m) :
    Survives m s f := by
  by_cases nd : ∀ i, f i ≠ .debt
  swap
  · push Not at nd
    exact survives_debt hm nd.choose_spec low
  have lev := level nd
  have h := tally hm hn ((s.le_level m).trans lev) nd low (many nd)
  have h₀ := h s.surcharge
    (by cases s <;> norm_num [Side.surcharge])
    (by cases s <;> norm_num [Side.surcharge])
    (fun _ _ => by cases s <;> norm_num [Side.surcharge]) (by rintro rfl; rfl)
  have cn : (0 : ℝ) ≤ count f .error := by positivity
  have heq : n = s.level m := by
    refine le_antisymm (Nat.le_of_lt_succ ?_) lev
    exact_mod_cast (show (n : ℝ) < s.level m + 1 by linarith only [s.margin hm, cn, h₀])
  refine .pure heq (fun i => ⟨nd i, fun hi => ?_⟩) ?_
  · have hc : 1 ≤ count f .error := card_pos.mpr ⟨i, by simp [hi]⟩
    have hc' : (1 : ℝ) ≤ count f .error := by exact_mod_cast hc
    have heq' : (n : ℝ) = s.level m := by rw [heq]
    linarith only [s.margin hm, hc', h₀, heq']
  · rintro rfl
    by_contra! nostar
    specialize h 0.34 (by norm_num) le_rfl
      (fun i hi => False.elim (nostar i hi)) (by simp)
    rw [Side.limit] at h
    have heq' : (n : ℝ) = m := by rw [heq]; rfl
    linarith only [h, heq', cn]

end Numeric

/-! ## Permutation accounting -/

variable {L I : Type}

/-- A tuple enumerating a finite set, without duplication. -/
def Lists (f : I → L) (s : Finset L) : Prop :=
  ∃ e : I ≃ s, ∀ i, f i = (e i).val

namespace Lists

variable {f : I → L} {s : Finset L}

lemma of_mem [Fintype I] (hf : Function.Injective f)
    (h : ∀ i, f i ∈ s) (hcard : Fintype.card I = #s) :
    Lists f s := by
  let g i : s := ⟨_, h i⟩
  have bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ he => hf (congrArg Subtype.val he), by simpa using hcard⟩
  exact ⟨.ofBijective g bij, fun _ => rfl⟩

lemma of_hits [Fintype I] (hcard : Fintype.card I = #s)
    (h : ∀ l ∈ s, ∃ i, f i = l) : Lists f s := by
  choose g hg using fun l : s => h l l.property
  have bij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ he => Subtype.ext <| by rw [← hg, ← hg, he], by simpa using hcard.symm⟩
  let e := Equiv.ofBijective g bij
  refine ⟨e.symm, fun i => ?_⟩
  obtain ⟨l, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  exact hg l

lemma mem_iff (h : Lists f s) {l} : l ∈ s ↔ ∃ i, f i = l := by
  obtain ⟨e, he⟩ := h
  constructor
  · exact fun hl => ⟨e.symm ⟨_, hl⟩, by rw [he, e.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩
    rw [he]
    exact (e i).property

lemma unique {t} (hs : Lists f s) (ht : Lists f t) : s = t := by
  ext l
  rw [hs.mem_iff, ht.mem_iff]

lemma card [Fintype I] (h : Lists f s) : Fintype.card I = #s := by
  simpa using Fintype.card_congr h.choose

open Classical in
private lemma card_lists [Fintype L] (t : Finset L) :
    #{g : Fin (#t) → L | Lists g t} = (#t).factorial := by
  calc
    _ = #(univ : Finset (Fin (#t) ≃ t)) := by
      symm
      refine card_bij (fun e _ i => (e i).val) ?_ ?_ ?_
      · exact fun e _ => mem_filter.mpr ⟨mem_univ _, e, fun _ => rfl⟩
      · intro _ _ _ _ h; exact Equiv.ext fun i => Subtype.ext (congrFun h i)
      · intro g hg
        obtain ⟨_, e, he⟩ := mem_filter.mp hg
        exact ⟨e, mem_univ _, (funext he).symm⟩
    _ = _ := by
      rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq (by simp))]
      simp

end Lists

variable [Zoom] [Fintype L] {A : Type} [AddCommGroup A] [Module K A]

/-- Taylor sum ignoring the constant term. `c` gives coefficients on
ordered letter tuples. -/
def weighted (m : ℕ) (c : ∀ n : ℕ, (Fin n → L) → A) : A :=
  ∑ n ∈ Icc 1 m, (n.factorial : K)⁻¹ • ∑ f, c n f

open Classical in
private lemma pay_one (t : Finset L) (ht : #t ∈ Icc 1 m) (a : A) :
    weighted m (fun _ f => if Lists f t then a else 0) = a := by
  rw [weighted, sum_eq_single_of_mem _ ht]
  · rw [← sum_filter, sum_const, Lists.card_lists, ← Nat.cast_smul_eq_nsmul K,
      inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero _)]
  · intro n _ hn
    rw [sum_eq_zero, smul_zero]
    intro f _
    exact ite_eq_right (fun hf => hn (by simpa using hf.card))

lemma weighted_sum (s : Finset I) (c : I → ∀ n : ℕ, (Fin n → L) → A) :
    weighted m (fun n f => ∑ i ∈ s, c i n f) = ∑ i ∈ s, weighted m (c i) := by
  unfold weighted
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm, smul_sum]

variable [Prices A] [PriceGroup A] [PriceSMul K A]

lemma weighted_close {c c' : ∀ n : ℕ, (Fin n → L) → A} {p : ℝ}
    (h : ∀ n ∈ Icc 1 m, ∀ f, Price p (c n f - c' n f)) :
    Price p (weighted m c - weighted m c') := by
  rw [weighted, weighted, ← sum_sub_distrib]
  refine Price.sum fun n hn => ?_
  rw [← smul_sub, ← sum_sub_distrib]
  have hfac : Price 0 ((n.factorial : K)⁻¹) := by
    simpa using Price.real ((n.factorial : ℝ)⁻¹)
  simpa only [zero_add] using
    hfac.smul (Price.sum (s := univ) (fun f _ => h n hn f))

/-- Prune when negligible, sort otherwise. -/
lemma take_prizes (c : ∀ n : ℕ, (Fin n → L) → A) (p : ℝ)
    (s : Finset I) (letters : I → Finset L) (prize : I → A)
    (inj : Function.Injective letters)
    (size : ∀ i ∈ s, #(letters i) ∈ Icc 1 m)
    (hit : ∀ n ∈ Icc 1 m, ∀ f, ∀ i ∈ s,
      Lists f (letters i) → Price p (c n f - prize i))
    (survival : ∀ n ∈ Icc 1 m, ∀ f, ¬ Price p (c n f) →
      ∃ i ∈ s, Lists f (letters i)) :
    Price p (weighted m c - ∑ i ∈ s, prize i) := by
  classical
  let w (i : I) (n : ℕ) (f : Fin n → L) :=
    if Lists f (letters i) then prize i else 0
  have e : weighted m (fun n f => ∑ i ∈ s, w i n f) = ∑ i ∈ s, prize i := by
    rw [weighted_sum]
    exact sum_congr rfl fun i hi => pay_one _ (size i hi) _
  rw [← e]
  refine weighted_close fun n hn f => ?_
  by_cases hf : ∃ i ∈ s, Lists f (letters i)
  · obtain ⟨i, hi, hf⟩ := hf
    rw [sum_eq_single_of_mem i hi, show w i n f = _ from ite_eq_left hf]
    · exact hit n hn f i hi hf
    · exact fun j _ hji => ite_eq_right fun hj => hji (inj (hj.unique hf))
  rw [sum_eq_zero (fun i hi => show w i n f = 0 from
    ite_eq_right fun h => hf ⟨i, hi, h⟩), sub_zero]
  by_contra low
  exact hf (survival n hn f low)

end

/-!
## The alphabet, the paid blocks

Pick an alphabet for the Taylor sorting. In particular wage letters
distinguish node, sign and leg, but **not** session or tag. The alphabet
is finite even when the transactions run over hyperfinite tables. This file
does not use any packet values.

Blocks are
* the debt,
* debt paired with a primary play (only paid in the host test),
* a (full or punctured) star edge,
* a (full or punctured) wage edge, with sign (not paid in the bill test).

The letter sets distinguish all these blocks, so they have unambiguous
prizes. We give the summation conventions here.
-/

open ZoomCalc Place

open Finset

variable [Request] [Design] [Forecast] (m : Menu) (j : ℕ)

open scoped Classical

abbrev Night := {d : Date m // j ≤ d.val}
abbrev Act := {n : Node m // n.Active j}
abbrev Fault := {r : Ray m // j ≤ r.node.date.val}

inductive Play where
  | star (d : Night m j) (p : Part)
  | wage (n : Act m j) (sign : Bool) (i : Leg n.val.kind)

inductive Letter where
  | debt
  | error (r : Fault m j)
  | play (g : Play m j)

inductive Lineup where
  | star (d : Night m j)
  | wage (n : Act m j) (sign : Bool) (e : Edge n.val.kind)

abbrev Mask (s : Side) := {t : Finset Part // #t = s.level Rung.order}

/-- A block, with puncture pattern controlled by the side. -/
inductive Claim (s : Side) where
  | debt
  | pair (g : Play m j)
  | edge (l : Lineup m j) (k : Mask s)

variable {m j} {s : Side}

instance : DecidableEq (Play m j) := Classical.decEq _
instance : DecidableEq (Letter m j) := Classical.decEq _

private def Play.equiv :
    ((Night m j × Part) ⊕ (Σ n : Act m j, Bool × Leg n.val.kind)) ≃ Play m j where
  toFun
    | .inl g => .star g.1 g.2
    | .inr g => .wage g.1 g.2.1 g.2.2
  invFun
    | .star d p => .inl (d, p)
    | .wage n b i => .inr ⟨n, b, i⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[no_expose] instance : Fintype (Play m j) := Fintype.ofEquiv _ Play.equiv

private def Letter.equiv :
    Option (Play m j ⊕ Fault m j) ≃ Letter m j where
  toFun
    | none => .debt
    | some (.inl g) => .play g
    | some (.inr r) => .error r
  invFun
    | .debt => none
    | .play g => some (.inl g)
    | .error r => some (.inr r)
  left_inv x := by rcases x with _|(_|_) <;> rfl
  right_inv x := by cases x <;> rfl

@[no_expose] instance : Fintype (Letter m j) := Fintype.ofEquiv _ Letter.equiv

private def Lineup.equiv :
    (Night m j ⊕ (Σ n : Act m j, Bool × Edge n.val.kind)) ≃ Lineup m j where
  toFun
    | .inl d => .star d
    | .inr g => .wage g.1 g.2.1 g.2.2
  invFun
    | .star d => .inl d
    | .wage n b e => .inr ⟨n, b, e⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[no_expose] instance : Fintype (Lineup m j) := Fintype.ofEquiv _ Lineup.equiv

private def Claim.equiv :
    Option (Play m j ⊕ Lineup m j × Mask s) ≃ Claim m j s where
  toFun
    | none => .debt
    | some (.inl g) => .pair g
    | some (.inr x) => .edge x.1 x.2
  invFun
    | .debt => none
    | .pair g => some (.inl g)
    | .edge l k => some (.inr (l, k))
  left_inv x := by rcases x with _|(_|_) <;> rfl
  right_inv x := by cases x <;> rfl

@[no_expose] instance : Fintype (Claim m j s) := Fintype.ofEquiv _ Claim.equiv

/-! ### Summation -/

def Claim.paid : Claim m j s → Bool
  | .debt => true
  | .pair _ => decide (s = .host)
  | .edge (.star _) _ => true
  | .edge (.wage ..) _ => decide (s ≠ .bill)

def awards (m : Menu) (j : ℕ) (s : Side) : Finset (Claim m j s) :=
  {c | c.paid}

lemma mem_awards {c : Claim m j s} : c ∈ awards m j s ↔ c.paid := by simp [awards]

section
variable {A : Type} [AddCommMonoid A]

lemma Letter.sum (f : Letter m j → A) :
    ∑ x, f x = f .debt + ((∑ g, f (.play g)) + ∑ r, f (.error r)) := by
  rw [← equiv.sum_comp, Fintype.sum_option, Fintype.sum_sum_type]
  rfl

lemma Play.sum (f : Play m j → A) :
    ∑ x, f x = (∑ d, ∑ p, f (.star d p)) +
      ∑ n, ∑ b, ∑ i, f (.wage n b i) := by
  rw [← equiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma Lineup.sum (f : Lineup m j → A) :
    ∑ x, f x = (∑ d, f (.star d)) +
      ∑ n, ∑ b, ∑ e, f (.wage n b e) := by
  rw [← equiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma Claim.sum (f : Claim m j s → A) :
    ∑ x, f x = f .debt + ((∑ g, f (.pair g)) + ∑ l, ∑ k, f (.edge l k)) := by
  rw [← equiv.sum_comp, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

lemma sum_awards (f : Claim m j s → A) :
    ∑ c ∈ awards m j s, f c =
      f .debt +
      ((if s = .host then ∑ g, f (.pair g) else 0) +
      ((∑ d, ∑ k, f (.edge (.star d) k)) +
      (if s ≠ .bill then ∑ n, ∑ b, ∑ e, ∑ k, f (.edge (.wage n b e) k) else 0))) := by
  rw [awards, sum_filter, Claim.sum, Lineup.sum]
  simp only [Claim.paid, ↓reduceIte, decide_eq_true_eq, sum_ite_irrel, sum_const_zero]

end

/-! ### Masks -/

section
omit [Forecast]

lemma order_big : 40000 ≤ Rung.order := dims.big

lemma Side.big (s : Side) : 39999 ≤ s.level Rung.order :=
  le_trans (Nat.sub_le_sub_right order_big 1) (s.le_level _)

lemma part_card : Fintype.card Part = Rung.order := ZMod.card _

namespace Mask

def full (h : s ≠ .fresh) : Mask s := ⟨univ, by
  rw [card_univ, part_card]
  cases s <;> first | rfl | contradiction⟩

lemma eq_full (h : s ≠ .fresh) (k : Mask s) : k = full h :=
  Subtype.ext (eq_of_subset_of_card_le (subset_univ _) ((full h).property.trans k.property.symm).le)

lemma sum_full {A : Type} [AddCommMonoid A] (h : s ≠ .fresh) (f : Mask s → A) :
    ∑ k, f k = f (full h) := by
  rw [sum_eq_single_of_mem (full h) (mem_univ _)]
  intro k _ hk
  exact (hk (eq_full h k)).elim

def skip (p : Part) : Mask .fresh := ⟨univ.erase p, by
  rw [card_erase_of_mem (mem_univ _), card_univ, part_card]; rfl⟩

lemma skip_bijective : Function.Bijective skip := by
  constructor
  · intro p q hpq
    by_contra h
    have hq : p ∈ (skip q).val := mem_erase.mpr ⟨h, mem_univ _⟩
    rw [← hpq] at hq
    exact (mem_erase.mp hq).1 rfl
  · intro k
    have : k.val ≠ univ := by
      intro h
      have h' : #k.val = Rung.order - 1 := k.property
      rw [h, card_univ, part_card] at h'
      have := order_big
      omega
    obtain ⟨p, hp⟩ : ∃ p, p ∉ k.val := by
      by_contra! h
      exact this (by ext; simp [h])
    have hs : k.val ⊆ (skip p).val :=
      fun q hq => mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩
    exact ⟨p, Subtype.ext (eq_of_subset_of_card_le hs
      ((skip p).property.trans k.property.symm).le).symm⟩

lemma sum_skip {A : Type} [AddCommMonoid A] (f : Mask .fresh → A) :
    ∑ k, f k = ∑ p, f (skip p) :=
  ((Equiv.ofBijective _ skip_bijective).sum_comp f).symm

end Mask
end

/-! ### Letters distinguish their blocks -/

def Play.part : Play m j → Part
  | .star _ p => p
  | .wage _ _ i => dims.part i

def Letter.part : Letter m j → Part
  | .debt => 0
  | .error r => r.val.part
  | .play g => g.part

namespace Lineup

def atPart (l : Lineup m j) (p : Part) : Play m j :=
  match l with
  | .star d => .star d p
  | .wage n b e => .wage n b (dims.hit e p)

def row (l : Lineup m j) (p : Part) : Letter m j :=
  .play (l.atPart p)

lemma part_row (l : Lineup m j) (p : Part) : (l.row p).part = p := by
  cases l with
  | star => rfl
  | wage => exact dims.part_hit ..

lemma row_inj (l : Lineup m j) : Function.Injective l.row :=
  Function.LeftInverse.injective l.part_row

lemma uniq {l l' : Lineup m j} {p q} (hne : p ≠ q)
    (hp : l.row p = l'.row p) (hq : l.row q = l'.row q) : l = l' := by
  cases l <;> cases l' <;> simp [row, atPart] at hp
  · rw [hp]
  · obtain ⟨rfl, rfl, hp⟩ := hp
    simp [row, atPart] at hq
    rw [dims.linear hne (eq_of_heq hp) hq]

end Lineup

namespace Claim

def letters : Claim m j s → Finset (Letter m j)
  | .debt => {.debt}
  | .pair g => {.debt, .play g}
  | .edge l k => k.val.image l.row

lemma size (c : Claim m j s) : #c.letters ∈ Icc 1 Rung.order := by
  rw [mem_Icc]
  have := order_big
  cases c with
  | debt => rw [letters, card_singleton]; omega
  | pair => rw [letters, card_pair (by simp)]; omega
  | edge l k =>
    rw [letters, card_image_of_injective _ l.row_inj, k.property]
    exact ⟨le_trans (by decide) s.big, s.level_le _⟩

private lemma from_edge {l : Lineup m j} {k : Mask s} {c}
    (h : (edge l k).letters = c.letters) : edge l k = c := by
  have hdebt : .debt ∉ c.letters := by rw [← h]; simp [letters, Lineup.row]
  cases c with
  | debt => simp [letters] at hdebt
  | pair => simp [letters] at hdebt
  | edge l' k' =>
    have rows (p) (hp : p ∈ k.val) : l.row p = l'.row p ∧ p ∈ k'.val := by
      have he : l.row p ∈ (edge l' k').letters := by
        rw [← h]; exact mem_image_of_mem _ hp
      obtain ⟨q, hq, he⟩ := mem_image.mp he
      have : q = p := by rw [← l'.part_row q, he, l.part_row]
      subst q
      exact ⟨he.symm, hq⟩
    have two : 1 < #k.val := k.property.symm ▸ lt_of_lt_of_le (by decide) s.big
    obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp two
    have hk := eq_of_subset_of_card_le (fun p hp => (rows p hp).2)
      (k'.property.trans k.property.symm).le
    rw [Lineup.uniq hne (rows p hp).1 (rows q hq).1, show k = k' from Subtype.ext hk]

lemma letters_injective : Function.Injective (letters (m := m) (j := j) (s := s)) := by
  intro c c' he
  cases c with
  | edge => exact from_edge he
  | debt =>
    cases c' with
    | edge => exact (from_edge he.symm).symm
    | debt => rfl
    | pair g =>
      have : Letter.play g ∈ _ := (Finset.ext_iff.mp he _).mpr (by simp [letters])
      simp [letters] at this
  | pair g =>
    have : Letter.play g ∈ _ := (Finset.ext_iff.mp he _).mp (by simp [letters])
    cases c' with
    | edge => exact (from_edge he.symm).symm
    | debt => simp [letters] at this
    | pair g' =>
      simp [letters] at this
      rw [this]

end Claim

/-! ### Survival implies hitting a block

Here and below `false` is for the designated positive wage legs,
`true` for their companions. -/

open Classical in
def Letter.fund : Letter m j → Fund
  | .debt => .debt
  | .error _ => .error
  | .play (.star ..) => .star
  | .play (.wage n _ i) =>
    if (n.val.ray i).Fragile then .fragile else .solid

lemma Letter.fund_debt (x : Letter m j) : x.fund = .debt ↔ x = .debt := by
  rcases x with _|_|(_|_) <;> simp [fund]
  split <;> simp

lemma Letter.play_of_fund {x : Letter m j} (h : x.fund.Play) : ∃ g, x = .play g := by
  cases x with
  | debt => exact (h.1 rfl).elim
  | error => exact (h.2 rfl).elim
  | play g => exact ⟨g, rfl⟩

def InLine {I : Type} (f : I → Letter m j) : Prop :=
  Function.Injective (fun i => (f i).part) ∧
  ∃ l : Lineup m j, ∀ i, f i = l.row (f i).part

lemma hit_award {n} {f : Fin n → Letter m j}
    (hs : Survives Rung.order s (fun i => (f i).fund))
    (pure : n = s.level Rung.order → (∀ i, (f i).fund.Play) → InLine f) :
    ∃ c ∈ awards m j s, Lists f c.letters := by
  cases hs with
  | debt hn i hi =>
    refine ⟨.debt, mem_awards.mpr rfl, .of_hits (by simp [Claim.letters, hn]) ?_⟩
    intro x hx
    simp [Claim.letters] at hx
    exact ⟨i, ((Letter.fund_debt _).mp hi).trans hx.symm⟩
  | pair hs hn i k hi hk =>
    obtain ⟨g, hg⟩ := Letter.play_of_fund hk
    refine ⟨.pair g, mem_awards.mpr (by simp [Claim.paid, hs]),
      .of_hits (by simp [Claim.letters, hn]) ?_⟩
    intro x hx
    simp [Claim.letters] at hx
    rcases hx with rfl | rfl
    · exact ⟨i, (Letter.fund_debt _).mp hi⟩
    · exact ⟨k, hg⟩
  | pure hn hp hb =>
    obtain ⟨inj, l, hl⟩ := pure hn hp
    let k : Mask s := ⟨univ.image (fun i => (f i).part), by
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, hn]⟩
    refine ⟨.edge l k, mem_awards.mpr ?_, .of_hits ?_ ?_⟩
    · cases l with
      | star => rfl
      | wage =>
        rw [Claim.paid]
        refine decide_eq_true fun h => ?_
        obtain ⟨i, hi⟩ := hb h
        rw [hl i, Lineup.row, Lineup.atPart, Letter.fund] at hi
        split at hi <;> cases hi
    · rw [Fintype.card_fin, Claim.letters, card_image_of_injective _ l.row_inj, k.property]
      exact hn
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact ⟨i, hl i⟩

/-! ### Score sheets and receipts

A score sheet can evaluate a coefficient in any order, on any finite set
of slots. The reward gives a preferred slot layout for each paid block.
-/

structure Scores (m : Menu) (j : ℕ) (A : Type) where
  eval : {I : Type} → [Finite I] → (I → Letter m j) → Finset I → A

namespace Scores

variable {A : Type} (c : Scores m j A)

def Symmetric (c : Scores m j A) : Prop :=
  ∀ {I J : Type} [Finite I] [Finite J] {u : Finset I} {v : Finset J}
    {f : I → Letter m j} {g : J → Letter m j} (e : u ≃ v),
    (∀ i : u, f i = g (e i)) → c.eval f u = c.eval g v

def term (n : ℕ) (f : Fin n → Letter m j) : A :=
  c.eval f univ

def reward : Claim m j s → A
  | .debt => c.eval (fun _ : Unit => .debt) univ
  | .pair g => c.eval (fun b => bif b then .debt else .play g) univ
  | .edge l k => c.eval l.row k.val

def receipt [AddCommMonoid A] (s : Side) : A :=
  ∑ t ∈ awards m j s, c.reward t

private lemma layout (hs : c.Symmetric) {n} {f : Fin n → Letter m j}
    {t : Claim m j s} (hf : Lists f t.letters)
    {I : Type} [Finite I] {g : I → Letter m j} {u : Finset I}
    (inj : Function.Injective g) (he : u.image g = t.letters) :
    c.term n f = c.eval g u := by
  have hlist : Lists (fun i : u => g i) t.letters := by
    rw [← he]
    exact .of_mem (fun _ _ h => Subtype.ext (inj h))
      (fun i => mem_image_of_mem _ i.property)
      (by simp [card_image_of_injective _ inj])
  obtain ⟨e, hef⟩ := hf
  obtain ⟨e', heg⟩ := hlist
  let want : (univ : Finset (Fin n)) ≃ u :=
    (Equiv.subtypeUnivEquiv (mem_univ (α := Fin n))).trans (e.trans e'.symm)
  apply hs want
  intro i
  change f i = g (e'.symm (e i))
  beta_reduce at heg
  rw [hef, heg, e'.apply_symm_apply]

lemma list_reward (hs : c.Symmetric) {n} {f : Fin n → Letter m j}
    {t : Claim m j s} (hf : Lists f t.letters) :
    c.term n f = c.reward t := by
  cases t with
  | debt =>
    rw [reward]
    exact c.layout hs hf (fun _ _ _ => rfl) (by simp [Claim.letters])
  | pair g =>
    rw [reward]
    refine c.layout hs hf ?_ ?_
    · rintro (_ | _) (_ | _) h <;> cases h <;> rfl
    · rw [show (univ : Finset Bool) = {true, false} from by decide, image_insert, image_singleton]
      rfl
  | edge l k =>
    rw [reward]
    exact c.layout hs hf l.row_inj rfl

def weight {n} (f : Fin n → Letter m j) : ℝ :=
  total Rung.order (fun i => (f i).fund)

def Clean {n} (f : Fin n → Letter m j) : Prop :=
  ∀ i, f i ≠ .debt

lemma clean_iff {n} (f : Fin n → Letter m j) :
    Clean f ↔ ∀ i, (f i).fund ≠ .debt := by
  simp only [Clean, Ne, Letter.fund_debt]

/-- Which terms can be nonzero. -/
structure Sparse [Zero A] (s : Side) (c : Scores m j A) : Prop where
  support {n} {f} : n ∈ Icc 1 Rung.order → Clean f → c.term n f ≠ 0 →
    s.level Rung.order ≤ n ∧
    (n = s.level Rung.order → (∀ i, (f i).fund.Play) → InLine f)

def ColdZero [Zero A] (s : Side) (c : Scores m j A) : Prop :=
  s ≠ .host → ∀ {n} {f}, n ∈ Icc 1 Rung.order → Clean f →
    Many (fun i => (f i).fund) → c.term n f = 0

def Funded [Prices A] (pay : ℝ → ℝ) (c : Scores m j A) : Prop :=
  ∀ {n}, n ∈ Icc 1 Rung.order → ∀ f,
    Price (pay (weight f - 0.001)) (c.term n f)

def Close [Sub A] [Prices A] (pay : ℝ → ℝ) (r : ℝ) (c c' : Scores m j A) : Prop :=
  ∀ {n}, n ∈ Icc 1 Rung.order → ∀ f,
    Price (pay (weight f - 0.001 + r)) (c.term n f - c'.term n f)

variable [AddCommGroup A] [Prices A] [PriceGroup A] {c} {pay : ℝ → ℝ}

private lemma seen {cold : Scores m j A}
    (paymono : Monotone pay) (sp : Sparse s c) (budget : Funded pay c)
    (zero : ColdZero s cold) (close : Close pay 0.201 c cold)
    {n} {f} (hn : n ∈ Icc 1 Rung.order)
    (low : ¬ Price (pay (s.limit Rung.order)) (c.term n f)) :
    ∃ t ∈ awards m j s, Lists f t.letters := by
  have dne : c.term n f ≠ 0 := fun e => low (e ▸ Price.zero)
  apply hit_award
  · refine survivor order_big (mem_Icc.mp hn).2 ?_ ?_ ?_
    · exact fun nd => (sp.support hn ((clean_iff _).mpr nd) dne).1
    · exact lt_of_not_ge fun h => low ((budget hn f).mono (paymono h))
    · intro nd side many
      have h := close hn f
      rw [zero side hn ((clean_iff _).mpr nd) many, sub_zero] at h
      exact lt_of_not_ge fun bad => low (h.mono (paymono bad))
  · intro he hp
    exact (sp.support hn ((clean_iff _).mpr fun i => (hp i).1) dne).2 he hp

private lemma moved {v : Scores m j A}
    (paymono : Monotone pay) (sp : Sparse s c) (sp' : Sparse s v)
    (close : Close pay 1.999 v c)
    {n} (hn : n ∈ Icc 1 Rung.order) (f) :
    Price (pay (s.limit Rung.order)) (v.term n f - c.term n f) := by
  by_cases h : v.term n f = 0 ∧ c.term n f = 0
  · rw [h.1, h.2, sub_zero]
    exact .zero
  have w : Rung.order - (1 : ℝ) ≤ weight f := by
    apply level_or_debt order_big
    by_cases nd : Clean f
    · left
      apply (s.le_level _).trans
      rcases not_and_or.mp h with h | h
      · exact (sp'.support hn nd h).1
      · exact (sp.support hn nd h).1
    · right
      simpa only [clean_iff, not_forall, not_ne_iff] using nd
  refine (close hn f).mono (paymono ?_)
  linarith only [w, s.limit_le Rung.order]

variable [Zoom] [Module K A] [PriceSMul K A]

/-- The Taylor sum at `v` agrees to the limit with the receipt at `c`.
We move all terms that can contribute to `c` (via sparsity and the
valuation cost); there we use the cold comparison for pruning and pay
for each survivor. -/
lemma prediction {cold v : Scores m j A}
    (paymono : Monotone pay)
    (symm : c.Symmetric)
    (sp : Sparse s c) (sp' : Sparse s v)
    (budget : Funded pay c)
    (zero : ColdZero s cold) (close : Close pay 0.201 c cold)
    (close' : Close pay 1.999 v c) :
    Price (pay (s.limit Rung.order)) (weighted Rung.order v.term - c.receipt s) := by
  rw [← sub_add_sub_cancel _ (weighted Rung.order c.term)]
  refine Price.add (weighted_close (fun _ hn => moved paymono sp sp' close' hn)) ?_
  refine take_prizes _ _ _ Claim.letters _ Claim.letters_injective
    (fun t _ => t.size) ?_ (fun _ hn _ => seen paymono sp budget zero close hn)
  intro n _ f t _ hit
  rw [c.list_reward symm hit, sub_self]
  exact .zero

end Scores

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser

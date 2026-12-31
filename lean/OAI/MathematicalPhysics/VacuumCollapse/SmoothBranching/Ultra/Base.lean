module

public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Ultrafilter conventions

We fix a countable index set (`UIdx`) with a nonprincipal ultrafilter. We often work with
families of objects there, e.g. `x : Hy ℕ`. We don't quotient. `Ev` means eventually, i.e.
on a set in this ultrafilter.

The index argument is instance-implicit. This makes Lean notation for pointwise operations on
families very close to the corresponding single-object notation; the index argument and lambda
are inserted by elaboration, as long as there is an appropriate expected type.

For example:
```
example (x y : Hy ℕ) (h : Ev (x < y)) : ∃ z : Hy ℕ, Ev (x < z) := by
  let z : Hy ℕ := y + 1
  refine ⟨z, ?_⟩
  filter_upwards [h] with i hxy
  exact lt_trans hxy (Nat.lt_succ_self y)
```

Inside the `filter_upwards`, `y` elaborates to `@y i`. Don't nest index binders; in particular,
avoid introducing a new hyper-variable or a new `Ev` while under such a binder (e.g. within
that `filter_upwards`). A pitfall: always type ascribe hyper binders;
otherwise e.g. `Ev (x = y)` with untyped `x`, `y` can silently compare the functions
instead of their values. Use pretty printer options to check. There
should be **no global instance** of `UIdx`.
-/

/-!
# A tower of ultrafilters

A nonprincipal ultrafilter with a countable tower of disintegrations. The index
is a natural number encoding a sequence of draws/digits (by pairing). The first
draw is the number of further independent draws; beyond that the draws are zero.
Each independent draw (and the first) uses a fixed nonprincipal ultrafilter on ℕ.

Level k knows the first k draws. Conditional on that prefix, the remaining draws
are taken according to the rule above. For each k, almost surely there is still
a nonprincipal draw immediately beyond level k.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

section

open Filter

noncomputable section

/-- The (countable) ultrapower index set. -/
public class UIdx where
  /-- Index of this world. Tends to infinity. -/
  index : ℕ

namespace Frame

def hd (i : UIdx) := (@UIdx.index i).unpair.1
abbrev tl (i : UIdx) : UIdx := ⟨(@UIdx.index i).unpair.2⟩
abbrev pair (n : ℕ) (i : UIdx) : UIdx := ⟨Nat.pair n (@UIdx.index i)⟩

@[simp] theorem hd_pair (n : ℕ) (i : UIdx) : hd (pair n i) = n := by
  change (Nat.unpair (Nat.pair n _)).1 = n
  rw [Nat.unpair_pair]

@[simp] theorem tl_pair (n : ℕ) (i : UIdx) : tl (pair n i) = i := by
  change UIdx.mk (Nat.unpair (Nat.pair n (@UIdx.index i))).2 = i
  rw [Nat.unpair_pair]

def digits : ℕ → UIdx → ℕ
  | 0, i => hd i
  | k + 1, i => digits k (tl i)

-- We use opaque here (and likewise for the ultrafilters below) so the
-- kernel needn't attempt reduction even with internals visible, e.g. for
-- independent verification.

opaque digitsBox : {f // f = digits} := ⟨_, rfl⟩

public def digit : ℕ → UIdx → ℕ := digitsBox.val

theorem digit_zero (i : UIdx) : digit 0 i = hd i := by
  simp [digit, digitsBox.property, digits]

theorem digit_succ (k : ℕ) (i : UIdx) : digit (k + 1) i = digit k (tl i) := by
  simp [digit, digitsBox.property, digits]

@[expose] public def fiber (k : ℕ) (i : UIdx) : Set UIdx :=
  {j | ∀ l < k, digit l j = digit l i}

public theorem mem_fiber (k : ℕ) (i : UIdx) : i ∈ fiber k i := fun _ _ => rfl

public theorem fiber_eq_of_mem {k : ℕ} {i j : UIdx} (h : j ∈ fiber k i) :
    fiber k j = fiber k i := by
  ext
  exact ⟨fun h' l hl => (h' l hl).trans (h l hl), fun h' l hl => (h' l hl).trans (h l hl).symm⟩

public theorem fiber_mono {k l : ℕ} {i : UIdx} (h : k ≤ l) : fiber l i ⊆ fiber k i :=
  fun _ hj m hm => hj m (hm.trans_le h)

public theorem fiber_zero (i : UIdx) : fiber 0 i = Set.univ := by simp [fiber]

theorem fiber_succ {k : ℕ} {i j : UIdx} :
    j ∈ fiber (k + 1) i ↔ hd j = hd i ∧ tl j ∈ fiber k (tl i) := by
  constructor
  · intro h
    exact ⟨by simpa [digit_zero] using h 0 (Nat.zero_lt_succ k),
      fun m hm => by simpa [digit_succ] using h (m + 1) (Nat.succ_lt_succ hm)⟩
  · rintro ⟨h, h'⟩ (_ | m) hm
    · simpa [digit_zero] using h
    · simpa [digit_succ] using h' m (Nat.lt_of_succ_lt_succ hm)

-- State: root (none), or remaining number of independent draws.

def draw : Option ℕ → Ultrafilter ℕ
  | none | some (_ + 1) => hyperfilter ℕ
  | some 0 => pure 0

def step : Option ℕ → ℕ → ℕ
  | none, n => n
  | some k, _ => k - 1

def block : ℕ → Ultrafilter UIdx
  | 0 => pure ⟨0⟩
  | k + 1 => (hyperfilter ℕ).bind fun n => (block k).map (pair n)

def law : Option ℕ → Ultrafilter UIdx
  | some k => block k
  | none => (hyperfilter ℕ).bind fun n => (block n).map (pair n)

theorem law_step (s : Option ℕ) :
    law s = (draw s).bind fun n => (law (some (step s n))).map (pair n) := by
  rcases s with _ | (_ | _) <;> rfl

def condAux : ℕ → Option ℕ → UIdx → Ultrafilter UIdx
  | 0, s, _ => law s
  | k + 1, s, i => (condAux k (some (step s (hd i))) (tl i)).map (pair (hd i))

theorem condAux_eq_of_mem {k : ℕ} {s : Option ℕ} {i j : UIdx} (h : j ∈ fiber k i) :
    condAux k s j = condAux k s i := by
  induction k generalizing s i j with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h, h'⟩ := fiber_succ.mp h
    rw [condAux, condAux, h, ih h']

theorem fiber_mem_condAux (k : ℕ) (s : Option ℕ) (i : UIdx) :
    fiber k i ∈ condAux k s i := by
  induction k generalizing s i with
  | zero =>
    rw [fiber_zero]
    exact univ_mem (f := (condAux 0 s i : Filter UIdx))
  | succ k ih =>
    rw [condAux, Ultrafilter.mem_map]
    have : pair (hd i) ⁻¹' fiber (k + 1) i = fiber k (tl i) := by
      ext
      simp [fiber_succ]
    rw [this]
    apply ih

theorem pair_condAux (k : ℕ) (s : Option ℕ) (n : ℕ) (i : UIdx) :
    condAux (k + 1) s (pair n i) = (condAux k (some (step s n)) i).map (pair n) := by
  rw [condAux, hd_pair, tl_pair]

theorem pair_bind (u : Ultrafilter UIdx) (n k : ℕ) (s : Option ℕ) :
    (u.map (pair n)).bind (condAux (k + 1) s) =
      (u.bind (condAux k (some (step s n)))).map (pair n) := by
  change u.bind (fun i => condAux (k + 1) s (pair n i)) = _
  simp only [pair_condAux]
  rfl

theorem law_bind (s : Option ℕ) (l : ℕ) :
    (law s).bind (condAux l s) = law s := by
  induction l generalizing s with
  | zero =>
    ext p
    change (∀ᶠ _ in (law s : Filter UIdx), p ∈ law s) ↔ p ∈ law s
    exact eventually_const
  | succ l ih =>
    rw [law_step s]
    change (draw s).bind (fun n =>
      ((law (some (step s n))).map (pair n)).bind (condAux (l + 1) s)) = _
    simp only [pair_bind, ih]

theorem condAux_bind (s : Option ℕ) {k l : ℕ} (h : k ≤ l) (i : UIdx) :
    (condAux k s i).bind (condAux l s) = condAux k s i := by
  induction k generalizing s i l with
  | zero => exact law_bind ..
  | succ k ih =>
    cases l with
    | zero => cases h
    | succ l =>
      rw [condAux, pair_bind, ih _ (Nat.le_of_succ_le_succ h)]

theorem law_hd (s : Option ℕ) : (law s).map hd = draw s := by
  rw [law_step s]
  ext p
  change (∀ᶠ n in (draw s : Filter ℕ),
    ∀ᶠ i in (law (some (step s n)) : Filter UIdx), hd (pair n i) ∈ p) ↔
    (∀ᶠ n in (draw s : Filter ℕ), n ∈ p)
  simp only [hd_pair, eventually_const]

theorem digit_block (k n : ℕ) (h : k < n) (i : UIdx) :
    (condAux k (some n) i).map (digit k) = hyperfilter ℕ := by
  induction k generalizing n i with
  | zero =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ n =>
      rw [show digit 0 = hd from funext digit_zero]
      exact law_hd _
  | succ k ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n =>
      rw [condAux, Ultrafilter.map_map]
      have : digit (k + 1) ∘ pair (hd i) = digit k := funext fun _ => by simp [digit_succ]
      rw [this]
      exact ih n (Nat.lt_of_succ_lt_succ h) _

opaque root : {u // u = law none} := ⟨_, rfl⟩
opaque tower : {f // f = fun k => condAux k none} := ⟨_, rfl⟩

end Frame

/-- A fixed nonprincipal ultrafilter. -/
public def ultra : Ultrafilter UIdx := Frame.root.val

namespace Frame

/-- Conditional ultrafilter on a level-`k` fiber. -/
public def given (k : ℕ) : UIdx → Ultrafilter UIdx := tower.val k

theorem ultra_eq : ultra = law none := root.property

theorem given_eq (k : ℕ) : given k = condAux k none := congrFun tower.property k

public theorem given_zero (i : UIdx) : given 0 i = ultra := by
  rw [given_eq, ultra_eq, condAux]

public theorem given_eq_of_mem {k : ℕ} {i j : UIdx} (h : j ∈ fiber k i) :
    given k j = given k i := by
  rw [given_eq]
  exact condAux_eq_of_mem h

public theorem fiber_mem_given (k : ℕ) (i : UIdx) : fiber k i ∈ given k i := by
  rw [given_eq]
  exact fiber_mem_condAux ..

public theorem given_bind {k l : ℕ} (h : k ≤ l) (i : UIdx) :
    (given k i).bind (given l) = given k i := by
  rw [given_eq, given_eq]
  exact condAux_bind _ h i

public theorem ultra_bind (k : ℕ) : ultra.bind (given k) = ultra := by
  rw [given_eq, ultra_eq]
  exact law_bind ..

theorem hd_large (n : ℕ) : ∀ᶠ i in (ultra : Filter UIdx), n ≤ hd i := by
  rw [ultra_eq]
  change {m : ℕ | n ≤ m} ∈ (law none).map hd
  rw [law_hd]
  exact Nat.hyperfilter_le_atTop (eventually_ge_atTop n)

public theorem index_large (n : ℕ) : ∀ᶠ i in (ultra : Filter UIdx), n ≤ @UIdx.index i :=
  (hd_large n).mono fun _ hi => hi.trans (Nat.unpair_left_le _)

/-- Given a prefix of length `k`, the next digit has the fixed nonprincipal law,
for ultra-almost every prefix. -/
public theorem given_map_digit (k : ℕ) :
    ∀ᶠ i in (ultra : Filter UIdx), (given k i).map (digit k) = hyperfilter ℕ := by
  cases k with
  | zero =>
    rw [given_eq, show digit 0 = hd from funext digit_zero]
    exact Eventually.of_forall fun _ => law_hd none
  | succ k =>
    filter_upwards [hd_large (k + 1)] with i hi
    rw [given_eq, condAux, Ultrafilter.map_map]
    have : digit (k + 1) ∘ pair (hd i) = digit k := funext fun _ => by simp [digit_succ]
    rw [this]
    exact digit_block k (hd i) hi _

end Frame
end
end

public section

section

open Filter

@[expose] section

/-- `ultra`, as filter. -/
noncomputable abbrev uf : Filter UIdx := ultra

/-- Families indexed by `UIdx`, with auto-inserted index. -/
abbrev Hy (α : Sort*) := [UIdx] → α

/-- Families of index-dependent type. -/
abbrev Family (α : Hy (Type*)) := [UIdx] → α

/-- Eventually, i.e. on a set in the ultrafilter. -/
def Ev (p : Hy Prop) : Prop := ∀ᶠ i in uf, @p i

end

theorem ev_index (n : ℕ) : Ev (n ≤ UIdx.index) :=
  Frame.index_large n

variable {p q : Hy Prop}

theorem Ev.exists_point (h : Ev p) : ∃ i, @p i := Filter.Eventually.exists h

theorem Ev.of_forall (h : ∀ [UIdx], p) : Ev p := Filter.Eventually.of_forall @h

theorem Ev.mono (h : Ev p) (hpq : ∀ [UIdx], p → q) : Ev q := Filter.Eventually.mono h @hpq

theorem ev_const {a : Prop} : Ev a ↔ a := eventually_const

theorem ev_and : Ev (p ∧ q) ↔ Ev p ∧ Ev q := eventually_and

theorem ev_or : Ev (p ∨ q) ↔ Ev p ∨ Ev q := Ultrafilter.eventually_or

theorem ev_imp : Ev (p → q) ↔ (Ev p → Ev q) := Ultrafilter.eventually_imp

theorem ev_not : Ev (¬p) ↔ ¬Ev p := Ultrafilter.eventually_not

theorem ev_iff : Ev (p ↔ q) ↔ (Ev p ↔ Ev q) := by
  simp only [iff_iff_implies_and_implies, ev_and, ev_imp]

theorem Ev.and (hp : Ev p) (hq : Ev q) : Ev (p ∧ q) := ev_and.mpr ⟨hp, hq⟩

theorem Ev.left (h : Ev (p ∧ q)) : Ev p := (ev_and.mp h).1

theorem Ev.right (h : Ev (p ∧ q)) : Ev q := (ev_and.mp h).2

theorem Ev.mp (hp : Ev p) (h : Ev (p → q)) : Ev q := ev_imp.mp h hp

section

variable {A : Hy (Type*)} {P : [UIdx] → A → Prop}

theorem Ev.all (h : Ev (∀ x, P x)) (x : [UIdx] → A) : Ev (P x) := by
  filter_upwards [h] with i hi using hi x

theorem ev_exists' [∀ [UIdx], Nonempty A] :
    Ev (∃ x, P x) ↔ ∃ x : ([UIdx] → A), Ev (P x) := by
  constructor
  · intro h
    let x : [UIdx] → A := Classical.epsilon P
    refine ⟨x, ?_⟩
    filter_upwards [h] with i hi
    exact Classical.epsilon_spec hi
  · rintro ⟨x, hx⟩
    filter_upwards [hx] with i hi
    exact ⟨x, hi⟩

theorem ev_forall' [∀ [UIdx], Nonempty A] :
    Ev (∀ x, P x) ↔ ∀ x : ([UIdx] → A), Ev (P x) := by
  refine not_iff_not.mp ?_
  rw [← ev_not]
  simp only [not_forall]
  rw [ev_exists']
  simp only [ev_not]

end

variable {α : Type*} {P : Hy (α → Prop)}

theorem ev_exists : Ev (∃ x, P x) ↔ ∃ x : Hy α, Ev (P x) := by
  constructor
  · intro h
    obtain ⟨_, x, _⟩ := h.exists_point
    have : Nonempty α := ⟨x⟩
    exact ev_exists'.mp h
  · rintro ⟨x, hx⟩
    filter_upwards [hx] with i hi using ⟨x, hi⟩

theorem ev_forall : Ev (∀ x, P x) ↔ ∀ x : Hy α, Ev (P x) := by
  refine not_iff_not.mp ?_
  rw [← ev_not]
  simp only [not_forall]
  rw [ev_exists]
  simp only [ev_not]

end

/-! ## Countable saturation -/

open Filter

variable {α β : Type*} {l : Filter α} {l' : Filter β} {x : Hy α}

/-- Generalized halo: `x` belongs to every standard set in filter `l`. -/
@[expose] def Near (l : Filter α) (x : Hy α) : Prop := Tendsto @x uf l

theorem Near.tendsto (h : Near l x) : Tendsto @x uf l := h

theorem Near.ev (h : Near l x) {p : α → Prop} (hp : ∀ᶠ y in l, p y) : Ev (p x) :=
  h.tendsto.eventually hp

theorem Near.map (h : Near l x) {f : α → β} (hf : Tendsto f l l') : Near l' (f x) :=
  hf.comp h.tendsto

theorem near_atTop [Preorder α] : Near atTop x ↔ ∀ y : α, Ev (y ≤ x) :=
  tendsto_atTop

/-- Overspill: an internal predicate on ℕ true of every standard number is true of
some infinite hypernatural. -/
theorem overspill (p : Hy (ℕ → Prop)) (h : ∀ n : ℕ, Ev (p n)) :
    ∃ N : Hy ℕ, Near atTop N ∧ Ev (p N) := by
  classical
  refine ⟨Nat.findGreatest p UIdx.index, near_atTop.mpr fun n => ?_, ?_⟩
  · filter_upwards [ev_index n, h n] with _ h1 h2 using Nat.le_findGreatest h1 h2
  · filter_upwards [h 0] with _ h0 using Nat.findGreatest_spec (Nat.zero_le _) h0

/-- Countable saturation for an internal list of predicates. -/
theorem sat (p : Hy (ℕ → α → Prop)) (h : ∀ n : ℕ, Ev (∃ y, ∀ k ≤ n, p k y)) :
    ∃ y : Hy α, ∀ k : ℕ, Ev (p k y) := by
  obtain ⟨N, hN, h⟩ := overspill (fun n => ∃ y, ∀ k ≤ n, p k y) h
  obtain ⟨y, hy⟩ := ev_exists.mp h
  exact ⟨y, fun k => ev_imp.mp (hy.all k) (near_atTop.mp hN k)⟩

/-- Getting back a uniform standard bound from a pointwise standard bound on
hyper-arguments. -/
theorem uniformize (p : Hy (ℕ → α → Prop))
    (mono : Ev (∀ y, Monotone fun n => p n y))
    (h : ∀ y : Hy α, ∃ n : ℕ, Ev (p n y)) : ∃ n : ℕ, Ev (∀ y, p n y) := by
  by_contra h'
  obtain ⟨N, hN, hbad⟩ := overspill (fun n => ¬∀ y, p n y)
    (fun n => ev_not.mpr (fun h'' => h' ⟨n, h''⟩))
  simp only [not_forall] at hbad
  obtain ⟨y, hy⟩ := ev_exists.mp hbad
  obtain ⟨n, hn⟩ := h y
  apply ev_not.mp hy
  filter_upwards [hn, mono, near_atTop.mp hN n] with _ hn hm hN using hm y hN hn

section

variable [l.IsCountablyGenerated]

/-- Like `uniformize`, but only on the halo of a countably generated filter.
Gives a standard bound on a *standard* set in that filter. -/
theorem uniformize_near (p : Hy (ℕ → α → Prop))
    (mono : Ev (∀ y, Monotone fun n => p n y))
    (h : ∀ y : Hy α, Near l y → ∃ n : ℕ, Ev (p n y)) :
    ∃ n : ℕ, ∃ s ∈ l, Ev (∀ y ∈ s, p n y) := by
  obtain ⟨s, hs, hb⟩ := l.exists_antitone_seq
  suffices ∃ n : ℕ, Ev (∀ y ∈ s n, p n y) from
    this.imp fun n hn => ⟨s n, hb.mpr ⟨n, .rfl⟩, hn⟩
  apply uniformize (fun n y => y ∈ s n → p n y)
  · filter_upwards [mono] with _ hm
    intro y m n hmn hmy hny
    exact hm y hmn (hmy (hs hmn hny))
  · intro y
    by_cases hy : ∀ n : ℕ, Ev (y ∈ s n)
    · have hnear : Near l y := by
        intro t ht
        obtain ⟨n, hn⟩ := hb.mp ht
        change Ev (y ∈ t)
        filter_upwards [hy n] with _ h using hn h
      obtain ⟨n, hn⟩ := h y hnear
      exact ⟨n, ev_imp.mpr (fun _ => hn)⟩
    · obtain ⟨n, hn⟩ := not_forall.mp hy
      exact ⟨n, ev_imp.mpr (fun h => (hn h).elim)⟩

/-- Internal predicate holding in the halo holds on a standard set. -/
theorem exists_set_of_near (p : Hy (α → Prop)) (h : ∀ y : Hy α, Near l y → Ev (p y)) :
    ∃ s ∈ l, Ev (∀ y ∈ s, p y) := by
  obtain ⟨_, hs⟩ := uniformize_near (fun _ => p)
    (Ev.of_forall fun _ => monotone_const)
    (fun y hy => ⟨0, h y hy⟩)
  exact hs

theorem eventually_iff_near {p : α → Prop} :
    (∀ᶠ y in l, p y) ↔ ∀ y : Hy α, Near l y → Ev (p y) := by
  refine ⟨fun hp _ hy => hy.ev hp, fun h => ?_⟩
  obtain ⟨s, hs, hp⟩ := exists_set_of_near p h
  exact mem_of_superset hs (fun y hy => ev_const.mp hp y hy)

theorem tendsto_iff_near {f : α → β} :
    Tendsto f l l' ↔ ∀ y : Hy α, Near l y → Near l' (f y) := by
  refine ⟨fun hf _ hy => hy.map hf, fun h => tendsto_iff_forall_eventually_mem.mpr fun _ hs =>
    eventually_iff_near.mpr fun y hy => ?_⟩
  exact (h y hy).tendsto hs

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Algebra.Lie.OfAssociative

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

noncomputable section

open Finset

public section

/-! ## Coefficient table -/

variable {n m m' : ℕ}

namespace Assoc

/-- Inverse of exp on nilpotents; used only in cases where this exists. -/
@[expose] def alog {R : Type*} [Ring R] [Module ℚ R] (a : R) : R :=
  Classical.epsilon fun z => IsNilpotent z ∧ IsNilpotent.exp z = a

open Classical in
/-- Shift matrix with ones on superdiagonal at steps indexed by `s`. -/
@[expose] def step (s : Set (Fin n)) : Module.End ℚ (ℕ → ℚ) where
  toFun f p := if hp : p < n then if (⟨p, hp⟩ : Fin n) ∈ s then f (p + 1) else 0 else 0
  map_add' f g := funext fun p => by dsimp; split_ifs <;> simp
  map_smul' t f := funext fun p => by dsimp; split_ifs <;> simp

/-- Matrix paths testing for word `i`. -/
@[expose] def path (i : Fin n → Fin m) (a : Fin m) : Module.End ℚ (ℕ → ℚ) :=
  step {p | i p = a}

/-- Entry (0, n) in a path matrix. -/
@[expose] def entry (n : ℕ) : Module.End ℚ (ℕ → ℚ) →ₗ[ℚ] ℚ where
  toFun T := T (fun p => if p = n then 1 else 0) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Word coefficient from associative log of a product of exponentials. -/
@[expose] def assocCoeff (i : Fin n → Fin m) : ℚ :=
  entry n (alog (List.ofFn (fun a => IsNilpotent.exp (path i a))).prod)

end Assoc

open Assoc

/-- Rational coefficient in nested bracket formula. -/
def coeff (i : Fin n → Fin m) : ℚ :=
  if n = 1 then 1 else assocCoeff i / n

@[simp] theorem coeff_one (i : Fin 1 → Fin m) : coeff i = 1 :=
  ite_eq_left rfl

theorem coeff_def (i : Fin n → Fin m) :
    coeff i = if n = 1 then 1 else assocCoeff i / n := by unfold coeff; rfl

section Fibers

open Classical

private def fibers (i : Fin n → Fin m) : List (Set (Fin n)) :=
  (List.ofFn (fun a => {p | i p = a})).filter (fun s => s.Nonempty)

private theorem mem_fibers (i : Fin n → Fin m) (s : Set (Fin n)) :
    s ∈ fibers i ↔ ∃ q, {p | i p = i q} = s := by
  simp only [fibers, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, rfl⟩, q, h⟩
    change i q = a at h
    subst a
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨_, rfl⟩, q, rfl⟩

private def before (i : Fin n → Fin m) (s t : Set (Fin n)) : Prop :=
  s.Nonempty ∧ t.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ t, i x < i y

private theorem fibers_pairwise (i : Fin n → Fin m) :
    (fibers i).Pairwise (before i) := by
  refine List.pairwise_filter.mpr (List.pairwise_ofFn.mpr fun a b hab ha hb => ?_)
  exact ⟨of_decide_eq_true ha, of_decide_eq_true hb, fun x hx y hy =>
    lt_of_eq_of_lt hx (lt_of_lt_of_eq hab (Eq.symm hy))⟩

private theorem fibers_eq {i : Fin n → Fin m} {j : Fin n → Fin m'}
    (h : ∀ x y, i x < i y ↔ j x < j y) : fibers i = fibers j := by
  have ha : Std.Asymm (before i) := ⟨by
    rintro s t ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ ⟨_, _, hyx⟩
    exact lt_asymm (hxy x hx y hy) (hyx y hy x hx)⟩
  apply (fibers_pairwise i).eq_of_mem_iff
  · exact (fibers_pairwise j).imp fun hs => by simpa only [before, h] using hs
  · intro s
    have he (x y) : i x = i y ↔ j x = j y := by simp only [le_antisymm_iff, ← not_lt, h]
    simp only [mem_fibers, he]

private theorem prod_fibers {M : Type*} [Monoid M] (f : Set (Fin n) → M) (h : f ∅ = 1)
    (i : Fin n → Fin m) :
    (List.ofFn (fun a => f {p | i p = a})).prod = ((fibers i).map f).prod := by
  suffices ∀ l : List (Set (Fin n)), (l.map f).prod =
      ((l.filter (fun s => s.Nonempty)).map f).prod by
    rw [fibers, ← this, List.map_ofFn]; rfl
  intro l
  induction l with
  | nil => rfl
  | cons s l ih =>
    by_cases hs : s.Nonempty
    · simp [hs, ih]
    · obtain rfl := Set.not_nonempty_iff_eq_empty.mp hs
      simp [h, ih]

private theorem assocCoeff_eq {i : Fin n → Fin m} {j : Fin n → Fin m'}
    (h : ∀ x y, i x < i y ↔ j x < j y) : assocCoeff i = assocCoeff j := by
  have hs : step (∅ : Set (Fin n)) = 0 := LinearMap.ext fun _ => funext fun _ => by simp [step]
  let f := fun s : Set (Fin n) => IsNilpotent.exp (step s)
  have hf : f ∅ = 1 := by simp only [f, hs, IsNilpotent.exp_zero]
  unfold assocCoeff path
  rw [prod_fibers f hf i, prod_fibers f hf j, fibers_eq h]

end Fibers

/-- Coefficients depend only on comparison pattern. -/
theorem coeff_eq {i : Fin n → Fin m} {j : Fin n → Fin m'}
    (h : ∀ x y, i x < i y ↔ j x < j y) : coeff i = coeff j := by
  rw [coeff_def, coeff_def, assocCoeff_eq h]

/-- Fixed table for degree `n`, indexed by strict comparison pattern. -/
def table (n : ℕ) : (Fin n → Fin n → Bool) → ℚ :=
  Function.extend (fun i : Σ m, Fin n → Fin m => fun x y => decide (i.2 x < i.2 y))
    (fun i => coeff i.2) (fun _ => 0)

theorem coeff_table (i : Fin n → Fin m) :
    coeff i = table n (fun x y => decide (i x < i y)) := by
  exact (Function.FactorsThrough.extend_apply
    (f := fun i : Σ m, Fin n → Fin m => fun x y => decide (i.2 x < i.2 y))
    (g := fun i => coeff i.2) (fun _ _ h => coeff_eq fun x y => by
      simpa using congrFun (congrFun h x) y) _ ⟨m, i⟩).symm

theorem coeff_mem (i : Fin n → Fin m) : coeff i ∈ Set.range (table n) :=
  ⟨_, (coeff_table i).symm⟩

/-! ## Formula -/

variable {L L' : Type*}

section

variable [Zero L] [Bracket L L]

/-- Right-nested bracket (length one returns the letter; length zero returns zero). -/
@[expose] def nest : (n : ℕ) → (Fin n → L) → L
  | 0, _ => 0
  | 1, x => x 0
  | n + 2, x => ⁅x 0, nest (n + 1) (Fin.tail x)⁆

@[simp] theorem nest_zero (x : Fin 0 → L) : nest 0 x = 0 := rfl

@[simp] theorem nest_one (x : Fin 1 → L) : nest 1 x = x 0 := rfl

theorem nest_succ (hn : 0 < n) (x : Fin (n + 1) → L) :
    nest (n + 1) x = ⁅x 0, nest n (Fin.tail x)⁆ := by
  obtain _ | n := n
  · exact absurd hn (lt_irrefl _)
  · rw [nest]

end

section

variable [AddCommMonoid L] [Bracket L L] [SMul ℚ L]

/-- Degree-`n` term in the BCH series for a list `xs`. -/
@[expose] def term (n : ℕ) (xs : List L) : L :=
  ∑ i : Fin n → Fin xs.length, coeff i • nest n (xs.get ∘ i)

/-- BCH through degree `k`. -/
@[expose] def trunc (k : ℕ) (xs : List L) : L :=
  ∑ n ∈ range (k + 1), term n xs

omit [AddCommMonoid L] [Bracket L L] [SMul ℚ L] in
private theorem applyGet_ofFn {S : Type*} (f : (m : ℕ) → (Fin m → L) → S) (x : Fin m → L) :
    f _ (List.ofFn x).get = f m x := by
  suffices ∀ p (y : Fin p → L) (h : p = m), (∀ i, y i = x (Fin.cast h i)) → f p y = f m x from
    this _ _ List.length_ofFn (List.get_ofFn x)
  rintro _ y rfl hy
  exact congrArg _ (funext hy)

theorem term_ofFn (n : ℕ) (x : Fin m → L) :
    term n (List.ofFn x) = ∑ i : Fin n → Fin m, coeff i • nest n (x ∘ i) :=
  applyGet_ofFn (fun _ x => ∑ i, coeff i • nest n (x ∘ i)) x

theorem trunc_succ (k : ℕ) (xs : List L) :
    trunc (k + 1) xs = trunc k xs + term (k + 1) xs :=
  sum_range_succ _ _

end

section

variable [AddCommMonoid L] [Bracket L L] [Module ℚ L]

@[simp] theorem term_zero (xs : List L) : term 0 xs = 0 :=
  sum_eq_zero fun _ _ => smul_zero _

@[simp] theorem term_one (xs : List L) : term 1 xs = xs.sum := by
  rw [← List.ofFn_get xs, term_ofFn, List.sum_ofFn]
  refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ (fun i => ?_)
  rw [coeff_one, one_smul]
  rfl

@[simp] theorem term_nil (n : ℕ) : term n ([] : List L) = 0 := by
  cases n with
  | zero => exact term_zero _
  | succ _ => exact sum_eq_zero fun i => Fin.elim0 (i 0)

@[simp] theorem trunc_nil (k : ℕ) : trunc k ([] : List L) = 0 :=
  sum_eq_zero fun n _ => term_nil n

@[simp] theorem trunc_zero (xs : List L) : trunc 0 xs = 0 := by
  rw [trunc, sum_range_one, term_zero]

@[simp] theorem trunc_one (xs : List L) : trunc 1 xs = xs.sum := by
  rw [trunc_succ, trunc_zero, zero_add, term_one]

end

/-! ## Relations, naturality -/

section

variable (r : L → L' → Prop)

theorem nest_rel [Zero L] [Zero L'] [Bracket L L] [Bracket L' L']
    (h0 : r 0 0) (hb : ∀ {x y x' y'}, r x x' → r y y' → r ⁅x, y⁆ ⁅x', y'⁆)
    {x : Fin n → L} {x' : Fin n → L'} (h : ∀ i, r (x i) (x' i)) :
    r (nest n x) (nest n x') := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    cases n with
    | zero => exact h 0
    | succ n =>
      simp only [nest]
      exact hb (h _) (ih fun i => h i.succ)

variable [AddCommMonoid L] [AddCommMonoid L']
variable (h0 : r 0 0)
  (ha : ∀ {x y x' y'}, r x x' → r y y' → r (x + y) (x' + y'))
include h0 ha

private theorem sum_rel {ι : Type*} (s : Finset ι) {f : ι → L} {g : ι → L'}
    (h : ∀ i, r (f i) (g i)) : r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty]
  | insert a s hs ih => simpa only [sum_insert hs] using ha (h a) ih

variable [Bracket L L] [Bracket L' L'] [SMul ℚ L] [SMul ℚ L']
  (hb : ∀ {x y x' y'}, r x x' → r y y' → r ⁅x, y⁆ ⁅x', y'⁆)
  (hs : ∀ (q : ℚ) {x x'}, r x x' → r (q • x) (q • x'))
include hb hs

theorem term_rel (n : ℕ) {x : Fin m → L} {x' : Fin m → L'} (h : ∀ i, r (x i) (x' i)) :
    r (term n (List.ofFn x)) (term n (List.ofFn x')) := by
  rw [term_ofFn, term_ofFn]
  exact sum_rel r h0 ha _ fun i => hs _ (nest_rel r h0 hb fun j => h (i j))

theorem trunc_rel (k : ℕ) {x : Fin m → L} {x' : Fin m → L'} (h : ∀ i, r (x i) (x' i)) :
    r (trunc k (List.ofFn x)) (trunc k (List.ofFn x')) :=
  sum_rel r h0 ha _ (term_rel r h0 ha hb hs · h)

end

section

variable [LieRing L] [LieRing L'] [LieAlgebra ℚ L] [LieAlgebra ℚ L'] (f : L →ₗ⁅ℚ⁆ L')

theorem lieHom_nest (n : ℕ) (x : Fin n → L) :
    f (nest n x) = nest n (f ∘ x) :=
  nest_rel (fun x y => f x = y) (map_zero f)
    (by rintro _ _ _ _ rfl rfl; exact f.map_lie ..) (fun _ => rfl)

theorem lieHom_term (n : ℕ) (xs : List L) :
    f (term n xs) = term n (xs.map f) := by
  rw [← List.ofFn_get xs, List.map_ofFn, term_ofFn, term_ofFn]
  simp only [map_sum, map_smul, lieHom_nest, Function.comp_assoc]

theorem lieHom_trunc (k : ℕ) (xs : List L) :
    f (trunc k xs) = trunc k (xs.map f) := by
  simp only [trunc, map_sum, lieHom_term]

end

/-! ## Homogeneity -/

section

variable [LieRing L] {K : Type*} [CommRing K] [LieAlgebra K L]

theorem nest_smul (n : ℕ) (c : Fin n → K) (x : Fin n → L) :
    nest n (fun i => c i • x i) = (∏ i, c i) • nest n x := by
  induction n with
  | zero => exact (smul_zero _).symm
  | succ n ih =>
    cases n with
    | zero => rw [Fin.prod_univ_one c]; rfl
    | succ n =>
      simp only [nest, smul_lie]
      change c 0 • ⁅x 0, nest _ (fun i => Fin.tail c i • Fin.tail x i)⁆ = _
      rw [ih (Fin.tail c) (Fin.tail x), lie_smul, smul_smul, Fin.prod_univ_succ c]
      rfl

theorem nest_smul_const (n : ℕ) (c : K) (x : Fin n → L) :
    nest n (fun i => c • x i) = c ^ n • nest n x := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using nest_smul n (fun _ => c) x

theorem term_smul [Module ℚ L] (n : ℕ) (c : K) (xs : List L) :
    term n (xs.map (c • ·)) = c ^ n • term n xs := by
  rw [← List.ofFn_get xs, List.map_ofFn, term_ofFn, term_ofFn, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm, ← nest_smul_const]
  rfl

end

/-! ## Commuting case -/

section

variable [LieRing L]

theorem nest_zero_of_comm {x : Fin n → L} (hn : n ≠ 1)
    (hc : ∀ i j, ⁅x i, x j⁆ = 0) : nest n x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      rw [nest]
      by_cases he : n + 1 = 1
      · obtain rfl : n = 0 := Nat.succ.inj he
        exact hc _ _
      rw [ih he, lie_zero]
      exact fun _ _ => hc _ _

variable [Module ℚ L]

theorem term_zero_of_comm (xs : List L) (hn : n ≠ 1)
    (hc : ∀ x ∈ xs, ∀ y ∈ xs, ⁅x, y⁆ = 0) : term n xs = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [nest_zero_of_comm hn, smul_zero]
  exact fun _ _ => hc _ (List.get_mem _ _) _ (List.get_mem _ _)

theorem trunc_of_comm {k : ℕ} (hk : 0 < k) (xs : List L)
    (hc : ∀ x ∈ xs, ∀ y ∈ xs, ⁅x, y⁆ = 0) : trunc k xs = xs.sum := by
  rw [trunc, sum_eq_single_of_mem 1 (mem_range.mpr (Nat.succ_lt_succ hk))
    (fun _ _ hn => term_zero_of_comm xs hn hc), term_one]

theorem trunc_singleton {k : ℕ} (hk : 0 < k) (x : L) : trunc k [x] = x := by
  rw [trunc_of_comm hk _ (by simp), List.sum_singleton]

theorem trunc_pair_of_comm {k : ℕ} (hk : 0 < k) {x y : L} (h : ⁅x, y⁆ = 0) :
    trunc k [x, y] = x + y := by
  rw [trunc_of_comm hk, List.sum_cons, List.sum_singleton]
  have h' : ⁅y, x⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  simp [h, h', lie_self]

lemma trunc_tail_mem {M : Submodule ℚ L} {xs : List L} {k : ℕ} (hk : 0 < k)
    (pair : ∀ x ∈ xs, ∀ y ∈ xs, ⁅x, y⁆ ∈ M)
    (stable : ∀ x ∈ xs, ∀ y ∈ M, ⁅x, y⁆ ∈ M) :
    trunc k xs - xs.sum ∈ M := by
  have h (n : ℕ) (x : Fin (n + 2) → L) (hx : ∀ i, x i ∈ xs) : nest (n + 2) x ∈ M := by
    induction n with
    | zero =>
      rw [nest_succ (Nat.succ_pos _), nest_one]
      exact pair _ (hx 0) _ (hx _)
    | succ n ih =>
      rw [nest_succ (Nat.succ_pos _)]
      exact stable _ (hx 0) _ (ih _ fun i => hx _)
  obtain _ | k := k; · contradiction
  induction k with
  | zero =>
    rw [trunc_one, sub_self]
    exact M.zero_mem
  | succ k ih =>
    rw [trunc_succ, add_sub_right_comm]
    refine M.add_mem (ih (Nat.succ_pos _)) ?_
    rw [term]
    exact M.sum_mem fun _ _ => M.smul_mem _ (h k _ fun _ => List.get_mem ..)

end

/-! ## Companion formula: exponential of an operator

Truncate *before* the given power (e.g. ClassLE k kills the kth ad power).
-/

section

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Cutoff exponential; powers < k. -/
@[expose] def cut (k : ℕ) (D : Module.End ℚ V) : Module.End ℚ V where
  toFun x := ∑ i ∈ range k, (i.factorial : ℚ)⁻¹ • (D ^ i) x
  map_add' x y := by simp only [map_add, smul_add, sum_add_distrib]
  map_smul' t x := by
    simp only [map_smul, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem cut_apply (k : ℕ) (D : Module.End ℚ V) (x : V) :
    cut k D x = ∑ i ∈ range k, (i.factorial : ℚ)⁻¹ • (D ^ i) x := rfl

theorem cut_succ (k : ℕ) (D : Module.End ℚ V) (x : V) :
    cut (k + 1) D x = cut k D x + (k.factorial : ℚ)⁻¹ • (D ^ k) x :=
  sum_range_succ _ _

theorem cut_scale (k : ℕ) (D : Module.End ℚ V) (t : ℚ) (x : V) :
    cut k (t • D) x = ∑ i ∈ range k, t ^ i • (i.factorial : ℚ)⁻¹ • (D ^ i) x := by
  rw [cut_apply]
  exact sum_congr rfl fun _ _ => by rw [smul_pow, LinearMap.smul_apply, smul_comm]

variable {D : Module.End ℚ V}

theorem pow_zero_scaled (t : ℚ) {x : V} (hx : (D ^ n) x = 0) :
    ((t • D) ^ n) x = 0 := by
  rw [smul_pow, LinearMap.smul_apply, hx, smul_zero]

theorem cut_stable {x : V} (hx : (D ^ n) x = 0) {k} (hk : n ≤ k) :
    cut n D x = cut k D x :=
  sum_subset (range_mono hk) fun i _ hi => by
    rw [Module.End.pow_map_zero_of_le (le_of_not_gt (hi ∘ mem_range.mpr)) hx, smul_zero]

theorem cut_fixed {x : V} (hx : D x = 0) (hn : 0 < n) : cut n D x = x := by
  rw [← cut_stable (n := 1) (by rwa [pow_one]) hn]
  simp [cut_apply]

variable {Q : Module.End ℚ W} (f : V →ₗ[ℚ] W) (hf : ∀ x, f (D x) = Q (f x))
include hf

theorem intertwine_pow (n : ℕ) (x : V) : f ((D ^ n) x) = (Q ^ n) (f x) := by
  rw [Module.End.coe_pow, Module.End.coe_pow]
  exact Function.Semiconj.iterate_right hf n x

theorem intertwine_cut (n : ℕ) (x : V) : f (cut n D x) = cut n Q (f x) := by
  simp only [cut_apply, map_sum, map_smul, intertwine_pow f hf]

end

section

open LieAlgebra

variable [LieRing L] [LieRing L'] [LieAlgebra ℚ L] [LieAlgebra ℚ L'] (f : L →ₗ⁅ℚ⁆ L')

theorem lieHom_ad_pow (x y : L) (n : ℕ) :
    f ((ad ℚ L x ^ n) y) = (ad ℚ L' (f x) ^ n) (f y) :=
  intertwine_pow f.toLinearMap (f.map_lie x) n y

theorem lieHom_cut (x y : L) (n : ℕ) :
    f (cut n (ad ℚ L x) y) = cut n (ad ℚ L' (f x)) (f y) :=
  intertwine_cut f.toLinearMap (f.map_lie x) n y

end

/-!
## Elementary facts about finite exponential sequences

`FinExp` says a map is given by the finite exponential of a locally
nilpotent operator. Invariance of a rational subspace under a single
nonzero time implies invariance under the operator itself: the operator
is recovered by the logarithm series. We prove this directly by
induction (or one could interpolate).
-/

@[expose] section

open Module.End (pow_map_zero_of_le)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def FinExp.At (D : Module.End ℚ V) (x y : V) : Prop :=
  ∃ n : ℕ, (D ^ n) x = 0 ∧ y = cut n D x

/-- Finite exponential action. -/
def FinExp (D : Module.End ℚ V) (A : V → V) : Prop :=
  ∀ x, FinExp.At D x (A x)

namespace FinExp

variable {D : Module.End ℚ V} {A : V → V}
    (h : FinExp D A) {x y : V}

theorem At.fixed (hx : D x = 0) : At D x x :=
  ⟨1, by rwa [pow_one], (cut_fixed hx one_pos).symm⟩

theorem At.eq (a : At D x y) (hx : (D ^ n) x = 0) : y = cut n D x := by
  obtain ⟨m, hm, e⟩ := a
  exact e.trans ((cut_stable hm (le_max_left _ _)).trans
    (cut_stable hx (le_max_right m n)).symm)

theorem At.unique {z} (a : At D x y) (b : At D x z) : y = z := by
  obtain ⟨_, hn, rfl⟩ := b
  exact a.eq hn

theorem At.add {u v} (a : At D x y) (b : At D u v) : At D (x + u) (y + v) := by
  obtain ⟨n, hn, _⟩ := id a
  obtain ⟨m, hm, _⟩ := id b
  have hx := pow_map_zero_of_le (le_max_left _ m) hn
  have hu := pow_map_zero_of_le (le_max_right n _) hm
  rw [a.eq hx, b.eq hu]
  refine ⟨max n m, by rw [map_add, hx, hu, add_zero], ?_⟩
  exact (map_add _ _ _).symm

section

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
    {Q : Module.End ℚ W} {B : W → W}

theorem At.map (a : At D x y) (f : V →ₗ[ℚ] W) (hf : ∀ x, f (D x) = Q (f x)) :
    At Q (f x) (f y) := by
  obtain ⟨n, hn, rfl⟩ := a
  exact ⟨n, by rw [← intertwine_pow f hf, hn, map_zero], intertwine_cut f hf ..⟩

include h in
theorem map (k : FinExp Q B) (f : V →ₗ[ℚ] W) (hf : ∀ x, f (D x) = Q (f x)) (x) :
    f (A x) = B (f x) :=
  ((h x).map f hf).unique (k _)

theorem pull (k : FinExp Q B) (f : V →ₗ[ℚ] W) (hi : Function.Injective f)
    (hf : ∀ x, f (D x) = Q (f x)) (ha : ∀ x, f (A x) = B (f x)) : FinExp D A := by
  intro x
  obtain ⟨n, hn, e⟩ := k (f x)
  refine ⟨n, hi ?_, hi ?_⟩
  · rw [map_zero, intertwine_pow f hf, hn]
  · rw [ha, e, intertwine_cut f hf]

end

theorem exp (hn : IsNilpotent D) : FinExp D (IsNilpotent.exp D : Module.End ℚ V) := by
  intro x
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, by rw [hn]; rfl, ?_⟩
  rw [IsNilpotent.exp_eq_sum hn, LinearMap.sum_apply]
  rfl

include h

theorem add (x y) : A (x + y) = A x + A y := (h _).unique ((h x).add (h y))

def linear (h : FinExp D A) : Module.End ℚ V where
  toFun := A
  map_add' := h.add
  map_smul' := map_rat_smul (AddMonoidHom.mk' A h.add)

theorem nil (x : V) : ∃ n : ℕ, (D ^ n) x = 0 :=
  (h x).imp fun _ => And.left

theorem eq (hx : (D ^ n) x = 0) : A x = cut n D x := (h x).eq hx

theorem diff_eq (hx : (D ^ (n + 1)) x = 0) :
    A x - x =
      ∑ i ∈ range n,
        (((i + 1).factorial : ℚ)⁻¹) • (D ^ (i + 1)) x := by
  rw [h.eq hx, cut_apply, sum_range_succ', Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul, pow_zero,
    Module.End.one_apply, add_sub_cancel_right]

theorem fixed (hx : D x = 0) : A x = x := (h x).unique (.fixed hx)

theorem comm_pow (i : ℕ) (x : V) : A ((D ^ i) x) = (D ^ i) (A x) := by
  refine (h.map h (D ^ i) (fun _ => ?_) x).symm
  rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]

theorem comm (x) : A (D x) = D (A x) := by simpa only [pow_one] using h.comm_pow 1 x

theorem diff_nil (hx : (D ^ (n + 1)) x = 0) : (D ^ n) (A x - x) = 0 := by
  rw [pow_succ', Module.End.mul_apply] at hx
  rw [map_sub, ← h.comm_pow, h.fixed hx, sub_self]

variable {M : Submodule ℚ V}

/-- Summing all nonconstant terms. -/
theorem diff_mem (mem : ∀ i : ℕ, (D ^ (i + 1)) x ∈ M) : A x - x ∈ M := by
  obtain ⟨n, hn⟩ := h.nil x
  rw [h.diff_eq (pow_map_zero_of_le (Nat.le_succ n) hn)]
  exact M.sum_mem fun i _ => M.smul_mem _ (mem i)

theorem app_mem (inv : ∀ x ∈ M, D x ∈ M) (hx : x ∈ M) : A x ∈ M := by
  obtain ⟨n, _, e⟩ := h x
  rw [e, cut_apply]
  have hp (i : ℕ) : (D ^ i) x ∈ M := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact inv _ ih
  exact M.sum_mem fun i _ => M.smul_mem _ (hp i)

theorem tail_mem (mem : ∀ i : ℕ, (D ^ (i + 1 + 1)) x ∈ M) :
    A x - x - D x ∈ M := by
  obtain ⟨n, hn⟩ := h.nil x
  rw [h.diff_eq (pow_map_zero_of_le (Nat.le_add_right n 2) hn),
    sum_range_succ', Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    pow_one, add_sub_cancel_right]
  exact M.sum_mem fun i _ => M.smul_mem _ (mem i)

variable (inv : ∀ x ∈ M, A x ∈ M)
include inv

private theorem extract_aux (hx : A x - x ∈ M) (zero : (D ^ n) x = 0) :
    ∀ i : ℕ, (D ^ (i + 1)) x ∈ M := by
  induction n generalizing x with
  | zero =>
    intro i
    rw [pow_map_zero_of_le (Nat.zero_le _) zero]
    exact M.zero_mem
  | succ n ih =>
    have h₁ := ih (M.sub_mem (inv _ hx) hx) (h.diff_nil zero) 0
    rw [pow_one, map_sub, ← h.comm] at h₁
    rw [pow_succ, Module.End.mul_apply] at zero
    have h₂ (i) : (D ^ (i + 1 + 1)) x ∈ M := by
      rw [pow_succ, Module.End.mul_apply]
      exact ih h₁ zero i
    rintro (_ | i)
    · have hh := M.sub_mem hx (h.tail_mem h₂)
      rw [pow_one]
      rwa [sub_sub_cancel] at hh
    · exact h₂ i

theorem extract (hx : A x - x ∈ M) : D x ∈ M := by
  obtain ⟨_, hn⟩ := h.nil x
  simpa only [zero_add, pow_one] using h.extract_aux inv hx hn 0

theorem invariant (hx : x ∈ M) : D x ∈ M :=
  h.extract inv (M.sub_mem (inv _ hx) hx)

omit inv in
theorem fixed_iff : A x = x ↔ D x = 0 :=
  ⟨fun e => h.extract (M := ⊥)
    (by rintro _ (rfl : _ = 0); exact h.fixed (map_zero _))
    (sub_eq_zero.mpr e), h.fixed⟩

/-- Solve a difference equation, staying in the invariant space. -/
theorem exists_diff (hx : x ∈ M) (r : ℚ) : ∃ y ∈ M, A y - y = r • D x := by
  let B := h.linear
  let K := M.map (B - LinearMap.id)
  have ik : ∀ x ∈ K, B x ∈ K := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨_, inv y hy, (map_sub B _ _).symm⟩
  exact K.smul_mem _ (h.extract ik ⟨x, hx, rfl⟩)

end FinExp

namespace FinExp

section Leibniz

variable {S : Type*} [Ring S] [Algebra ℚ S] {D : Module.End ℚ S}
  (der : ∀ x y, D (x * y) = D x * y + x * D y) {z : S} (lin : D (D z) = 0)

include der lin

private theorem mul_pow (x : S) (n : ℕ) :
    (D ^ (n + 1)) (x * z) = (D ^ (n + 1)) x * z + ((n : ℚ) + 1) • ((D ^ n) x * D z) := by
  induction n with
  | zero =>
    rw [pow_one, der, Nat.cast_zero, zero_add, one_smul, pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, der, map_smul, der, lin, mul_zero, add_zero,
      ← Module.End.mul_apply, ← pow_succ', add_assoc, Nat.cast_succ]
    rw [add_smul ((n : ℚ) + 1), one_smul, ← Module.End.mul_apply, ← pow_succ']
    exact congrArg (_ + ·) (add_comm ..)

omit der lin in
private theorem coeff_step (n : ℕ) :
    ((n + 1).factorial : ℚ)⁻¹ * (n + 1) = (n.factorial : ℚ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, ← Nat.cast_succ, inv_mul_cancel_right₀]
  exact_mod_cast Nat.succ_ne_zero n

private theorem mul_partial (x : S) (n : ℕ) :
    cut (n + 1) D (x * z) =
      cut (n + 1) D x * z + cut n D x * D z := by
  induction n with
  | zero => simp [cut_apply]
  | succ n ih =>
    rw [cut_succ, ih, mul_pow der lin, cut_succ (n + 1), add_mul,
      smul_add, add_add_add_comm, smul_mul_assoc]
    refine congrArg (Add.add _) ?_
    rw [cut_succ, add_mul, smul_smul, coeff_step, smul_mul_assoc]

/-- Computing finite exponentials inductively by multiplying by
generators on which only the constant and linear terms act. -/
theorem At.mul_linear {x y : S} (a : At D x y) :
    At D (x * z) (y * (z + D z)) := by
  obtain ⟨n, hn, rfl⟩ := a
  refine ⟨n + 1, ?_, ?_⟩
  · rw [mul_pow der lin, hn, pow_map_zero_of_le (Nat.le_succ n) hn,
      zero_mul, zero_mul, smul_zero, add_zero]
  · rw [mul_partial der lin, ← cut_stable hn (Nat.le_succ n), mul_add]

end Leibniz
end FinExp

end

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

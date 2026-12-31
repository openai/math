module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators

/-!
# Series for restoration

Fields on the clock torus in the exterior construction (ADS bchirp)
also carry *formal degrees*, ordinary commutative monomials in finitely
many variables.  The formal series are auxiliary (truncate/evaluate
them to produce physical fields); in particular we don't need an analytic
notion of convergence.

`Series σ R` is specialized to **finite** variable sets and uses the
Cartesian multi-index, as opposed to `Finsupp`. Often
we establish properties only through some lower set `D` of degrees;
it's convenient to work with the untruncated ring all the same.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {σ R S : Type*}

/-- Multiindices (pointwise order, addition, truncated subtraction). -/
abbrev MI (σ : Type*) := σ → ℕ

namespace MI

variable {m n : MI σ}

/-- Lower sets of degrees are used for truncation/hypotheses. -/
structure Down (D : Set (MI σ)) : Prop where
  zero : 0 ∈ D
  mem : ∀ {m n}, n ∈ D → m ≤ n → m ∈ D

theorem down_le (n : MI σ) : Down {m | m ≤ n} :=
  ⟨fun _ => Nat.zero_le _, fun hn h => le_trans h hn⟩

theorem down_lt (hn : n ≠ 0) : Down {m | m < n} :=
  ⟨lt_of_le_of_ne (fun _ => Nat.zero_le _) (Ne.symm hn), fun h h' => lt_of_le_of_lt h' h⟩

open Classical in
/-- One occurrence of variable `i`. -/
def basis (i : σ) : MI σ := fun j => if j = i then 1 else 0

theorem basis_apply [DecidableEq σ] (i j : σ) :
    basis i j = if j = i then 1 else 0 :=
  by simp [basis]

@[simp] theorem basis_self (i : σ) : basis i i = 1 := ite_eq_left rfl
theorem basis_ne {i j : σ} (h : j ≠ i) : basis i j = 0 := ite_eq_right h

@[simp] theorem basis_le_iff {i : σ} : basis i ≤ n ↔ 0 < n i := by
  constructor
  · intro h
    change 1 ≤ n i
    simpa only [basis_self] using h i
  · intro h j
    by_cases hj : j = i
    · rw [hj, basis_self]
      exact h
    · rw [basis_ne hj]; exact Nat.zero_le _

@[simp] theorem basis_ne_zero (i : σ) : basis i ≠ 0 := by
  intro h
  simpa using congrFun h i

@[simp] theorem basis_inj {i j : σ} : basis i = basis j ↔ i = j := by
  refine ⟨fun h => ?_, congrArg _⟩
  by_contra hij
  have e := congrFun h i
  rw [basis_self, basis_ne hij] at e
  contradiction

theorem exists_basis_le (h : n ≠ 0) : ∃ i, basis i ≤ n := by
  by_contra hh
  exact h (funext fun i => Nat.eq_zero_of_not_pos (fun hi => hh ⟨i, basis_le_iff.mpr hi⟩))

theorem sub_lt (h : m ≤ n) (hm : m ≠ 0) : n - m < n := by
  have hlt : 0 < m := lt_of_le_of_ne (fun _ => Nat.zero_le _) (Ne.symm hm)
  calc n - m < n - m + m := lt_add_of_pos_right _ hlt
       _ = n := tsub_add_cancel_of_le h

variable [Finite σ]

/-- All variables, as an explicit finset (no `Fintype` argument needed). -/
def letters (σ : Type*) [Finite σ] : Finset σ := @Finset.univ _ (Fintype.ofFinite _)

@[simp] theorem mem_letters (i : σ) : i ∈ letters σ := @Finset.mem_univ _ (Fintype.ofFinite _) _

/-- Total degree as a natural number. -/
def size (n : MI σ) : ℕ := ∑ i ∈ letters σ, n i

@[simp] theorem size_zero : size (0 : MI σ) = 0 := Finset.sum_const_zero
@[simp] theorem size_add (m n : MI σ) : size (m + n) = size m + size n :=
  Finset.sum_add_distrib
@[simp] theorem size_basis (i : σ) : size (basis i) = 1 := by
  classical
  simp [size, basis]

theorem size_lt_size (h : m < n) : size m < size n := by
  obtain ⟨hle, i, hlt⟩ := Pi.lt_def.mp h
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, mem_letters i, hlt⟩

theorem size_mono (h : m ≤ n) : size m ≤ size n :=
  Finset.sum_le_sum (fun i _ => h i)

theorem eq_of_le_size (h : m ≤ n) (e : size n ≤ size m) : m = n :=
  Classical.byContradiction fun hmn => not_lt_of_ge e (size_lt_size (lt_of_le_of_ne h hmn))

@[simp] theorem size_eq_zero : size n = 0 ↔ n = 0 := by
  rw [← size_zero (σ := σ)]
  exact ⟨fun h => (eq_of_le_size (fun _ => Nat.zero_le _) h.le).symm, congrArg _⟩

@[simp] theorem size_pos : 0 < size n ↔ n ≠ 0 := Nat.pos_iff_ne_zero.trans (not_congr size_eq_zero)

theorem le_size (n : MI σ) (i : σ) : n i ≤ size n :=
  Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_letters i)

theorem down_size (k : ℕ) : Down {n : MI σ | size n ≤ k} :=
  ⟨show size (0 : MI σ) ≤ k by simp, fun h h' => (size_mono h').trans h⟩

@[elab_as_elim]
theorem strong_induction {P : MI σ → Prop} (n : MI σ)
    (step : ∀ n, (∀ m, m < n → P m) → P n) : P n :=
  (measure size).wf.induction n (fun n ih => step n fun m h => ih m (size_lt_size h))

@[elab_as_elim]
theorem induction {P : MI σ → Prop} (zero : P 0)
    (step : ∀ n i, P n → P (n + basis i)) (n : MI σ) : P n := by
  induction n using strong_induction with
  | step n ih =>
    by_cases h : n = 0
    · exact h.symm ▸ zero
    obtain ⟨i, hi⟩ := exists_basis_le h
    rw [← tsub_add_cancel_of_le hi]
    exact step _ i (ih _ (sub_lt hi (basis_ne_zero i)))

section Weight
variable [AddCommMonoid R]

/-- Additive statistic of a multiindex (e.g. a cost or a frequency). -/
def weight (w : σ → R) (n : MI σ) : R := ∑ i ∈ letters σ, n i • w i

variable (w : σ → R)

@[simp] theorem weight_zero : weight w 0 = 0 := by simp [weight]
@[simp] theorem weight_add (m n : MI σ) :
    weight w (m + n) = weight w m + weight w n := by
  simp only [weight, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
@[simp] theorem weight_basis (i : σ) : weight w (basis i) = w i := by
  classical
  simp [weight, basis, ite_smul]

theorem weight_unique (f : MI σ → R) (zero : f 0 = 0)
    (step : ∀ n i, f (n + basis i) = f n + w i) (n : MI σ) :
    weight w n = f n := by
  induction n using induction with
  | zero => rw [weight_zero, zero]
  | step n i ih => rw [weight_add, weight_basis, step, ih]

theorem weight_const (r : R) (n : MI σ) :
    weight (fun _ => r) n = size n • r :=
  weight_unique (fun _ => r) (fun n => size n • r) (by simp) (fun _ _ => by simp [add_nsmul]) _

end Weight

/-! ### Finite enumerations -/

open Classical in
/-- Finset of multiindices below a bound (inclusive). -/
def box (n : MI σ) : Finset (MI σ) :=
  letI := Fintype.ofFinite σ
  Fintype.piFinset (fun i => Finset.range (n i + 1))

@[simp] theorem mem_box : m ∈ box n ↔ m ≤ n := by
  simp [box, Nat.lt_succ_iff]
  rfl

/-- Finset of multiindices up through a given total degree. -/
def cap (k : ℕ) : Finset (MI σ) := {n ∈ box (fun _ => k) | size n ≤ k}

@[simp] theorem mem_cap {k : ℕ} : n ∈ cap k ↔ size n ≤ k := by
  rw [cap, Finset.mem_filter, mem_box]
  exact and_iff_right_of_imp fun h i => (le_size n i).trans h

@[simp] theorem cap_zero : (cap 0 : Finset (MI σ)) = {0} :=
  Finset.ext fun _ => by simp

theorem down_cap (k : ℕ) : Down (↑(cap (σ := σ) k) : Set (MI σ)) := by
  have e : (↑(cap (σ := σ) k) : Set (MI σ)) = {n | size n ≤ k} := Set.ext fun _ => mem_cap
  rw [e]; exact down_size k

open Classical in
/-- Splits `(i,j)` of a multiindex, `i + j = n`. -/
def split (n : MI σ) : Finset (MI σ × MI σ) :=
  {k ∈ box n ×ˢ box n | k.1 + k.2 = n}

variable {k : MI σ × MI σ}

@[simp] theorem mem_split : k ∈ split n ↔ k.1 + k.2 = n := by
  classical
  rw [split, Finset.mem_filter, Finset.mem_product, mem_box, mem_box]
  exact and_iff_right_of_imp fun h => by rw [← h]; exact ⟨le_self_add, le_add_self⟩

theorem fst_le (h : k ∈ split n) : k.1 ≤ n := by
  rw [← mem_split.mp h]; exact le_self_add
theorem snd_le (h : k ∈ split n) : k.2 ≤ n := by
  rw [← mem_split.mp h]; exact le_add_self
theorem fst_lt (h : k ∈ split n) (h₂ : k.2 ≠ 0) : k.1 < n := by
  rw [← mem_split.mp h]
  exact lt_add_of_pos_right _ (lt_of_le_of_ne (fun _ => Nat.zero_le _) (Ne.symm h₂))
theorem snd_lt (h : k ∈ split n) (h₁ : k.1 ≠ 0) : k.2 < n := by
  rw [← mem_split.mp h]
  exact lt_add_of_pos_left _ (lt_of_le_of_ne (fun _ => Nat.zero_le _) (Ne.symm h₁))

theorem snd_eq (h : k ∈ split n) : k.2 = n - k.1 := by
  rw [← mem_split.mp h, add_tsub_cancel_left]
theorem fst_eq (h : k ∈ split n) : k.1 = n - k.2 := by
  rw [← mem_split.mp h, add_tsub_cancel_right]

@[simp] theorem split_zero : split (0 : MI σ) = {(0, 0)} :=
  Finset.ext fun _ => by simp [Prod.ext_iff]

variable [AddCommMonoid R]

theorem split_swap (n : MI σ) (f : MI σ × MI σ → R) :
    ∑ k ∈ split n, f k = ∑ k ∈ split n, f k.swap :=
  have h (k : MI σ × MI σ) (hk : k ∈ split n) : k.swap ∈ split n :=
    mem_split.mpr ((add_comm k.2 k.1).trans (mem_split.mp hk))
  Finset.sum_bij' (fun k _ => k.swap) (fun k _ => k.swap) h h
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem split_sum_eq (n : MI σ) (f : MI σ × MI σ → R) :
    ∑ k ∈ split n, f k = ∑ m ∈ box n, f (m, n - m) :=
  have e (k) (hk : k ∈ split n) : (k.1, n - k.1) = k := Prod.ext rfl (snd_eq hk).symm
  Finset.sum_bij' (fun k _ => k.1) (fun m _ => (m, n - m))
    (fun _ hk => mem_box.mpr (fst_le hk))
    (fun _ hm => mem_split.mpr (add_tsub_cancel_of_le (mem_box.mp hm)))
    e (fun _ _ => rfl) (fun k hk => congrArg f (e k hk).symm)

theorem split_assoc (n : MI σ) (f : MI σ → MI σ → MI σ → R) :
    ∑ k ∈ split n, ∑ j ∈ split k.1, f j.1 j.2 k.2 =
    ∑ k ∈ split n, ∑ j ∈ split k.2, f k.1 j.1 j.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), x.2.2, x.1.2⟩)
    (fun x _ => ⟨(x.1.1 + x.2.1, x.2.2), x.1.1, x.2.1⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [Finset.mem_sigma, mem_split] at h
    rcases h with ⟨_, rfl⟩
  · exact Finset.mem_sigma.mpr
      ⟨mem_split.mpr (by dsimp; rw [← add_assoc]; assumption), mem_split.mpr rfl⟩
  · exact Finset.mem_sigma.mpr
      ⟨mem_split.mpr (by dsimp; rw [add_assoc]; assumption), mem_split.mpr rfl⟩
  · rfl
  · rfl

end MI

/-- Formal series. `f n` is the coefficient of multiindex `n`. Multiplication
is convolution when the variable set is finite (not pointwise). -/
structure Series (σ R : Type*) where
  coeff : MI σ → R

namespace Series

instance : CoeFun (Series σ R) (fun _ => MI σ → R) := ⟨coeff⟩

theorem coeff_injective : Function.Injective (coeff : Series σ R → MI σ → R)
  | ⟨_⟩, ⟨_⟩, h => congrArg _ h

@[ext] theorem ext {f g : Series σ R} (h : ∀ n, f n = g n) : f = g := coeff_injective (funext h)

instance [Inhabited R] : Inhabited (Series σ R) := ⟨⟨fun _ => default⟩⟩
instance [Nontrivial R] : Nontrivial (Series σ R) :=
  Function.Surjective.nontrivial (f := coeff) (fun f => ⟨⟨f⟩, rfl⟩)

instance [Zero R] : Zero (Series σ R) := ⟨⟨fun _ => 0⟩⟩
instance [Add R] : Add (Series σ R) := ⟨fun f g => ⟨fun n => f n + g n⟩⟩
instance [Neg R] : Neg (Series σ R) := ⟨fun f => ⟨fun n => -f n⟩⟩
instance [Sub R] : Sub (Series σ R) := ⟨fun f g => ⟨fun n => f n - g n⟩⟩
instance [SMul S R] : SMul S (Series σ R) := ⟨fun s f => ⟨fun n => s • f n⟩⟩

instance [AddCommMonoid R] : AddCommMonoid (Series σ R) :=
  coeff_injective.addCommMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommGroup R] : AddCommGroup (Series σ R) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [Semiring S] [AddCommMonoid R] [Module S R] : Module S (Series σ R) :=
  Function.Injective.module S
    ({ toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl } : Series σ R →+ (MI σ → R))
    coeff_injective (fun _ _ => rfl)

@[simp] theorem zero_apply [Zero R] (n : MI σ) : (0 : Series σ R) n = 0 := rfl
@[simp] theorem add_apply [Add R] (f g : Series σ R) (n) : (f + g) n = f n + g n := rfl
@[simp] theorem neg_apply [Neg R] (f : Series σ R) (n) : (-f) n = -f n := rfl
@[simp] theorem sub_apply [Sub R] (f g : Series σ R) (n) : (f - g) n = f n - g n := rfl
@[simp] theorem smul_apply [SMul S R] (s : S) (f : Series σ R) (n) : (s • f) n = s • f n := rfl

def coeffAdd [AddCommMonoid R] (n : MI σ) : Series σ R →+ R where
  toFun f := f n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coeffAdd_apply [AddCommMonoid R] (n : MI σ) (f : Series σ R) :
    coeffAdd n f = f n := rfl

@[simp] theorem sum_apply [AddCommMonoid R] (s : Finset S) (f : S → Series σ R) (n) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  map_sum (coeffAdd n) _ _

section Single

variable [Zero R]

open Classical in
/-- A single nonzero coefficient (if `r ≠ 0`). -/
def single (n : MI σ) (r : R) : Series σ R := ⟨fun m => if m = n then r else 0⟩

theorem single_apply (m : MI σ) (r : R) (n : MI σ) [Decidable (n = m)] :
    single m r n = if n = m then r else 0 := by simp [single]

@[simp] theorem single_same (n : MI σ) (r : R) : single n r n = r := ite_eq_left rfl

theorem single_ne {m n : MI σ} (h : n ≠ m) (r : R) : single m r n = 0 := ite_eq_right h

@[simp] theorem single_zero (n : MI σ) : single n (0 : R) = 0 :=
  ext fun _ => by simp [single]

/-- Formal variable. -/
def X [One R] (i : σ) : Series σ R := single (MI.basis i) 1

theorem X_apply [One R] (i : σ) (n : MI σ) [Decidable (n = MI.basis i)] :
    X (R := R) i n = if n = MI.basis i then 1 else 0 := single_apply _ _ _

@[simp] theorem X_basis [One R] (i : σ) : X (R := R) i (MI.basis i) = 1 := single_same _ _

@[simp] theorem X_zero [One R] (i : σ) : X (R := R) i 0 = 0 :=
  single_ne (Ne.symm (MI.basis_ne_zero _)) _

instance [One R] : One (Series σ R) := ⟨single 0 1⟩

@[simp] theorem single_zero_one [One R] : single (0 : MI σ) (1 : R) = 1 := rfl

theorem one_apply [One R] (n : MI σ) [Decidable (n = 0)] :
    (1 : Series σ R) n = if n = 0 then 1 else 0 := single_apply _ _ _

@[simp] theorem one_apply_zero [One R] : (1 : Series σ R) 0 = 1 := single_same _ _

theorem one_apply_ne [One R] {n : MI σ} (h : n ≠ 0) : (1 : Series σ R) n = 0 := single_ne h _

end Single

theorem single_add [AddCommMonoid R] (n : MI σ) (r s : R) :
    single n (r + s) = single n r + single n s := by
  apply ext; intro m
  rw [add_apply]
  by_cases h : m = n
  · rw [h, single_same, single_same, single_same]
  · rw [single_ne h, single_ne h, single_ne h, add_zero]

/-- Apply a function coefficientwise. -/
def map (f : Series σ R) (φ : R → S) : Series σ S := ⟨fun n => φ (f n)⟩

@[simp] theorem map_apply (f : Series σ R) (φ : R → S) (n) : f.map φ n = φ (f n) := rfl

def mapAdd [AddCommMonoid R] [AddCommMonoid S] (φ : R →+ S) : Series σ R →+ Series σ S where
  toFun f := f.map φ
  map_zero' := ext fun _ => map_zero φ
  map_add' f g := ext fun n => map_add φ (f n) (g n)

@[simp] theorem mapAdd_apply [AddCommMonoid R] [AddCommMonoid S] (φ : R →+ S)
    (f : Series σ R) (n) : mapAdd φ f n = φ (f n) := rfl

variable [Finite σ]

section Semiring

variable [Semiring R]

instance : Mul (Series σ R) := ⟨fun f g => ⟨fun n => ∑ k ∈ MI.split n, f k.1 * g k.2⟩⟩

theorem mul_apply (f g : Series σ R) (n) :
    (f * g) n = ∑ k ∈ MI.split n, f k.1 * g k.2 := rfl

@[simp] theorem mul_apply_zero (f g : Series σ R) : (f * g) 0 = f 0 * g 0 := by
  rw [mul_apply, MI.split_zero, Finset.sum_singleton]

theorem single_mul_apply (m : MI σ) (r : R) (f : Series σ R) (n) [Decidable (m ≤ n)] :
    (single m r * f) n = if m ≤ n then r * f (n - m) else 0 := by
  classical
  rw [mul_apply, MI.split_sum_eq]
  simp [single_apply, ite_mul]

theorem mul_single_apply (f : Series σ R) (m : MI σ) (r : R) (n) [Decidable (m ≤ n)] :
    (f * single m r) n = if m ≤ n then f (n - m) * r else 0 := by
  classical
  rw [mul_apply, MI.split_swap, MI.split_sum_eq]
  simp [single_apply, mul_ite]

theorem single_zero_mul_apply (r : R) (f : Series σ R) (n) :
    (single (0 : MI σ) r * f) n = r * f n := by
  classical
  rw [single_mul_apply, ite_eq_left (show 0 ≤ n from fun _ => Nat.zero_le _), tsub_zero]

theorem mul_single_zero_apply (f : Series σ R) (r : R) (n) :
    (f * single (0 : MI σ) r) n = f n * r := by
  classical
  rw [mul_single_apply, ite_eq_left (show 0 ≤ n from fun _ => Nat.zero_le _), tsub_zero]

theorem single_mul_single (m n : MI σ) (r s : R) :
    single m r * single n s = single (m + n) (r * s) := by
  classical
  apply ext; intro k
  rw [single_mul_apply]
  by_cases e : k = m + n
  · rw [e, ite_eq_left le_self_add, add_tsub_cancel_left, single_same, single_same]
  · rw [single_ne e]
    split
    next h =>
      have hne : k - m ≠ n := by
        intro he
        exact e (by rw [← he, add_tsub_cancel_of_le h])
      rw [single_ne hne, mul_zero]
    next => rfl

theorem mul_assoc_series (f g h : Series σ R) : f * g * h = f * (g * h) := by
  apply ext; intro n
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact MI.split_assoc n (fun i j k => f i * (g j * h k))

instance : Semiring (Series σ R) where
  zero_mul f := ext fun n => by simp [mul_apply]
  mul_zero f := ext fun n => by simp [mul_apply]
  left_distrib f g h := ext fun n => by
    simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := ext fun n => by
    simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
  mul_assoc := mul_assoc_series
  one_mul f := ext fun n => (single_zero_mul_apply 1 f n).trans (one_mul _)
  mul_one f := ext fun n => (mul_single_zero_apply f 1 n).trans (mul_one _)
  natCast k := single 0 k
  natCast_zero := by
    change single (0 : MI σ) ((0 : ℕ) : R) = 0
    rw [Nat.cast_zero, single_zero]
  natCast_succ k := by
    change single (0 : MI σ) ((k.succ : ℕ) : R) = single 0 (k : R) + single 0 1
    rw [Nat.cast_succ, single_add]

/-- Embed constants. -/
def C : R →+* Series σ R where
  toFun := single 0
  map_one' := rfl
  map_zero' := single_zero _
  map_add' := single_add _
  map_mul' r s := by rw [single_mul_single, add_zero]

theorem C_apply (r : R) (n : MI σ) [Decidable (n = 0)] :
    C r n = if n = 0 then r else 0 := single_apply _ _ _

@[simp] theorem C_zero (r : R) : C r (0 : MI σ) = r := single_same _ _

theorem C_ne (r : R) {n : MI σ} (h : n ≠ 0) : C r n = 0 := single_ne h _

@[simp] theorem C_mul_apply (r : R) (f : Series σ R) (n) :
    (C (σ := σ) r * f) n = r * f n := single_zero_mul_apply _ _ _

@[simp] theorem mul_C_apply (f : Series σ R) (r : R) (n) :
    (f * C (σ := σ) r) n = f n * r := mul_single_zero_apply _ _ _

theorem C_mul (r : R) (f : Series σ R) : C r * f = r • f :=
  ext fun n => C_mul_apply r f n

/-- Extract the degree-zero coefficient. -/
def head : Series σ R →+* R where
  toFun f := f 0
  map_one' := one_apply_zero
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' := mul_apply_zero

@[simp] theorem head_apply (f : Series σ R) : head f = f 0 := rfl

def mapRing [Semiring S] (φ : R →+* S) : Series σ R →+* Series σ S where
  toFun f := f.map φ
  map_one' := ext fun n => by
    classical
    simp only [map_apply, one_apply]
    split
    · exact map_one φ
    · exact map_zero φ
  map_zero' := ext fun _ => map_zero φ
  map_add' f g := ext fun n => map_add φ (f n) (g n)
  map_mul' f g := ext fun n => by simp only [map_apply, mul_apply, map_sum, map_mul]

@[simp] theorem mapRing_apply [Semiring S] (φ : R →+* S) (f : Series σ R) (n) :
    mapRing φ f n = φ (f n) := rfl

@[simp] theorem mapRing_C [Semiring S] (φ : R →+* S) (r : R) :
    mapRing (σ := σ) φ (C r) = C (φ r) := by
  apply ext
  intro n
  rw [mapRing_apply]
  by_cases h : n = 0
  · rw [h, C_zero, C_zero]
  · rw [C_ne _ h, C_ne _ h, map_zero]

end Semiring

instance [CommSemiring R] : CommSemiring (Series σ R) where
  mul_comm f g := ext fun n => by
    rw [mul_apply, mul_apply, MI.split_swap]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Finite σ] in
theorem single_neg [AddCommGroup R] (n : MI σ) (r : R) :
    single n (-r) = -single n r := by
  apply ext; intro m
  rw [neg_apply]
  by_cases h : m = n
  · rw [h, single_same, single_same]
  · rw [single_ne h, single_ne h, neg_zero]

instance [Ring R] : Ring (Series σ R) where
  intCast k := single 0 k
  intCast_ofNat k := congrArg (single (0 : MI σ)) (Int.cast_natCast (R := R) k)
  intCast_negSucc k := by
    change single (0 : MI σ) ((Int.negSucc k : ℤ) : R) = -single 0 ((k + 1 : ℕ) : R)
    rw [← single_neg]
    exact congrArg _ (AddGroupWithOne.intCast_negSucc k)

instance [CommRing R] : CommRing (Series σ R) where

instance [Semiring R] [CommSemiring S] [Algebra S R] : Algebra S (Series σ R) where
  algebraMap := C.comp (algebraMap S R)
  commutes' s f := ext fun n => by
    rw [RingHom.comp_apply, C_mul_apply, mul_C_apply]
    exact Algebra.commutes s (f n)
  smul_def' s f := ext fun n => by
    rw [RingHom.comp_apply, C_mul_apply, smul_apply]
    exact Algebra.smul_def s (f n)

theorem algebraMap_eq [Semiring R] [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (Series σ R) s = C (algebraMap S R s) := rfl

/-! ### Agreement through a lower set of degrees -/

omit [Finite σ] in
/-- Equality on indicated coefficients. -/
def Agree (D : Set (MI σ)) (f g : Series σ R) : Prop := ∀ ⦃n⦄, n ∈ D → f n = g n

namespace Agree

variable {D E : Set (MI σ)} {f g h f' g' : Series σ R}

section
omit [Finite σ]

theorem refl (f : Series σ R) : Agree D f f := fun _ _ => rfl

theorem symm (e : Agree D f g) : Agree D g f := fun _ h => (e h).symm

theorem trans (e : Agree D f g) (e' : Agree D g h) : Agree D f h :=
  fun _ hd => (e hd).trans (e' hd)

theorem mono (e : Agree D f g) (h : E ⊆ D) : Agree E f g :=
  fun _ hd => e (h hd)

theorem add [Add R] (e : Agree D f g) (e' : Agree D f' g') :
    Agree D (f + f') (g + g') :=
  fun _ hd => congrArg₂ (· + ·) (e hd) (e' hd)

theorem sub [Sub R] (e : Agree D f g) (e' : Agree D f' g') :
    Agree D (f - f') (g - g') :=
  fun _ hd => congrArg₂ (· - ·) (e hd) (e' hd)

theorem neg [Neg R] (e : Agree D f g) : Agree D (-f) (-g) :=
  fun _ hd => congrArg _ (e hd)

end

variable [Semiring R]

theorem mul (d : MI.Down D) (e : Agree D f g) (e' : Agree D f' g') :
    Agree D (f * f') (g * g') := by
  intro n hn
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [e (d.mem hn (MI.fst_le hk)), e' (d.mem hn (MI.snd_le hk))]

/-- Multiplication by positive-degree series improves order of agreement. -/
theorem succ_mul (e : Agree D f g) (hh : h 0 = 0)
    (grow : ∀ {m n}, n ∈ E → m < n → m ∈ D) :
    Agree E (f * h) (g * h) := by
  intro n hn
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases he : k.2 = 0
  · rw [he, hh, mul_zero, mul_zero]
  rw [e (grow hn (MI.fst_lt hk he))]

theorem mul_succ (e : Agree D f g) (hh : h 0 = 0)
    (grow : ∀ {m n}, n ∈ E → m < n → m ∈ D) :
    Agree E (h * f) (h * g) := by
  intro n hn
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases he : k.1 = 0
  · rw [he, hh, zero_mul, zero_mul]
  rw [e (grow hn (MI.snd_lt hk he))]

end Agree

/-! ### Evaluation -/

section Eval

variable [AddCommMonoid R]

/-- Evaluate the indicated total-degree truncation at all ones. -/
def eval (d : ℕ) (f : Series σ R) : R := ∑ n ∈ MI.cap d, f n

@[simp] theorem eval_zero (d : ℕ) : eval d (0 : Series σ R) = 0 := by simp [eval]
@[simp] theorem eval_add (d : ℕ) (f g : Series σ R) :
    eval d (f + g) = eval d f + eval d g := Finset.sum_add_distrib

@[simp] theorem eval_at_zero (f : Series σ R) : eval 0 f = f 0 := by simp [eval]

def evalAdd (d : ℕ) : Series σ R →+ R where
  toFun := eval d
  map_zero' := eval_zero _
  map_add' := eval_add _

@[simp] theorem evalAdd_apply (d : ℕ) (f : Series σ R) : evalAdd d f = eval d f := rfl

@[simp] theorem eval_sum (d : ℕ) (s : Finset S) (f : S → Series σ R) :
    eval d (∑ i ∈ s, f i) = ∑ i ∈ s, eval d (f i) := map_sum (evalAdd d) _ _

theorem eval_map [AddCommMonoid S] (d : ℕ) (f : Series σ R) (φ : R →+ S) :
    eval d (f.map φ) = φ (eval d f) := (map_sum φ f.coeff _).symm

theorem eval_single (d : ℕ) (n : MI σ) (r : R) :
    eval d (single n r) = if MI.size n ≤ d then r else 0 := by
  classical
  simp [eval, single_apply]

end Eval

@[simp] theorem eval_neg [AddCommGroup R] (d : ℕ) (f : Series σ R) :
    eval d (-f) = -eval d f := map_neg (evalAdd d) _

@[simp] theorem eval_sub [AddCommGroup R] (d : ℕ) (f g : Series σ R) :
    eval d (f - g) = eval d f - eval d g := map_sub (evalAdd d) _ _

section Semiring

variable [Semiring R]

@[simp] theorem eval_C (d : ℕ) (r : R) : eval d (C (σ := σ) r) = r :=
  (eval_single d 0 r).trans (ite_eq_left (by simp))

@[simp] theorem eval_one (d : ℕ) : eval d (1 : Series σ R) = 1 :=
  eval_C d _

/-- Tail of the product of two evaluated series. -/
def tail (d : ℕ) : Finset (MI σ × MI σ) :=
  {k ∈ MI.cap d ×ˢ MI.cap d | ¬ MI.size (k.1 + k.2) ≤ d}

theorem mem_tail {d : ℕ} {k : MI σ × MI σ} :
    k ∈ tail d ↔ MI.size k.1 ≤ d ∧ MI.size k.2 ≤ d ∧ d < MI.size (k.1 + k.2) := by
  rw [tail, Finset.mem_filter, Finset.mem_product, MI.mem_cap, MI.mem_cap,
    not_le, and_assoc]

theorem eval_mul (d : ℕ) (f g : Series σ R) :
    eval d (f * g) + ∑ k ∈ tail d, f k.1 * g k.2 = eval d f * eval d g := by
  let short (k : MI σ × MI σ) := MI.size (k.1 + k.2) ≤ d
  have small : eval d (f * g) =
      ∑ k ∈ (MI.cap d ×ˢ MI.cap d).filter short, f k.1 * g k.2 := by
    simp only [eval, mul_apply]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => p.2) (fun k _ => ⟨k.1 + k.2, k⟩) ?_ ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, MI.mem_split] at h
      obtain ⟨hn, rfl⟩ := h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
        (MI.down_cap d).mem hn le_self_add, (MI.down_cap d).mem hn le_add_self⟩, MI.mem_cap.mp hn⟩
    · intro k h
      exact Finset.mem_sigma.mpr
        ⟨MI.mem_cap.mpr (Finset.mem_filter.mp h).2, MI.mem_split.mpr rfl⟩
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, MI.mem_split] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  rw [small, tail, Finset.sum_filter_add_sum_filter_not, Finset.sum_product]
  rw [eval, eval, Finset.sum_mul]
  simp only [Finset.mul_sum]

end Semiring

/-! ### Partial derivatives -/

section Lower
omit [Finite σ]

variable [AddCommMonoid R]

/-- Formal partial derivative; lowers degree in variable `i`. -/
def lower (i : σ) (f : Series σ R) : Series σ R :=
  ⟨fun n => (n i + 1) • f (n + MI.basis i)⟩

theorem lower_apply (i : σ) (f : Series σ R) (n) :
    lower i f n = (n i + 1) • f (n + MI.basis i) := rfl

@[simp] theorem lower_zero (i : σ) : lower i (0 : Series σ R) = 0 :=
  ext fun _ => smul_zero _

theorem lower_add (i : σ) (f g : Series σ R) : lower i (f + g) = lower i f + lower i g :=
  ext fun n => smul_add (n i + 1) (f _) (g _)

def lowerAdd (i : σ) : Series σ R →+ Series σ R where
  toFun := lower i
  map_zero' := lower_zero i
  map_add' := lower_add i

@[simp] theorem lowerAdd_apply (i : σ) (f : Series σ R) : lowerAdd i f = lower i f := rfl

theorem lower_map [AddCommMonoid S] (i : σ) (f : Series σ R) (φ : R →+ S) :
    lower i (f.map φ) = (lower i f).map φ :=
  ext fun n => (map_nsmul φ (n i + 1) (f _)).symm

end Lower

section Semiring

variable [Semiring R]

theorem X_mul_apply (i : σ) (f : Series σ R) (n) :
    (X (R := R) i * f) n = if 0 < n i then f (n - MI.basis i) else 0 := by
  classical
  rw [X, single_mul_apply]
  simp only [MI.basis_le_iff, one_mul]

theorem X_mul_comm (i : σ) (f : Series σ R) : X i * f = f * X i := by
  classical
  apply ext; intro n
  rw [X, single_mul_apply, mul_single_apply, one_mul, mul_one]

@[simp] theorem X_mul_apply_succ (i : σ) (f : Series σ R) (n) :
    (X (R := R) i * f) (n + MI.basis i) = f n := by
  rw [X_mul_apply, add_tsub_cancel_right, ite_eq_left (by simp)]

theorem X_regular (i : σ) {f g : Series σ R} (h : X i * f = X i * g) : f = g :=
  ext fun n => by rw [← X_mul_apply_succ i f, h, X_mul_apply_succ]

theorem X_mul_lower_apply (i : σ) (f : Series σ R) (n) :
    (X (R := R) i * lower i f) n = n i • f n := by
  rw [X_mul_apply]
  split
  next h =>
    have le := MI.basis_le_iff.mpr h
    rw [lower_apply, tsub_add_cancel_of_le le, Pi.sub_apply,
      MI.basis_self, Nat.sub_add_cancel (show 1 ≤ n i from h)]
  next h => rw [Nat.eq_zero_of_not_pos h, zero_smul]

theorem lower_mul (i : σ) (f g : Series σ R) :
    lower i (f * g) = lower i f * g + f * lower i g := by
  apply X_regular i
  rw [mul_add, ← mul_assoc, ← mul_assoc (X i) f, X_mul_comm i f, mul_assoc f]
  apply ext; intro n
  rw [X_mul_lower_apply, mul_apply f, add_apply, mul_apply _ g, mul_apply f,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← MI.mem_split.mp hk, Pi.add_apply, add_nsmul, X_mul_lower_apply,
    X_mul_lower_apply, smul_mul_assoc, mul_smul_comm]

@[simp] theorem lower_C (i : σ) (r : R) : lower i (C r) = 0 := by
  apply ext; intro n
  have h : n + MI.basis i ≠ 0 := by simp
  rw [lower_apply, C_ne r h, smul_zero, zero_apply]

@[simp] theorem lower_one (i : σ) : lower i (1 : Series σ R) = 0 := lower_C i 1

theorem lower_X [DecidableEq σ] (i j : σ) :
    lower i (X (R := R) j) = if i = j then 1 else 0 := by
  apply X_regular i
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one]
    apply ext; intro n
    rw [X_mul_lower_apply]
    by_cases e : n = MI.basis i
    · rw [e, MI.basis_self, one_smul]
    · rw [X, single_ne e, smul_zero]
  · rw [ite_eq_right h, mul_zero]
    apply ext; intro n
    rw [X_mul_lower_apply, zero_apply]
    by_cases e : n = MI.basis j
    · rw [e, MI.basis_ne h, zero_smul]
    · rw [X, single_ne e, smul_zero]

end Semiring

end Series

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

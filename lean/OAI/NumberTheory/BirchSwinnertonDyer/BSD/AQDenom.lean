module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Rat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] {I J : Type}

/-- All entries integral after multiplying by a common denominator, locally
on bounded budgets. -/
def LocalDenom (S : Subring R) (b : Budget I) (x : I → R) : Prop :=
  ∀ t : ℝ, ∃ d : ℕ, 0 < d ∧ ∀ i, b.u i ≤ t → d • x i ∈ S

namespace LocalDenom

variable {S : Subring R} {b : Budget I} {x y : I → R}

theorem integral (hx : ∀ i, x i ∈ S) : LocalDenom S b x :=
  fun _ ↦ ⟨1, Nat.one_pos, fun _ _ ↦ by simpa using hx _⟩

theorem sub (hx : LocalDenom S b x) (hy : LocalDenom S b y) :
    LocalDenom S b (x - y) := by
  intro t
  obtain ⟨a, ha, hx⟩ := hx t
  obtain ⟨b, hb, hy⟩ := hy t
  refine ⟨a * b, Nat.mul_pos ha hb, fun i hi ↦ ?_⟩
  rw [Pi.sub_apply, smul_sub]
  apply S.sub_mem
  · rw [mul_comm, mul_smul]
    exact S.nsmul_mem (hx i hi) _
  · rw [mul_smul]
    exact S.nsmul_mem (hy i hi) _


theorem mul (hx : LocalDenom S b x) (hy : LocalDenom S b y) :
    LocalDenom S b (x * y) := by
  intro t
  obtain ⟨a, ha, hx⟩ := hx t
  obtain ⟨b, hb, hy⟩ := hy t
  refine ⟨a * b, Nat.mul_pos ha hb, fun i hi ↦ ?_⟩
  rw [Pi.mul_apply, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  exact S.mul_mem (hx i hi) (hy i hi)

theorem sum {n : I → Type} [∀ i, Fintype (n i)] {x : ∀ i, n i → R}
    (hx : LocalDenom S (b.comp Sigma.fst) (fun i : (Σ i, n i) ↦ x i.1 i.2)) :
    LocalDenom S b (fun i ↦ ∑ j, x i j) := by
  intro t
  obtain ⟨d, hd, hx⟩ := hx t
  refine ⟨d, hd, fun i hi ↦ ?_⟩
  rw [Finset.smul_sum]
  exact S.sum_mem fun j _ ↦ hx ⟨i, j⟩ hi

/-- Scaling a product. -/
theorem scaled_prod {n : ℕ} {x : Fin n → R} {d : ℕ}
    (hx : ∀ i, d • x i ∈ S) :
    (d ^ n) • (List.ofFn x).prod ∈ S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ', mul_smul,
      ← mul_smul_comm, ← smul_mul_assoc]
    exact S.mul_mem (hx _) (ih fun _ ↦ hx _)


theorem prod {n : I → ℕ} {x : ∀ i, Fin (n i) → R}
    (hn : Poly b.u (fun i ↦ (n i : ℝ)))
    (hx : LocalDenom S (b.comp Sigma.fst) (fun i : (Σ i, Fin (n i)) ↦ x i.1 i.2)) :
    LocalDenom S b (fun i ↦ (List.ofFn (x i)).prod) := by
  intro t
  obtain ⟨d, hd, hx⟩ := hx t
  obtain ⟨P, hn⟩ := hn
  let m := ⌈P t⌉₊
  refine ⟨d ^ m, pow_pos hd _, fun i hi ↦ ?_⟩
  have hm : n i ≤ m := by
    have h := (le_abs_self _).trans (hn i)
    rw [abs_of_pos (b.u_pos i)] at h
    exact Nat.cast_le.mp ((h.trans (P.mono hi)).trans (Nat.le_ceil _))
  rw [← Nat.sub_add_cancel hm, pow_add, mul_smul]
  exact S.nsmul_mem (scaled_prod fun j ↦ hx ⟨i, j⟩ hi) _

theorem reindex (hx : LocalDenom S b x) (r : J → I) {c : Budget J}
    (hr : Poly c.u (fun i ↦ b.u (r i))) :
    LocalDenom S c (fun i ↦ x (r i)) := by
  obtain ⟨P, hr⟩ := hr
  intro t
  obtain ⟨d, hd, hx⟩ := hx (P t)
  refine ⟨d, hd, fun i hi ↦ hx _ ?_⟩
  exact ((le_abs_self _).trans (hr i)).trans (P.mono (by rwa [abs_of_pos (c.u_pos _)]))

theorem prod' {n : I → ℕ} {x : ∀ i, Fin (n i) → R}
    (hn : Poly b.v (fun i ↦ (n i : ℝ)))
    (hx : LocalDenom S (b.comp Sigma.fst) (fun i : (Σ i, Fin (n i)) ↦ x i.1 i.2)) :
    LocalDenom S b (fun i ↦ (List.ofFn (x i)).prod) :=
  prod (b.v_lin.poly.trans hn) hx

theorem reindex' (hx : LocalDenom S b x) (r : J → I) {c : Budget J}
    (hr : (b.comp r).Le c) :
    LocalDenom S c (fun i ↦ x (r i)) :=
  hx.reindex r hr.size

end LocalDenom


/-- Plot imposing only local denominators. -/
def Plot.localDenom (S : Subring R) : Plot R where
  Tame := LocalDenom S
  bit h := .integral fun i ↦ by rcases h i with h|h <;> simp [h]
  sub := LocalDenom.sub
  mul := LocalDenom.mul
  reindex r h hx := hx.reindex' r h
  sum _ _ := LocalDenom.sum
  prod _ := LocalDenom.prod'


variable {R' : Type*} [Ring R']

/-- Plot imposing local denominators in addition to another test. -/
def Plot.withLocalDenom (L : Plot R') (φ : R →+* R') (S : Subring R) : Plot R where
  Tame b x := L.Tame b (fun i ↦ φ (x i)) ∧ LocalDenom S b x
  bit h :=
    ⟨L.bit fun i ↦ by rcases h i with h|h <;> simp [h], (localDenom S).bit h⟩
  sub h k := ⟨by simpa only [Pi.sub_apply, map_sub] using! L.sub h.1 k.1, h.2.sub k.2⟩
  mul h k := ⟨by simpa only [Pi.mul_apply, map_mul] using! L.mul h.1 k.1, h.2.mul k.2⟩
  reindex r h k := ⟨L.reindex r h k.1, k.2.reindex' r h⟩
  sum x hn hx := ⟨by simpa only [map_sum] using! L.sum (fun i j ↦ φ (x i j)) hn hx.1, hx.2.sum⟩
  prod x hn hx := ⟨by simpa [map_list_prod, List.map_ofFn] using! L.prod (fun i j ↦ φ (x i j)) hn hx.1,
    hx.2.prod' hn⟩

theorem LocalDenom.map {S : Subring R} {S' : Subring R'} {b : Budget I} {x : I → R}
    (hx : LocalDenom S b x) (φ : R →+* R')
    (h : ∀ a ∈ S, φ a ∈ S') :
    LocalDenom S' b (fun i ↦ φ (x i)) := by
  intro t
  obtain ⟨d, hd, hx⟩ := hx t
  exact ⟨d, hd, fun i hi ↦ by simpa using h _ (hx i hi)⟩


/-- Matrix local denominators. -/
def MatLocalDenom (S : Subring R) (b : Budget I) {m n : I → Type}
    (x : ∀ i, Matrix (m i) (n i) R) : Prop :=
  ∀ t : ℝ, ∃ d : ℕ, 0 < d ∧ ∀ i, b.u i ≤ t → ∀ j k, d • x i j k ∈ S

theorem matLocalDenom_iff (S : Subring R) (b : Budget I) {m n : I → Type}
    (x : ∀ i, Matrix (m i) (n i) R) :
    MatLocalDenom S b x ↔ LocalDenom S (b.comp Sigma.fst)
      (fun i : (Σ i, m i × n i) ↦ x i.1 i.2.1 i.2.2) := by
  constructor
  · intro h t
    obtain ⟨d, hd, h⟩ := h t
    exact ⟨d, hd, fun _ hi ↦ h _ hi _ _⟩
  · intro h t
    obtain ⟨d, hd, h⟩ := h t
    exact ⟨d, hd, fun i hi j k ↦ h ⟨i, j, k⟩ hi⟩

theorem Plot.good_localDenom_iff (S : Subring R) (b : Budget I) {m n : I → Shape}
    (x : MF (fun _ : I ↦ R) m n) :
    (Plot.localDenom S).Good b x ↔ b.Fits m ∧ b.Fits n ∧ MatLocalDenom S b x := by
  rw [matLocalDenom_iff]
  exact ⟨fun h ↦ ⟨h.row, h.col, h.tame⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩


theorem Plot.good_withLocalDenom_iff (L : Plot R') (φ : R →+* R') (S : Subring R)
    (b : Budget I) {m n : I → Shape} (x : MF (fun _ : I ↦ R) m n) :
    (L.withLocalDenom φ S).Good b x ↔
      L.Good b (fun i ↦ (x i).map φ) ∧ MatLocalDenom S b x := by
  rw [matLocalDenom_iff]
  exact ⟨fun h ↦ ⟨⟨h.row, h.col, h.tame.1⟩, h.tame.2⟩,
    fun h ↦ ⟨h.1.row, h.1.col, h.1.tame, h.2⟩⟩

end BSD.Log

/-!
# Rational spans of noncommutative rings

Explicit clearing by positive integer denominators.
-/


namespace BSD.RatSpan

variable {R : Type*} [Ring R]

/-- Clearing by a positive integer. -/
def Cleared (S : Subring R) (x : R) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d • x ∈ S

variable {S : Subring R} {x y : R}

theorem cleared_of_mem (hx : x ∈ S) : Cleared S x :=
  ⟨1, Nat.one_pos, by simpa using hx⟩

theorem Cleared.add (hx : Cleared S x) (hy : Cleared S y) : Cleared S (x + y) := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
  rw [smul_add]
  apply S.add_mem
  · rw [mul_comm, mul_smul]
    exact S.nsmul_mem hx _
  · rw [mul_smul]
    exact S.nsmul_mem hy _

theorem Cleared.mul (hx : Cleared S x) (hy : Cleared S y) : Cleared S (x * y) := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
  rw [mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  exact S.mul_mem hx hy


theorem cleared_family {ι : Type*} [Finite ι] {f : ι → R}
    (hf : ∀ i, Cleared S (f i)) : ∃ d : ℕ, 0 < d ∧ ∀ i, d • f i ∈ S := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ d : ℕ, 0 < d ∧ ∀ i ∈ s, d • f i ∈ S by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | insert i s _ ih =>
    obtain ⟨a, ha, hs⟩ := ih
    obtain ⟨b, hb, hi⟩ := hf i
    refine ⟨a * b, Nat.mul_pos ha hb, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [mul_smul]
      exact S.nsmul_mem hi _
    · rw [mul_comm, mul_smul]
      exact S.nsmul_mem (hs j hj) _

variable [Algebra ℚ R]

theorem cleared_rat (S : Subring R) (q : ℚ) : Cleared S (algebraMap ℚ R q) := by
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [← map_nsmul, nsmul_eq_mul, Rat.den_mul_eq_num, map_intCast]
  exact intCast_mem S _

/-- Rational subalgebra spanned by a subring. -/
def span (S : Subring R) : Subalgebra ℚ R where
  carrier := { x | Cleared S x }
  add_mem' := Cleared.add
  mul_mem' := Cleared.mul
  algebraMap_mem' := cleared_rat S

theorem mem_span : x ∈ span S ↔ Cleared S x := Iff.rfl


theorem cancel_div (d : ℕ) (hd : 0 < d) (x : R) :
    ((d : ℚ)⁻¹) • (d • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact inv_smul_smul₀ (by exact_mod_cast hd.ne') _

theorem nsmul_inj (d : ℕ) (hd : 0 < d) :
    Function.Injective (fun x : R ↦ d • x) :=
  Function.LeftInverse.injective (cancel_div d hd)

variable {A B : Type*} [Ring A] [Ring B] [Algebra ℚ B]

/-- The ambient algebra is the rational span. -/
structure IsSpan (ι : A →+* R) : Prop where
  inj : Function.Injective ι
  clr : ∀ x : R, ∃ d : ℕ, 0 < d ∧ ∃ a, d • x = ι a

namespace IsSpan
section
omit [Algebra ℚ R]

variable {ι : A →+* R} (h : IsSpan ι)

include h in
theorem ext {f g : R →+* B} (e : ∀ a, f (ι a) = g (ι a)) : f = g := by
  ext x
  obtain ⟨d, hd, a, ha⟩ := h.clr x
  apply nsmul_inj d hd
  simpa only [← map_nsmul, ha] using! e a

section

variable (φ : A →+* B)

/-- Relation characterizing the extension of a ring hom. -/
def Rel (ι : A →+* R) (φ : A →+* B) (x : R) (y : B) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ a, d • x = ι a ∧ d • y = φ a

omit [Algebra ℚ B] in
theorem rel_apply (ι : A →+* R) (a : A) : Rel ι φ (ι a) (φ a) :=
  ⟨1, Nat.one_pos, a, by simp⟩


include h in
theorem exists_rel (x : R) : ∃ y, Rel ι φ x y := by
  obtain ⟨d, hd, a, ha⟩ := h.clr x
  exact ⟨(d : ℚ)⁻¹ • φ a, d, hd, a, ha, by rw [smul_comm, cancel_div d hd]⟩

variable {φ}

include h in
theorem rel_unique {x : R} {y z : B} (hy : Rel ι φ x y) (hz : Rel ι φ x z) : y = z := by
  obtain ⟨d, hd, a, hx, hy⟩ := hy
  obtain ⟨e, he, b, hx', hz⟩ := hz
  have hab : e • a = d • b := by
    apply h.inj
    rw [map_nsmul, map_nsmul, ← hx, ← hx', smul_comm]
  apply nsmul_inj (e * d) (Nat.mul_pos he hd)
  dsimp
  rw [mul_smul, hy, ← map_nsmul, hab, map_nsmul, mul_comm, mul_smul, hz]

omit [Algebra ℚ B] in
theorem Rel.add {x x' : R} {y y' : B} (hx : Rel ι φ x y) (hx' : Rel ι φ x' y') :
    Rel ι φ (x + x') (y + y') := by
  obtain ⟨d, hd, a, hx, hy⟩ := hx
  obtain ⟨e, he, b, hx', hy'⟩ := hx'
  exact ⟨e * d, Nat.mul_pos he hd, e • a + d • b,
    by rw [smul_add, mul_smul, hx, mul_comm, mul_smul, hx', map_add, map_nsmul, map_nsmul],
    by rw [smul_add, mul_smul, hy, mul_comm, mul_smul, hy', map_add, map_nsmul, map_nsmul]⟩


omit [Algebra ℚ B] in
theorem Rel.mul {x x' : R} {y y' : B} (hx : Rel ι φ x y) (hx' : Rel ι φ x' y') :
    Rel ι φ (x * x') (y * y') := by
  obtain ⟨d, hd, a, hx, hy⟩ := hx
  obtain ⟨e, he, b, hx', hy'⟩ := hx'
  exact ⟨d * e, Nat.mul_pos hd he, a * b,
    by rw [mul_smul, ← mul_smul_comm, ← smul_mul_assoc, hx, hx', map_mul],
    by rw [mul_smul, ← mul_smul_comm, ← smul_mul_assoc, hy, hy', map_mul]⟩

end

variable (φ : A →+* B)

/-- Extend a ring hom to the rational span. -/
def lift : R →+* B where
  toFun x := (h.exists_rel φ x).choose
  map_one' := h.rel_unique (h.exists_rel _ _).choose_spec (by simpa using rel_apply φ ι 1)
  map_zero' := h.rel_unique (h.exists_rel _ _).choose_spec (by simpa using rel_apply φ ι 0)
  map_mul' x y := h.rel_unique (h.exists_rel _ _).choose_spec
    ((h.exists_rel _ _).choose_spec.mul (h.exists_rel _ _).choose_spec)
  map_add' x y := h.rel_unique (h.exists_rel _ _).choose_spec
    ((h.exists_rel _ _).choose_spec.add (h.exists_rel _ _).choose_spec)

@[simp] theorem lift_apply (a : A) : h.lift φ (ι a) = φ a :=
  h.rel_unique (h.exists_rel _ _).choose_spec (rel_apply ..)


end

variable {ι : A →+* R} (h : IsSpan ι) (φ : A →+* B)

theorem lift_injective (hφ : Function.Injective φ) : Function.Injective (h.lift φ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨d, hd, a, ha⟩ := h.clr x
  have h0 : a = 0 := hφ (by rw [← h.lift_apply φ a, ← ha, map_nsmul, hx, smul_zero, map_zero])
  exact nsmul_inj d hd (ha.trans (by simp [h0]))

end IsSpan

/-- Inclusion of a subring in its rational span. -/
def inc (S : Subring R) : S →+* span S :=
  S.subtype.codRestrict (span S) fun x ↦ cleared_of_mem x.property

@[simp] theorem inc_val (S : Subring R) (x : S) : (inc S x : R) = x := rfl

theorem inc_isSpan (S : Subring R) : IsSpan (inc S) where
  inj _ _ h := Subtype.ext (congrArg (fun x : span S ↦ (x : R)) h)
  clr x :=
    let ⟨d, hd, h⟩ := mem_span.mp x.property
    ⟨d, hd, ⟨_, h⟩, rfl⟩

end BSD.RatSpan

end OAI.NumberTheory.BirchSwinnertonDyer

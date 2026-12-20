module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Int.Interval

/-!
# The jet ring for the surface calculation

`Jet k S d` is (S → k((t))[x]/x^d), S a finite set of marks.
Its bounded version `Band k S d b` is (S → k[e,t]/(e^d,t^b)),
e=x/t. We unify both as `Jet k S d w` with w : Option ℕ (default none).
Coefficients `Jet.cf i j` are for x^i t^j, always; indices are integers.

This file constructs the k-algebra using Hahn series with the product
partial order on ℤ × ℤ, hiding the implementation from users.
No finiteness hypothesis on S needed (uniform lower bound on t powers).
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf


variable (k S : Type) [Field k]

namespace Jet

@[expose] section

/-- Exponents in range. Test w=none via a natural-number comparison so
`omega` handles Box and Pos after unfolding. -/
def Box (d : ℕ) (w : Option ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ i < d ∧ (w.toList.length = 0 ∨ (0 ≤ i+j ∧ i+j < w.getD 0))

instance (d : ℕ) (w : Option ℕ) (i j : ℤ) : Decidable (Box d w i j) := by
  unfold Box
  infer_instance

/-- Nonnegative exponents in the applicable coordinates (not imposing upper bounds). -/
def Pos (w : Option ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ (w.toList.length = 0 ∨ 0 ≤ i+j)

end

variable {w : Option ℕ} {d : ℕ} {i j a b : ℤ}

@[simp] lemma box_none : Box d none i j ↔ 0 ≤ i ∧ i < d := by simp [Box]

@[simp] lemma box_some {b : ℕ} :
    Box d (some b) i j ↔ 0 ≤ i ∧ i < d ∧ 0 ≤ i + j ∧ i + j < b := by simp [Box]

@[simp] lemma pos_none : Pos none i j ↔ 0 ≤ i := by simp [Pos]

@[simp] lemma pos_some {b : ℕ} :
    Pos (some b) i j ↔ 0 ≤ i ∧ 0 ≤ i+j := by simp [Pos]

lemma Pos.add (h : Pos w i j) (h' : Pos w a b) : Pos w (i+a) (j+b) := by
  simp only [Pos] at *
  omega

lemma Box.pos (h : Box d w i j) : Pos w i j := by
  simp only [Pos, Box] at *
  omega

lemma Box.of_sub (h : Box d w i j) (hp : Pos w a b) (hq : Pos w (i-a) (j-b)) :
    Box d w a b := by
  simp only [Pos, Box] at *
  omega

open HahnSeries

private def PosSeries (w : Option ℕ) : Subalgebra k (HahnSeries (ℤ × ℤ) (S → k)) where
  carrier := {z | ∀ p : ℤ × ℤ, z.coeff p ≠ 0 → Pos w p.1 p.2}
  algebraMap_mem' r p h := by
    rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one] at h
    split_ifs at h with he
    · simp [he, Pos]
    · simp at h
  add_mem' {x y} hx hy p h := by
    by_contra hn
    exact h (by rw [coeff_add, not_imp_comm.mp (hx p) hn, not_imp_comm.mp (hy p) hn, add_zero])
  mul_mem' {x y} hx hy p h := by
    obtain ⟨q, hq, r, hr, rfl⟩ := support_mul_subset ((mem_support _ _).mpr h)
    exact (hx q hq).add (hy r hr)

private def Past (d : ℕ) (w : Option ℕ) : Ideal (PosSeries k S w) where
  carrier := {z | ∀ p : ℤ × ℤ, Box d w p.1 p.2 → z.val.coeff p = 0}
  zero_mem' p _ := rfl
  add_mem' {x y} hx hy p hp := by
    rw [Subalgebra.coe_add, coeff_add, hx p hp, hy p hp, add_zero]
  smul_mem' x y hy p hp := by
    by_contra h
    change (x.val * y.val).coeff p ≠ 0 at h
    obtain ⟨q, hq, r, hr, rfl⟩ := support_mul_subset ((mem_support _ _).mpr h)
    exact hr (hy r (hp.of_sub (y.property _ hr) (by simpa using x.property _ hq)))

end Jet

private local instance (w : Option ℕ) : CommRing (Jet.PosSeries k S w) := inferInstance

/-- Jets of x-thickness d at marks S (bounded band if w = some b). -/
def Jet (k S : Type) [Field k] (d : ℕ) (w : Option ℕ := none) : Type :=
  (Jet.PosSeries k S w) ⧸ Jet.Past k S d w

/-- Bounded jets with x/t-length d and total-degree length b. -/
abbrev Band (d b : ℕ) := Jet k S d (some b)

namespace Jet

variable {k S} {d : ℕ} {w : Option ℕ} {i j : ℤ}

@[no_expose] instance : CommRing (Jet k S d w) := by unfold Jet; infer_instance

@[no_expose] instance : Algebra k (Jet k S d w) :=
  inferInstanceAs (Algebra k (_ ⧸ Past k S d w))

open HahnSeries

private def mk (d : ℕ) : (PosSeries k S w) →ₐ[k] Jet k S d w :=
  Ideal.Quotient.mkₐ k _

private lemma mk_surj : Function.Surjective (mk d : PosSeries k S w →ₐ[k] Jet k S d w) :=
  Ideal.Quotient.mkₐ_surjective k _

private def rawCf (i j : ℤ) : (PosSeries k S w) →ₗ[k] (S → k) where
  toFun z := z.val.coeff (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cfOfBox (h : Box d w i j) : Jet k S d w →ₗ[k] (S → k) :=
  ((Past k S d w).restrictScalars k).liftQ (rawCf i j) (fun _ hz ↦ hz (i,j) h)

/-- Coefficient of x^i t^j. -/
def cf (i j : ℤ) : Jet k S d w →ₗ[k] (S → k) :=
  if h : Box d w i j then cfOfBox h else 0

private lemma cf_mk (h : Box d w i j) (f : PosSeries k S w) :
    cf i j (mk d f) = f.val.coeff (i,j) := by
  rw [cf, dite_eq_left h]
  rfl

lemma cf_zero_of_not_box (h : ¬ Box d w i j) (z : Jet k S d w) :
    cf i j z = 0 := by rw [cf, dite_eq_right h, LinearMap.zero_apply]

lemma cf_box {z : Jet k S d w} (h : cf i j z ≠ 0) : Box d w i j :=
  by_contra fun hn ↦ h (cf_zero_of_not_box hn z)

lemma ext_box {z z' : Jet k S d w}
    (h : ∀ i j, Box d w i j → cf i j z = cf i j z') : z = z' := by
  obtain ⟨f,rfl⟩ := mk_surj z
  obtain ⟨g,rfl⟩ := mk_surj z'
  suffices f - g ∈ Past k S d w from Ideal.Quotient.eq.mpr this
  rintro ⟨i,j⟩ hp
  have := h i j hp
  rw [cf_mk hp, cf_mk hp] at this
  rw [Subalgebra.coe_sub, coeff_sub, this, sub_self]

@[ext] lemma ext {z z' : Jet k S d w} (h : ∀ i j, cf i j z = cf i j z') : z = z' :=
  ext_box fun i j _ ↦ h i j

lemma cf_one_of_box (h : Box d w i j) :
    cf i j (1 : Jet k S d w) = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [← map_one (mk d), cf_mk h, Subalgebra.coe_one, coeff_one]
  simp [Prod.ext_iff]

lemma bdd_cf (z : Jet k S d w) : ∃ m, ∀ i j, cf i j z ≠ 0 → m ≤ j := by
  obtain ⟨f,rfl⟩ := mk_surj z
  let s := Prod.snd '' f.val.support
  have hs : s.IsWF :=
    (f.val.isPWO_support.image_of_monotone (f := Prod.snd) (fun _ _ h ↦ h.2)).isWF
  have hb : BddBelow s := by
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h]; exact bddBelow_empty
    exact ⟨hs.min h, fun _ ↦ hs.min_le h⟩
  obtain ⟨m,hm⟩ := hb
  refine ⟨m, fun i j h ↦ hm ⟨(i,j), ?_, rfl⟩⟩
  rw [cf_mk (cf_box h)] at h
  exact h

private lemma pos_raw (a : ℤ → ℤ → (S → k))
    (ha : ∀ i j, a i j ≠ 0 → Pos w i j)
    (hb : ∃ m, ∀ i j, a i j ≠ 0 → m ≤ j) :
    ∃ f : PosSeries k S w, ∀ i j, f.val.coeff (i,j) = a i j := by
  obtain ⟨m,hm⟩ := hb
  have hw (j : ℤ) : (Set.Ici j).IsPWO :=
    Set.IsWF.isPWO bddBelow_Ici.wellFoundedOn_lt
  refine ⟨⟨⟨Function.uncurry a, ((hw 0).prod (hw m)).mono ?_⟩, fun p ↦ ha p.1 p.2⟩, fun _ _ ↦ rfl⟩
  rintro ⟨i,j⟩ h
  exact ⟨(ha i j h).1, hm i j h⟩

lemma exists_cf (a : ℤ → ℤ → (S → k))
    (hb : ∃ m, ∀ i j, Box d w i j → a i j ≠ 0 → m ≤ j) :
    ∃ z : Jet k S d w, ∀ i j, Box d w i j → cf i j z = a i j := by
  obtain ⟨m,hm⟩ := hb
  refine (pos_raw (w := w) (fun i j ↦ if Box d w i j then a i j else 0) ?_ ⟨m, ?_⟩).elim
    (fun f hf ↦ ⟨mk d f, fun i j h ↦ by rw [cf_mk h, hf, ite_eq_left h]⟩)
  · intro i j h
    split_ifs at h with hp
    · exact hp.pos
    · exact (h rfl).elim
  · intro i j h
    split_ifs at h with hp
    · exact hm i j hp h
    · exact (h rfl).elim

private lemma good_repr (z : Jet k S d w) :
    ∃ f : PosSeries k S w, mk d f = z ∧ ∀ i j, f.val.coeff (i,j) = cf i j z := by
  obtain ⟨f,hf⟩ := pos_raw (fun i j ↦ cf i j z)
    (fun i j h ↦ (cf_box h).pos) z.bdd_cf
  exact ⟨f, ext_box (fun i j h ↦ by rw [cf_mk h, hf]), hf⟩

private lemma convolution (f g : HahnSeries (ℤ × ℤ) (S → k)) (p : ℤ × ℤ) :
    (f * g).coeff p = ∑ᶠ a, f.coeff a * g.coeff (p-a) := by
  let s := Finset.antidiagonal f.isPWO_support g.isPWO_support p
  have hs (x : _) (hx : x ∈ s) : p - x.1 = x.2 := sub_eq_iff_eq_add'.mpr
    (Finset.mem_antidiagonal.mp hx).2.2.symm
  rw [coeff_mul, finsum_eq_sum_of_support_subset _ (s := s.image Prod.fst), Finset.sum_image]
  · exact Finset.sum_congr rfl fun x hx ↦ by rw [hs x hx]
  · intro x hx y hy he
    exact Prod.ext he (by rw [← hs x hx, he, hs y hy])
  · intro a ha
    exact Finset.mem_image.mpr ⟨(a,p-a), Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha, add_sub_cancel _ _⟩, rfl⟩

lemma cf_mul (h : Box d w i j) (z z' : Jet k S d w) :
    cf i j (z*z') = ∑ᶠ a : ℤ × ℤ, cf a.1 a.2 z * cf (i-a.1) (j-a.2) z' := by
  obtain ⟨f,rfl,hf⟩ := good_repr z
  obtain ⟨g,rfl,hg⟩ := good_repr z'
  rw [← map_mul, cf_mk h, Subalgebra.coe_mul, convolution]
  refine finsum_congr fun a ↦ ?_
  rw [← hf, ← hg]
  rfl

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

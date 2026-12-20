module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Shape

/-!
# Tallying costs over shapes

A tally records the value of a finite-support weighted sum.
Use also on pairs of grades to compute after tensoring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
open Function
variable {α β : Type*}

structure Tally (w f : α → ℝ) (x : ℝ) : Prop where
  fin : (support f).Finite
  eq : x = ∑ᶠ i, w i * f i

namespace Tally

variable {w f g : α → ℝ} {x y : ℝ}

lemma finite (h : Tally w f x) : (support fun i => w i * f i).Finite :=
  h.fin.subset (support_mul_subset_right ..)

lemma add (h : Tally w f x) (k : Tally w g y) :
    Tally w (fun i => f i + g i) (x+y) where
  fin := (h.fin.union k.fin).subset (support_add ..)
  eq := by
    simp only [mul_add]
    rw [h.eq,k.eq,finsum_add_distrib h.finite k.finite]

lemma sub (h : Tally w f x) (k : Tally w g y) :
    Tally w (fun i => f i - g i) (x-y) where
  fin := (h.fin.union k.fin).subset (support_sub ..)
  eq := by
    simp only [mul_sub]
    rw [h.eq,k.eq,finsum_sub_distrib h.finite k.finite]

lemma zero (w : α → ℝ) : Tally w (fun _ => 0) 0 :=
  ⟨by simp,by simp⟩

lemma scale (h : Tally w f x) (r : ℝ) : Tally w (fun i => r * f i) (r*x) where
  fin := h.fin.subset (support_mul_subset_right (fun _ => r) _)
  eq := by
    rw [h.eq,mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

lemma same (h : Tally w f x) (k : Tally w g y) (p : ∀ i, f i = g i) :
    x = y := by rw [h.eq,k.eq,funext p]

lemma only (h : Tally w f x) (i : α) (k : ∀ j, j ≠ i → f j = 0) :
    x = w i * f i := by
  rw [h.eq,finsum_eq_single _ i]
  exact fun j ne => by rw [k j ne,mul_zero]

lemma mul (h : Tally w f x) {w' g : β → ℝ} (k : Tally w' g y) :
    Tally (fun p : α × β => w p.1 * w' p.2)
      (fun p => f p.1 * g p.2) (x*y) := by
  have fin : (support fun p : α × β => f p.1 * g p.2).Finite :=
    (h.fin.prod k.fin).subset fun _ e =>
      ⟨left_ne_zero_of_mul e,right_ne_zero_of_mul e⟩
  refine ⟨fin,?_⟩
  rw [finsum_curry _ (fin.subset (support_mul_subset_right (fun p => w p.1 * w' p.2) _)),
    h.eq,k.eq,finsum_mul]
  apply finsum_congr
  intro i
  rw [mul_finsum]
  exact finsum_congr fun _ => mul_mul_mul_comm ..

private lemma fibers (g : α → β) (z : α → ℝ) (fin : (support z).Finite) :
    ∑ᶠ i, z i = ∑ᶠ j, ∑ᶠ i : {i // g i = j}, z (i : α) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := fin.toFinset) (by simp),
    ← finsum_sum_filter g fin.toFinset z]
  apply finsum_congr
  intro j
  rw [← Finset.sum_subtype_eq_sum_filter]
  exact (finsum_eq_sum_of_support_subset _ (fun _ e =>
    Finset.mem_subtype.mpr (fin.mem_toFinset.mpr e))).symm

section graded

variable {f g : c.g.G → ℝ}

lemma le (h : Tally c.g.weight f x) (k : Tally c.g.weight g y) (p : ∀ i, f i ≤ g i) :
    x ≤ y := by
  rw [← sub_nonneg,(k.sub h).eq]
  exact finsum_nonneg fun i => mul_nonneg (c.g.weight_pos i).le (sub_nonneg.mpr (p i))

lemma live (h : Tally c.g.weight f x) (X : Shape c)
    (k : ∀ a, IsEmpty (X.Slot a) → f a = 0) :
    x = ∑ a : X.live, c.g.weight a * f a := by
  rw [← Finset.attach_eq_univ,
    Finset.sum_attach X.live (fun a => c.g.weight a * f a), h.eq]
  apply finsum_eq_sum_of_support_subset
  intro i e
  exact (X.mem_live i).mpr (by_contra fun hi =>
    right_ne_zero_of_mul e (k i (not_nonempty_iff.mp hi)))

lemma of_empty (X : Shape c) (k : ∀ a, IsEmpty (X.Slot a) → f a = 0) :
    Tally c.g.weight f (∑ᶠ a, c.g.weight a * f a) :=
  ⟨X.live.finite_toSet.subset fun a ha =>
    (X.mem_live a).mpr (by_contra fun h => ha (k a (not_nonempty_iff.mp h))), rfl⟩

abbrev double (c : Loom) := (fun p : c.g.G × c.g.G => c.g.weight p.1 * c.g.weight p.2)

lemma expand (h : Tally c.g.weight f x) (X Y : Shape c) (z : c.g.G × c.g.G → ℝ)
    (k : ∀ p, IsEmpty (X.Slot p.1 × Y.Slot p.2) → z p = 0)
    (e : ∀ d, f d = ∑ᶠ p : Fib d, z p) :
    Tally (double c) z x := by
  have fin : (support z).Finite := by
    refine (X.live.finite_toSet.prod Y.live.finite_toSet).subset fun p hp => ?_
    have a : Nonempty (X.Slot p.1 × Y.Slot p.2) := by
      by_contra he
      exact hp (k p (not_nonempty_iff.mp he))
    exact ⟨(X.mem_live _).mpr (a.map Prod.fst),(Y.mem_live _).mpr (a.map Prod.snd)⟩
  refine ⟨fin,?_⟩
  rw [h.eq,fibers (fun p => p.1 * p.2) _ (fin.subset (support_mul_subset_right (double c) _))]
  apply finsum_congr
  intro d
  rw [e d,mul_finsum]
  apply finsum_congr
  rintro ⟨p,rfl⟩
  rw [c.g.weight_mul]

end graded
end Tally
end OAI.NumberTheory.BSD.RADCOM.C03.Casting

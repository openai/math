module

public import Mathlib.Analysis.Convex.Cone.Extension
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Change

/-!
# Sublinear, submodular score functionals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy

open Finset
open scoped Classical

structure Cost (I : Type) where
  D : (I → ℝ) → ℝ
  const (c : ℝ) : D (fun _ => c) = c
  mono : Monotone D
  scale {c : ℝ} (hc : 0 ≤ c) (x) : D (c • x) = c * D x
  add x y : D (x + y) ≤ D x + D y
  sub x y : D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y

variable {I : Type}

def bit (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

namespace Cost

variable (A B : Cost I)

def cap (S) := A.D (bit S)

@[simp] lemma cap_empty : A.cap ∅ = 0 := by
  unfold cap
  rw [show bit (∅ : Finset I) = fun _ => 0 from funext fun _ => by simp [bit], A.const]

@[simp] lemma cap_univ [Fintype I] : A.cap univ = 1 := by
  unfold cap
  rw [show bit (univ : Finset I) = fun _ => 1 from funext fun _ => by simp [bit], A.const]

lemma cap_sub [DecidableEq I] (S T) :
    A.cap (S ∪ T) + A.cap (S ∩ T) ≤ A.cap S + A.cap T := by
  have u : bit (S ∪ T) = bit S ⊔ bit T := by
    ext; simp [bit]; split_ifs <;> simp_all
  have i : bit (S ∩ T) = bit S ⊓ bit T := by
    ext; simp [bit]; split_ifs <;> simp_all
  unfold cap
  rw [u, i]
  exact A.sub ..

lemma translate x c : A.D (fun i => x i + c) = A.D x + c := by
  apply le_antisymm
  · exact (A.add ..).trans_eq (congrArg _ (A.const _))
  · have := A.add (fun i => x i + c) (fun _ => -c)
    rw [A.const, show (fun i => x i + c) + (fun _ => -c) = x from funext fun _ => by simp] at this
    linarith

lemma clip x c :
    A.D (fun i => max (x i) c) + A.D (fun i => min (x i) c) = A.D x + c := by
  apply le_antisymm
  · exact (A.sub ..).trans_eq (congrArg _ (A.const _))
  · rw [← A.translate, show (fun i => x i + c) = (fun i => max (x i) c) +
      (fun i => min (x i) c) from funext fun i => (max_add_min (x i) c).symm]
    exact A.add ..

variable [Fintype I]

def level (x : I → ℝ) (c : ℝ) : Finset I := univ.filter (fun i => c ≤ x i)

lemma step (x : I → ℝ) {c d : ℝ} (h : c ≤ d) (hole : ∀ i, c < x i → d ≤ x i) :
    A.D (fun i => max (x i) c) - c =
      A.D (fun i => max (x i) d) - d + (d - c) * A.cap (level x d) := by
  have eq := A.clip (fun i => max (x i) c) d
  have e : (fun i => min (max (x i) c) d) =
      fun i => ((d - c) • bit (level x d)) i + c := by
    ext i
    simp [bit, level]
    split_ifs with hi
    · rw [min_eq_right (hi.trans (le_max_left _ _))]
      ring
    · have hi' : x i ≤ c := le_of_not_gt (fun h => hi (hole _ h))
      rw [max_eq_right hi', min_eq_left h]
      ring
  rw [e, A.translate, A.scale (sub_nonneg.mpr h)] at eq
  simp only [max_assoc, max_eq_right h] at eq
  unfold cap
  linarith

lemma le_of_level (x : I → ℝ) (H : ∀ d, A.cap (level x d) ≤ B.cap (level x d)) :
    A.D x ≤ B.D x := by
  have aux (s : Finset ℝ) (c : ℝ) (lo : ∀ d ∈ s, c ≤ d)
      (cov : ∀ i, c < x i → x i ∈ s) :
      A.D (fun i => max (x i) c) ≤ B.D (fun i => max (x i) c) := by
    induction s using induction_on_min generalizing c with
    | empty =>
      have : (fun i => max (x i) c) = fun _ => c :=
        funext fun i => max_eq_right (le_of_not_gt (fun hi => notMem_empty _ (cov i hi)))
      rw [this, A.const, B.const]
    | insert d s gt ih =>
      have h := lo d (mem_insert_self ..)
      have hole i (hi : c < x i) : d ≤ x i :=
        (mem_insert.mp (cov i hi)).elim (fun e => e.ge) (fun h => (gt _ h).le)
      have l := ih d (fun _ h => (gt _ h).le) (fun i hi =>
        (mem_insert.mp (cov i (h.trans_lt hi))).resolve_left (ne_of_gt hi))
      rw [← sub_le_sub_iff_right c, A.step x h hole, B.step x h hole]
      exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (H d) (by linarith))
  obtain ⟨c, hc⟩ := (univ.image x).bddBelow
  have low i : c ≤ x i := hc (mem_image_of_mem x (mem_univ i))
  rw [← show (fun i => max (x i) c) = x from funext fun i => max_eq_left (low i)]
  exact aux (univ.image x) c (fun _ h => hc h) (fun i _ => mem_image_of_mem _ (mem_univ _))

lemma tight (le : ∀ v, B.D v ≤ A.D v) (x) (h : A.D x = B.D x) (d) :
    A.cap (level x d) = B.cap (level x d) := by
  have cutMax c : A.D (fun i => max (x i) c) = B.D (fun i => max (x i) c) := by
    linarith [A.clip x c, B.clip x c, le (fun i => max (x i) c), le (fun i => min (x i) c)]
  let s := insert (d - 1) ((univ.image x).filter (· < d))
  obtain ⟨c, hc⟩ := s.exists_max_image id (insert_nonempty ..)
  have cd : c < d := (mem_insert.mp hc.1).elim (by intro; linarith)
    (fun h => (mem_filter.mp h).2)
  have hole i (hi : c < x i) : d ≤ x i := by
    by_contra! lt
    exact not_le.mpr hi (hc.2 _ (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), lt⟩)))
  have eq := A.step x cd.le hole
  rw [cutMax, cutMax, B.step x cd.le hole] at eq
  exact mul_left_cancel₀ (by linarith : d - c ≠ 0) (add_left_cancel eq.symm)

def Feasible (p : I → ℝ) := ∀ v, p ⬝ᵥ v ≤ A.D v

lemma maximizing (x : I → ℝ) : ∃ p, A.Feasible p ∧ A.D x = p ⬝ᵥ x := by
  have z : A.D 0 = 0 := A.const 0
  let f : (I → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' x (A.D x) (by
    intro c h
    rcases smul_eq_zero.mp h with h|h <;> simp [h, z])
  have small (t : f.domain) : f t ≤ A.D t := by
    obtain ⟨u, hu⟩ := t
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    dsimp only [f]
    rw [LinearPMap.mkSpanSingleton'_apply]
    change c * _ ≤ A.D (c • x)
    rcases le_total 0 c with hc|hc
    · rw [A.scale hc]
    have := A.add (c • x) (-c • x)
    rw [← add_smul, add_neg_cancel, zero_smul, z, A.scale (neg_nonneg.mpr hc)] at this
    linarith
  obtain ⟨g, h, k⟩ := exists_extension_of_le_sublinear f _ (fun _ hc => A.scale hc.le) A.add small
  let p := fun i => g (Pi.single i 1)
  have expand v : p ⬝ᵥ v = g v := by
    calc
      _ = ∑ i, g (v i • Pi.single i 1) := by simp [p, dotProduct, mul_comm]
      _ = g v := by
        rw [← map_sum]
        congr
        ext i
        simp [Pi.single_apply]
  refine ⟨p, fun v => (expand v).trans_le (k v), ?_⟩
  rw [expand]
  have hh := h ⟨x, Submodule.mem_span_singleton_self x⟩
  erw [LinearPMap.mkSpanSingleton'_apply_self] at hh
  exact hh.symm

variable {A} {p : I → ℝ}

lemma Feasible.nn (h : A.Feasible p) : 0 ≤ p := by
  intro i
  have n := h (Pi.single i (-1))
  rw [dotProduct_single, mul_neg_one] at n
  exact neg_nonpos.mp (n.trans (le_trans (A.mono (show _ ≤ (fun _ => 0) by
    intro j; simp [Pi.single_apply]; split_ifs <;> simp)) (A.const _).le))

lemma Feasible.one (h : A.Feasible p) : ∑ i, p i = 1 := by
  have both c := (h _).trans_eq (A.const c)
  simp only [dotProduct, ← sum_mul] at both
  linarith [both 1, both (-1)]

def expect (nn : 0 ≤ p) (one : ∑ i, p i = 1) : Cost I where
  D := (p ⬝ᵥ ·)
  const _ := by simp [dotProduct, ← sum_mul, one]
  scale _ _ := dotProduct_smul ..
  mono _ _ le := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (nn i)
  add x y := (dotProduct_add ..).le
  sub x y := by
    rw [← dotProduct_add, ← dotProduct_add]
    rw [show (x ⊔ y) + (x ⊓ y) = x + y from funext fun i => max_add_min (x i) (y i)]

set_option backward.isDefEq.respectTransparency.types false in
lemma bit_mass (p : I → ℝ) (S) : p ⬝ᵥ bit S = ∑ i ∈ S, p i := by
  simp [dotProduct, bit]

lemma Feasible.event (h : A.Feasible p) (S) : ∑ i ∈ S, p i ≤ A.cap S :=
  bit_mass p S ▸ h (bit S)

lemma feasible_of_event (nn : 0 ≤ p) (one : ∑ i, p i = 1)
    (h : ∀ S, ∑ i ∈ S, p i ≤ A.cap S) : A.Feasible p :=
  fun x => (expect nn one).le_of_level A x (fun _ => (bit_mass _ _).trans_le (h _))

def Upper [Preorder I] (S : Finset I) :=
  ∀ ⦃i j⦄, i ≤ j → i ∈ S → j ∈ S

def Best [Preorder I] (A : Cost I) (p : I → ℝ) :=
  ∀ S : Finset I, Upper S → A.cap S ≤ ∑ i ∈ S, p i

lemma Best.opt [Preorder I] (b : A.Best p) (h : A.Feasible p) (x) (m : Monotone x) :
    A.D x = p ⬝ᵥ x := by
  refine (A.le_of_level (expect h.nn h.one) x (fun d => ?_)).antisymm (h _)
  refine le_trans (b _ ?_) (bit_mass _ _).ge
  intro i j le
  simp [level]
  exact fun h => h.trans (m le)

variable [LinearOrder I]

lemma Feasible.best (h : A.Feasible p) {x} (m : StrictMono x) (eq : A.D x = p ⬝ᵥ x) :
    A.Best p := by
  intro S hi
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨i, hi', first⟩ := exists_min_image S id hne
  have l := A.tight (expect h.nn h.one) h x eq (x i)
  rw [show level x (x i) = S from ?_] at l
  · exact (l.trans (bit_mass ..)).le
  · ext j
    simp [level, m.le_iff_le]
    exact ⟨fun g => hi g hi', first _⟩

lemma exists_strict (I : Type) [LinearOrder I] [Fintype I] : ∃ x : I → ℝ, StrictMono x := by
  let s i := univ.filter (fun j : I => j < i)
  refine ⟨fun i => (s i).card, fun i j lt => Nat.cast_lt.mpr (card_lt_card ⟨?_, ?_⟩)⟩
  · exact monotone_filter_right _ (fun _ _ h => lt_trans h lt)
  · exact fun h => (show i ∉ s i by simp [s]) (h (by simpa [s] using lt))

lemma Best.unique {q} (b : A.Best p) (h : A.Feasible p) (c : A.Best q)
    (k : A.Feasible q) : p = q := by
  funext i
  have eq S (g : Upper S) : ∑ j ∈ S, p j = ∑ j ∈ S, q j :=
    ((h.event S).trans (c S g)).antisymm ((k.event S).trans (b S g))
  let s := univ.filter (fun j => i < j)
  have gs : Upper s := by
    intro _ _ l
    simp [s]
    exact (·.trans_le l)
  have t : Upper (insert i s) := by
    intro _ _ l
    simp [s]; grind
  have e := eq _ t
  have n : i ∉ s := by simp [s]
  rwa [sum_insert n, sum_insert n, eq s gs, add_left_inj] at e

end Cost

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy

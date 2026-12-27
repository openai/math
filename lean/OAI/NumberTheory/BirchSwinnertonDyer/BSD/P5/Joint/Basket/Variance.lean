module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite variance inequality from overlaps, using weights on tuples of labels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

section

variable {A : Type*} [Ring A]

structure Weight (w : A → ℝ) : Prop where
  nonneg (x) (hx : IsIdempotentElem x) : 0 ≤ w x
  ortho {x y} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : x*y=0) (h' : y*x=0) : w (x+y) = w x + w y

variable {w : A → ℝ}

lemma Weight.div (hw : Weight w) {r} (hr : 0 ≤ r) :
    Weight (fun x => w x / r) where
  nonneg x hx := div_nonneg (hw.nonneg x hx) hr
  ortho hx hy h k := by rw [hw.ortho hx hy h k,add_div]

end

lemma Weight.zero {A : Type*} [Ring A] {w : A → ℝ} (h : Weight w) :
    w 0 = 0 := by
  simpa using h.ortho .zero .zero (mul_zero _) (mul_zero _)

lemma Weight.sum {A : Type*} [Ring A] {w : A → ℝ} (h : Weight w)
    {ι : Type*} {x : ι → A} (hx : OrthogonalIdempotents x) (s : Finset ι) :
    w (∑ i ∈ s, x i) = ∑ i ∈ s, w (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h.zero]
  | @insert i s hn ih =>
    rw [Finset.sum_insert hn, h.ortho (hx.idem i) hx.isIdempotentElem_sum
      (hx.mul_sum_of_notMem hn), ih, Finset.sum_insert hn]
    simp [Finset.sum_mul, hx.mul_eq, hn]

namespace Distribution

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
open scoped Classical

abbrev Label (ι κ : Type*) := ι → Option κ

private lemma atoms_comm {A : Type*} [CommRing A] (x : ι → κ → A)
    (hx : ∀ i, OrthogonalIdempotents (x i)) :
    ∃ p : Label ι κ → A, CompleteOrthogonalIdempotents p ∧
      ∀ i e s, x i e * p s = if s i = some e then p s else 0 := by
  let z i a := Option.elim a (1 - ∑ e, x i e) (x i)
  have hz i : CompleteOrthogonalIdempotents (z i) := by
    have h := (hx i).isIdempotentElem_sum (s := univ)
    refine ⟨(hx i).option _ h.one_sub ?_ ?_,?_⟩
    · rw [sub_mul, one_mul, h.eq, sub_self]
    · rw [mul_sub, mul_one, h.eq, sub_self]
    · rw [Fintype.sum_option]; exact sub_add_cancel ..
  refine ⟨fun s => ∏ i, z i (s i), CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨?_,?_⟩,?_⟩
  · intro s t ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [← prod_mul_distrib]
    exact prod_eq_zero (mem_univ i) ((hz i).ortho hi)
  · rw [← Fintype.prod_sum]
    simp [fun i => (hz i).complete]
  · intro i e s
    dsimp only
    rw [show x i e = z i (some e) from rfl, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_assoc]
    split
    · rw [‹s i = some e›, ((hz i).idem _).eq]
    · rw [(hz i).ortho (Ne.symm ‹_›), zero_mul]

variable {A : Type*} [Ring A]

open scoped IsMulCommutative in
lemma atoms (x : ι → κ → A)
    (hx : ∀ i, OrthogonalIdempotents (x i))
    (hc : ∀ i j e f, Commute (x i e) (x j f)) :
    ∃ p : Label ι κ → A, CompleteOrthogonalIdempotents p ∧
      ∀ i e s, x i e * p s = if s i = some e then p s else 0 := by
  let S := Subring.closure (Set.range (Function.uncurry x))
  have : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro _ ⟨⟨i, e⟩, rfl⟩ _ ⟨⟨j, f⟩, rfl⟩ _
    exact hc i j e f)
  let y i e : S := ⟨x i e, Subring.subset_closure ⟨(i,e),rfl⟩⟩
  obtain ⟨p,hp,hl⟩ := atoms_comm y (fun i =>
    (OrthogonalIdempotents.map_injective_iff S.subtype Subtype.val_injective).mp (hx i))
  refine ⟨_, hp.map S.subtype, fun i e s => ?_⟩
  change S.subtype (y i e * p s) = _
  rw [hl, apply_ite S.subtype, map_zero]
  rfl

def yes (i : ι) (e : κ) (s : Label ι κ) : ℝ :=
  if s i = some e then 1 else 0

variable {w y : A → ℝ} {p : Label ι κ → A}

def avg (w : A → ℝ) (p : Label ι κ → A) : (Label ι κ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ s, f s * w (p s)
  map_add' _ _ := by simp [add_mul, sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum, mul_assoc]

variable (hw : Weight w) (hp : CompleteOrthogonalIdempotents p)
include hw hp

lemma avg_one : avg w p 1 = w 1 := by
  change ∑ s, 1 * w (p s) = _
  simp only [one_mul, ← hw.sum hp.toOrthogonalIdempotents, hp.complete]

lemma avg_indicator (t : Label ι κ → Prop) [DecidablePred t] (z : A)
    (h : ∀ s, z * p s = if t s then p s else 0) :
    avg w p (fun s => if t s then 1 else 0) = w z := by
  have e : z = ∑ s ∈ univ.filter t, p s := by
    conv_lhs => rw [← mul_one z, ← hp.complete]
    simp only [mul_sum, h, sum_filter]
  rw [e, hw.sum hp.toOrthogonalIdempotents, sum_filter]
  change ∑ s, (if t s then 1 else 0) * w (p s) = _
  simp

lemma avg_single {x : ι → κ → A}
    (hx : ∀ i e s, x i e * p s = if s i = some e then p s else 0) (i e) :
    avg w p (yes i e) = w (x i e) :=
  avg_indicator hw hp _ _ (hx i e)

lemma avg_pair {x : ι → κ → A}
    (hx : ∀ i e s, x i e * p s = if s i = some e then p s else 0) (i j e) :
    avg w p (yes i e * yes j e) = w (x i e * x j e) := by
  rw [← avg_indicator hw hp (fun s => s j = some e ∧ s i = some e)]
  · congr 1; ext; simp [yes, ite_and]
  · intro s; rw [mul_assoc,hx,mul_ite,hx,mul_zero,ite_and]

lemma avg_sq (f : Label ι κ → ℝ) : 0 ≤ avg w p (f ^ 2) :=
  sum_nonneg (fun s _ => mul_nonneg (sq_nonneg (f s)) (hw.nonneg _ (hp.idem s)))

lemma avg_cs (f : Label ι κ → ℝ) :
    avg w p f ^ 2 ≤ w 1 * avg w p (f ^ 2) := by
  rw [← hp.complete, hw.sum hp.toOrthogonalIdempotents]
  change (∑ s, f s * w (p s)) ^ 2 ≤ _ * ∑ s, (f s)^2 * w (p s)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun s _ => hw.nonneg _ (hp.idem s))
    (fun s _ => mul_nonneg (sq_nonneg _) (hw.nonneg _ (hp.idem s))) (fun _ _ => le_of_eq (by ring))

omit hw hp

abbrev N (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

/-- Centered count (N times centered frequency). -/
def dev (l : ℝ) (e : κ) : Label ι κ → ℝ :=
  (∑ i, yes i e) - (N ι * l) • (1 : Label ι κ → ℝ)

variable {x : ι → κ → A} {l d r : ℝ}

include hw hp in
lemma dev_moment (hx : ∀ i e s, x i e * p s = if s i = some e then p s else 0) (e : κ) :
    avg w p (dev (ι := ι) l e ^ 2) =
      (∑ i, ∑ j, w (x i e * x j e)) - 2 * (N ι * l) * (∑ i, w (x i e))
      + (N ι * l)^2 * w 1 := by
  have eq (T : Label ι κ → ℝ) (t : ℝ) :
      (T - t • 1)^2 = T*T - (2*t) • T + t^2 • 1 := by
    ext; simp; ring
  rw [dev, eq, sum_mul]
  simp only [ mul_sum, map_add, map_sub, map_smul, map_sum, smul_eq_mul,
    avg_pair hw hp hx, avg_single hw hp hx, avg_one hw hp]

include hw hp in
lemma total_moment (hx : ∀ i e s, x i e * p s = if s i = some e then p s else 0)
    (xi : ∀ i, OrthogonalIdempotents (x i)) (hw1 : w 1 = 1)
    (hs : ∀ i, ∑ e, w (x i e) = N κ * l)
    (ht : ∀ i j, i ≠ j → ∑ e, w (x i e * x j e) = N κ * (l*l)) :
    ∑ e, avg w p (dev l e ^ 2) = N ι * N κ * (l-l*l) := by
  have cross i j : ∑ e, w (x i e * x j e) =
      N κ * (l*l) + if i = j then N κ * l - N κ * (l*l) else 0 := by
    split
    · subst j
      simp only [((xi _).idem _).eq, hs, add_sub_cancel]
    · rw [ht _ _ ‹_›, add_zero]
  have row i : ∑ e, ∑ j, w (x i e * x j e) =
      N ι * (N κ * (l*l)) + (N κ * l - N κ * (l*l)) := by
    rw [sum_comm]
    simp [cross, sum_add_distrib, N]
  simp_rw [dev_moment hw hp hx, hw1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_comm]
  simp_rw [row]
  rw [show (∑ e, ∑ i, w (x i e)) = _ from sum_comm]
  simp only [hs, sum_const, card_univ, nsmul_eq_mul, N]
  ring

include hw

/-- Coincidence averages force the mean over a dominated weight. -/
lemma concentration (hy : Weight y) (hle : ∀ z, IsIdempotentElem z → y z ≤ w z)
    (hw1 : w 1 = 1) (hy1 : y 1 = d) (x : ι → κ → A)
    (xi : ∀ i, OrthogonalIdempotents (x i))
    (xc : ∀ i j e f, Commute (x i e) (x j f))
    (hs : ∀ i, ∑ e, w (x i e) = N κ * l)
    (ht : ∀ i j, i ≠ j → ∑ e, w (x i e * x j e) = N κ * (l*l))
    (e : κ) (hr : ∀ i, y (x i e) = r) :
    (N ι * (r - d*l))^2 ≤ d * (N ι * N κ * (l-l*l)) := by
  obtain ⟨p,hp,hx⟩ := atoms x xi xc
  have h : avg y p (dev l e) = N ι * (r-d*l) := by
    simp only [dev, map_sub, map_sum, avg_single hy hp hx, hr, map_smul,
      avg_one hy hp, hy1, smul_eq_mul, sum_const, card_univ, nsmul_eq_mul, N]
    ring
  rw [← h, ← total_moment hw hp hx xi hw1 hs ht, ← hy1]
  refine (avg_cs hy hp _).trans (mul_le_mul_of_nonneg_left ?_ (hy.nonneg _ .one))
  apply le_trans _ (single_le_sum (fun _ _ => avg_sq hw hp _) (mem_univ e))
  exact sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hle _ (hp.idem s)) (sq_nonneg _)

omit hw

lemma squeeze {x k : ℝ} (h : ∀ n : ℕ, ((n:ℝ)*x)^2 ≤ n*k) : x = 0 := by
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (max (k/x^2) 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn'
  have a := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_ne_zero hn)).mp h₁) h₂
  rw [← mul_assoc, ← sq (n:ℝ), ← mul_pow] at a
  exact a.not_ge (h n)

end Distribution

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

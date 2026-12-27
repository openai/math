module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Length

/-!
# Bounds from roots

An elementary Gauss argument in one variable. We factor completely;
a value not too close to any root then controls the coefficients.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
open BSD.Common.Hodge

variable {p : Nat.Primes}

variable {x y : Cp p} {a b : ℝ}

/-- Lower valuation bound. -/
@[expose] def V (a : ℝ) (x : Cp p) : Prop := ↑a ≤ valp p x

lemma V.mono (hx : V b x) (h : a ≤ b) : V a x :=
  (WithTop.coe_le_coe.mpr h).trans hx

@[simp] lemma V.zero : V a (0 : Cp p) := by simp [V]

lemma V.one : V 0 (1 : Cp p) := by simp [V]

lemma V.add (hx : V a x) (hy : V a y) : V a (x+y) :=
  (le_min hx hy).trans ((valp p).map_add x y)

lemma V.neg (hx : V a x) : V a (-x) := by simpa [V] using hx

lemma V.sub (hx : V a x) (hy : V a y) : V a (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma V.mul (hx : V a x) (hy : V b y) : V (a+b) (x*y) := by
  rw [V, AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add hx hy

lemma V.pow (hx : V a x) (n : ℕ) : V (a*n) (x^n) := by
  induction n with
  | zero => simpa using V.one
  | succ n ih => simpa [pow_succ, mul_add] using ih.mul hx

lemma V.flip (h : V a (x-y)) : V a (y-x) := by simpa using h.neg

lemma V.chain {z : Cp p} (h : V a (x-y)) (h' : V a (y-z)) : V a (x-z) := by
  simpa using h.add h'

lemma V.sum {α : Type*} {S : Finset α} {x : α → Cp p} (h : ∀ i ∈ S, V a (x i)) :
    V a (∑ i ∈ S, x i) := by
  exact (valModule p (Cp p) a).sum_mem h

lemma V.prod {α : Type*} {S : Finset α} {x : α → Cp p} {w : α → ℝ}
    (h : ∀ i ∈ S, V (w i) (x i)) : V (∑ i ∈ S, w i) (∏ i ∈ S, x i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using V.one
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma V.cancel (h : V a (x*y)) (hx : valp p x ≤ ↑b) : V (a-b) y := by
  rw [V, ← WithTop.add_le_add_iff_left (WithTop.coe_ne_top (a := b)),
    ← WithTop.coe_add, add_sub_cancel]
  rw [V, AddValuation.map_mul] at h
  exact h.trans (add_le_add hx le_rfl)

lemma sub_eq_left (h : valp p x < valp p y) :
    valp p (x-y) = valp p x := by
  refine le_antisymm ?_ ?_
  · by_contra! H
    exact lt_irrefl _ ((lt_min H h).trans_le (by
      simpa using (valp p).map_add (x-y) y))
  · simpa [sub_eq_add_neg, h.le] using (valp p).map_add x (-y)

lemma sub_eq_right (h : valp p y < valp p x) :
    valp p (x-y) = valp p y := by
  rw [← neg_sub y x, AddValuation.map_neg, sub_eq_left h]

lemma sub_le_left (h : valp p x ≠ valp p y) :
    valp p (x-y) ≤ valp p x := by
  rcases lt_or_gt_of_ne h with h|h
  · exact (sub_eq_left h).le
  · rw [sub_eq_right h]; exact h.le

lemma close_eq (h : valp p y < valp p (x-y)) :
    valp p x = valp p y := by
  have : valp p y < valp p (-(x-y)) := by rwa [AddValuation.map_neg]
  simpa using sub_eq_left this

lemma upper_prod {α : Type*} {S : Finset α} {x : α → Cp p} {w : α → ℝ}
    (h : ∀ i ∈ S, valp p (x i) ≤ ↑(w i)) :
    valp p (∏ i ∈ S, x i) ≤ ↑(∑ i ∈ S, w i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, WithTop.coe_add, AddValuation.map_mul]
    simp only [Finset.forall_mem_insert] at h
    exact add_le_add h.1 (ih h.2)

open Polynomial

/-- Factored form with a root list indexed by `Fin n`. -/
theorem factors (f : (Cp p)[X]) (n : ℕ) (hn : f.natDegree = n) :
    ∃ r : Fin n → Cp p,
      f = C f.leadingCoeff * ∏ i, (X - C (r i)) := by
  have h := IsAlgClosed.splits f
  have hl : n = f.roots.toList.length := by simp [← hn, h.natDegree_eq_card_roots]
  rw [hl]
  refine ⟨f.roots.toList.get, h.eq_prod_roots.trans ?_⟩
  congr 1
  let φ (x : Cp p) := X - C x
  calc
    _ = (f.roots.toList.map φ).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = _ := by
      nth_rw 1 [← List.ofFn_get f.roots.toList]
      rw [List.map_ofFn, List.prod_ofFn]
      rfl

/-- Control all coefficients from a single evaluation not too close
to any root. With signed radius `w`, a root is charged the excess
depth (or zero if shallow). -/
theorem coeff_from_eval {ι : Type*} {S : Finset ι} {r : ι → Cp p}
    {f : (Cp p)[X]} {c : Cp p}
    (hf : f = C c * ∏ i ∈ S, (X - C (r i)))
    {m w : ℝ} (hx : V w x) (he : V m (f.eval x))
    (d : ι → ℝ) (hd : ∀ i ∈ S, 0 ≤ d i ∧ valp p (x-r i) ≤ ↑(w + d i)) (j : ℕ) :
    V (m - w * j - ∑ i ∈ S, d i) (f.coeff j) := by
  classical
  induction S using Finset.induction generalizing j f m with
  | empty =>
    simp only [Finset.prod_empty, mul_one] at hf
    subst f
    cases j with
    | zero => simpa using he
    | succ => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hd
    let g := C c * ∏ i ∈ S, (X - C (r i))
    have hg : f = g * (X - C (r i)) := by
      rw [hf, Finset.prod_insert hi]; unfold g; ring
    obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp
      (hd.1.2.trans_lt (WithTop.coe_lt_top _)).ne
    have hz' : z ≤ w + d i := WithTop.coe_le_coe.mp (hz.le.trans hd.1.2)
    rw [hg, eval_mul, eval_sub, eval_X, eval_C, mul_comm] at he
    have H := ih (f := g) rfl (he.cancel hz.ge) hd.2
    rw [hg, mul_sub, coeff_sub, coeff_mul_C]
    apply V.sub
    · cases j with
      | zero => simp
      | succ j =>
        rw [coeff_mul_X]
        exact (H j).mono (by push_cast; linarith)
    have hr : V (z - d i) (r i) := by
      rw [← sub_sub_cancel x (r i)]
      exact (hx.mono (by linarith)).sub ((show V z (x-r i) from hz.le).mono (by
        linarith [hd.1.1]))
    exact ((H j).mul hr).mono (by linarith)

/-- Choose an element in any open interval of valuations,
avoiding any given finite set of specific values. -/
lemma dense (p : Nat.Primes) (h : a < b) (B : Finset (WithTop ℝ)) :
    ∃ (x : Cp p) (r : ℝ), a < r ∧ r < b ∧ valp p x = ↑r ∧ valp p x ∉ B := by
  classical
  induction B using Finset.induction generalizing a b with
  | empty =>
    obtain ⟨x,r,hx,h1,h2⟩ := valp_between p h
    exact ⟨x,r,h1,h2,hx,by simp⟩
  | @insert z B _ ih =>
    obtain ⟨t,ha,hb⟩ := exists_between h
    rcases le_total z (t : WithTop ℝ) with h|h
    · obtain ⟨x,r,h1,h2,hx,hB⟩ := ih hb
      exact ⟨x,r,ha.trans h1,h2,hx,by
        rw [Finset.mem_insert, not_or]; exact ⟨(h.trans_lt ((WithTop.coe_lt_coe.mpr h1).trans_eq hx.symm)).ne', hB⟩⟩
    · obtain ⟨x,r,h1,h2,hx,hB⟩ := ih ha
      exact ⟨x,r,h1,h2.trans hb,hx,by
        rw [Finset.mem_insert, not_or]; exact ⟨(hx.trans_lt ((WithTop.coe_lt_coe.mpr h2).trans_le h)).ne, hB⟩⟩

private lemma centers (p : Nat.Primes) (h : a < b) (n : ℕ) :
    ∃ S : Finset (Cp p), S.card = n ∧ Set.InjOn (valp p) (S : Set (Cp p)) ∧
      ∀ x ∈ S, V a x ∧ valp p x < ↑b := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨S,hS,hi,hm⟩ := ih
    obtain ⟨x,r,h1,h2,hx,hB⟩ := dense p h (S.image (valp p))
    have hne : x ∉ S := fun e => hB (Finset.mem_image_of_mem _ e)
    refine ⟨insert x S, by simp [hne,hS], ?_, (by
      rw [Finset.forall_mem_insert]; exact ⟨⟨(WithTop.coe_le_coe.mpr h1.le).trans hx.ge, hx.trans_lt (WithTop.coe_lt_coe.mpr h2)⟩, hm⟩)⟩
    intro y hy0 z hz0 he
    rcases Finset.mem_insert.mp hy0 with rfl|hy <;> rcases Finset.mem_insert.mp hz0 with rfl|hz
    · rfl
    · exact (hB (Finset.mem_image.mpr ⟨z,hz,he.symm⟩)).elim
    · exact (hB (Finset.mem_image.mpr ⟨y,hy,he⟩)).elim
    · exact hi hy hz he

/-- A finite union of target balls in depth `w`, stable at precision
`t`, testing univariate coefficients up to loss ε per degree.
Testing still works after deleting smaller balls around arbitrary
finitely many points (used to avoid critical values). -/
structure Grid (p : Nat.Primes) (w t ε : ℝ) where
  S : Finset (Cp p)
  center : ∀ c ∈ S, V w c
  test : ∀ (f : (Cp p)[X]) (m : ℝ) (B : Finset (Cp p)),
    (∀ x, (∃ c ∈ S, V t (x-c)) → (∀ y ∈ B, valp p (x-y) ≤ ↑(t+1)) →
      V m (f.eval x)) →
    ∀ j : ℕ, V (m - w*j - ε * f.natDegree) (f.coeff j)

variable {w t ε : ℝ}

lemma grid (p : Nat.Primes) (ht : w < t) (hε : 0 < ε) :
    Nonempty (Grid p w t ε) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt ((t+1-w)/(ε/2))
  have hnp : 0 < n := by
    exact_mod_cast (div_pos (by linarith : 0 < t+1-w) (half_pos hε)).trans hn
  obtain ⟨S,hS,hi,hm⟩ := centers p (lt_min ht (show w < w + ε/2 by linarith)) n
  refine ⟨⟨S,fun c hc => (hm c hc).1, ?_⟩⟩
  intro f m B H j
  obtain ⟨r,hr⟩ := factors f _ rfl
  let d (c : Cp p) i := ε/2 + if valp p c = valp p (r i) then t+1-w else 0
  have total : ∑ c ∈ S, ∑ i, d c i ≤ ∑ _c ∈ S, ε * f.natDegree := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin f.natDegree, n * ε := Finset.sum_le_sum fun i _ => by
        dsimp [d]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hS]
        have hx : ∑ c ∈ S, (if valp p c = valp p (r i) then t+1-w else 0) ≤ t+1-w := by
          by_cases he : ∃ c ∈ S, valp p c = valp p (r i)
          · obtain ⟨c,hc,h⟩ := he
            rw [Finset.sum_eq_single_of_mem c hc, _root_.ite_eq_left h]
            exact fun c' hc' ne => _root_.ite_eq_right fun he => ne (hi hc' hc (he.trans h.symm))
          · push Not at he
            rw [Finset.sum_eq_zero fun c hc => _root_.ite_eq_right (he c hc)]
            linarith
        linarith [(div_lt_iff₀ (half_pos hε)).mp hn]
      _ = _ := by simp [hS]; ring
  obtain ⟨c,hc,hd⟩ := Finset.exists_le_of_sum_le (by simpa [← hS] using hnp) total
  let F := B ∪ Finset.univ.image r
  obtain ⟨z,u,h1,h2,hz,hne⟩ := dense p (show t < t+1 by linarith)
    (F.image fun y => valp p (y-c))
  let x := z+c
  have hx : V t (x-c) := by
    simpa [x] using (show V t z from (WithTop.coe_le_coe.mpr h1.le).trans hz.ge)
  have hxc : valp p x = valp p c := close_eq
    (((hm c hc).2.trans_le (WithTop.coe_le_coe.mpr (min_le_left ..))).trans_le hx)
  have hw : V w x := (hm c hc).1.trans hxc.ge
  have hu : ∀ y ∈ F, valp p (x-y) ≤ ↑(t+1) := by
    intro y hy
    rw [show x-y = z-(y-c) by unfold x; ring]
    refine (sub_le_left ?_).trans (hz.le.trans (WithTop.coe_le_coe.mpr h2.le))
    exact fun e => hne (Finset.mem_image.mpr ⟨y,hy,e.symm⟩)
  have he := H x ⟨c,hc,hx⟩ fun y hy => hu y (Finset.mem_union_left _ hy)
  refine (coeff_from_eval hr hw he (d c) ?_ j).mono (by linarith)
  intro i hi
  dsimp [d]
  split
  · exact ⟨by linarith, (hu _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hi))).trans (WithTop.coe_le_coe.mpr (by linarith))⟩
  next h =>
    rw [add_zero]
    refine ⟨by linarith, (sub_le_left (by rwa [hxc])).trans ?_⟩
    rw [hxc]
    exact (hm c hc).2.le.trans (WithTop.coe_le_coe.mpr (by simp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA

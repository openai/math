module

public import OAI.NumberTheory.Langlands.FinLaw.Pi
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.FinLaw.Uniform
import OAI.NumberTheory.Langlands.FinLaw.Condition

/-!
# Uniform coding estimates

Two applications of second moment sampling + maximal coupling:
* predict from a smaller alphabet, still larger than the effective support;
* extract an independent coordinate predictable from another coordinate.

All couplings by permutations of finite uniform spaces (which may include
an extra padding factor).
-/

namespace OAI.NumberTheory.Langlands.EN.Predict

open Langlands FinLaw
open scoped Classical

variable {A B C D I : Type}

lemma map_apply_sum [DecidableEq B] [Fintype A] (p : FinLaw A) (f : A → B) (b : B) :
    (p.map f) b = ∑ a, if f a = b then p a else 0 := by
  rw [map_apply, prob_eq_expect, expect_univ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp

lemma min_exists [Finite A] [Nonempty A] (f : A → ℝ) : ∃ a, ∀ x, f a ≤ f x := by
  let := Fintype.ofFinite A
  simpa using Finset.exists_min_image Finset.univ f Finset.univ_nonempty

lemma matching [Finite A] [Nonempty A] [Fintype B]
    (f g : A → B) (l : B → C) (hl : ∀ a, l (f a) = l (g a)) :
    ∃ e : Equiv.Perm A,
      (∀ a, l (f a) = l (g (e a))) ∧
      ∑ b, min ((unif A).map f b) ((unif A).map g b) ≤
        1 - (unif A).prob {x | f x ≠ g (e x)} := by
  let T := {e : Equiv.Perm A // ∀ a, l (f a) = l (g (e a))}
  have : Nonempty T := ⟨1, hl⟩
  let := Fintype.ofFinite A
  let cost (e : Equiv.Perm A) (a : A) := if f a = g (e a) then (0:ℝ) else 1
  obtain ⟨⟨e, he⟩, hm⟩ := min_exists fun p : T => ∑ a, cost p.val a
  have disj (x y : A) (hx : f x ≠ g (e x)) (hy : f y ≠ g (e y)) :
      f x ≠ g (e y) := by
    intro hxy
    let e' := (Equiv.swap x y).trans e
    have h : l (f x) = l (f y) := by rw [hxy, he y]
    have he' (a) : l (f a) = l (g (e' a)) := by
      rw [Equiv.trans_apply, ← he]
      by_cases h₁ : a = x
      · rwa [h₁, Equiv.swap_apply_left]
      by_cases h₂ : a = y
      · rw [h₂, Equiv.swap_apply_right, h]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have c : cost e' x < cost e x := by
      unfold cost
      rw [ite_eq_right hx, Equiv.trans_apply, Equiv.swap_apply_left, ite_eq_left hxy]
      norm_num
    refine (hm ⟨e', he'⟩).not_gt (Finset.sum_lt_sum (fun a _ => ?_) ⟨x, Finset.mem_univ _, c⟩)
    change cost e' a ≤ cost e a
    by_cases h₁ : a = x
    · exact h₁ ▸ c.le
    unfold cost
    by_cases h₂ : a = y
    · rw [h₂, ite_eq_right hy]
      split <;> norm_num
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  refine ⟨e, he, ?_⟩
  calc
    _ ≤ ∑ b, (unif A).prob {x | f x = b ∧ f x = g (e x)} := by
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases h : ∀ x, f x = b → f x = g (e x)
      · refine min_le_of_left_le ?_
        rw [map_apply]
        exact prob_mono _ fun x hx => ⟨hx, h x hx⟩
      · push Not at h
        obtain ⟨x, rfl, hx⟩ := h
        refine min_le_of_right_le ?_
        rw [map_apply]
        conv_lhs => rw [← map_unif_equiv e, prob_map]
        refine prob_mono _ fun y hy => ?_
        change g (e y) = f x at hy
        have h : f y = g (e y) := by_contra fun h => disj x y hx h hy.symm
        exact ⟨h.trans hy, h⟩
    _ = (unif A).prob {x | f x = g (e x)} := by
      unfold prob
      rw [← expect_sum]
      refine expect_congr _ fun a _ => ?_
      rw [Finset.sum_eq_single (f a)]
      · simp [Set.indicator]
      · intro b _ hb
        simp [hb.symm]
      · simp
    _ = _ := by
      rw [show {x | f x ≠ g (e x)} = {x | f x = g (e x)}ᶜ from rfl, prob_compl]
      ring

lemma variance [Fintype I] (p : I → FinLaw A) (w : I → A → ℝ)
    {M : ℝ} (hw : ∀ i x, w i x ∈ Set.Icc 0 M) :
    (FinLaw.pi p).expect (fun f => (∑ i, (w i (f i) - (p i).expect (w i))) ^ 2) ≤
      M * ∑ i, (p i).expect (w i) := by
  let m i := (p i).expect (w i)
  let d i x := w i x - m i
  have hd i : (p i).expect (d i) = 0 := by simp [d, expect_sub, m]
  let z i j := (FinLaw.pi p).expect (fun f => d i (f i) * d j (f j))
  have off i j (ne : j ≠ i) : z i j = 0 := by
    unfold z
    have h := expect_update_pi p i (p i) (fun f => d i (f i) * d j (f j))
    rw [Function.update_eq_self] at h
    simp_rw [Function.update_self, Function.update_of_ne ne, expect_mul_const, hd,
      zero_mul, expect_const] at h
    exact h
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, z i j := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum, expect_sum]
      rfl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi (fun _ _ => off i _)]
      calc
        z i i = (p i).expect (fun x => d i x * d i x) := expect_eval_pi p i (fun x => d i x * d i x)
        _ ≤ (p i).expect (fun x => M * w i x - (2 * m i) * d i x) := by
          refine expect_mono _ fun x _ => ?_
          obtain ⟨a,b⟩ := hw i x
          unfold d
          nlinarith [sq_nonneg (m i)]
        _ = _ := by rw [expect_sub, expect_const_mul, expect_const_mul, hd, mul_zero, sub_zero]

lemma sample [Fintype I] [Nonempty A] [Finite A] [Fintype B]
    (p : I → FinLaw A) (w : B → I → A → ℝ) (s : Finset B)
    {M : ℝ} (hM : 0 ≤ M) (hw : ∀ b ∈ s, ∀ i x, w b i x ∈ Set.Icc 0 M)
    (q : FinLaw B) (r : (I → A) → FinLaw B)
    (hq : ∀ b ∈ s, ∑ i, (p i).expect (w b i) ≤ q b)
    (hr : ∀ f, ∀ b ∈ s, ∑ i, w b i (f i) ≤ r f b) :
    ∃ f, (∑ b ∈ s, ∑ i, (p i).expect (w b i)) - √(s.card * M) ≤
      ∑ b, min (q b) (r f b) := by
  let m b := ∑ i, (p i).expect (w b i)
  let d (f : I → A) b := (∑ i, w b i (f i)) - m b
  obtain ⟨f, hf⟩ := min_exists (fun g => ∑ b ∈ s, d g b ^ 2)
  have he : ∑ b ∈ s, d f b ^ 2 ≤ M := calc
    _ ≤ (FinLaw.pi p).expect (fun g => ∑ b ∈ s, d g b ^ 2) :=
      le_expect _ fun _ _ => hf _
    _ ≤ ∑ b ∈ s, M * q b := by
      rw [expect_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      unfold d m
      simp_rw [← Finset.sum_sub_distrib]
      exact (variance _ _ (hw b hb)).trans (mul_le_mul_of_nonneg_left (hq b hb) hM)
    _ ≤ M := by
      rw [← Finset.mul_sum, ← prob_finset]
      exact mul_le_of_le_one_right hM (prob_le_one ..)
  have he' : (∑ b ∈ s, |d f b|) ≤ √(s.card * M) := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun b => |d f b|)
  use f
  calc
    _ ≤ ∑ b ∈ s, (m b - |d f b|) := by
      rw [Finset.sum_sub_distrib]
      exact sub_le_sub le_rfl he'
    _ ≤ ∑ b ∈ s, min (q b) (r f b) := by
      refine Finset.sum_le_sum fun b hb => le_min
        (le_trans (sub_le_self _ (abs_nonneg _)) (hq b hb)) ?_
      unfold d
      exact le_trans (by linarith [neg_le_abs ((∑ i, w b i (f i)) - m b)]) (hr f b hb)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => le_min (q.nonneg _) ((r f).nonneg _))

variable [Finite A] [Nonempty A] [Finite B]

public lemma pack (X : A → B) (s : Finset B) (D : Type) [Finite D] [Nonempty D] :
    ∃ (R : A × D → D) (f : D → B),
      (unif (A × D)).map R = unif D ∧
      (unif (A × D)).prob {x | f (R x) ≠ X x.1} ≤
        (unif A).prob {a | X a ∉ s} + √(s.card / (Nat.card D : ℝ)) := by
  have : Nonempty B := Nonempty.map X inferInstance
  let := Fintype.ofFinite B
  let := Fintype.ofFinite D
  let q := (unif A).map X
  let w b (i : D) (x : B) := if x = b then unif D i else 0
  have hw b : ∑ i : D, q.expect (w b i) = q b := by
    have h (i : D) : q.expect (w b i) = q b * unif D i := by
      simp [w, expect_univ]
    simp_rw [h]
    rw [← Finset.mul_sum, sum_one_univ, mul_one]
  obtain ⟨f, hf⟩ := sample (fun _ : D => q) w s
    (M := (Nat.card D : ℝ)⁻¹) (by positivity)
    (by intros; unfold w; rw [unif_apply]; split <;> constructor <;> first | rfl | positivity)
    q (fun f => (unif D).map f) (fun b _ => (hw b).le)
    (fun _ _ _ => (map_apply_sum ..).symm.le)
  simp_rw [hw] at hf
  obtain ⟨e, _, h⟩ := matching (fun a : A × D => X a.1)
    (fun a => f a.2) (fun _ => ()) (fun _ => rfl)
  refine ⟨fun a => (e a).2, f, ?_, ?_⟩
  · rw [← map_map _ e Prod.snd, map_unif_equiv, map_unif_snd]
  · rw [← map_map _ Prod.fst X, ← map_map _ Prod.snd f, map_unif_fst, map_unif_snd] at h
    have ht := hf.trans h
    rw [← prob_finset, prob_map] at ht
    rw [show {a | X a ∉ s} = (X ⁻¹' (s : Set B))ᶜ from rfl, prob_compl, div_eq_mul_inv,
      show {x : A × D | f (e x).2 ≠ X x.1} = {x | X x.1 ≠ f (e x).2} from
        Set.ext fun _ => ne_comm]
    linarith

variable [Finite C] [Nonempty C]

public lemma split_bin (X : A → B) (Y : A → C) (hy : (unif A).map Y = unif C)
    {M : ℝ} (hM : 0 ≤ M) (D : Type) [Finite D] [Nonempty D] :
    let p := (unif A).map (fun a => (X a, Y a))
    ∃ (Z : A × D → D) (f : B → D),
      (unif (A × D)).map (fun x => (Y x.1, Z x)) = unif (C × D) ∧
      (unif (A × D)).prob {x | f (X x.1) ≠ Z x} ≤
        p.prob {z | M < p z} + √(Nat.card C * Nat.card D * M) := by
  intro p
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  let t b c := if p (b,c) ≤ M then p (b,c) else 0
  have t_le b c : t b c ≤ p (b,c) := by
    unfold t; split; exact le_rfl; exact p.nonneg _
  let w (z : C × D) b d := if d = z.2 then t b z.1 else 0
  have hw z b d : w z b d ∈ Set.Icc 0 M := by
    unfold w t; split_ifs
    · exact ⟨p.nonneg _, by assumption⟩
    all_goals exact ⟨le_rfl,hM⟩
  have m z b : (unif D).expect (w z b) = t b z.1 * unif D z.2 := by
    simp [w, expect_univ, mul_comm]
  have hq z : ∑ b, (unif D).expect (w z b) ≤ unif (C × D) z := by
    simp_rw [m]
    rw [← Finset.sum_mul, unif_prod, prod_apply]
    refine mul_le_mul_of_nonneg_right ?_ ((unif D).nonneg _)
    have hc : p.map Prod.snd = unif C := (map_map ..).trans hy
    rw [← hc, map_apply_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun b _ => ?_
    simpa using t_le b z.1
  let u := unif (A × D)
  let F (f : B → D) (x : A × D) := (Y x.1, f (X x.1))
  have hr f z : ∑ b, w z b (f b) ≤ u.map (F f) z := by
    let g (a : B × C) := (a.2, f a.1)
    have : p.map g = u.map (F f) :=
      (map_map ..).trans (by rw [← map_unif_fst (β := D), map_map])
    rw [← this, map_apply_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun b _ => ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun c => if g (b,c) = z then p (b,c) else 0)
      (by intros; split; exact p.nonneg _; exact le_rfl) (Finset.mem_univ z.1))
    obtain ⟨c,d⟩ := z
    simpa [w,g] using (show (if f b = d then t b c else 0) ≤
      (if f b = d then p (b,c) else 0) by split; exact t_le _ _; rfl)
  obtain ⟨f,hf⟩ := sample _ _ Finset.univ hM (fun z _ => hw z) _ _
    (fun z _ => hq z) (fun f z _ => hr f z)
  have total : ∑ z, ∑ b, (unif D).expect (w z b) = 1 - p.prob {z | M < p z} := by
    rw [Finset.sum_comm, ← prob_compl, prob_eq_expect, expect_univ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [m]
    simp [t, ← Finset.mul_sum, sum_one_univ]
  let g (x : A × D) := (Y x.1, x.2)
  have hg : u.map g = unif (C × D) := by
    unfold u
    rw [unif_prod, unif_prod]
    simpa [hy, g] using map_prod (unif A) (unif D) Y id
  obtain ⟨e,he,h⟩ := matching (F f) g Prod.fst (fun _ => rfl)
  rw [hg] at h
  rw [total, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.cast_mul] at hf
  refine ⟨fun x => (e x).2, f, ?_, ?_⟩
  · rw [show (fun x => (Y x.1, (e x).2)) = (fun x => g (e x)) from
        funext fun x => Prod.ext (he x) rfl, ← map_map, map_unif_equiv]
    exact hg
  · refine le_trans (prob_mono _ (t := {x | F f x ≠ g (e x)})
      (fun x hx h => hx (congrArg Prod.snd h))) ?_
    simp_rw [min_comm ((unif (C × D)) _)] at hf
    linarith [hf.trans h]

end OAI.NumberTheory.Langlands.EN.Predict

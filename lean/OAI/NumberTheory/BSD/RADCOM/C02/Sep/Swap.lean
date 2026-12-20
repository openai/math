module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Leads
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Opposite gain variation via paired swap

Consider a power box and its row-permuted copy: some charge is incurred
to switch from the one to the other. Bound the increase in this charge
upon lowering a chosen collection of column scores.

The trick is to tensor with the other end and compare via swapping:
the price loss in meeting scores on the swapped gadget is bounded
using root-mean-square under further partial swaps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare

open OAI.NumberTheory.HeckeWeil T QBox
open scoped Classical BigOperators

variable {J : Type} [Fintype J]

private def sign (b : Bool) : ℝ := if b then -1 else 1

private lemma orthogonal {i j : J} (h : i ≠ j) :
    (𝔼 b : J → Bool, sign (b i) * sign (b j)) = 0 := by
  let F (b : J → Bool) k := if i = k then !(b k) else b k
  have hF : Function.Involutive F := by
    intro b
    funext k
    by_cases he : i = k <;> simp [F, he]
  let v (b : J → Bool) := sign (b i) * sign (b j)
  have h' : (𝔼 b, v b) = 𝔼 b, -v b := by
    refine Fintype.expect_equiv hF.toPerm _ _ (fun b => ?_)
    change v b = -v (F b)
    cases e : b i <;> simp [v, F, sign, h, e] <;> split <;> norm_num
  rw [Finset.expect_neg_distrib] at h'
  change (𝔼 b, v b) = 0
  linarith

private lemma rms (a : J → ℝ) :
    (𝔼 b : J → Bool, (∑ i, a i * sign (b i)) ^ 2) = ∑ i, a i ^ 2 := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
  simp_rw [show ∀ j (b : J → Bool), a i * sign (b i) * (a j * sign (b j)) =
    a i * a j * (sign (b i) * sign (b j)) from fun _ _ => mul_mul_mul_comm .., ← Finset.mul_expect]
  rw [Finset.sum_eq_single i]
  · simp [hs]
  · intro j _ hj; rw [orthogonal (Ne.symm hj), mul_zero]
  · simp

omit [Fintype J] in
private abbrev shuffleFun (b : J → Bool) {X : Type} (v : (J → X) × (J → X)) :=
  ((fun j => if b j then v.2 j else v.1 j), (fun j => if b j then v.1 j else v.2 j))

private def shuffle (b : J → Bool) (X : Type) :
    Equiv.Perm ((J → X) × (J → X)) :=
  Function.Involutive.toPerm (shuffleFun b) (by intro v; ext <;> dsimp [shuffleFun] <;> split <;> rfl)

/-! ## Averaging the lesser of two score sums -/

private def paired {X : Type} (s : ℝ → X → ℝ)
    (v : (J → X) × (J → X)) (q t : ℝ) : ℝ :=
  (∑ j, s q (v.1 j)) + ∑ j, s t (v.2 j)

private lemma avg {X : Type} (s : ℝ → X → ℝ) (bit : X → ℝ)
    (hb : ∀ x, bit x = 0 ∨ bit x = 1)
    (hs : ∀ t x, s t x = s 0 x - t * bit x)
    (v : (J → X) × (J → X)) (q d : ℝ) :
    let u := q + d/2 + 1000*d^2
    paired s v u u - 0.0000625 ≤
    𝔼 b, min (paired s (shuffleFun b v) q (q+d)) (paired s (shuffleFun b v) (q+d) q) := by
  let t := q + d/2
  let a (j : J) := bit (v.1 j) - bit (v.2 j)
  let Δ (b : J → Bool) := ∑ j, a j * sign (b j)
  have key (b : J → Bool) (k : ℝ) :
      paired s (shuffleFun b v) (t-k) (t+k) = paired s v t t + k * Δ b := by
    unfold paired Δ
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hs, hs (t+k), hs t, hs t (v.2 j)]
    cases e : b j <;> simp [e, sign, a] <;> ring
  intro u
  refine le_trans (b := 𝔼 b, ((paired s v t t - 1000*d^2 * (Δ b)^2) - 0.0000625))
    ?_ (Finset.expect_le_expect (fun b _ => ?_))
  · unfold Δ
    rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect, rms,
      Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty,
      sub_le_sub_iff_right]
    unfold paired
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [hs, hs u (v.2 j), hs t, hs t (v.2 j)]
    have h : a j ^ 2 ≤ bit (v.1 j) + bit (v.2 j) := by
      unfold a
      rcases hb (v.1 j) with h|h <;> rcases hb (v.2 j) with g|g <;> norm_num [h,g]
    unfold u t
    linear_combination 1000*d^2*h
  · have e := key b (d/2)
    have e' := key b (-(d/2))
    rw [show t - d/2 = q by unfold t; ring, show t + d/2 = q+d by unfold t; ring] at e
    rw [show t + -(d/2) = q by unfold t; ring, show t - -(d/2) = q+d by unfold t; ring] at e'
    rw [e, e']
    apply le_min
    · linear_combination 1000 * sq_nonneg (d * Δ b + 1/4000)
    · linear_combination 1000 * sq_nonneg (d * Δ b - 1/4000)

variable {A E : Type}

/-- Bare u; tail v. -/
@[instance_reducible] def trail (u v : QBox A E) (t : ℝ) : QBox A E :=
  u.concat (v.shift (-t))

variable (u v : QBox A E)

lemma trail_zero : trail u v 0 = u.concat v := by simp [trail]

private def bit : u.C ⊕ v.C → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

private lemma score_trail (t : ℝ) (x : u.C ⊕ v.C) :
    (trail u v t).s x = (trail u v 0).s x - t * bit u v x := by
  cases x <;> simp [trail, concat, shift, bit, sub_eq_add_neg]

private abbrev couple (J : Type) [Fintype J] (q t : ℝ) :=
  ((trail u v q).power J).prod ((trail u v t).power J)

private lemma shuffle_iso (s : (couple u v J 0 0).C → ℝ) (b : J → Bool) :
    ((couple u v J 0 0).rescore (s ∘ shuffleFun b)).Iso
      ((couple u v J 0 0).rescore s) (shuffle b A) (shuffle b E) := by
  refine ⟨shuffle b _, fun _ => rfl, fun c a i => ?_⟩
  dsimp [couple, rescore, power, prod, shuffle, shuffleFun]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split <;> first | rfl | exact mul_comm ..

variable (f : Fare) [Price.ScoreRules] [WidthAPI] [VolAPI]
variable [Finite A] [Finite E] [Nonempty A] [Nonempty J]

omit [WidthAPI] in
private lemma w_jensen {B : Type} [Fintype B] [Nonempty B] {x : QBox A E}
    (hx : x.Full) (s : B → x.C → ℝ) (h : ∀ c, x.s c ≤ 𝔼 b, s b c)
    {r : ℝ} (hr : ∀ b, f.w (x.rescore (s b)) = r) :
    f.w x ≤ r := by
  have hsum : (∑ _ : B, (Fintype.card B : ℝ)⁻¹) = 1 := by simp
  have hj := (f.w_convex hx).map_sum_le (p := s) (by intros; positivity)
    hsum (by simp)
  simp_rw [hr, smul_eq_mul, ← Finset.sum_mul, hsum, one_mul] at hj
  refine le_trans (f.w_mono hx (x.rescore_mono (s := x.s) ?_)) hj
  intro c
  simpa [Finset.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum] using h c

lemma gain_intermediate {x y z : QBox A E}
    (hz : z.Full) (hx : z ≤ x) (hy : z ≤ y) :
    f.gain x y ≤ f.w y - f.w z + 2 * f.h := by
  have h := f.gain_triangle (hz.mono hx) hz y
  have h1 := f.w_tag_le (hz.mono hx) z
  have h2 := f.w_tag_le hz y
  have h3 := f.w_mono ((hz.mono hx).concat z) (concat_le le_rfl hx)
  have h4 := f.w_mono (hz.concat y) (concat_le hy le_rfl)
  unfold gain at *
  linarith

/-- Gain against a permuted copy is bounded via a paired tensor. -/
private lemma gain_swap (p : A ≃ A) {x y : QBox A E} (hx : x.Full) (hy : y.Full) :
    f.gain y (y.perm p) ≤ f.gain x (x.perm p) + 2 * f.gain (x.prod y) (y.prod x) := by
  rw [← f.gain_prod hy _ hx]
  refine (f.gain_triangle (hy.prod hx) (hx.prod hy) _).trans ?_
  rw [f.gain_iso (iso_prod_flip y x) (iso_prod_flip x y)]
  have hg : f.gain ((x.perm p).prod y) ((y.perm p).prod x) =
      f.gain (x.prod y) (y.prod x) :=
    f.gain_perm (x.prod y) (y.prod x) (p.prodCongr (.refl _))
  have h := f.gain_triangle (hx.prod hy) ((hx.perm p).prod hy) ((y.perm p).prod x)
  rw [gain_prod _ hx _ hy, hg] at h
  linarith

def costAt (f : Fare) (u v : QBox A E) (J : Type) [Fintype J] (p : A ≃ A)
    (t : ℝ) : ℝ :=
  let z := trail u v t
  f.gain (z.power J) ((z.perm p).power J)

/-- Quadratic-step comparison before taking subgradients. -/
lemma step_raw (hu : u.Full) (p : A ≃ A) (q d : ℝ) :
    let m := (Fintype.card J : ℝ)
    let V := fun t => f.w (trail u v t)
    f.costAt u v J p (q+d) ≤ f.costAt u v J p q + 4 * f.h + 0.000125 +
      2 * m * (V q + V (q+d) - 2 * V (q + d/2 + 1000*d^2)) := by
  intro m V
  let t := q + d/2 + 1000*d^2
  let c := couple u v J
  have hf (i) : (trail u v i).Full := hu.concat _
  have hc (i j) : (c i j).Full := ((hf i).power _).prod ((hf j).power _)
  have hw (i j) : f.w (c i j) = m * (V i + V j) := by
    unfold c couple
    rw [w_prod _ ((hf i).power _) ((hf j).power _),
      w_power _ (hf _), w_power _ (hf _), ← mul_add]
  let s : (c 0 0).C → ℝ := fun i => min ((c q (q+d)).s i) ((c (q+d) q).s i)
  let z := (c 0 0).rescore s
  have h1 : f.w ((c t t).shift (-0.0000625)) ≤ f.w z := by
    refine f.w_jensen ((hc t t).shift _) (fun b : J → Bool => s ∘ shuffleFun b) ?_
      (fun b => f.w_iso (shuffle_iso u v s b))
    intro k
    exact avg (X := u.C ⊕ v.C) (fun a => (trail u v a).s) (bit u v)
      (by rintro (_|_) <;> simp [bit]) (score_trail u v) k q d
  rw [w_shift _ (hc t t), hw] at h1
  have hl : z ≤ c q (q+d) :=
    (c q (q+d)).rescore_mono (s := s) (t := (c q (q+d)).s) (fun i => min_le_left ..)
  have hr : z ≤ c (q+d) q :=
    (c (q+d) q).rescore_mono (s := s) (t := (c (q+d) q).s) (fun i => min_le_right ..)
  have h2 := f.gain_intermediate ((hc 0 0).rescore s) hl hr
  rw [hw] at h2
  have h3 : f.costAt u v J p (q+d) ≤ f.costAt u v J p q +
      2 * f.gain (c q (q+d)) (c (q+d) q) :=
    f.gain_swap ((Equiv.refl J).arrowCongr p) ((hf q).power J) ((hf (q+d)).power J)
  linear_combination h3 + 2*h2 + 2*h1

omit [Price.ScoreRules] [WidthAPI] [Nonempty A] in
lemma trail_convex (hu : u.Full) :
    ConvexOn ℝ Set.univ (fun t => f.w (trail u v t)) := by
  refine ⟨convex_univ, ?_⟩
  intro q _ t _ a b ha hb h
  have he : a • ((trail u v q).s : u.C ⊕ v.C → ℝ) + b • (trail u v t).s =
      (trail u v (a • q + b • t)).s := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [score_trail, score_trail u v t, score_trail u v (a*q+b*t)]
    linear_combination ((trail u v 0).s i) * h
  have hw := (f.w_convex (x := trail u v 0) (hu.concat _)).2
    (Set.mem_univ (trail u v q).s) (Set.mem_univ (trail u v t).s) ha hb h
  rw [he] at hw
  exact hw

omit [WidthAPI] in
lemma trail_anti (hu : u.Full) :
    Antitone (fun t => f.w (trail u v t)) :=
  fun _ _ h => f.w_mono (hu.concat _)
    (concat_mono le_rfl (shift_mono le_rfl (neg_le_neg h)))

omit [WidthAPI] in
lemma bound_bare (hu : u.Full) (p : A ≃ A) (q : ℝ) :
    f.gain (u.power J) ((u.perm p).power J) ≤ f.costAt u v J p q +
      Fintype.card J * (f.w (trail u v q) - f.w u) := by
  let w := trail u v q
  have hw : w.Full := hu.concat _
  change _ ≤ f.gain (w.power J) ((w.perm p).power J) + Fintype.card J * (f.w w - _)
  have h1 : u.power J ≤ w.power J :=
    le_of_columns fun c => (w.power J).column (fun j => .inl (c j))
  have h2 : (u.perm p).power J ≤ (w.perm p).power J :=
    le_of_columns fun c => ((w.perm p).power J).column (fun j => .inl (c j))
  have h := f.w_mono ((hu.power J).tag _) (tag_mono h1 h2)
  rw [gain, gain, w_power _ hu, w_power _ hw]
  linear_combination h

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare

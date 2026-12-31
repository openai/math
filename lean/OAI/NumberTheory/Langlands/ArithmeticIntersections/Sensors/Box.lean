module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Z
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Averaging cells with exact squared scales

Only countably many translations are needed (the given separation shift
and powers at the places). Use boxes going in their negative directions:
then all real positions exponentiate to reciprocal integers. This fits
exactly with the multiplicities in the tensor product of sensor outputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open scoped BigOperators
open Finset Filter

/-- A finite box, uniformly averaged; repetitions allowed. -/
structure Box (G : Type) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  x : I → G

attribute [instance] Box.finite Box.nonempty

namespace Box
variable {G : Type} [AddCommGroup G]

/-- Near invariance under translation by g, measured against bounded tests. -/
def Stable (B : Box G) (g : G) (ε : ℝ) : Prop :=
  ∀ (C : ℝ) (f : G → ℝ), (∀ x, f x ∈ Set.Icc 0 C) →
    𝔼 i, (f (B.x i) - f (B.x i + g)) ≤ ε * C

abbrev conv (B D : Box G) : Box G where
  I := B.I × D.I
  x i := B.x i.1 + D.x i.2

lemma Stable.left {B D : Box G} {g : G} {ε : ℝ} (h : B.Stable g ε) :
    (B.conv D).Stable g ε := by
  intro C f hf
  simp only [conv]
  rw [← univ_product_univ, expect_product, expect_comm]
  refine expect_le univ_nonempty (fun j _ => ?_)
  simpa only [add_right_comm _ g] using h C (fun x => f (x + D.x j)) (fun _ => hf _)

lemma Stable.right {B D : Box G} {g : G} {ε : ℝ} (h : D.Stable g ε) :
    (B.conv D).Stable g ε := by
  intro C f hf
  simp only [conv]
  rw [← univ_product_univ, expect_product]
  refine expect_le univ_nonempty (fun i _ => ?_)
  simpa only [add_assoc] using h C (fun x => f (B.x i + x)) (fun _ => hf _)


abbrev line (g : G) (n : ℕ) : Box G where
  I := Fin (n+1)
  x i := -((i.val + 1) • g)

lemma line_stable (g : G) (n : ℕ) : (line g n).Stable g (1 / (n+1 : ℝ)) := by
  intro C f hf
  let a (i : ℕ) := f (-(i • g))
  calc
    _ = 𝔼 i : Fin (n+1), (a (i.val+1) - a i.val) := by
      apply expect_congr rfl
      intro i _
      simp [a, add_smul, add_right_comm]
    _ = (a (n+1) - a 0) / (n+1) := by
      rw [expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range (fun i => a (i+1)-a i), sum_range_sub]
      simp
    _ ≤ C / (n+1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (hf _).1 |>.trans (hf _).2) (by positivity)
    _ = _ := by ring

lemma stable_box (S : AddSubmonoid G) (n : ℕ) (s : Finset G) (hs : ∀ g ∈ s, -g ∈ S) :
    ∃ B : Box G, (∀ i, B.x i ∈ S) ∧ ∀ g ∈ s, B.Stable g (1 / (n+1 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{ I := Unit, x := fun _ => 0 }, fun _ => S.zero_mem, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨B,hb,h⟩ := ih (fun _ hg => hs _ (mem_insert_of_mem hg))
    refine ⟨B.conv (line g n), fun i => S.add_mem (hb _) ?_, fun g' hg' => ?_⟩
    · change -(_ • g) ∈ S
      rw [← smul_neg]
      exact S.nsmul_mem (hs _ (mem_insert_self ..)) _
    · rcases mem_insert.mp hg' with rfl|h'
      · exact (line_stable _ _).right
      · exact (h _ h').left

abbrev shift (B : Box G) (z : G) : Box G := { B with x := fun i => z+B.x i }

lemma Stable.shift {B : Box G} {g : G} {ε : ℝ} (h : B.Stable g ε) (z : G) :
    (B.shift z).Stable g ε := by
  intro C f hf
  simpa only [Box.shift, add_assoc] using h C (fun x => f (z+x)) (fun _ => hf _)

end Box

open _root_.NumberField
variable {F : Type} [Field F] [NumberField F]

structure Box.Frame (F : Type) [Field F] [NumberField F] extends Box (Z F) where
  b : ℝ
  mult : I → ℕ
  scale : ∀ i, mult i * Real.exp (b+(x i).1)^2 = 1 / (Fintype.card I : ℝ)

namespace Box

def inverse (F : Type) [Field F] [NumberField F] : AddSubmonoid (Z F) where
  carrier := {z | ∃ n : ℕ, n * Real.exp z.1 = 1}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m*n, ?_⟩
    rw [Nat.cast_mul, Prod.fst_add, Real.exp_add, mul_mul_mul_comm, hm, hn, one_mul]

lemma frame_exists (n : ℕ) (s : Finset (Z F)) (hs : ∀ g ∈ s, -g ∈ inverse F) :
    ∃ B : Frame F, (∀ i, n ≤ (B.x i).1) ∧ ∀ g ∈ s, B.toBox.Stable g (1 / (n+1 : ℝ)) := by
  obtain ⟨B, hb, h⟩ := stable_box _ n s hs
  change ∀ i, ∃ m : ℕ, m * Real.exp (B.x i).1 = 1 at hb
  choose m hm using hb
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => (B.x i).1) univ_nonempty
  let a : Z F := (n-(B.x i).1,0)
  let N := Fintype.card B.I
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have he j : ↑(N * m j ^ 2) * Real.exp (-a.1-Real.log N+(a.1+(B.x j).1))^2 =
      (1 : ℝ) / N := by
    rw [Nat.cast_mul, Nat.cast_pow, show -a.1-_+(a.1+_) = (B.x j).1-Real.log N by ring,
      Real.exp_sub, Real.exp_log hN]
    field_simp
    nlinarith [hm j, sq_nonneg ((m j : ℝ) * Real.exp (B.x j).1)]
  refine ⟨⟨B.shift a, -a.1-Real.log N, fun j => N*m j^2, he⟩,
    fun j => ?_, fun g hg => (h g hg).shift a⟩
  change n ≤ n-(B.x i).1 + (B.x j).1
  linarith [hi j (mem_univ _)]

end Box

/-- Frames for aggregate states. Positions tend to infinity (first coordinate),
and boxes are near-invariant for any fixed required translation, eventually. -/
structure Frames (γ : Additive (PicZero F)) where
  B : ℕ → Box.Frame F
  grows : ∀ n i, n ≤ ((B n).x i).1
  sep : ∀ᶠ n in atTop, (B n).toBox.Stable (0,γ) (1 / (n+1 : ℝ))
  power (w : FinPlace F) (a : ℕ) :
    ∀ᶠ n in atTop, (B n).toBox.Stable (a • Δ w) (1 / (n+1 : ℝ))

lemma frames_nonempty (γ : Additive (PicZero F)) : Nonempty (Frames γ) := by
  classical
  let t : Option (FinPlace F × ℕ) → Z F
    | none => (0,γ)
    | some (w,a) => a • Δ w
  have ht u : -(t u) ∈ Box.inverse F := by
    match u with
    | none => exact ⟨1, by simp [t]⟩
    | some (w,a) =>
      show -(a • Δ w) ∈ _
      rw [← smul_neg]
      apply AddSubmonoid.nsmul_mem
      have hw : (0 : ℝ) < w.q := by exact_mod_cast w.q_pos
      exact ⟨w.q, by rw [Prod.fst_neg, Δ, Real.exp_neg, Real.exp_log hw, mul_inv_cancel₀ hw.ne']⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat (Option (FinPlace F × ℕ))
  choose B hg h using fun n => Box.frame_exists n ((range n).image (t ∘ p)) (by
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact ht _)
  have he u : ∀ᶠ n in atTop, (B n).toBox.Stable (t u) (1 / (n+1 : ℝ)) := by
    obtain ⟨i,rfl⟩ := hp u
    filter_upwards [eventually_gt_atTop i] with n hn
    exact h n _ (mem_image.mpr ⟨i,mem_range.mpr hn,rfl⟩)
  exact ⟨⟨B,hg,he none,fun w a => he (some (w,a))⟩⟩


namespace Box
variable {G : Type} [AddCommGroup G]

lemma Stable.abs {B : Box G} {g : G} {ε : ℝ} (h : B.Stable g ε)
    {C : ℝ} {f : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 C) :
    |(𝔼 i, f (B.x i)) - 𝔼 i, f (B.x i + g)| ≤ ε * C := by
  rw [abs_sub_le_iff]
  refine ⟨by rw [← expect_sub_distrib]; exact h _ _ hf, ?_⟩
  have := h C (fun x => C - f x) fun x =>
    ⟨sub_nonneg.mpr (hf x).2, sub_le_self _ (hf x).1⟩
  simp only [expect_sub_distrib] at this
  linarith

namespace Frame

variable (B : Frame F)

def factor (i : B.I) : ℝ := Real.exp (B.b+(B.x i).1)

lemma factor_pos (i : B.I) : 0 < B.factor i := Real.exp_pos _

abbrev Copies := Σ i : B.I, Fin (B.mult i)

lemma mean (f : B.I → ℝ) :
    ∑ j : B.Copies, B.factor j.1 ^ 2 * f j.1 = 𝔼 i, f i := by
  simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← mul_assoc, factor, B.scale]
  rw [←mul_sum, one_div, expect_eq_sum_div_card, card_univ, div_eq_mul_inv, mul_comm]

end Frame

end Box

lemma Frames.eventually {γ : Additive (PicZero F)} (X : Frames γ)
    {p : Z F → Prop} (hp : ∀ᶠ z in comap Prod.fst atTop, p z) (z : Z F) :
    ∀ᶠ n in atTop, ∀ i, p (z+(X.B n).x i) := by
  obtain ⟨s,hs,h⟩ := hp
  obtain ⟨a,ha⟩ := mem_atTop_sets.mp hs
  obtain ⟨m,hm⟩ := exists_nat_gt (a-z.1)
  filter_upwards [eventually_ge_atTop m] with n hn i
  apply h
  apply ha
  rw [Prod.fst_add]
  linarith [X.grows n i, show (m : ℝ) ≤ n by exact_mod_cast hn]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

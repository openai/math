module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Grid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Edge
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Raw vertical thresholds

At infinity use degree cap; elsewhere ordinary jets. `sprig` is an
auxiliary inner cut; literal upper sets use its left regularization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Edge MPoly MvPolynomial

variable {μ : Type} {u : Ultrafilter ℕ}
variable {n : ℕ} {f : Poly μ} {l a : μ → ℝ} {i : μ} {t : ℝ}

lemma rectAt.degree (hf : rectAt n l a f) (hn : f ≠ 0) (i : μ) :
    (f.degreeOf i : ℝ) < n.factorial * a i := by
  obtain ⟨e, he, eq⟩ := Finset.exists_mem_eq_sup f.support (by simpa using hn)
    (fun e => e i)
  rw [degreeOf_eq_sup, eq]
  exact (hf e he i).2

lemma degree_linear (i : μ) (x : K) : degreeOf i (X i - C x) = 1 := by
  rw [sub_eq_add_neg, ← map_neg, degreeOf_add_eq_of_degreeOf_lt, degreeOf_X_self]
  simp

lemma linear_ne (i : μ) (x : K) : X i - C x ≠ 0 := by
  intro h
  have := degree_linear i x
  simp [h] at this

lemma linear_pow_le {x : K} {k : ℕ} (hd : (X i - C x)^k ∣ f) (hn : f ≠ 0) :
    k ≤ degreeOf i f := by
  obtain ⟨g, rfl⟩ := hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    degreeOf_pow_eq _ _ _ (linear_ne i x), degree_linear, mul_one]
  exact Nat.le_add_right ..

lemma rect_empty (ha : a i ≤ 0) : rect u l a = ⊥ := by
  apply bot_unique
  intro f
  induction f using Germ.inductionOn
  intro hf
  refine Germ.coe_eq.mpr ((mem_rect.mp hf).mono fun n hn => ?_)
  by_contra h
  exact not_le_of_gt (hn.degree h i) ((mul_nonpos_of_nonneg_of_nonpos
    (fac_pos _).le ha).trans (Nat.cast_nonneg _))

lemma rect_jet_high (hu : (u : Filter ℕ) ≤ atTop) {x : K} (ha : a i < t) :
    rect u l a ⊓ jet u i x t = ⊥ := by
  apply bot_unique
  intro f
  induction f using Germ.inductionOn
  rintro ⟨hf,hg⟩
  have ht : ∀ᶠ n : ℕ in u, n.factorial * a i + 1 ≤ n.factorial * t := by
    filter_upwards [(fac_grows.mono_left hu).eventually
      (eventually_ge_atTop (1 / (t - a i)))] with n hn
    linarith [(div_le_iff₀ (sub_pos.mpr ha)).mp hn]
  refine Germ.coe_eq.mpr ((((mem_rect.mp hf).and (mem_jet.mp hg)).and ht).mono ?_)
  rintro n ⟨⟨hr,hj⟩,hw⟩
  by_contra h
  have bad := (Nat.cast_le (α := ℝ)).mpr (linear_pow_le hj h)
  linarith [hr.degree h i, Nat.lt_floor_add_one ((n.factorial : ℝ)*t)]

open Classical in
def shorten (a : μ → ℝ) (i : μ) (t : ℝ) : μ → ℝ :=
  fun j => if j = i then a i - t else a j

lemma shorten_here : shorten a i t i = a i - t := ite_eq_left rfl
lemma shorten_other {j} (h : j ≠ i) : shorten a i t j = a j := ite_eq_right h


lemma shorten_anti : Antitone (shorten a i) := by
  intro s t h j
  by_cases h' : j = i
  · rw [h', shorten_here, shorten_here]
    exact sub_le_sub_left h _
  · rw [shorten_other h', shorten_other h']

lemma shorten_zero (a : μ → ℝ) (i : μ) : shorten a i 0 = a := by
  funext j
  by_cases h : j = i
  · rw [h, shorten_here, sub_zero]
  · exact shorten_other h

def sprig (u : Ultrafilter ℕ) (a : μ → ℝ) (i : μ) (x : Option K) (t : ℝ) : Word μ u :=
  match x with
  | none => rect u 0 (shorten a i t)
  | some x => jet u i x t

variable {x : Option K}

lemma tame_sprig : Tame (sprig u a i x t) := by
  cases x
  · exact tame_rect
  · exact tame_jet

lemma sprig_anti : Antitone (sprig u a i x) := by
  intro s t h
  cases x
  · exact rect_mono le_rfl (shorten_anti h)
  · exact jet_anti h

lemma sprig_low (h : t ≤ 0) : rect u 0 a ≤ sprig u a i x t := by
  apply le_trans _ (sprig_anti h)
  cases x
  · simp only [sprig, shorten_zero, le_refl]
  · rw [sprig, jet_nonpos le_rfl]
    exact le_top

lemma sprig_high (hu : (u : Filter ℕ) ≤ atTop) (ha : a i < t) :
    rect u 0 a ⊓ sprig u a i x t = ⊥ := by
  cases x
  · rw [sprig, rect_empty (i := i) (a := shorten a i t), inf_bot_eq]
    rw [shorten_here]; exact sub_nonpos.mpr ha.le
  · exact rect_jet_high hu ha


lemma tame_close {d : ℝ → Word μ u} (h : Antitone d) (ht : ∀ s, Tame (d s)) (t : ℝ) :
    Tame (close d t) := by
  rw [close_tick h]
  exact tame_iInf_nat (fun _ => ht _)

lemma tame_close_sprig : Tame (close (sprig u a i x) t) :=
  tame_close sprig_anti (fun _ => tame_sprig) _

lemma close_sprig_low (h : t ≤ 0) : rect u 0 a ≤ close (sprig u a i x) t :=
  le_close_iff.mpr fun _ hs => sprig_low (hs.le.trans h)

lemma close_sprig_high (hu : (u : Filter ℕ) ≤ atTop) (ha : a i < t) :
    rect u 0 a ⊓ close (sprig u a i x) t = ⊥ := by
  obtain ⟨s,h₁,h₂⟩ := exists_between ha
  exact bot_unique ((inf_le_inf_left _ (close_le _ h₂)).trans (sprig_high hu h₁).le)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Reading
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Histogram
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Paper.Cone

/-!
# Polynomial-rank construction supplying arbitrary scalars

A weighted coefficient-sum gauge satisfies weak rank laws. To make
it multiplicative on tensor products we use a common eigenvector in
the cone defined by those laws (`find_full`). To upgrade to
composition monotonicity we first take a loss by the support size,
then use tensor powers (whose support grows only polynomially).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac
namespace Paper
open Blot

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}

@[instance_reducible] def repeats (X : C) : ℕ → C
  | 0 => tUnit C
  | n + 1 => repeats X n ⊗ₒ X

def repeatHom (f : Hom X Y) : (n : ℕ) → Hom (repeats X n) (repeats Y n)
  | 0 => seed C
  | n + 1 => ten (repeatHom f n) f

lemma repeat_seq (f : Hom X Y) (g : Hom Y Z) (n) :
    repeatHom (seq f g) n = seq (repeatHom f n) (repeatHom g n) := by
  induction n with
  | zero => exact (id_seq (seed C)).symm
  | succ n ih => rw [repeatHom, repeatHom, repeatHom, ih, interchange]

lemma sparse (f : Hom X Y) (n) :
    (((repeatHom f n).support.card : ℕ) : ℝ) ≤
      ((n : ℝ) + 1) ^ Fintype.card (↥f.support) := by
  let x : ↥f.support → Deg := Subtype.val
  have sub (n) (d) (h : d ∈ (repeatHom f n).support) :
      ∃ a : Histogram (↥f.support) n, a.eval x = d := by
    induction n generalizing d with
    | zero =>
      refine ⟨.nil, ?_⟩
      rw [Histogram.eval_nil]
      by_contra ne
      simp [repeatHom, seed, old, Finsupp.mem_support_iff, ne] at h
    | succ n ih =>
      rw [repeatHom, ten] at h
      obtain ⟨b, hb, c, hc, rfl⟩ := support_ink _ h
      obtain ⟨a, rfl⟩ := ih b hb
      exact ⟨a.push ⟨c, hc⟩, Histogram.eval_push ..⟩
  have l : (repeatHom f n).support ⊆
      Finset.univ.image (fun a : Histogram (↥f.support) n => a.eval x) := by
    intro d h
    simpa using sub n d h
  have s := (Finset.card_le_card l).trans Finset.card_image_le
  rw [Finset.card_univ] at s
  exact_mod_cast s.trans Histogram.count

namespace Full

variable {r : Rank C} {q : ∀ {X Y : C}, Hom X Y → ℝ} (t : Full r q)
include t

lemma power (f : Hom X Y) (n) : q (repeatHom f n) = q f ^ n := by
  induction n with
  | zero => rw [repeatHom, t.unit, pow_zero]
  | succ n ih => rw [repeatHom, t.mul, ih, pow_succ]

lemma loss (f : Hom X Y) (L : Hom X Y → Hom Z W)
    (add : ∀ f g, L (f + g) = L f + L g) (c : ℝ)
    (b : ∀ a d, q (L (shift d (old a))) ≤ c) :
    q (L f) ≤ f.support.card * c := by
  refine (t.expand f L add).trans ?_
  have eq : ∑ _ ∈ f.support, c = f.support.card * c := by simp
  rw [←eq]
  exact Finset.sum_le_sum fun _ _ => b _ _

lemma seq_left (f : Hom X Y) (g : Hom Y Z) :
    q (seq f g) ≤ q f := by
  apply amplify (Fintype.card (↥g.support)) (t.nn f)
  intro n _
  rw [←t.power, ←t.power, repeat_seq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sparse g n) (t.nn _))
  refine t.loss _ (seq _) (seq_add _) _ ?_
  intro a d
  rw [seq_shift, t.scale]
  exact (mul_le_of_le_one_left (t.nn _) d.2.2).trans (t.post ..)

lemma seq_right (f : Hom X Y) (g : Hom Y Z) :
    q (seq f g) ≤ q g := by
  apply amplify (Fintype.card (↥f.support)) (t.nn g)
  intro n _
  rw [←t.power, ←t.power, repeat_seq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sparse f n) (t.nn _))
  refine t.loss _ (fun i => seq i _) (fun _ _ => add_seq ..) _ ?_
  intro a d
  rw [shift_seq, t.scale]
  exact (mul_le_of_le_one_left (t.nn _) d.2.2).trans (t.pre ..)

def rank : Rank (poly C) where
  val f := ⟨q f, t.nn f⟩
  zero X Y := Subtype.ext (t.zero X Y)
  seq_left f g := t.seq_left f g
  seq_right f g := t.seq_right f g
  block f g := Subtype.ext (t.block_val f g)
  unit := Subtype.ext t.unit
  mul f g := Subtype.ext (t.mul f g)

lemma keeps : r.Keeps t.rank (embed C) := fun _ _ f => Subtype.ext (t.old_eq t.unit f)

end Full

def deg (a : unitInterval) (h : a ≠ 0) : Deg :=
  ⟨a, lt_of_le_of_ne a.2.1 (fun e => h (Subtype.ext e.symm)), a.2.2⟩

def coin (C : Ac.{0}) [Tensor C] (a : unitInterval) : Hom (tUnit C) (tUnit C) :=
  if h : a ≠ 0 then Finsupp.single (deg a h) (aid _) else 0

lemma coin_mul (a b) : coin C (a * b) = seq (coin C a) (coin C b) := by
  by_cases ha : a = 0
  · simp [ha, coin]
  by_cases hb : b = 0
  · simp [hb, coin]
  have hn : a * b ≠ 0 := fun e =>
    (mul_pos (deg a ha).2.1 (deg b hb).2.1).ne' (congrArg Subtype.val e)
  rw [coin, dite_eq_left hn, coin, dite_eq_left ha, coin, dite_eq_left hb, single_seq_single, Mor.seq_aid]
  rfl

def stock {r : Rank C} {q : ∀ {X Y : C}, Hom X Y → ℝ} (t : Full r q) :
    Stock t.rank where
  coin := coin C
  zero := by
    change coin C 0 = 0
    simp [coin]
  one := by
    change coin C 1 = seed C
    rw [coin, dite_eq_left (fun h => one_ne_zero (α := ℝ) (congrArg Subtype.val h))]
    rfl
  mul a b := by rw [mul_comm a b]; exact coin_mul b a
  value a := by
    change q (coin C a) = _
    by_cases ha : a = 0
    · simp [ha, coin, t.zero]
    rw [coin, dite_eq_left ha, ←shift_old, t.scale]
    exact (congrArg ((a : ℝ)* ·) t.unit).trans (mul_one _)

end Paper

public theorem provision : Provision := by
  intro C _ r
  obtain ⟨_, t⟩ := Paper.find_full r
  exact ⟨_, inferInstance, t.rank, _, t.keeps, ⟨Paper.stock t⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

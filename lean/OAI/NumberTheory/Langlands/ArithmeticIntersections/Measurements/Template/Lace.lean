module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.BlockPad

/-!
# Ink samples before stretching

Transmit frame pads starting with families of samples indexed jointly by
the coarse ink index and the scale index of the packet code.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter Reel

variable {p : ℕ} [Fact p.Prime] {s : Scale}

abbrev Lace (c : Code p s) (X Y : Block) :=
  ∀ (i : s.ι), Seat i → Cell c.J i → Ink X Y (QpBar p)

namespace Lace

variable {c : Code p s} {X Y Z : Block}

/-- Encodable ink samples. -/
structure Fast (F : Lace c X Y) (d : ℕ) : Prop where
  fixed : ∀ᶠ E in stages p, ∀ᶠ n in atTop, ∀ i k t y x, F i k t n y x ∈ E
  band (n i k y x) : (fun t => F i k t n y x) ∈ (c.grid k).band (d * n)

variable {F : Lace c X Y} {d : ℕ}

def snap (F : Lace c X Y) (M : Ink X Y (QpBar p)) : Lace c X Y :=
  fun i k t => F i k t - (F i k none - M)

lemma Fast.snap (h : F.Fast d) {M : Ink X Y (QpBar p)} (m : M.Fixed) :
    (F.snap M).Fast d where
  fixed := by
    filter_upwards [h.fixed, m] with E e g
    filter_upwards [e, g] with n e g i k t y x
    exact E.sub_mem (e ..) (E.sub_mem (e ..) (g ..))
  band n i k y x := sub_mem (h.band n i k y x) ((c.grid k).const ..)

lemma Fast.pre (h : F.Fast d) {M : Ink Z X (QpBar p)} (m : M.Fixed) :
    Fast (fun i k t => M.seq (F i k t)) d where
  fixed := by
    filter_upwards [h.fixed, m] with E e g
    filter_upwards [e, g] with n e g i k t y x
    simp only [Ink.seq, Matrix.mul_apply]
    exact sum_mem fun _ _ => E.mul_mem (e ..) (g ..)
  band n i k y x := by
    simp only [Ink.seq, Matrix.mul_apply, mul_comm _ (M n _ x)]
    have v : (∑ z, M n z x • (fun t => F i k t n y z)) ∈ (c.grid k).band (d * n) :=
      sum_mem fun _ _ => Submodule.smul_mem _ _ (h.band ..)
    convert v using 1
    ext
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma Fast.shear (h : F.Fast d) :
    Fast (fun i k t => (Twist.shear (F i k t)).hom) d where
  fixed := by
    have x : (Ink.id (S := QpBar p) X).Fixed := .id
    have y : (Ink.id (S := QpBar p) Y).Fixed := .id
    filter_upwards [h.fixed, x, y] with E e x y
    filter_upwards [e, x, y] with n e x y i k t
    rintro (_ | _) (_ | _)
    · exact x ..
    · exact E.zero_mem
    · exact e ..
    · exact y ..
  band n i k := by
    rintro (y | y) (x | x)
    · exact (c.grid k).const _ (Ink.id X n y x)
    · exact (c.grid k).const _ 0
    · exact h.band ..
    · exact (c.grid k).const _ (Ink.id Y n y x)

open BlockPad in
lemma Fast.film {r : Request p} {F : Lace c r.X r.Y} (h : F.Fast d)
    {δ : ℝ} {A : HaloInk r} (ha : A.Halo δ) :
    Fast (fun i k t => (negativeFilm r A (F i k t)).hom) d := by
  have x : ((shiftX r).pair (shiftY r)).Good := Twist.good_shift.pair Twist.good_shift
  have y : (r.swell A).Good := Twist.good_refl.pair ha.good_widen
  exact (h.shear.pre x.small.fixed).pre y.small.fixed

structure Lands (F : Lace c X X) (d : ℕ) (M : Ink X X (QpBar p)) (N : c.J → Twist p X X) :
    Prop extends F.Fast d where
  center (i k) : F i k none = M
  good (j) : (N j).Good
  cost (j) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i k t,
    Tally n ((N j).inv n * F i k (some (j, t)) n) ε

lemma Lands.pad {F : Lace c X X} {M N} (h : F.Lands d M N) (a : PosReal) :
    ∃ π : Pads c (X.space s a), π.Work (d * ⌈(a : ℝ)⌉₊)
      (M.stretch s a) (fun j => (N j).hom.stretch s a) := by
  let π : Pads c (X.space s a) := fun i k j t =>
    ((F i k (some (j, t))).seq (N j).inv).stretch s a i
  refine ⟨π, ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [h.fixed, eventually_all.mpr fun j => (h.good j).inv_small.fixed] with E e g
    filter_upwards [(index_grows s a).eventually e,
      (index_grows s a).eventually (eventually_all.mpr g)] with i e g k j t y x
    simp only [π, Ink.stretch_apply, Ink.seq, Matrix.mul_apply]
    split
    · exact sum_mem fun _ _ => E.mul_mem (g ..) (e ..)
    exact E.zero_mem
  · intro ε he
    filter_upwards [(index_grows s a).eventually
      (eventually_all.mpr fun j => h.cost j (ε / a) (div_pos he a.prop))] with i e k j t y x
    simp only [π, Ink.stretch_apply, Ink.seq]
    split
    · rw [Grade, neg_mul, neg_neg]
      apply (e j i k t y.1 x.1).trans
      apply Real.exp_le_exp.mpr
      have le : (index s a i : ℝ) ≤ a * (s.K i : ℝ) :=
        Nat.floor_le (mul_nonneg a.prop.le (Nat.cast_nonneg _))
      apply (mul_le_mul_of_nonneg_left le (div_pos he a.prop).le).trans
      rw [← mul_assoc, div_mul_cancel₀ _ a.prop.ne']
    simp
  · filter_upwards [(index_grows s a).eventually
      (eventually_all.mpr fun j => (h.good j).right)] with i e k y x
    have le : index s a i ≤ ⌈(a : ℝ)⌉₊ * s.K i := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_mul]
      apply (Nat.floor_le (mul_nonneg a.prop.le (Nat.cast_nonneg _))).trans
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    have goal : (fun t => (F i k t).stretch s a i y x) ∈
        (c.grid k).band (d * ⌈(a : ℝ)⌉₊ * s.K i) := by
      simp only [Ink.stretch_apply]
      split
      · rw [mul_assoc]
        exact (c.grid k).mono (Nat.mul_le_mul_left _ le) (h.band ..)
      exact (c.grid k).const _ _
    convert goal using 1
    funext t
    rcases t with _ | ⟨j, t⟩
    · rw [paint, h.center]
    simp only [paint, π]
    rw [← Mat.seq_apply, ← Ink.stretch_seq, Ink.stretch_apply, Ink.stretch_apply]
    simp only [Ink.seq, ← Matrix.mul_assoc, e, Matrix.one_mul]

end Lace

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

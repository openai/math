module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Arm

/-!
# The width law

For Paper 9 TP. Compare the actual solution modules of any two
rectangles. Here and below a desk gives widths through finite offset
from a base; it can describe changes on inactive ("spectator") axes
just as well as on active axes. `O` assigns equation data to desks.
`Law` below is intended in our working setup (proper site, equations
and growth gauge); the definitions here just spell out what we want.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum
open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

structure Legal (d : Desk K) (b : ℕ → ℝ) (S : Finset (Place ℚ)) (A : Finset ℕ) : Prop where
  base : d.b = b
  stamp : d.S = S
  valid : d.Valid
  card : 2 ≤ A.card

/-- Product of width ratios (include all axes that change). -/
def ratio (d e : Desk K) (I : Finset ℕ) : ℝ :=
  ∏ i ∈ I, d.width i / e.width i

/-- Rational ratios, and a choice of replication counts. -/
structure Match (d e : Desk K) (I : Finset ℕ) (m n : ℕ) : Prop where
  same (i) : i ∉ I → d.width i = e.width i
  rat (i) : i ∈ I → ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ d.width i / e.width i * q = p
  bal : m * ratio d e I = n

variable (O : Desk K → Orchestra K E) (b : ℕ → ℝ) (S : Finset (Place ℚ))

abbrev Sol (d : Desk K) (A : Finset ℕ) : Type :=
  ((O d).auditorium A).tame

structure Law : Prop where
  rank {d A e B} : Legal d b S A → Legal e b S B →
    ∀ I, (∀ i ∉ I, d.width i = e.width i) →
      ((O d).auditorium A).rank = ENNReal.ofReal (ratio d e I) * ((O e).auditorium B).rank
  rational {d A e B} : Legal d b S A → Legal e b S B →
    ∀ {I m n}, Match d e I m n →
      Nonempty ((Fin m → Sol O d A) ≃ₗ[E.R] (Fin n → Sol O e B))

/-- An operator for each experiment; in use, obtained uniformly
from a coefficient action (e.g., complex structure). -/
abbrev Spin :=
  ∀ d A, Legal d b S A → (Sol O d A →ₗ[E.R] Sol O d A)

variable {O b S}

structure Rotary (J : Spin O b S) : Prop where
  rational {d A e B} (hd : Legal d b S A) (he : Legal e b S B)
    {I m n} : Match d e I m n →
      ∃ f : (Fin m → Sol O d A) ≃ₗ[E.R] (Fin n → Sol O e B),
        ∀ x, f (fun i => J d A hd (x i)) = fun i => J e B he (f x i)

/-! ## Half desks

Single-normalization interpretation: reserve one spectator $z$;
run at half width on that axis using the explicit desk here.
-/

def half (d : Desk K) (z : ℕ) : Desk K :=
  { d with
    v := d.v - Finsupp.single z (Pole.pin K ((d.width z / 2) • Pin.base (firstPlace d.S))) }

variable {d : Desk K} {A : Finset ℕ}

lemma half_off {i z : ℕ} (h : i ≠ z) : (half d z).v i = d.v i := by
  rw [half, Finsupp.sub_apply, Finsupp.single_eq_of_ne h, sub_zero]

lemma half_width (d : Desk K) (z i) :
    (half d z).width i = if i = z then d.width i / 2 else d.width i := by
  split
  · subst i
    unfold half Desk.width
    simp only [Finsupp.sub_apply, Finsupp.single_eq_same, map_sub, Pole.width_pin, map_smul,
      Pin.width_base, smul_eq_mul, mul_one]
    ring
  · rename_i h
    rw [Desk.width, half_off h]
    rfl

private lemma half_same (d : Desk K) (z : ℕ) :
    ∀ i ∉ ({z} : Finset ℕ), (half d z).width i = d.width i :=
  fun i hi => by rw [half_width, ite_eq_right (by simpa using hi)]

lemma Legal.half (hd : Legal d b S A) (z) : Legal (half d z) b S A where
  base := hd.base
  stamp := hd.stamp
  valid := by
    refine ⟨fun i => ?_, hd.valid.openWindow⟩
    rw [half_width]
    split
    · exact half_pos (hd.valid.warm i)
    · exact hd.valid.warm i
  card := hd.card

lemma half_ratio (hd : Legal d b S A) (z) : ratio (half d z) d {z} = 1 / 2 := by
  rw [ratio, Finset.prod_singleton, half_width, ite_eq_left rfl, div_right_comm,
    div_self (hd.valid.warm z).ne']

lemma Law.rank_half (h : Law O b S) (z : ℕ) (d : Desk K) (A) (hd : Legal d b S A) :
    ((O (half d z)).auditorium A).rank =
      (1 / 2) * ((O d).auditorium A).rank := by
  rw [h.rank (hd.half z) hd {z} (half_same d z), half_ratio hd,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

lemma Rotary.half {J : Spin O b S} (h : Rotary J) (z : ℕ)
    (d : Desk K) (A) (hd : Legal d b S A) :
    ∃ f : (Sol O (half d z) A × Sol O (half d z) A) ≃ₗ[E.R] Sol O d A,
      ∀ v w, f (J _ _ (hd.half z) v, J _ _ (hd.half z) w) = J d A hd (f (v, w)) := by
  have r := half_ratio hd z
  have m : Match (Pendulum.half d z) d {z} 2 1 := by
    refine ⟨half_same d z, ?_, by rw [r]; norm_num⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    rw [ratio, Finset.prod_singleton] at r
    exact ⟨1, 2, by decide, by decide, by rw [r]; norm_num⟩
  let X := Arm.of (J _ _ (hd.half z))
  let Y := Arm.of (J _ _ hd)
  have t : (X.copies 2).Turns (Y.copies 1) := h.rational (hd.half z) hd m
  obtain ⟨f, hf⟩ := X.two.symm.trans (t.trans Y.one)
  exact ⟨f, fun v w => hf (v, w)⟩

variable {e : Desk K} {B : Finset ℕ} {I : Finset ℕ} {m n : ℕ} {J : Spin O b S}

/-- The laws still apply with a fixed half-axis throughout. -/
lemma ratio_half (d e : Desk K) (z) (I : Finset ℕ) :
    ratio (half d z) (half e z) I = ratio d e I :=
  Finset.prod_congr rfl fun i _ => by
    rw [half_width, half_width]
    split
    · exact div_div_div_cancel_right₀ two_ne_zero _ _
    · rfl

lemma Match.half (h : Match d e I m n) (z) :
    Match (half d z) (half e z) I m n where
  same i hi := by rw [half_width, half_width, h.same i hi]
  rat i hi := by
    have eq := ratio_half d e z {i}
    simp only [ratio, Finset.prod_singleton] at eq
    rw [eq]
    exact h.rat i hi
  bal := by rw [ratio_half, h.bal]

lemma Rotary.iso (h : Rotary J) (hd : Legal d b S A) (he : Legal e b S B)
    (match_ : Match d e I 1 1) :
    ∃ f : Sol O d A ≃ₗ[E.R] Sol O e B, ∀ x, f (J d A hd x) = J e B he (f x) := by
  let X := Arm.of (J _ _ hd)
  let Y := Arm.of (J _ _ he)
  have t : (X.copies 1).Turns (Y.copies 1) := h.rational hd he match_
  exact X.one.symm.trans (t.trans Y.one)

lemma Rotary.equal (h : Rotary J) (hd : Legal d b S A) (he : Legal e b S B)
    (eq : ∀ i, d.width i = e.width i) :
    ∃ f : Sol O d A ≃ₗ[E.R] Sol O e B, ∀ x, f (J d A hd x) = J e B he (f x) :=
  h.iso hd he (I := ∅) ⟨fun i _ => eq i, by simp, by simp [ratio]⟩

private lemma switch (hd : Legal d b S A) {x y} (h : x ≠ y) :
    Match (half d x) (half d y) {x, y} 1 1 := by
  have left : (half d x).width x / (half d y).width x = 1 / 2 := by
    rw [half_width, half_width, ite_eq_left rfl, ite_eq_right h, div_right_comm,
      div_self (hd.valid.warm x).ne']
  have right : (half d x).width y / (half d y).width y = 2 := by
    rw [half_width, half_width, ite_eq_right h.symm, ite_eq_left rfl, div_div_eq_mul_div,
      mul_comm, mul_div_cancel_right₀ _ (hd.valid.warm y).ne']
  constructor
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [half_width, half_width, ite_eq_right hi.1, ite_eq_right hi.2]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨1, 2, by decide, by decide, by rw [left]; norm_num⟩
    · exact ⟨2, 1, by decide, by decide, by rw [right]; norm_num⟩
  · rw [ratio, Finset.prod_insert (by simpa using h), Finset.prod_singleton, left, right]
    norm_num

lemma half_iso (h : Rotary J) (hd : Legal d b S A) (x y : ℕ) :
    ∃ f : Sol O (half d x) A ≃ₗ[E.R] Sol O (half d y) A,
      ∀ v, f (J _ _ (hd.half x) v) = J _ _ (hd.half y) (f v) := by
  by_cases he : x = y
  · subst y
    exact ⟨.refl .., fun _ => rfl⟩
  · exact h.iso (hd.half x) (hd.half y) (switch hd he)

/-! ## Unit-width comparisons -/

lemma Law.product (h : Law O b S)
    (hd : Legal d b S A) (he : Legal e b S B)
    (I : Finset ℕ) (same : ∀ i ∉ I, d.width i = e.width i)
    (unit : ∀ i ∈ I, e.width i = 1) :
    ((O d).auditorium A).rank =
      ENNReal.ofReal (∏ i ∈ I, d.width i) * ((O e).auditorium B).rank := by
  have eq : ratio d e I = ∏ i ∈ I, d.width i :=
    Finset.prod_congr rfl (fun i hi => by rw [unit i hi, div_one])
  rw [h.rank hd he I same, eq]

lemma Match.unit (d e : Desk K)
    (I : Finset ℕ) (same : ∀ i ∉ I, d.width i = e.width i)
    (one : ∀ i ∈ I, e.width i = 1)
    (p q : ℕ → ℕ)
    (width : ∀ i ∈ I, 0 < p i ∧ 0 < q i ∧ d.width i = (p i : ℝ) / q i) :
    Match d e I (∏ i ∈ I, q i) (∏ i ∈ I, p i) := by
  have mul (i) (hi : i ∈ I) : d.width i / e.width i * q i = p i := by
    rw [(width i hi).2.2, one i hi, div_one,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr (width i hi).2.1).ne']
  refine ⟨same, fun i hi => ⟨_, _, (width i hi).1, (width i hi).2.1, mul i hi⟩, ?_⟩
  rw [Nat.cast_prod, Nat.cast_prod, mul_comm, ratio, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl mul

end OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

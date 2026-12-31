module

public import OAI.NumberTheory.Langlands.Calibration.Defs
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Uniform actions respect every price

All additive nonnegative real invariants scale exactly by coefficient
length, by real Archimedean approximation. This includes upper-cut
masses, hence implies preservation of both phase bounds.
-/

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Limits
open scoped Ac

variable {A : Ac.{0}} [Abel A] [Measured A] [AllLengths A]

public lemma weight_ratio (f : A → ℝ)
    (nn : ∀ a, 0 ≤ f a) (add : ∀ a b, f (bip a b) = f a + f b)
    (eq : ∀ a b, len A a = len A b → f a = f b)
    (u : A) (hu : len A u = 1) (a : A) :
    f a = len A a * f u := by
  have mono (b c : A) (le : len A b ≤ len A c) : f b ≤ f c := by
    obtain ⟨d, h⟩ := AllLengths.exists_len (C := A) _ (sub_nonneg.mpr le)
    rw [← eq (bip b d) c (by simp [h]), add]
    exact le_add_of_nonneg_right (nn _)
  have z : f 0 = 0 := by
    linarith [eq (bip 0 0) 0 (by simp), add 0 0]
  have copies (b : A) (n : ℕ) :
      ∃ c, len A c = n * len A b ∧ f c = n * f b := by
    induction n with
    | zero => exact ⟨0, by simp [z]⟩
    | succ n ih =>
      obtain ⟨c, h, k⟩ := ih
      exact ⟨bip c b, by simp [add, h, k, add_mul]⟩

  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := exists_nat_gt (f u / |f a - len A a * f u|)
  have lt := (div_lt_iff₀ pos).mp hn
  let m := ⌊(n : ℝ) * len A a⌋₊
  have lo : (m : ℝ) ≤ _ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ((len A).nonneg a))
  have hi : _ ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  obtain ⟨b, hb, fb⟩ := copies a n
  obtain ⟨c, hc, fc⟩ := copies u m
  obtain ⟨d, hd, fd⟩ := copies u (m+1)
  rw [hu, mul_one] at hc hd
  push_cast at hd fd
  have p := mono c b (hc.le.trans <| lo.trans hb.ge)
  have q := mono b d (hb.le.trans <| hi.trans hd.ge)
  rw [fc, fb] at p
  rw [fb, fd] at q
  refine lt.not_ge ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul]
  apply abs_le.mpr
  exact ⟨by linarith only [p, mul_le_mul_of_nonneg_right hi (nn u)],
    by linarith only [q, mul_le_mul_of_nonneg_right lo (nn u)]⟩

variable [Tensor A] [TensorMeasured A]
  {C : TriCat.{0}} {S : ActionA C.ac A}

namespace Uniform

variable (h : Uniform S)
include h

public lemma scales (f : C → ℝ) (nn : ∀ X, 0 ≤ f X)
    (iso : ∀ ⦃X Y⦄, (X ≅ Y) → f X = f Y)
    (add : ∀ X Y, f (X ⊞ Y) = f X + f Y)
    (a : A) (X : C) :
    f ((S.right a).untri.obj X) = len A a * f X := by
  let Y := C.pack X
  have r := weight_ratio (fun b => f (C.unpack (S Y b))) (fun _ => nn _)
    (fun b c => (iso ((S.left Y).bipIso b c).untri).trans (add ..))
    (fun b c e => iso (h Y b c e).some.untri)
    _ (len_tUnit A) a
  rw [iso (S.unit Y).untri] at r
  exact r

variable (P : Price C) (a : A) (p : ℝ) (X : C)

public lemma mass : P.mass ((S.right a).untri.obj X) = len A a * P.mass X :=
  h.scales P.mass P.mass_nonneg (fun _ _ => P.mass_iso) P.mass_biprod a X

public lemma upper :
    P.mass (P.upper p ((S.right a).untri.obj X)) = len A a * P.mass (P.upper p X) :=
  h.scales (fun X => P.mass (P.upper p X)) (fun _ => P.mass_nonneg _)
    (fun _ _ e => P.mass_iso (P.upper_iso p e).some)
    (fun _ _ => (P.mass_iso (P.upper_biprod ..).some).trans (P.mass_biprod ..)) a X

public lemma lower :
    P.mass (P.lower p ((S.right a).untri.obj X)) = len A a * P.mass (P.lower p X) := by
  have e := h.mass P a X
  rw [P.mass_cut p, P.mass_cut p X, h.upper, mul_add] at e
  exact add_left_cancel e

private lemma coord (g : ℂ → ℝ)
    (b : ∀ z, |g z| ≤ ‖z‖) (add : ∀ z w, g (z + w) = g z + g w) :
    g (P.Z ((S.right a).untri.obj X)) = len A a * g (P.Z X) := by
  have e : _ + g (P.Z ((S.right a).untri.obj X)) = _ :=
    h.scales (fun Y => P.mass Y + g (P.Z Y))
      (fun Y => neg_le_iff_add_nonneg.mp <| neg_le.mp <|
        (abs_le.mp ((b _).trans (P.norm_Z_le_mass Y))).1)
      (fun _ _ i => by rw [P.mass_iso i, P.Z_iso i])
      (fun _ _ => by rw [P.mass_biprod, P.add (C.biprod_tri _ _).ext, add]; ring)
      a X
  rw [h.mass, mul_add] at e
  exact add_left_cancel e

public lemma charge : P.Z ((S.right a).untri.obj X) = len A a * P.Z X := by
  apply Complex.ext
  · simpa using h.coord P a X Complex.re Complex.abs_re_le_norm Complex.add_re
  · simpa using h.coord P a X Complex.im Complex.abs_im_le_norm Complex.add_im

variable {p X}

public lemma high (hX : P.High p X) : P.High p ((S.right a).untri.obj X) := by
  rw [(P.cut p _).high_iff, ← P.mass_eq_zero_iff, h.lower,
    P.mass_of_isZero (P.lower_zero hX), mul_zero]

public lemma low (hX : P.Low p X) : P.Low p ((S.right a).untri.obj X) := by
  rw [(P.cut p _).low_iff, ← P.mass_eq_zero_iff, h.upper,
    P.mass_of_isZero (P.upper_zero hX), mul_zero]

end Uniform
end OAI.NumberTheory.Langlands.Calibration

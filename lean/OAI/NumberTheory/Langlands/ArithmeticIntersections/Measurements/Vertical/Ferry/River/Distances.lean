module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.River
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Carries.Basics

/-!
# Price and duplicate criterion at scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N : Type}

open Filter

universe u

variable {Ω : Type} {I : Type u} {f : Frame s}

namespace River

variable (R : River Ω I f p N) {L M : Ω → Type}
variable [∀ ω, Finite (L ω)] [∀ ω, Finite (M ω)]

variable {R} {S T : (ω : Ω) → I → Sale o s p N (L ω)} {x y : R.Grid L}

lemma addresses_iff : R.Addresses S x ↔ R.Close S x ∧ R.Free S x := by
  constructor
  · intro h
    exact ⟨fun ε hε => (h ε hε).mono fun _ k i => ⟨(k i).upper, (k i).lower⟩,
      fun ε hε => (h ε hε).mono fun _ k i => (k i).absorbs⟩
  · rintro ⟨close, free⟩ ε hε
    filter_upwards [close ε hε, free ε hε] with ω h k i
    exact ⟨(h i).1,(h i).2,k i⟩

lemma Addresses.close (h : R.Addresses S x) : R.Close S x := (addresses_iff.mp h).1

lemma Close.gratis_iff (h : R.Close T x) : R.Gratis S T ↔ R.Free S x := by
  constructor
  · intro k ε hε
    filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with ω h k i
    exact ((Compares.of_le (h i).2).trans (k i).1).mono (add_halves ε).le
  · intro k ε hε
    filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with ω h k i
    refine ⟨((Compares.of_le (h i).1).trans (k i)).mono (add_halves ε).le, ?_⟩
    refine (Compares.of_le ?_).mono (half_le_self hε.le)
    exact (x ω i).one_le.trans (h i).2

theorem addresses_iff_duplicate :
    R.Addresses S x ↔ R.Close S x ∧ R.Gratis S S := by
  rw [addresses_iff]
  exact and_congr_right fun h => h.gratis_iff.symm

theorem addresses_of_duplicate (h : R.Close S x)
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in R.U, ∀ i,
      Absorbs (R.c i) (S ω i) (landed (R.c i) (S ω i)) ε) :
    R.Addresses S x := by
  refine addresses_iff_duplicate.mpr ⟨h, fun ε he => ?_⟩
  filter_upwards [h ε he, k ε he] with ω h k i
  exact ⟨k i, Compares.of_le ((x ω i).one_le.trans (h i).2)⟩

/-- Price increment after absorbing x, for freshly buying y.
Lower bound zero and upper bound d (up to infinitesimals). -/
theorem Addresses.increment (h : R.Free S x) (k : R.Addresses T y)
    {d : ℝ}
    (le : ∀ ω i, (y ω i).val ≤ (x ω i).val.shift d)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ω in R.U, ∀ i,
      Absorbs (R.c i) (S ω i) (landed (R.c i) (T ω i)) (d + ε) ∧
      Compares (R.c i) (S ω i) 1 (landed (R.c i) (T ω i)) ε := by
  filter_upwards [h _ (half_pos he), k _ (half_pos he)] with ω h k i
  refine ⟨?_, ?_⟩
  · exact ((Compares.of_le (k i).upper).trans ((Compares.of_le (le ω i)).trans (h i))).mono
      (by linarith)
  · exact (Compares.of_le ((y ω i).one_le.trans (k i).lower)).mono (half_le_self he.le)

variable [Process] [Helpers]

theorem Addresses.free_iff (h : R.Addresses S x) : R.Free S y ↔ R.Gap x y := by
  constructor
  · intro k ε hε
    filter_upwards [h (ε/3) (by positivity), k (ε/3) (by positivity)] with ω h k i
    refine Probe.gap_le_ofReal ?_
    have he : ε/3+ε/3+ε/3 = ε := by ring
    rw [← he]
    exact (h i).le_of_absorbs (k i)
  · intro k ε hε
    filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with ω h k i
    rw [← add_halves ε]
    exact (h i).absorbs_of ((Probe.gap_le_ofReal_iff (half_pos hε).le).mp (k i))

theorem Addresses.gratis_iff (h : R.Addresses S x) (k : R.Addresses T y) :
    R.Gratis S T ↔ R.Gap x y :=
  k.close.gratis_iff.trans h.free_iff

private lemma sandwich {L : Type} [Finite L] {c : LocalScene p N} {s t : Sale o c.s p N L} {d : ℝ}
    (h : Compares c s 1 (landed c t) d)
    (k : Compares c t (landed c s) 1 d) :
    landed c s ≤ (landed c t).shift (d+d : ℝ) := by
  have u := h.standalone
  rw [mul_one, mul_comm] at u
  rw [EReal.coe_add]
  exact Probe.le_shift_trans u (Absorbs.standalone k)

/-- Semantic uniqueness. Suppose T implements an observation (Addresses).
Another sale S also implements it iff it gives freedom for it,
and after T its purchase is free. -/
theorem addresses_iff_gratis (t : R.Addresses T x) :
    R.Addresses S x ↔ R.Free S x ∧ R.Gratis T S := by
  have tx := (addresses_iff.mp t).2
  constructor
  · exact fun s => ⟨(addresses_iff.mp s).2, s.close.gratis_iff.mpr tx⟩
  · rintro ⟨sx,h⟩
    have k : R.Gratis S T := t.close.gratis_iff.mpr sx
    refine addresses_iff.mpr ⟨fun ε he => ?_, sx⟩
    set d := ε / 3
    have hd : 0 < d := by positivity
    filter_upwards [t d hd, h d hd, k d hd] with ω t h k i
    constructor
    · rw [show ε = d+d+d by dsimp [d]; ring, EReal.coe_add]
      exact Probe.le_shift_trans (sandwich (k i).2 (h i).1) (t i).upper
    · rw [show ε = d+(d+d) by dsimp [d]; ring, EReal.coe_add]
      exact Probe.le_shift_trans (t i).lower (sandwich (h i).2 (k i).1)

end River

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

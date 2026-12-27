module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher

/-!
# Promotion to higher weights

We add to the geometric low primaries:

* stickers (their strictly positive Tate twists), and
* stamped extensions (of Gaussian Artin letters by primaries).

Stamped extensions are required to bring both local arithmetic and
unipotent path geometry (see Voucher for precise conditions and scope).
We do not have to assume that paths generate the extension or its kernel.
For primaries they do generate (Polaris).

Uses the (trivial) `HighOn` marker.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter CategoryTheory
namespace BSD.P4.Coeff

/-- Local requirements, with no prescribed width bound. -/
structure Sound (A : Coeff) : Prop where
  weights : ∃ n : ℕ, A.DRWeights 0 n
  eventually_goodAt : ∀ᶠ p in cofinite, A.GoodAt p
  ramBounded : ∀ p, A.RamBounded p

/-- An integrally isomorphic copy of a positive twist of a low primary. -/
@[expose] def Sticker (A : Coeff) : Prop :=
  ∃ (B : Coeff) (n : ℕ), B.IsLow ∧ 0 < n ∧ Nonempty (B.shift n ≅ A)

/-- Path voucher predicate. See Voucher for the witness. -/
def Vouch {A B C : Coeff} (_i : A ⟶ B) (_p : B ⟶ C) : Prop := by
  exact Nonempty (Coupon _i _p)


/-- An eligible exact sequence (for use when A is primary). -/
structure Stamp {A B C : Coeff} (i : A ⟶ B) (p : B ⟶ C) : Prop where
  on : HighOn
  split : Nonempty (Matrix.Splitting i.matrix p.matrix)
  sound : B.Sound
  kTrivial : C.KTrivial
  vouch : Vouch i p

variable {A B C : Coeff} {i : A ⟶ B} {p : B ⟶ C}

lemma Stamp.zero (h : Stamp i p) : i ≫ p = 0 :=
  hom_ext h.split.some.zero

lemma Effective.sound (h : A.Effective) : A.Sound :=
  ⟨⟨1, h.drWeights⟩, h.eventually_goodAt, h.ramBounded⟩

lemma IsLow.sound (h : A.IsLow) : A.Sound := h.effective.sound

namespace Sound

lemma of_iso (h : A.Sound) (e : A ≅ B) : B.Sound :=
  ⟨h.weights.imp fun _ hw => hw.of_iso e,
    h.eventually_goodAt.mono fun _ hp => hp.of_iso e,
    fun p => (h.ramBounded p).of_iso e⟩

lemma has_height (h : A.Sound) : ∃ n : ℕ, 1 ≤ n ∧ A.DRWeights 0 n := by
  obtain ⟨n, hw⟩ := h.weights
  exact ⟨max n 1, le_max_right .., hw.mono le_rfl (Int.ofNat_le.mpr (le_max_left ..))⟩

lemma sum (h : A.Sound) (k : B.Sound) : (A.sum B).Sound where
  weights := by
    obtain ⟨n, hw⟩ := h.weights
    obtain ⟨m, kw⟩ := k.weights
    exact ⟨max n m, (hw.mono le_rfl (by omega)).sum (kw.mono le_rfl (by omega))⟩
  eventually_goodAt := (h.eventually_goodAt.and k.eventually_goodAt).mono fun _ hp =>
    hp.1.sum hp.2
  ramBounded p := (h.ramBounded p).sum (k.ramBounded p)

lemma tensor (h : A.Sound) (k : B.Sound) : (A.tensor B).Sound where
  weights := by
    obtain ⟨n, hw⟩ := h.weights
    obtain ⟨m, kw⟩ := k.weights
    exact ⟨n + m, by rw [Int.natCast_add]; exact hw.tensor kw⟩
  eventually_goodAt := (h.eventually_goodAt.and k.eventually_goodAt).mono fun _ hp =>
    hp.1.tensor hp.2
  ramBounded p := (h.ramBounded p).tensor (k.ramBounded p)

end Sound

lemma DRWeights.shift {a b : ℤ} (h : A.DRWeights a b) (n : ℕ) :
    (A.shift n).DRWeights (a+n) (b+n) := by
  induction n with
  | zero => simpa [shift_zero] using h
  | succ n ih => simpa only [shift_succ, Int.natCast_succ, ← add_assoc] using ih.twist

lemma GoodAt.shift {p} (h : A.GoodAt p) (n : ℕ) : (A.shift n).GoodAt p := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.twist

lemma RamBounded.shift {p} (h : A.RamBounded p) (n : ℕ) : (A.shift n).RamBounded p := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.twist


lemma Sound.shift (h : A.Sound) (n : ℕ) : (A.shift n).Sound where
  weights := h.weights.elim fun m hw => ⟨m+n, (hw.shift n).mono (by omega) (by omega)⟩
  eventually_goodAt := h.eventually_goodAt.mono fun _ hp => hp.shift n
  ramBounded p := (h.ramBounded p).shift n

namespace Sticker

lemma shift (h : A.IsLow) (n : ℕ) (hn : 0 < n) : (A.shift n).Sticker :=
  ⟨A, n, h, hn, ⟨Iso.refl _⟩⟩

lemma of_iso (h : A.Sticker) (f : A ≅ B) : B.Sticker := by
  obtain ⟨C, n, hc, hn, ⟨e⟩⟩ := h
  exact ⟨C, n, hc, hn, ⟨e ≪≫ f⟩⟩

lemma sound (h : A.Sticker) : A.Sound := by
  obtain ⟨C, n, hc, -, ⟨e⟩⟩ := h
  exact (hc.sound.shift n).of_iso e

lemma weights (h : A.Sticker) : ∃ n : ℕ, 0 < n ∧ A.DRWeights n (n+1) := by
  obtain ⟨C, n, hc, hn, ⟨e⟩⟩ := h
  refine ⟨n, hn, ?_⟩
  simpa only [zero_add, add_comm (1:ℤ)] using (hc.effective.drWeights.shift n).of_iso e

lemma positive (h : A.Sticker) : ∃ k, A.DRWeights 1 k := by
  obtain ⟨n,hn,w⟩ := h.weights
  exact ⟨_,w.mono (by omega) le_rfl⟩

end BSD.P4.Coeff.Sticker

end OAI.NumberTheory.BirchSwinnertonDyer

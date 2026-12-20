module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs
public import OAI.NumberTheory.BSD.RADCOM.LogPrime

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Box

variable (B : Box)

/-- Band subdivision, as a family of boxes. -/
structure Split {ι : Type*} (A : ι → Box) : Prop where
  part : B.band.Subdivision (fun i ↦ (A i).band)
  thick : ∀ i, (A i).h = B.h

/-- Period partition at thickness `h`. -/
structure Period (p : Nat.Primes) (h : ℝ) {ι : Type*} (A : ι → Box) : Prop where
  exists_part : ∃ x, Band.Partition x (x + logPrime p) (fun i ↦ (A i).band)
  thick : ∀ i, (A i).h = h

def allowance : ℝ := B.h * Real.log (2 / B.ell)

def lowDepth (p : Nat.Primes) (s : ℝ) : ℝ :=
  max (s - B.h * logPrime p) 0 * B.nuLo

def highDepth (p : Nat.Primes) (s : ℝ) : ℝ :=
  (s + B.h * logPrime p) * B.nuHi

theorem lowDepth_nonneg (p : Nat.Primes) (s : ℝ) : 0 ≤ B.lowDepth p s :=
  mul_nonneg (le_max_right ..) B.nuLo_pos.le

theorem highDepth_nonneg (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ B.highDepth p s := by
  have := logPrime_pos p
  unfold highDepth
  positivity

structure Aligned (p : Nat.Primes) (d : ℝ) (B A : Box) : Prop where
  band : ∃ n : ℤ, A.band.translate (n * logPrime p) = B.band
  thick : A.h ≤ B.h
  depth : d ≤ logPrime p * min A.nuLo B.nuLo * (B.h - A.h)

/-- Crossing preorder (including ordinary slot restriction). -/
def Cross (p : Nat.Primes) (d : ℝ) (B A : Box) : Prop :=
  ∃ n : ℤ, A.translate (n * logPrime p) ≤ B ∧
    (n ≠ 0 → d ≤ logPrime p * min A.nuLo (A.band.translate (n * logPrime p)).nuLo * (B.h - A.h))

variable {B} {A : Box} {p : Nat.Primes} {d : ℝ}

theorem Aligned.cross (h : Aligned p d B A) : Cross p d B A := by
  obtain ⟨n, hn⟩ := h.band
  exact ⟨n, ⟨hn.le,h.thick⟩, fun _ ↦ by rw [hn]; exact h.depth⟩

theorem Cross.of_le (h : A ≤ B) : Cross p d B A :=
  ⟨0, by simpa, fun h' ↦ absurd rfl h'⟩

theorem Cross.thick (h : Cross p d B A) : A.h ≤ B.h := by
  obtain ⟨_,h,_⟩ := h
  exact h.2

theorem Cross.mono (h : Cross p d B A) {d' : ℝ} (hd : d' ≤ d) : Cross p d' B A := by
  obtain ⟨n,h,k⟩ := h
  exact ⟨n,h,fun hn ↦ hd.trans (k hn)⟩

end OAI.NumberTheory.BSD.RADCOM.Box

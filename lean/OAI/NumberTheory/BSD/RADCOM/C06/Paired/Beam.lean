module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive square-affine functions

Finite-difference calculus used in paired tests. Domain can be a
**closed** upper set. This way we only ever use positivity on
actual widths, not extrapolation to the boundary or beyond.

`Beam s D f`: D is upper, f nonnegative and square-affine there.
These hypotheses are stable under taking a first difference along
an allowed step. Use this also for mixed differences.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

variable {s : Finset ℕ} {d e : HMat ℕ}

/-- Allowed (single rank-one, or zero) step on support s. -/
structure Ray (s : Finset ℕ) (d : HMat ℕ) : Prop where
  «on» : d.On s
  step : d.Step

lemma Ray.nonneg (h : Ray s d) : 0 ≤ d := h.step.nonneg

lemma Ray.width (h : Ray s d) : d.Width s := h.step.width h.on

lemma Ray.smul (h : Ray s d) {t : ℚ} (ht : 0 ≤ t) : Ray s (t • d) :=
  ⟨(h.width.rat_smul t).on, h.step.rat_smul ht⟩

lemma Ray.mono (h : Ray s d) {s'} (hsub : s ⊆ s') : Ray s' d :=
  ⟨(h.width.mono hsub).on, h.step⟩

lemma Ray.axis {i} (hi : i ∈ s) : Ray s (HMat.diagId {i}) :=
  ⟨((HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).on,
    .axis i⟩

structure Upper (s : Finset ℕ) (D : Set (HMat ℕ)) : Prop where
  width {A} : A ∈ D → A.Width s
  upper {A B} : A ∈ D → B.Width s → A ≤ B → B ∈ D

structure Beam (s : Finset ℕ) (D : Set (HMat ℕ)) (f : HMat ℕ → ℝ) : Prop
    extends Upper s D where
  nonneg {A} : A ∈ D → 0 ≤ f A
  mid {A d} : A ∈ D → Ray s d → f A + f (A + d + d) = 2 * f (A + d)

variable {D : Set (HMat ℕ)} {f g : HMat ℕ → ℝ} {A B : HMat ℕ}

lemma Upper.add (h : Upper s D) (ha : A ∈ D) (hd : d.Width s) (hn : 0 ≤ d) :
    A + d ∈ D :=
  h.upper ha ((h.width ha).add hd) (le_add_of_nonneg_right hn)

lemma Upper.advance (h : Upper s D) (ha : A ∈ D) (hd : Ray s d) :
    A + d ∈ D :=
  h.add ha hd.width hd.nonneg

/-- Forward difference. -/
def delta (d : HMat ℕ) (f : HMat ℕ → ℝ) (A : HMat ℕ) : ℝ :=
  f (A + d) - f A

/-- Mixed second difference. -/
def blend (d e : HMat ℕ) (f : HMat ℕ → ℝ) : HMat ℕ → ℝ :=
  delta d (delta e f)

lemma blend_apply (d e f A) :
    blend d e f A = f (A + d + e) + f A - f (A + d) - f (A + e) := by
  unfold blend delta
  ring

lemma blend_comm (d e) : blend d e = blend e d := by
  funext f A
  rw [blend_apply, blend_apply, add_right_comm, sub_right_comm]

lemma blend_add (d e f g) : blend d e (f + g) = blend d e f + blend d e g := by
  funext A
  simp only [Pi.add_apply, blend_apply]
  ring

lemma blend_sub (d e f g) : blend d e (f - g) = blend d e f - blend d e g := by
  funext A
  simp only [Pi.sub_apply, blend_apply]
  ring

namespace Beam

lemma congr (h : Beam s D f) (he : ∀ A ∈ D, f A = g A) : Beam s D g where
  toUpper := h.toUpper
  nonneg ha := by rw [← he _ ha]; exact h.nonneg ha
  mid ha hd := by
    have h1 := h.advance ha hd
    rw [← he _ ha, ← he _ h1, ← he _ (h.advance h1 hd), h.mid ha hd]

lemma restrict (h : Beam s D f) {D'} (hD : Upper s D') (hs : D' ⊆ D) :
    Beam s D' f :=
  ⟨hD, fun ha => h.nonneg (hs ha), fun ha => h.mid (hs ha)⟩

lemma plus (hf : Beam s D f) (hg : Beam s D g) : Beam s D (f + g) where
  toUpper := hf.toUpper
  nonneg ha := add_nonneg (hf.nonneg ha) (hg.nonneg ha)
  mid ha hd := by
    simp only [Pi.add_apply]
    rw [add_add_add_comm, hf.mid ha hd, hg.mid ha hd, mul_add]

lemma sub (hf : Beam s D f) (hg : Beam s D g) (hle : ∀ A ∈ D, g A ≤ f A) :
    Beam s D (f - g) where
  toUpper := hf.toUpper
  nonneg ha := sub_nonneg.mpr (hle _ ha)
  mid ha hd := by
    simp only [Pi.sub_apply]
    linarith only [hf.mid ha hd, hg.mid ha hd]

lemma scale (h : Beam s D f) {c : ℝ} (hc : 0 ≤ c) :
    Beam s D (fun A => c * f A) where
  toUpper := h.toUpper
  nonneg ha := mul_nonneg hc (h.nonneg ha)
  mid ha hd := by rw [← mul_add, h.mid ha hd, mul_left_comm]

lemma translate (h : Beam s D f) (he : Ray s e) : Beam s D (fun A => f (A + e)) where
  toUpper := h.toUpper
  nonneg ha := h.nonneg (h.advance ha he)
  mid {A d} ha hd := by
    rw [add_right_comm (A + d), add_right_comm A d, h.mid (h.advance ha he) hd]

lemma line (h : Beam s D f) (ha : A ∈ D) (hd : Ray s d) {t : ℚ} (ht : 0 ≤ t) :
    f (A + t • d) = f A + t * (f (A + d) - f A) := by
  let g (x : ℚ) := f (A + x • d)
  have hg (x y : ℚ) (hx : 0 ≤ x) (hy : 0 < y) :
      g x + g (x+y+y) = g (x+y) + g (x+y) := by
    simp only [g, add_smul, ← add_assoc]
    rw [h.mid (h.advance ha (hd.smul hx)) (hd.smul hy.le), two_mul]
  simpa [g] using affine_q g hg ht

lemma le_add (h : Beam s D f) (ha : A ∈ D) (hd : Ray s d) :
    f A ≤ f (A + d) := by
  by_contra! hlt
  have hpos : 0 < f A - f (A + d) := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (f A / (f A - f (A + d)))
  have hn' : (0:ℚ) ≤ n := Nat.cast_nonneg _
  have h0 := h.nonneg (h.advance ha (hd.smul hn'))
  rw [h.line ha hd hn', Rat.cast_natCast] at h0
  linarith only [h0, (div_lt_iff₀ hpos).mp hn]

lemma mono [Pen.Steps] (h : Beam s D f) : MonotoneOn f D := by
  intro A ha B hb hle
  refine Pen.Steps.walk (P := fun u => f A ≤ f u)
    (h.width ha) (h.width hb) hle one_pos le_rfl ?_
  intro u d hu hon hd _ hau _ ih
  exact ih.trans (h.le_add (h.upper ha hu hau) ⟨hon,hd⟩)

lemma delta_beam (h : Beam s D f) (hd : Ray s d) : Beam s D (delta d f) :=
  (h.translate hd).sub h (fun _ ha => h.le_add ha hd)

lemma delta_smul (h : Beam s D f) (ha : A ∈ D) (hd : Ray s d) {t : ℚ} (ht : 0 ≤ t) :
    delta (t • d) f A = t * delta d f A := by
  rw [delta, delta, h.line ha hd ht, add_sub_cancel_left]

lemma blend_beam (h : Beam s D f) (hd : Ray s d) (he : Ray s e) :
    Beam s D (blend d e f) :=
  (h.delta_beam he).delta_beam hd

lemma blend_nonneg (h : Beam s D f) (ha : A ∈ D) (hd : Ray s d) (he : Ray s e) :
    0 ≤ blend d e f A :=
  (h.blend_beam hd he).nonneg ha

lemma blend_le (h : Beam s D f) (ha : A ∈ D) (hd : Ray s d) (he : Ray s e) :
    blend d e f A ≤ f (A + d + e) := by
  rw [blend_apply]
  linarith only [h.le_add ha hd, h.nonneg (h.advance ha he)]

lemma blend_smul_left (h : Beam s D f) (ha : A ∈ D)
    (hd : Ray s d) (he : Ray s e) {t : ℚ} (ht : 0 ≤ t) :
    blend (t • d) e f A = t * blend d e f A :=
  (h.delta_beam he).delta_smul ha hd ht

lemma blend_smul_right (h : Beam s D f) (ha : A ∈ D)
    (hd : Ray s d) (he : Ray s e) {t : ℚ} (ht : 0 ≤ t) :
    blend d (t • e) f A = t * blend d e f A := by
  rw [blend_comm, h.blend_smul_left ha he hd ht, blend_comm]

lemma blend_smul (h : Beam s D f) (ha : A ∈ D)
    (hd : Ray s d) (he : Ray s e) {r t : ℚ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    blend (r • d) (t • e) f A = (r:ℝ) * t * blend d e f A := by
  rw [h.blend_smul_left ha hd (he.smul ht) hr,
    h.blend_smul_right ha hd he ht, mul_assoc]

/-- If two variations have opposite signs in two axes,
the midpoint value dominates their average. Only the three
widths need to be in domain. -/
lemma midpoint (h : Beam s D f)
    (ha : A ∈ D) (hb : B ∈ D) {C} (hc : C ∈ D)
    (hd : Ray s d) (he : Ray s e)
    (ea : A + d = C + e) (eb : B + e = C + d) :
    f A + f B ≤ 2 * f C := by
  have h1 := h.mid ha hd
  have h2 := h.mid hb he
  have h3 := h.blend_nonneg hc hd he
  rw [ea, add_right_comm] at h1
  rw [eb] at h2
  rw [blend_apply] at h3
  linarith only [h1,h2,h3]

end Beam
end OAI.NumberTheory.BSD.RADCOM.Paired

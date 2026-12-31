module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Panel

/-!
Realizing layouts. Tags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

open scoped NNRat

def layout (d : Panel I J W) (b : Caps) : Layout I J W where
  inCap w := b.1 (x.wire w)
  outCap w := b.2 (x.wire w)
  cap h := (d h).1
  center i s j := (d (.inr (i,s,j,none))).2

lemma layout_surj (z : Layout I J W) : ∃ d b, x.layout d b = z := by
  rcases z with ⟨f,g,k,q⟩
  let extra : Request I J W → ℚ≥0
    | .inr (i,s,j,_) => q i s j
    | .inl _ => 0
  refine ⟨fun h => (k h,extra h),
    (Function.extend x.wire f 0, Function.extend x.wire g 0), ?_⟩
  simp [layout,extra, x.wire.injective.extend_apply]

variable (φ : I → ℕ → ℝ) (u : L → ℝ)
variable (d : Panel I J W) (b : Caps)
local notation "D" => x.layout d b
local notation "P" => r.price t.degree n u φ

lemma layout_step (h) : (D).step (step m) h = size m h (d h) := by
  rcases h with _ | ⟨_,_,_,_|_⟩ <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma layout_score (v : (D).Key L) :
    (D).score (step m) P v = (x.pack φ d u).tag.score v := by
  rw [Layout.score]
  simp only [Layout.requestScore,layout_step]
  change _ = u v.1 + ((∑ᶠ _ : W, (0 : ℝ)) + ∑ᶠ h, _)
  rw [finsum_zero,zero_add,finsum_eq_sum_of_fintype]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
open Tensor.Format in
lemma layout_fmt (z : Book N) (v v' : (D).Key L) :
    (((D).fmt L).map (fun h => a.site (r.sites h))).eqAt z v v' ↔
      (x.pack φ d u).tag.fmt.eqAt z v v' := by
  simp only [Layout.fmt,pack,map_eqAt,prod_eqAt,pi_eqAt,single_eqAt]
  have z0 : a.site (r.sites none) = (0,0) := a.site_zero
  constructor
  · intro h
    exact ⟨fun e => (h _ (z0.trans e.symm)).1 rfl,
      fun i e => (h (some (.inl i)) e.symm).2.1 _ rfl,
      fun i e => (h (some (.inr i)) e.symm).2.2 _ rfl⟩
  · rintro ⟨h,k,g⟩ y rfl
    exact ⟨by rintro rfl; exact h z0,
      by rintro i rfl; exact k _ rfl,
      by rintro i rfl; exact g _ rfl⟩

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

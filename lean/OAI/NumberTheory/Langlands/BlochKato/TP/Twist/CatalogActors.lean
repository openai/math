module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Catalog.Lip

/-!
# Catalog to actors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Binomial Grid

variable {F : Frame g mass}
namespace Catalog
variable (L : Catalog F) {f k : Poly μ} {r s : ℚ}

variable (f k) (hr : 0 ≤ r) (d : ℕ)

include hr in
private lemma end_split (hx : Good (f + k)) (i : Fin (d + 1))
    (t : ℚ) (ht : 0 ≤ t) (eq : t + gap d = 1)
    (same :
      L.ink.write f (r * front i) * L.ink.write k (r * back i) =
        L.ink.write (f + k) (r * t))
    (small : dye (f + k) (r * gap d) ≤ tag (nib f k (r * gap d))) :
    L.ink.Split f k r d (tailFee f k r d) := by
  have full : dye (f + k) r ≤ dye (f + k) (r * t) + tag (tail f k r d) := by
    refine le_trans ?_ (add_le_add le_rfl (small.trans (nib_le_tail f k d hr)))
    rw [← dye_add hx (mul_nonneg hr ht) (mul_nonneg hr (gap_pos _).le),
        ← mul_add, eq, mul_one]
  obtain ⟨z, e, h⟩ := L.house.div_fit
    (L.witness hx (mul_nonneg hr ht)) ((L.witness hx hr).fit.mono full)
  refine ⟨fun j => if j = i then z else 0, fun j => ?_, ?_⟩
  · dsimp only
    split
    · exact h.shift
    · exact Shift.zero _
  simp [mul_ite, same, e]

lemma split (hf : Integral f) (hk : Integral k) (hr : 0 < r) :
    L.ink.Split f k r d (tailFee f k r d) := by
  by_cases z : f + k = 0
  · exact ⟨fun _ => 0, fun _ => Shift.zero _, by simp [z, L.zero hr]⟩
  have hx : Good (f + k) := ⟨hf.add hk, z⟩
  have gap0 := mul_nonneg hr.le (gap_pos d).le
  by_cases a : f = 0
  · subst f
    let i : Fin (d + 1) := 0
    have e : front i = 0 := by simp [front, i]
    apply L.end_split _ _ hr.le d hx i _ (back_nonneg i)
    · simpa [e] using whole i
    · rw [e, mul_zero, L.at_zero, one_mul, zero_add]
    · rw [zero_add] at hx ⊢; exact dye_right _ hx gap0
  by_cases b : k = 0
  · subst k
    let i := Fin.last d
    have e : back i = 0 := by simp [back, i]
    apply L.end_split _ _ hr.le d hx i _ (front_nonneg i)
    · simpa [e] using whole i
    · rw [e, mul_zero, L.at_zero, mul_one, add_zero]
    · rw [add_zero]; exact dye_left _ ⟨hf, a⟩ gap0
  exact L.positive_split ⟨f, k, r, d, ⟨hf, a⟩, ⟨hk, b⟩, z, hr⟩

lemma raw : L.ink.Raw :=
  ⟨L.square, fun _ hf _ hr => L.limit hf hr, fun _ _ hf hk _ hr _ _ => L.split _ _ _ hf hk hr⟩

end Catalog

theorem Answers.actors [Finite μ] {w : Task μ → Couple g}
    (h : Answers F Task.aim 0 w) : Nonempty (Actors g) :=
  let ⟨L⟩ := h.catalog
  ⟨L.actors L.raw⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist

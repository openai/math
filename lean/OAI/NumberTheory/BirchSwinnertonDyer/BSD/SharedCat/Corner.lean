module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fitting

import Mathlib.Algebra.Ring.Idempotent

/-!
# Fitting and corners
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

variable [Length.Complete C]

lemma live_of_unit {x : End X} (h : IsUnit x) : live x = 1 := (live_eq_one _).mpr h

lemma live_neg (x : End X) : live (-x) = live x := by
  rw [← neg_one_mul, live_mul ((Commute.one_left x).neg_left),
    live_of_unit isUnit_one.neg, one_mul]

lemma live_of_idempotent {e : End X} (he : IsIdempotentElem e) : live e = e := by
  -- Intertwiner e → 1 along e
  have h : e * live e = live 1 * e :=
    live_square (show e * e = 1 * e by rw [he.eq, one_mul])
  have h' : (1-e) * live e = live 0 * (1-e) :=
    live_square (show (1-e) * e = 0 * (1-e) by rw [sub_mul, he.eq, one_mul, sub_self, zero_mul])
  simpa [sub_mul, h, sub_eq_zero] using h'

lemma live_patch {e x : End X} (he : IsIdempotentElem e) (h : Commute x e) :
    live (x*e + (1-e)) = live x * e + (1-e) := by
  let y := x*e + (1-e)
  have hy : Commute y e := (h.mul_left (Commute.refl _)).add_left
    ((Commute.one_left _).sub_left (Commute.refl _))
  have e₁ : y * e = x*e := by
    simp [y, add_mul, sub_mul, mul_assoc, he.eq]
  have e₂ : y * (1-e) = (1-e) := by
    rw [mul_sub, mul_one, e₁]
    dsimp [y]; abel
  have h₁ := congrArg live e₁
  have h₂ := congrArg live e₂
  rw [live_mul hy, live_mul h, live_of_idempotent he] at h₁
  rw [live_mul ((Commute.one_right _).sub_right hy), live_of_idempotent he.one_sub] at h₂
  rw [← h₁]
  rw [mul_sub, mul_one] at h₂
  exact sub_eq_iff_eq_add'.mp h₂

lemma isUnit_patch {e x : End X} (he : IsIdempotentElem e) (h : Commute x e) :
    IsUnit (x*e + (1-e)) ↔ live x * e = e := by
  rw [← live_eq_one, live_patch he h, ← eq_sub_iff_add_eq, sub_sub_cancel]

lemma isUnit_compl_patch {e x : End X} (he : IsIdempotentElem e) (h : Commute x e)
    (hz : live x * e = 0) : IsUnit ((1-x)*e + (1-e)) := by
  rw [isUnit_patch he ((Commute.one_left _).sub_left h)]
  simpa [mul_assoc, sub_mul, hz] using
    congrArg (· * e) (live_one_sub x)

lemma tendsto_rk_pow_mul_zero_iff {e x : End X} (he : IsIdempotentElem e) (h : Commute x e) :
    Tendsto (fun n : ℕ ↦ rk (End.coeHom (x^n * e))) atTop (𝓝 0) ↔ live x * e = 0 := by
  have hs : Tendsto (fun n : ℕ ↦ rk (End.coeHom (x^n * e))) atTop (𝓝 (stableRank (x*e))) := by
    apply (tendsto_rk_pow _).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [h.mul_pow, he.pow_eq hn.ne']
  have eq : live (x*e) = live x * e := by rw [live_mul h, live_of_idempotent he]
  rw [← eq, live_eq_zero]
  exact ⟨tendsto_nhds_unique hs, fun h => h ▸ hs⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

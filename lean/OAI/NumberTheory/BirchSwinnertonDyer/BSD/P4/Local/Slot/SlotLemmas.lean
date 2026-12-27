module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Consequences of the slot axioms

For two cutoffs at least 1, arbitrarily deep stages map into
arbitrarily high p-powers in the cutoff increment quotient:
`eventually_le_scale`. This is qualitative; polynomial-uniform
bounds used in the convergence argument are separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open SharedCat Adic Filter

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
variable {p : Nat.Primes} {H : C} (A : Slot p H)

lemma tf_U (r t : ℝ) : TF p (A.U r t : C) := A.tf.of_mono (A.U r t).arrow

lemma complete_U [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    (r t : ℝ) : Adic.Complete p (A.U r t : C) := by
  let i := (A.U r t).arrow
  have h : A.complete.desc i ≫ (A.U r t).proj = 0 := by
    apply (A.quot_complete _ _).separated.hat_ext
    simp [i]
  apply complete_of_retraction (Abelian.monoLift i (A.complete.desc i) h)
  rw [← cancel_mono i, assoc, Abelian.monoLift_comp, A.complete.ι_desc, id_comp]

lemma le_scale_one_step (n : ℕ) {s : ℝ} (hs : s ≤ grid p (n+1)) (t : ℝ) :
    A.U s (t + (((p : ℕ) ^ (n+1) * A.height : ℕ) : ℝ)) ≤
      A.U (grid p n) t ⊔ scale p 1 (A.U s t) := by
  have pow (m k : ℕ) : A.x (m*k) = iter (A.x m) k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, A.x_add, ih, iter_succ]
  let f := iter (A.x ((p : ℕ) ^ (n+1)) - (p : ℕ) • 𝟙 H) A.height
  refine (A.le_push_x ..).trans ?_
  rw [pow, scale_one, ← sub_add_cancel (iter _ _) f, add_comm _ f]
  refine (push_add_le ..).trans (sup_le_sup ((A.step n t).mono_left (A.mono hs _)) ?_)
  exact maps_iter_sub_shift (A.maps_x ..) _ _

lemma exists_le_scale_one {r : ℝ} (hr : 0 ≤ r) (s t : ℝ) :
    ∃ u, t ≤ u ∧ A.U s u ≤ A.U r t ⊔ scale p 1 (A.U s t) := by
  obtain ⟨n, h⟩ := grid_cofinal p s
  induction n generalizing s with
  | zero =>
    rw [grid_zero] at h
    exact ⟨t, le_rfl, (A.mono (h.trans hr) t).trans le_sup_left⟩
  | succ n ih =>
    rcases le_total s (grid p n) with hs|hs
    · exact ih _ hs
    obtain ⟨u, tu, le⟩ := ih _ le_rfl
    refine ⟨_, ?_, (A.le_scale_one_step n h u).trans (sup_le (le.trans ?_) ?_)⟩
    · exact tu.trans (le_add_of_nonneg_right (by positivity))
    · exact sup_le_sup_left (scale_mono _ _ (A.mono hs t)) _
    · exact (scale_mono _ _ (A.anti _ tu)).trans le_sup_right

lemma exists_le_scale {r : ℝ} (hr : 0 ≤ r) (s t : ℝ) (k : ℕ) :
    ∃ u, t ≤ u ∧ A.U s u ≤ A.U r t ⊔ scale p k (A.U s t) := by
  induction k with
  | zero => exact ⟨t, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨u, tu, le⟩ := ih
    obtain ⟨v, uv, h⟩ := A.exists_le_scale_one hr s u
    refine ⟨v, tu.trans uv, h.trans (sup_le ((A.anti _ tu).trans le_sup_left)
      ((scale_mono _ _ le).trans ?_))⟩
    rw [scale_one, push_sup, ← scale_one, ← scale_one, ← Int.natCast_one, scale_nat_nat,
      Int.natCast_one, Nat.cast_succ k, add_comm]
    exact sup_le_sup_right (scale_le _ zero_le_one _) _

lemma eventually_le_scale {r : ℝ} (hr : 0 ≤ r) (s t : ℝ) (k : ℕ) :
    ∀ᶠ u in atTop, A.U s u ≤ A.U r t ⊔ scale p k (A.U s t) := by
  obtain ⟨u, _, h⟩ := A.exists_le_scale hr s t k
  exact (eventually_ge_atTop u).mono (fun _ le => (A.anti _ le).trans h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot

module

public import OAI.NumberTheory.EffectiveVojta.Transfer.JetTransfer
public import OAI.NumberTheory.EffectiveVojta.Transfer.TupleEncoding
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField

/-!
# Full finite-place cost

Sum over the coordinates of absolute logs, at finite places only. Identify
the cost appearing in the transferred estimate in terms of the external tuple.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} [Fintype I]

/-- The full cost for tuple `y`. Subtract a big enough archimedean term and take
positive part to enforce zero at infinity. -/
def full (y : I → M.Q) : M.Cost .rat :=
  ((∑ i, |M.logAbs (y i)|) - M.arch .rat (∑ i, M.height (y i))) ⊔ 0

variable (y : I → M.Q) {v : M.Place .rat}

theorem full_inf (hv : v.IsInf) : full y v = 0 := by
  rw [full, Cost.sup_apply, Cost.zero_apply, Cost.sub_apply, arch_apply _ v, ite_eq_left hv,
    sup_eq_right, sub_nonpos]
  simp only [Cost.sum_apply, Cost.abs_apply]
  exact Finset.sum_le_sum fun _ _ => v.abs_logAbs_rat_le _

theorem full_fin (hv : ¬v.IsInf) : full y v = ∑ i, |M.logAbs (y i) v| := by
  rw [full, Cost.sup_apply, Cost.zero_apply, Cost.sub_apply, arch_apply _ v, ite_eq_right hv,
    sub_zero]
  simp only [Cost.sum_apply, Cost.abs_apply]
  exact sup_eq_left.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem full_nonneg : 0 ≤ full y := le_sup_right

theorem mean_full_le : M.mean (full y) ≤ ∑ i, 2 * M.height (y i) := by
  have h : full y ≤ ∑ i, |M.logAbs (y i)| := Cost.le_iff.mpr fun v => by
    simp only [Cost.sum_apply, Cost.abs_apply]
    by_cases hv : v.IsInf
    · rw [full_inf _ hv]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact (full_fin _ hv).le
  simpa only [mean_sum, mean_abs_logAbs] using M.mean_mono h

theorem full_mul_le (z : I → M.Q) (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    full (y * z) ≤ full y + full z := Cost.le_iff.mpr fun v => by
  rw [Cost.add_apply]
  by_cases hv : v.IsInf
  · rw [full_inf _ hv, full_inf _ hv, full_inf _ hv, add_zero]
  rw [full_fin _ hv, full_fin _ hv, full_fin _ hv, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Pi.mul_apply, M.logAbs_mul (hy i) (hz i), Cost.add_apply]
    exact abs_add_le _ _

class FullLaws (M : ManySortedModel C) [M.Basic] : Prop where
  inf (d : M.N) (y : Vec M) (v : M.Place .rat) : v.IsInf → cost d y v = 0
  zero (y : Vec M) (v : M.Place .rat) : ¬v.IsInf → cost 0 y v = 0
  succ (d : M.N) (y : Vec M) (v : M.Place .rat) :
    ¬v.IsInf → cost (d + 1) y v = cost d y v + |M.logAbs (y d) v|

def fullLaws : Event (fun M : ManySortedModel C => ∀ [M.Basic], FullLaws M) := by
  at_generic M =>
  intro _
  constructor <;> transfer <;> intro c
  · rintro d y (_ | v) h
    · rfl
    · exact (OAI.NumberTheory.Transcendence.Arith.Place.not_isInf_fin _ h).elim
  · rintro y (_ | v) h
    · exact (h rfl).elim
    · simp [World.cost, OAI.NumberTheory.Vojta.Geometry.Boundary.full]
  · rintro d y (_ | v) h
    · exact (h rfl).elim
    · rw [World.cost, World.cost, OAI.NumberTheory.Vojta.Geometry.Boundary.full, OAI.NumberTheory.Vojta.Geometry.Boundary.full,
        Fin.sum_univ_castSucc]
      rfl

variable [FullLaws M]

omit [M.NumberFieldTheory .rat] in
private theorem cost_fin (hv : ¬v.IsInf) (d : ℕ) (x : Vec M) :
    cost d x v = ∑ i : Fin d, |M.logAbs (x i.val) v| := by
  induction d with
  | zero => rw [Nat.cast_zero, FullLaws.zero _ _ hv]; simp
  | succ d ih =>
    rw [Nat.cast_succ, FullLaws.succ _ _ _ hv, ih, Fin.sum_univ_castSucc]
    rfl

theorem cost_bundle [Packing M .rat] {d : ℕ} (e : I ≃ Fin d) (v : M.Place .rat) :
    cost d (bundle e y) v = full y v := by
  by_cases hv : v.IsInf
  · rw [FullLaws.inf _ _ _ hv, full_inf _ hv]
  rw [cost_fin hv, full_fin _ hv]
  refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
  rw [← bundle_apply e y i]
  rfl

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

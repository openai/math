module

public import OAI.NumberTheory.BSD.C06.Pair.Span
public import OAI.NumberTheory.BSD.C07.Pair.Plus.View
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Diagonal widths for rows

Marker views, PD, monotonicity and validity for paired modules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair
open scoped ComplexOrder

variable {c : Color} {ι : Type}

namespace Row
variable (r : Row c ι)

def view : C07.View ι r.scope := C07.View.all r.equiv.symm
def showQ (a : ι → ℚ) : r.scope → ℚ := fun y => a (r.equiv.symm y)

theorem view_valid : r.view.Valid c := C07.View.valid_all _ r.uniform

@[simp] theorem view_e (i) : r.view.e (r.equiv i) = i := r.equiv.symm_apply_apply i

@[simp] theorem showQ_equiv (a) (i) : r.showQ a (r.equiv i) = a i := by
  simp [showQ]

theorem showQ_pos {a} (ha : ∀ i, 0 < a i) (y) : 0 < r.showQ a y := ha _

@[simp] theorem fill_showQ (a) : r.view.fill (r.showQ a) = a := by
  funext i
  simpa using r.view.fill_e (r.showQ a) (r.equiv i)

theorem prod_showQ [Fintype ι] {M : Type*} [CommMonoid M] (a) (f : ℚ → M) :
    (∏ y, f (r.showQ a y)) = ∏ i, f (a i) := r.equiv.symm.prod_comp (fun i => f (a i))

theorem diag_showQ (a) (y : r.scope) : r.diag a y y = r.showQ a y := by
  obtain ⟨i, rfl⟩ := r.equiv.surjective y
  simp

theorem diagR_real (a) : RealWidth (r.diagR a) := by
  let := r.fintype
  exact .sum fun i _ => (r i).realWidth.smul _

theorem diag_goodIn (a) : GoodWidthIn r.scope (r.diag a) := by
  let := r.fintype
  refine .sum fun i _ => ?_
  rw [Rat.cast_smul_eq_qsmul]
  exact (GoodWidthIn.sq (r.mem_scope i) (r.div i)).qsmul r.allDiv _

theorem diag_good (a) : GoodWidth (r.diag a) := (r.diag_goodIn a).1

theorem diagR_pd {a} (ha : ∀ i, 0 < a i) : (r.diagR a).PD r.scope := by
  let := r.fintype
  have h : r.scope = Finset.univ.biUnion fun i => {r i} := by
    ext
    simp [r.mem_scope_iff, eq_comm]
  rw [h]
  refine .sum_union fun i _ => .smul ?_ (ha i)
  rw [Axis.sq_eq_proj]
  exact .proj

theorem diag_pd {a} (ha : ∀ i, 0 < a i) : (r.diag a).PD r.scope :=
  r.diagR_pd (fun i => by exact_mod_cast ha i)

theorem diagR_mono {a b} (h : a ≤ b) : r.diagR a ≤ r.diagR b := by
  let := r.fintype
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr (h i)) (FMat.outer_nonneg _)

theorem diag_mono {a b} (h : a ≤ b) : r.diag a ≤ r.diag b :=
  r.diagR_mono (fun i => Rat.cast_le.mpr (h i))

end Row

namespace Span
variable (S : Span c ι)

theorem diagR_real (a b) : RealWidth (S.diagR a b) :=
  .add (S.y.diagR_real a) (S.z.diagR_real b)

theorem diag_good (a b) : GoodWidth (S.diag a b) :=
  .add (S.y.diag_good a) (S.z.diag_good b)

theorem diag_goodIn (a b) : GoodWidthIn S.scope (S.diag a b) :=
  ⟨S.diag_good a b, S.diag_in a b⟩

theorem diagR_pd {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (S.diagR a b).PD S.scope :=
  (S.y.diagR_pd ha).add_union (S.z.diagR_pd hb)

theorem diag_pd {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (S.diag a b).PD S.scope :=
  (S.y.diag_pd ha).add_union (S.z.diag_pd hb)

theorem diagR_mono {a a' b b'} (ha : a ≤ a') (hb : b ≤ b') :
    S.diagR a b ≤ S.diagR a' b' :=
  add_le_add (S.y.diagR_mono ha) (S.z.diagR_mono hb)

theorem diag_mono {a a' b b'} (ha : a ≤ a') (hb : b ≤ b') :
    S.diag a b ≤ S.diag a' b' :=
  add_le_add (S.y.diag_mono ha) (S.z.diag_mono hb)

end Span
end OAI.NumberTheory.BSD.C06.Pair

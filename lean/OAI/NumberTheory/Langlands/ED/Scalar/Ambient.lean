module

public import OAI.NumberTheory.Langlands.ED.Scalar.Space

/-!
# Ambient height API

These results are for any `Arith` R with `[R.Coherent]`. Like other
core height results they require division data and laws including
pencil extension. See `AmbientDefs` for definitions.

Besides density and generator formulas this file gives the real
inner product and norm defect formulas in the introduction of Paper 2.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable [Division] [Division.Laws] [PencilExtension.{0}] {R : Arith} [R.Coherent]
variable {s : Scalar R}
variable {d e : Type} [Fintype d] [Fintype e]
variable {A : Diagram d R.B} {B : Diagram e R.B}

namespace Valid

variable (hs : s.Valid)

include hs

theorem inner_vec (ha : s.Horizontal A) (hb : s.Horizontal B) (x : d → ℂ) (y : e → ℂ) :
    ⟪s.vec B y, s.vec A x⟫_ℂ = s.pair A B x y :=
  hs.isHeight.inner_vec ha hb x y

theorem dense : Dense {v | ∃ A : Diagram Unit R.B, s.Horizontal A ∧ v = s.vec A 1} :=
  hs.isHeight.dense

theorem ext_vec {v w : s.H}
    (h : ∀ A : Diagram Unit R.B, s.Horizontal A → ⟪s.vec A 1, v⟫_ℂ = ⟪s.vec A 1, w⟫_ℂ) :
    v = w := by
  apply ext_inner_left ℂ
  intro x
  refine (closure_minimal ?_ (isClosed_eq (continuous_id.inner (continuous_const (y := v)))
    (continuous_id.inner (continuous_const (y := w))))) (hs.dense x)
  rintro _ ⟨A,ha,rfl⟩
  exact h A ha

end Valid

namespace Horizontal

variable (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

theorem pair_self (x : d → ℂ) :
    s.pair A A x x = (‖s.vec A x‖^2 : ℝ) := by
  rw [← hs.inner_vec ha ha, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

theorem norm_sq_le (x : d → ℂ) : ‖s.vec A x‖^2 ≤ (gram A x x).re := by
  simpa only [ha.pair_self hs, Complex.ofReal_re] using (Complex.le_def.mp (ha.pair_le hs x)).1

theorem defect (x : d → ℂ) : (gram A x x).re - ‖s.vec A x‖^2 =
    (gram (s.cross A A) (leftRow x - rightRow x) (leftRow x - rightRow x)).re / 2 := by
  rw [ha.gram_minus hs, ha.pair_self hs]
  simp [-Complex.ofReal_pow]

theorem vec_compare (hb : s.Horizontal B)
    {L : Matrix d e GaussRat} (h : Compares Set.univ A Set.univ B L)
    (x : d → ℂ) : s.vec A x = s.vec B (rowAct L x) :=
  hs.ext_vec fun _ hc => by rw [hs.inner_vec ha hc, hs.inner_vec hb hc, ha.pair_compare hs hc hb h]

theorem vec_subst (L : Matrix e d GaussRat) (x : e → ℂ) :
    s.vec (A.subst L) x = s.vec A (rowAct L x) :=
  (ha.subst hs L).vec_compare hs ha (.subst (fun _ _ => Set.mem_univ _)) x

theorem vec_row (x : d → GaussRat) :
    s.vec (A.subst (row x)) 1 = s.vec A (GaussRat.toComplex ∘ x) := by
  rw [ha.vec_subst hs, rowAct_row]

theorem vec_spect {Z : R.B} (hz : 0 < brank Z) (x : d → ℂ) :
    s.vec (A.post (tRight Z)) x = s.vec A x :=
  hs.ext_vec fun _ hc => by
    rw [hs.inner_vec (ha.spect hs hz) hc, hs.inner_vec ha hc, ha.pair_spect hs hc hz]

variable (hb : s.Horizontal B) {X : Diagram (d ⊕ e) R.B}
include hb

theorem vec_left (h : s.Product A B X) (x : d → ℂ) : s.vec X (leftRow x) = s.vec A x :=
  hs.ext_vec fun _ hc => by
    rw [hs.inner_vec (ha.product hb h) hc, hs.inner_vec ha hc, ha.pair_left hs hb h hc]

theorem vec_right (h : s.Product A B X) (y : e → ℂ) : s.vec X (rightRow y) = s.vec B y :=
  hs.ext_vec fun _ hc => by
    rw [hs.inner_vec (ha.product hb h) hc, hs.inner_vec hb hc, ha.pair_right hs hb h hc]

attribute [local instance] InnerProductSpace.complexToReal

theorem height_pairing (x : d → ℂ) (y : e → ℂ) :
    ⟪s.vec A x, s.vec B y⟫_ℝ =
      ((gram (s.cross A B) (leftRow x + rightRow y) (leftRow x + rightRow y)).re -
        (gram A x x).re - (gram B y y).re) / 2 := by
  have h := ha.product_cross hs hb
  have hx := ha.cross hs hb
  rw [real_inner_comm]
  change (⟪s.vec B y, s.vec A x⟫_ℂ).re = _
  rw [hs.inner_vec ha hb, hx.gram_add_left hs, hx.gram_add_right hs, hx.gram_add_right hs,
    ha.gram_left hs hb h, ha.gram_right hs hb h,
    ← hx.conj_gram hs (leftRow x), ← ha.pair_eq hs hb h]
  simp
  ring

end Horizontal
end OAI.NumberTheory.Langlands.ED.Scalar

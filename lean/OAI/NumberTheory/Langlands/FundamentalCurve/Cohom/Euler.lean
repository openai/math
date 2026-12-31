module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Upper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.CategoryTheory.Langlands.Arrow.Snake
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Euler length
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation

namespace Balance

open CategoryTheory.Langlands

variable {C : Ac} [Abel C] (ℓ : Length C ℝ≥0∞)
    {X Y Z : Arrow C}

def finite (X : Arrow C) : Prop :=
  ℓ (ker X) ≠ ∞ ∧ ℓ (coker X) ≠ ∞

theorem add {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    ℓ (ker X) + ℓ (ker Z) + ℓ (coker Y) = ℓ (coker X) + ℓ (coker Z) + ℓ (ker Y) := by
  obtain ⟨k,m⟩ := ker_leftExact h.exact h.monic
  obtain ⟨c,e⟩ := coker_rightExact h.exact h.epic
  rw [← ℓ.rk_add k, ← ℓ.rk_add c, ← ℓ.rk_add (ker_map_δ h),
    ← ℓ.rk_add (δ_coker_map h),ℓ.rk_monic m,ℓ.rk_epic e]
  ac_rfl

def value (X : Arrow C) :=
  (ℓ (ker X)).toReal - (ℓ (coker X)).toReal

theorem exact {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (x : finite ℓ X) (y : finite ℓ Y) (z : finite ℓ Z) :
    value ℓ X + value ℓ Z = value ℓ Y := by
  have e := congrArg ENNReal.toReal (add ℓ h)
  simp [ENNReal.toReal_add,x.1,x.2,y.1,y.2,z.1,z.2] at e
  unfold value
  linarith


theorem finite_bip (x : finite ℓ X) (y : finite ℓ Y) : finite ℓ (bip X Y) := by
  constructor
  · rw [ℓ.iso (ker.bipIso _ _),Length.bip]
    exact ENNReal.add_ne_top.mpr ⟨x.1,y.1⟩
  · rw [ℓ.iso (coker.bipIso _ _),Length.bip]
    exact ENNReal.add_ne_top.mpr ⟨x.2,y.2⟩

theorem sum (x : finite ℓ X) (y : finite ℓ Y) :
    value ℓ (bip X Y) = value ℓ X + value ℓ Y :=
  (exact ℓ (bip.short_inl X Y) x (finite_bip ℓ x y) y).symm

end Balance

open ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {c : Cohom i t}

def err (c : Cohom i t) (X : R.C) (w) :=
  Balance.value (length H) (c.Γ w X) - R.chi w X

theorem err_def (X : R.C) (w) :
    c.err X w = (length H (c.H0 w X)).toReal - (length H (c.H1 w X)).toReal - R.chi w X :=
  rfl

namespace Upper

variable (h : c.Upper)
include h

theorem finite (w X) : Balance.finite (length H) (c.Γ w X) :=
  ⟨((h.h0 w X).trans_lt ENNReal.ofReal_lt_top).ne,
    ((h.h1 w X).trans_lt ENNReal.ofReal_lt_top).ne⟩

theorem real_le [R.Coherent] (w X) :
    (length H (c.H0 w X)).toReal ≤ R.capacity w X :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.h0 w X)).trans
    (ENNReal.toReal_ofReal (R.capacity_nonneg ..)).le


theorem err_le [R.Coherent] (X w) : c.err X w ≤ R.capacity w X - R.chi w X := by
  rw [err_def]
  exact sub_le_sub ((sub_le_self _ ENNReal.toReal_nonneg).trans (h.real_le w X)) le_rfl

theorem recur {p q} (hk : c.Koszul p q) (X) {w v} (hv : w ≤ v) :
    c.err X w = c.err X v + c.err X v - c.err X (v+v-w) := by
  have e := Balance.exact (length H) (hk (z := v+v-w) hv hv (by ring) X)
    (h.finite ..) (Balance.finite_bip _ (h.finite ..) (h.finite ..)) (h.finite ..)
  rw [Balance.sum _ (h.finite ..) (h.finite ..)] at e
  unfold err chi
  linarith only [e]

end Upper
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

module

public import OAI.NumberTheory.Langlands.FinPlace.FrobOrder

/-!
# Rows (inertia cosets)

Labels are elements of `Gal(K/ℚ)`, thought of as maps *to* the completion at `v`.
Rows are their orbits for the left action by inertia.
The convention is that a positive step acts by inverse arithmetic Frobenius.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-- Right cosets of inertia. -/
def Row := Gal(K/ℚ) ⧸ v.inertia ℚ

instance : Finite v.Row := inferInstanceAs (Finite (_ ⧸ _))

/-- Row of a label. -/
def row (g : Gal(K/ℚ)) : v.Row := QuotientGroup.mk g⁻¹

theorem row_surjective : Function.Surjective v.row := by
  intro r
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
  exact ⟨g⁻¹, by rw [row, inv_inv]⟩

instance : Nonempty v.Row := ⟨v.row 1⟩

theorem row_eq {g h : Gal(K/ℚ)} :
    v.row g = v.row h ↔ g * h⁻¹ ∈ v.inertia ℚ := by
  change (QuotientGroup.mk g⁻¹ : _ ⧸ v.inertia ℚ) = QuotientGroup.mk h⁻¹ ↔ _
  rw [QuotientGroup.eq, inv_inv]

variable {v}

/-- Representative label. -/
def Row.rep (r : v.Row) : Gal(K/ℚ) := (v.row_surjective r).choose

@[simp] theorem Row.row_rep (r : v.Row) : v.row r.rep = r := (v.row_surjective r).choose_spec

theorem row_mul_iff {g h : Gal(K/ℚ)} :
    v.row (g * h) = v.row h ↔ g ∈ v.inertia ℚ := by rw [row_eq, mul_inv_cancel_right]

variable (v)

theorem row_mul_right (g h d : Gal(K/ℚ)) :
    v.row (g * d) = v.row (h * d) ↔ v.row g = v.row h := by
  rw [row_eq, row_eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem row_mul_left {d : Gal(K/ℚ)} (hd : d ∈ v.decomp ℚ) (g h : Gal(K/ℚ)) :
    v.row (d * g) = v.row (d * h) ↔ v.row g = v.row h := by
  rw [row_eq, row_eq, mul_inv_rev, ← mul_assoc, mul_assoc d g]
  exact (Subgroup.mem_normalizer_iff.mp (v.decomp_le_normalizer ℚ hd) _).symm

instance : MulAction (v.decomp ℚ) v.Row where
  smul d r := v.row (d.val * r.rep)
  one_smul r := by
    change v.row (1 * r.rep) = r
    simp
  mul_smul d e r := by
    change v.row (d.val * e.val * r.rep) = v.row (d.val * (v.row (e.val * r.rep)).rep)
    rw [mul_assoc, row_mul_left _ d.property, Row.row_rep]

theorem smul_row (d : v.decomp ℚ) (g : Gal(K/ℚ)) :
    d • v.row g = v.row (d.val * g) :=
  (v.row_mul_left d.property _ _).mpr (Row.row_rep _)

/-- Identify the fiber over a label with inertia. -/
@[expose] def equivRow (g : Gal(K/ℚ)) :
    v.inertia ℚ ≃ {h // v.row h = v.row g} where
  toFun d := ⟨d.val * g, row_mul_iff.mpr d.property⟩
  invFun h := ⟨h.val * g⁻¹, v.row_eq.mp h.property⟩
  left_inv _ := Subtype.ext (mul_inv_cancel_right ..)
  right_inv _ := Subtype.ext (inv_mul_cancel_right ..)

@[simp] theorem equivRow_apply (g : Gal(K/ℚ)) (d : v.inertia ℚ) :
    (v.equivRow g d).val = d.val * g := rfl

variable [IsGalois ℚ K]

theorem card_fiber (r : v.Row) :
    Nat.card {g // v.row g = r} = v.ramIdx ℚ := by
  obtain ⟨g, rfl⟩ := v.row_surjective r
  rw [← Nat.card_congr (v.equivRow g), card_inertia]

/-- Inverse arithmetic Frobenius on rows. -/
def step : Equiv.Perm v.Row :=
  MulAction.toPermHom (v.decomp ℚ) _ (⟨_, v.arFrob_mem ℚ⟩ : v.decomp ℚ)⁻¹

theorem step_zpow_row (i : ℤ) (g : Gal(K/ℚ)) :
    (v.step ^ i) (v.row g) = v.row (v.arFrob ℚ ^ (-i) * g) := by
  rw [step, ← map_zpow, inv_zpow, ← zpow_neg]
  exact v.smul_row _ _

theorem step_row (g : Gal(K/ℚ)) :
    v.step (v.row g) = v.row ((v.arFrob ℚ)⁻¹ * g) := by
  simpa using v.step_zpow_row 1 g

theorem step_period (r : v.Row) (i : ℤ) :
    (v.step ^ i) r = r ↔ ↑(v.inertiaDeg ℚ) ∣ i := by
  obtain ⟨g, rfl⟩ := v.row_surjective r
  rw [step_zpow_row, row_mul_iff, arFrob_zpow_mem, dvd_neg]

/-- An integer power of arithmetic Frobenius modulo inertia. -/
@[expose] def IsFrobPow (g : Gal(K/ℚ)) (i : ℤ) : Prop :=
  v.row g = v.row (v.arFrob ℚ ^ i)

theorem isFrobPow_arFrob (i : ℤ) : v.IsFrobPow (v.arFrob ℚ ^ i) i := rfl

theorem isFrobPow_iff (g : Gal(K/ℚ)) (i : ℤ) :
    v.IsFrobPow g i ↔ g * v.arFrob ℚ ^ (-i) ∈ v.inertia ℚ := by
  rw [IsFrobPow, row_eq, zpow_neg]

theorem isFrobPow_zero (g : Gal(K/ℚ)) :
    v.IsFrobPow g 0 ↔ g ∈ v.inertia ℚ := by simp [isFrobPow_iff]

variable {v} {g h : Gal(K/ℚ)} {i j : ℤ}

theorem IsFrobPow.row_mul (hg : v.IsFrobPow g i) (h : Gal(K/ℚ)) :
    v.row (g * h) = (v.step ^ (-i)) (v.row h) := by
  rw [step_zpow_row, neg_neg, row_mul_right]
  exact hg

theorem IsFrobPow.mem (hg : v.IsFrobPow g i) : g ∈ v.decomp ℚ :=
  have hf := (v.decomp ℚ).zpow_mem (v.arFrob_mem ℚ) (-i)
  ((v.decomp ℚ).mul_mem_cancel_right hf).mp
    (v.inertia_le_decomp ℚ ((v.isFrobPow_iff ..).mp hg))

theorem IsFrobPow.mul (hg : v.IsFrobPow g i) (hh : v.IsFrobPow h j) :
    v.IsFrobPow (g * h) (i + j) := by
  rw [IsFrobPow, hg.row_mul, zpow_add, (v.isFrobPow_arFrob _).row_mul]
  rw [hh]

theorem IsFrobPow.inv (hg : v.IsFrobPow g i) :
    v.IsFrobPow g⁻¹ (-i) := by
  rw [IsFrobPow, ← v.row_mul_left hg.mem, mul_inv_cancel]
  rw [hg.row_mul, step_zpow_row, neg_neg, zpow_neg, mul_inv_cancel]

theorem exists_isFrobPow : (∃ i, v.IsFrobPow g i) ↔ g ∈ v.decomp ℚ :=
  ⟨fun ⟨_, hg⟩ => hg.mem, fun hg => by
    obtain ⟨i, hi⟩ := v.exists_zpow_arFrob ℚ hg
    exact ⟨i, (v.isFrobPow_iff ..).mpr hi⟩⟩

theorem row_eq_step_iff :
    v.row g = (v.step ^ i) (v.row h) ↔ v.IsFrobPow (g * h⁻¹) (-i) := by
  rw [step_zpow_row, IsFrobPow, ← v.row_mul_right (g * h⁻¹) _ h, inv_mul_cancel_right]

theorem exists_step_row :
    (∃ i : ℤ, (v.step ^ i) (v.row g) = v.row h) ↔ g * h⁻¹ ∈ v.decomp ℚ := by
  simp_rw [eq_comm (b := v.row h), row_eq_step_iff]
  rw [Equiv.exists_congr_left (Equiv.neg ℤ)]
  change (∃ i, v.IsFrobPow (h * g⁻¹) (- - i)) ↔ _
  simp_rw [neg_neg]
  rw [exists_isFrobPow,
    ← Subgroup.inv_mem_iff, mul_inv_rev, inv_inv]

theorem exists_step_iff_source :
    (∃ i : ℤ, (v.step ^ i) (v.row g) = v.row h) ↔ g⁻¹ • v = h⁻¹ • v := by
  rw [exists_step_row, mem_decomp, mul_smul, eq_comm, inv_smul_eq_iff]

end OAI.NumberTheory.Langlands.FinPlace

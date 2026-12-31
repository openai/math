module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.OscBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Triangular

/-!
Oscillator coordinate charts and reversibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

namespace Osc

variable {p : ℕ} [Fact p.Prime] {L : Type} {M : Osc p L} {R : ℝ → L → L → Prop}
variable {o a : Var} {l : L} {t : ℝ} {b : Bool} {P : Poly p Var}

def Lower (M : Osc p L) : Prop := ∀ o l, Uses (M.delta o l) (M.prior o)

lemma Valid.lower (h : M.Valid) : M.Lower := h.prior

lemma active_dom : M.active t ⊆ M.dom := fun _ h ↦ h.1

lemma prior_dom : M.prior o ⊆ M.dom := fun _ h ↦ h.1

lemma prior_trans (ha : a ∈ M.prior o) : M.prior a ⊆ M.prior o :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans ha.2⟩

lemma coord_outside (ho : o ∉ M.dom) : M.coord t b o l = X o := by
  simp [coord, power, row, delta_outside ho]

@[simp] lemma fromSide_X : M.fromSide t b l (X o) = M.coord t b o l :=
  bind₁_X_right ..

@[simp] lemma fromChart_X : M.fromChart t l (X o) = M.coord t false o l :=
  fromSide_X

lemma fromSide_sub :
    M.fromSide t b l (X o) - X o = if (M.port o).shifted t b then M.delta o l else 0 := by
  rw [fromSide_X, coord]; split <;> simp [power,row]

lemma Lower.delta_dom (h : M.Lower) : Uses (M.delta o l) M.dom := (h o l).mono prior_dom

namespace Lower

lemma triangular (h : M.Lower) :
    Triangular (fun o ↦ (M.port o).level) (M.fromSide t b l) := by
  intro o
  rw [fromSide_sub]
  split
  · exact (h o l).mono fun _ ha ↦ ha.2
  · exact uses_zero

lemma chartSide_from (h : M.Lower) (P) :
    M.chartSide t b l (M.fromSide t b l P) = P := by
  rw [chartSide, dite_eq_left h.triangular.bijective]
  exact (AlgEquiv.ofBijective _ h.triangular.bijective).symm_apply_apply P

lemma from_chartSide (h : M.Lower) (P) :
    M.fromSide t b l (M.chartSide t b l P) = P := by
  rw [chartSide, dite_eq_left h.triangular.bijective]
  exact (AlgEquiv.ofBijective _ h.triangular.bijective).apply_symm_apply P

lemma chart_from (h : M.Lower) (P) :
    M.chart t l (M.fromChart t l P) = P := h.chartSide_from P

lemma from_chart (h : M.Lower) (P) :
    M.fromChart t l (M.chart t l P) = P := h.from_chartSide P

lemma chartSide_coord (h : M.Lower) : M.chartSide t b l (M.coord t b o l) = X o := by
  rw [← fromSide_X, h.chartSide_from]

lemma chart_coord (h : M.Lower) : M.chart t l (M.coord t false o l) = X o :=
  h.chartSide_coord

lemma triangular_inv (h : M.Lower) :
    Triangular (fun o ↦ (M.port o).level) (M.chartSide t b l) :=
  h.triangular.triangular_inv h.chartSide_from

lemma chartSide_sub (h : M.Lower) :
    M.chartSide t b l (X o) - X o =
      if (M.port o).shifted t b then - M.chartSide t b l (M.delta o l) else 0 := by
  rw [Triangular.sub_image_inv h.chartSide_from _, fromSide_sub]
  split <;> simp

lemma from_closed (h : M.Lower) {S : Set Var} (hs : ∀ x ∈ S, M.prior x ⊆ S)
    (ho : o ∈ S) : Uses (M.fromSide t b l (X o)) S := by
  rw [fromSide_X, coord]
  have hx := uses_X (p := p) (S := S) |>.mpr ho
  split
  · exact hx.add ((h o l).mono (hs o ho))
  · exact hx

lemma from_dom (h : M.Lower) (hP : Uses P M.dom) : Uses (M.fromSide t b l P) M.dom :=
  hP.map fun _ hx ↦ h.from_closed (fun _ _ ↦ prior_dom) hx

lemma chartSide_closed (h : M.Lower) {S : Set Var} (hs : ∀ x ∈ S, M.prior x ⊆ S)
    (hP : Uses P S) : Uses (M.chartSide t b l P) S :=
  hP.map (h.triangular.uses_inv h.chartSide_from (fun _ ↦ h.from_closed hs))

lemma chartSide_dom (h : M.Lower) (hP : Uses P M.dom) : Uses (M.chartSide t b l P) M.dom :=
  h.chartSide_closed (fun _ _ ↦ prior_dom) hP

lemma chartSide_prior (h : M.Lower) (hP : Uses P (M.prior o)) :
    Uses (M.chartSide t b l P) (M.prior o) :=
  h.chartSide_closed (fun _ hx ↦ prior_trans hx) hP

lemma chartSide_delta (h : M.Lower) :
    Uses (M.chartSide t b l (M.delta o l)) (M.prior o) :=
  h.chartSide_prior (h o l)

end Lower

lemma Here.dom_of_lower (h : M.Here t l P) (hM : M.Lower) : Uses P M.dom := by
  rw [← hM.from_chart (t := t) (l := l) P]
  exact hM.from_dom (Uses.mono h active_dom)

lemma Here.dom (h : M.Here t l P) (hM : M.Valid) : Uses P M.dom :=
  h.dom_of_lower hM.lower

namespace Valid

lemma gauss_power (h : M.Valid) : Gauss M.base (M.power o l) (M.base o) :=
  (gauss_X o).add ((h.gauss o l).mono (by linarith))

lemma gauss_coord (h : M.Valid) : Gauss M.base (M.coord t b o l) (M.base o) := by
  unfold coord; split
  · exact h.gauss_power
  · exact gauss_X _

lemma gauss_fromSide (h : M.Valid) {r : ℝ} (hP : Gauss M.base P r) :
    Gauss M.base (M.fromSide t b l P) r :=
  hP.map fun _ ↦ by rw [fromSide_X]; exact h.gauss_coord

lemma gauss_chartSide (h : M.Valid) {r : ℝ} (hP : Gauss M.base P r) :
    Gauss M.base (M.chartSide t b l P) r :=
  hP.map (h.lower.triangular.gauss_inv h.lower.chartSide_from (fun _ ↦
    by rw [fromSide_X]; exact h.gauss_coord))

lemma gauss_chartSide_iff (h : M.Valid) {r : ℝ} :
    Gauss M.base (M.chartSide t b l P) r ↔ Gauss M.base P r :=
  ⟨fun hp ↦ h.lower.from_chartSide P ▸ h.gauss_fromSide hp, h.gauss_chartSide⟩

lemma gauss_fromSide_iff (h : M.Valid) {r : ℝ} :
    Gauss M.base (M.fromSide t b l P) r ↔ Gauss M.base P r :=
  ⟨fun hp ↦ h.lower.chartSide_from P ▸ h.gauss_chartSide hp, h.gauss_fromSide⟩

lemma gauss_chart_iff (h : M.Valid) {r : ℝ} :
    Gauss M.base (M.chart t l P) r ↔ Gauss M.base P r :=
  h.gauss_chartSide_iff

lemma gauss_fromChart_iff (h : M.Valid) {r : ℝ} :
    Gauss M.base (M.fromChart t l P) r ↔ Gauss M.base P r :=
  h.gauss_fromSide_iff

end Valid
end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

module

public import OAI.NumberTheory.Langlands.Bose.Panel
public import OAI.NumberTheory.Langlands.Bose.Roots.RootShift
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-!
# Comparison of increments

Paper VII, wave-measurements "Comparison of increments":
after translating the independent variables and restoring the old taps,
take a face by degree.
-/


noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

open MvPolynomial
namespace Roots

variable {E K ι : Type} [Field K] [Fintype ι] {A : Type} [CommRing A] [Algebra K A]

open Panel

private theorem homog (P : Panel E ι) (n) :
    (P.entry (A := MvPolynomial ι A) X n).IsHomogeneous (∑ i, n i) := by
  apply IsHomogeneous.prod
  intro j _
  have h : (dot (P.L j) X : MvPolynomial ι A).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i _
    simpa [zsmul_eq_mul] using
      (isHomogeneous_X (R := A) i).C_mul (P.L j i : A)
  simpa using h.pow (n j)


private theorem degree_fin (m : ι → ℕ) : (fin m).degree = ∑ i, m i := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp)]
  simp

public theorem balanced (q) (P : Panel E ι) (m n)
    (h : extract q m (P.entry (A := MvPolynomial ι A) X n) ≠ 0) :
    ∑ i, m i = ∑ j, n j := by
  contrapose! h
  rw [extract_apply, (homog P n).coeff_eq_zero (by rwa [degree_fin])]
  simp

private theorem extract_le (q) (P : Panel E ι) (m n)
    (he : ∑ i, m i ≤ ∑ j, n j) (f : MvPolynomial ι A) :
    extract q m (P.entry X n * f) = extract q m (P.entry X n) * constantCoeff f := by
  classical
  rw [extract_apply, extract_apply]
  split
  · rw [coeff_mul, Finset.sum_eq_single_of_mem (fin m, 0) (by simp)]
    · rfl
    rintro ⟨a, b⟩ hab hn
    dsimp
    rw [(homog P n).coeff_eq_zero, zero_mul]
    intro h
    have eq : a + b = fin m := Finset.mem_antidiagonal.mp hab
    rw [← degree_fin, ← eq, map_add, h] at he
    have : b = 0 := by simpa [Finsupp.degree_eq_zero_iff] using he
    subst b; rw [add_zero] at eq; exact hn (by rw [eq])
  · rw [zero_mul]


private theorem degree_local (z : ι → E) :
    (Format.pi fun i => .single (z i)).LocalSum (fun m : ι → ℕ => ↑(∑ i, m i)) := by
  open Format.LocalSum in
  refine (pi (fun i => single (z i) (fun n : ℕ => (n : ℝ)))).congr ?_
  intro m
  rw [finsum_eq_sum_of_fintype, Nat.cast_sum]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : Roots E ι) (σ : Stage E K) (s : Back E K A)

private theorem specialize_le (P : Panel E ι) (x : Sheet E (MvPolynomial ι A)) :
    bill σ.p (R.extend σ.b s) (P.sheet σ.b X * ((x.map constantCoeff).map C)) ≤
    bill σ.p (R.extend σ.b s) (P.sheet σ.b X * x) := by
  induction s using Sheet.inductionOn with | @mk α _ S g =>
  induction x using Sheet.inductionOn with | @mk β _ T v =>
  rw [bill_extend, bill_extend]
  simp only [sheet_eq, Sheet.map_mk, Sheet.mk_mul, bill, Back.applyTo,
    lower, Sheet.zipWith_mk, σ.sheet.cost_mk]
  let F := S.prod ((R.fmt σ.b).prod ((P.fmt σ.b).prod T))
  let ψ (i : α × (ι → ℕ) × (P.J → ℕ) × β) :=
    ((∑ j, i.2.1 j : ℕ) : ℝ) - ↑(∑ j, i.2.2.1 j)
  have loc : F.fmt.LocalSum ψ := by
    open Format.LocalSum in
    refine ((const 0).prod ((degree_local _).prod (((degree_local _).neg).prod (const 0)))).congr ?_
    intro; simp [ψ, sub_eq_add_neg]

  refine le_trans ?_ (σ.sheet.face_le F _ loc 0 ?_)
  · apply le_of_eq; congr 1
    funext ⟨a, m, n, i⟩
    classical
    simp only [Set.indicator, Set.mem_ofPred_eq, ψ, sub_eq_zero, Nat.cast_inj, id_eq]
    rw [mul_comm _ (C _), extract_C_mul]
    split
    · rename_i h
      rw [extract_le _ _ _ _ h.le, mul_comm]
    · rename_i h
      rw [show extract R.q m (P.entry (A := MvPolynomial ι A) X n) = 0 from
        not_ne_iff.mp (fun e => h (balanced _ _ _ _ e)), mul_zero, map_zero]
  · rintro ⟨a, m, n, i⟩ h
    dsimp at h
    simp only [ψ, sub_nonneg, Nat.cast_le]
    by_contra! e
    rw [extract_le _ _ _ _ e.le] at h
    have he : extract R.q m (P.entry (A := MvPolynomial ι A) X n) = 0 :=
      not_ne_iff.mp (fun a => e.ne (balanced _ _ _ _ a))
    exact h (by rw [he, zero_mul, map_zero])

public theorem bill_price (x : Sheet E A) (P : Panel E ι) :
    bill σ.p (R.extend σ.b s) (x.map C * P.sheet σ.b X) = bill σ.p s x + R.price σ P := by
  simpa only [sheet_map, map_X, price] using R.bill_independent σ s x (P.sheet σ.b X)

private theorem restore {P : Panel E ι} {x : Sheet E A} {y z}
    (h : P.Available σ s x y) :
    Under σ.p s (x * P.sheet σ.b z) (x * P.sheet σ.b (fun i => z i + y i)) := by
  let w := P.sheet σ.b (fun i => z i + y i)
  have g : P.Available σ s (x * w) z := by
    intro j
    have a := (Available.self (σ := σ) (P := P) (s := s)
      (y := fun i => z i + y i)).left x j
    rw [dot_add] at a
    simpa only [add_sub_cancel_right] using a.sub (h.right w j)
  exact (((P.del σ s _).del_right x).mul_right _).trans g.free

/-- Comparison of increments with independent polynomials. -/
public theorem increment (hok : CutOK K R.q) {P : Panel E ι} (Q : Panel E ι)
    {x : Sheet E A} {y : ι → A} (hid : ∀ i, Hidden R.q s (y i))
    (hr : R.panel.Available σ s x y)
    (hp : P.Available σ s x y) :
    bill σ.p s (x * Q.sheet σ.b y) + R.price σ P ≤
    bill σ.p s x + R.price σ (P+Q) := by
  let B := bill σ.p (R.extend σ.b s)
  let z : ι → MvPolynomial ι A := fun i => X i + C (y i)
  let u := x.map C * (P+Q).sheet σ.b X
  rw [← R.bill_price, ← R.bill_price]
  calc
    _ ≤ B (P.sheet σ.b X * (x.map C * Q.sheet σ.b z)) := by
      rw [mul_comm]
      have h := R.specialize_le σ s P (x.map C * Q.sheet σ.b z)
      have xx : (x.map C).map (constantCoeff (σ := ι)) = x := by simp [Sheet.map_map]; exact x.map_id
      rw [Sheet.map_mul_hom (f := constantCoeff), xx, sheet_map,
        show (fun i => constantCoeff (z i)) = y by ext; simp [z]] at h
      exact h
    _ ≤ B (x.map C * (P+Q).sheet σ.b z) := by
      rw [sheet_add, ← mul_assoc, ← mul_assoc, mul_comm _ (x.map C)]
      exact restore σ _ (hp.lift R) _
    _ ≤ B (R.taps σ.b (fun i => C (y i)) * u) := by
      rw [show x.map C * (P+Q).sheet σ.b z = u.map (shear y) by simp [u, Sheet.map_mul_hom,
        Sheet.map_map, sheet_map, z]]
      exact R.shear_le s y σ hok hid u
    _ ≤ _ := by
      rw [show u = _ from rfl, ← mul_assoc, ← panel_sheet, mul_comm _ (x.map C)]
      exact (hr.lift R).free _


public theorem price_cast {P} (h : R.price σ P < ⊤) :
    ((R.price σ P).toReal : EReal) = R.price σ P :=
  EReal.coe_toReal h.ne ((by simp : (⊥ : EReal) < 0).trans_le (R.price_nonneg σ P)).ne'

public theorem pays (hok : CutOK K R.q) {P : Panel E ι} (Q : Panel E ι)
    {x : Sheet E A} {y : ι → A} (hid : ∀ i, Hidden R.q s (y i))
    (hr : R.panel.Available σ s x y)
    (hp : P.Available σ s x y)
    (h : R.price σ P < ⊤) {c : ℝ}
    (hc : R.price σ (P+Q) ≤ R.price σ P + c) :
    Pays σ.p s x (Q.sheet σ.b y) c := by
  intro z
  rw [mul_right_comm]
  have cancel : AddLECancellable (R.price σ P) :=
    R.price_cast σ h ▸ EReal.addLECancellable_coe _
  apply cancel.add_le_add_iff_right.mp
  rw [add_assoc, add_comm (c : EReal)]
  exact (R.increment σ s hok Q hid (hr.right z) (hp.right z)).trans
    (add_le_add le_rfl hc)

public theorem increment_empty (hok : CutOK K R.q) (Q : Panel E ι)
    {x : Sheet E A} {y : ι → A} (hid : ∀ i, Hidden R.q s (y i))
    (hr : R.panel.Available σ s x y) :
    bill σ.p s (x * Q.sheet σ.b y) ≤ bill σ.p s x + R.price σ Q := by
  have h := R.increment σ s hok Q hid hr Available.zero
  simpa only [bill_base_one, add_zero, price, sheet_add, sheet_zero, one_mul] using h

end OAI.NumberTheory.Langlands.Bose.Roots

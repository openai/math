module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Partial length in finite products, cohomology and Euler characteristics
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits HomologicalComplex

open scoped ENNReal
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [PartialLength C]

attribute [local instance] Abelian.hasFiniteBiproducts


section Products
variable {J : Type*} (X : J → C)

/- Following Len.len_biproduct. -/
private lemma biproduct_good [Fintype J] (h : ∀ j, AdmitsLen (X j)) :
    AdmitsLen (⨁ X) ∧ plen (⨁ X) = ∑ j, plen (X j) := by
  classical
  induction n : Fintype.card J using Nat.strong_induction_on generalizing J with
  | h _ ih =>
    cases isEmpty_or_nonempty J with
    | inl hj =>
      have z := (IsZero.iff_id_eq_zero (⨁ X)).mpr (biproduct.hom_ext _ _ fun j => isEmptyElim j)
      rw [Fintype.sum_empty]
      exact ⟨.of_isZero z, plen_of_isZero z⟩
    | inr hj =>
      obtain ⟨i⟩ := hj
      obtain ⟨a,e⟩ := ih (Fintype.card {j // j ≠ i})
        ((Fintype.card_subtype_lt (x := i) (by simp)).trans_eq n)
        (Subtype.restrict (· ≠ i) X) (fun _ => h _) rfl
      let f := cokernelBiproductιIso X i
      constructor
      · exact .X₂ (.mk (ShortComplex.exact_cokernel (biproduct.ι X i))) (h i) (a.iso f.symm)
      · rw [plen_of_mono (biproduct.ι X i) (h i), plen_iso f, e]
        have r := Fintype.sum_subtype_add_sum_subtype (· = i) (fun j => plen (X j))
        rw [@Fintype.sum_unique _ _ (Subtype.fintype (· = i)) _ _] at r
        exact r


lemma admitsLen_biproduct [Finite J] :
    AdmitsLen (⨁ X) ↔ ∀ j, AdmitsLen (X j) := by
  let := Fintype.ofFinite J
  exact ⟨fun h j => h.retract ⟨_,_,biproduct.ι_π_self X j⟩, fun h => (biproduct_good X h).1⟩

lemma plen_biproduct [Fintype J] :
    plen (⨁ X) = ∑ j, plen (X j) := by
  by_cases h : ∀ j, AdmitsLen (X j)
  · exact (biproduct_good X h).2
  rw [plen_of_not_admitsLen (mt (admitsLen_biproduct X).mp h)]
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact le_antisymm ((plen_of_not_admitsLen hj) ▸
    Finset.single_le_sum (f := fun j => plen (X j)) (fun _ _ => zero_le) (Finset.mem_univ j)) le_top

lemma AdmitsLen.prod [Finite J] (h : ∀ j, AdmitsLen (X j)) :
    AdmitsLen (∏ᶜ X) :=
  ((admitsLen_biproduct X).mpr h).iso (biproduct.isoProduct X)

lemma plen_prod [Fintype J] :
    plen (∏ᶜ X) = ∑ j, plen (X j) :=
  (plen_iso (biproduct.isoProduct X)).symm.trans (plen_biproduct X)

lemma FinLen.prod [Finite J] (h : ∀ j, FinLen (X j)) :
    FinLen (∏ᶜ X) := by
  let := Fintype.ofFinite J
  rw [FinLen,plen_prod,ENNReal.sum_ne_top]
  exact fun j _ => h j

lemma flen_prod [Fintype J] (h : ∀ j, FinLen (X j)) :
    flen (∏ᶜ X) = ∑ j, flen (X j) := by
  rw [flen,plen_prod]; exact ENNReal.toReal_sum fun j _ => h j

end Products

section ShortComplex
variable (S : ShortComplex C)

private def cok : S.homology ≅ cokernel S.toCycles :=
  S.homologyIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)

lemma AdmitsLen.short_homology (h₁ : AdmitsLen S.X₁)
    (h₂ : AdmitsLen S.X₂) (h₃ : AdmitsLen S.X₃) :
    AdmitsLen S.homology :=
  (h₁.cokernel S.toCycles ((h₂.kernel S.g h₃).iso S.cyclesIsoKernel.symm)).iso (cok S).symm

lemma FinLen.short_homology (h₁ : FinLen S.X₁)
    (h₂ : FinLen S.X₂) (h₃ : FinLen S.X₃) :
    FinLen S.homology :=
  (h₁.cokernel S.toCycles ((h₂.kernel S.g h₃).iso S.cyclesIsoKernel.symm)).iso (cok S).symm


lemma flen_short_homology (h₁ : FinLen S.X₁)
    (h₂ : FinLen S.X₂) (h₃ : FinLen S.X₃) :
    flen S.X₂ = flen S.homology + flen (image S.f) + flen (image S.g) := by
  let e : image S.toCycles ≅ image S.f :=
    image.isoStrongEpiMono (factorThruImage S.toCycles) (image.ι S.toCycles ≫ S.iCycles)
      (by rw [← Category.assoc, image.fac, S.toCycles_i])
  have c := (h₂.kernel S.g h₃).iso S.cyclesIsoKernel.symm
  rw [flen_kernel_image _ h₂ h₃, ← flen_iso S.cyclesIsoKernel,
    flen_image_cokernel _ h₁ c, flen_iso (cok S), flen_iso e]
  ring

end ShortComplex

section Complex
variable {I : Type*} {c : ComplexShape I} (X : HomologicalComplex C c)

lemma AdmitsLen.homology (h : ∀ j, AdmitsLen (X.X j)) (i) :
    AdmitsLen (X.homology i) :=
  .short_homology (X.sc i) (h _) (h _) (h _)

lemma FinLen.homology (h : ∀ j, FinLen (X.X j)) (i) :
    FinLen (X.homology i) :=
  .short_homology (X.sc i) (h _) (h _) (h _)

lemma flen_term (h : ∀ j, FinLen (X.X j)) (i) :
    flen (X.X i) = flen (X.homology i) + flen (image (X.d (c.prev i) i)) +
      flen (image (X.d i (c.next i))) :=
  flen_short_homology (X.sc i) (h _) (h _) (h _)

end Complex


section Euler
variable (X : CochainComplex C ℤ)

private lemma cancel_alt (u v : ℕ → ℝ) (h : ∀ i, v (i+1) = u i) (z : v 0 = 0) (n) :
    (∑ i ∈ Finset.range (n+1), (-1)^i * v i) +
    (∑ i ∈ Finset.range (n+1), (-1)^i * u i) = (-1)^n * u n := by
  rw [Finset.sum_range_succ' (fun i => (-1)^i * v i), z, mul_zero, add_zero,
    Finset.sum_range_succ (fun i => (-1)^i * u i), ← add_assoc, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero (fun i _ => by rw [h,pow_succ]; ring), zero_add]


lemma flen_euler (h : ∀ i, FinLen (X.X i))
    (low : IsZero (X.X (-1))) (n : ℕ) (high : IsZero (X.X (n+1))) :
    ∑ i ∈ Finset.range (n+1), (-1)^i * flen (X.homology (i:ℤ)) =
      ∑ i ∈ Finset.range (n+1), (-1)^i * flen (X.X (i:ℤ)) := by
  have nx (j) : (ComplexShape.up ℤ).next j = j+1 := ComplexShape.next_eq' _ rfl
  have pr (j) : (ComplexShape.up ℤ).prev j = j-1 := ComplexShape.prev_eq' _ (sub_add_cancel _ _)
  have eq (i) : flen (X.X i) = flen (X.homology i) + flen (image (X.d (i-1) i)) +
      flen (image (X.d i (i+1))) := by rw [flen_term X h,nx,pr]
  simp_rw [eq, mul_add, Finset.sum_add_distrib]
  rw [add_assoc,cancel_alt]
  · have z := IsZero.of_mono (image.ι (X.d n (n+1))) high
    simp [flen_of_isZero z]
  · intro i
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  · have z := IsZero.of_epi (factorThruImage (X.d (-1) 0)) low
    simp [flen_of_isZero z]

lemma flen_top (h : ∀ i, FinLen (X.X i))
    (low : IsZero (X.X (-1))) (n : ℕ) (high : IsZero (X.X (n+1)))
    (exact : ∀ i : ℤ, i < n → X.ExactAt i) :
    flen (X.homology n) =
      (-1)^n * ∑ i ∈ Finset.range (n+1), (-1)^i * flen (X.X (i:ℤ)) := by
  rw [← flen_euler X h low n high, Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [zero_add,← mul_assoc,← mul_pow]
    simp
  · intro i hi
    rw [flen_of_isZero (exact i (by simpa using hi)).isZero_homology,mul_zero]

end Euler


section Cells
variable {I : Type*} [Preorder I] (c : Cell I) (X : I ⥤ C)

lemma AdmitsLen.cell [Finite I] (h : ∀ i, AdmitsLen (X.obj i)) (j) :
    AdmitsLen ((c.cochain X).X j) :=
  .prod (fun i : {i // c.deg i = j} => X.obj i) (fun _ => h _)

lemma FinLen.cell [Finite I] (h : ∀ i, FinLen (X.obj i)) (j) :
    FinLen ((c.cochain X).X j) :=
  .prod (fun i : {i // c.deg i = j} => X.obj i) (fun _ => h _)

variable [Fintype I]
open Finset

lemma Cell.flen_term (h : ∀ i, FinLen (X.obj i)) (j) :
    flen ((c.cochain X).X j) = ∑ i, if c.deg i = j then flen (X.obj i) else 0 := by
  rw [← sum_filter]
  rw [sum_subtype _ (p := fun i => c.deg i = j) (by simp)]
  exact flen_prod _ (fun _ => h _)

lemma Cell.flen_euler (h : ∀ i, FinLen (X.obj i)) (n : ℕ)
    (d : I → ℕ) (deg : ∀ i, c.deg i = d i) (bound : ∀ i, d i ≤ n) :
    ∑ k ∈ range (n+1), (-1)^k * flen ((c.cochain X).X (k:ℤ)) =
      ∑ i, (-1)^(d i) * flen (X.obj i) := by
  simp_rw [c.flen_term X h, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp_rw [deg,Nat.cast_inj]
  simp [bound]


omit [PartialLength C] in
private lemma term_zero (i) (h : ∀ j, c.deg j ≠ i) : IsZero ((c.cochain X).X i) :=
  (IsZero.iff_id_eq_zero _).mpr (c.π_ext X fun j e => (h j e).elim)

lemma Cell.flen_top (h : ∀ i, FinLen (X.obj i)) (n : ℕ)
    (d : I → ℕ) (deg : ∀ i, c.deg i = d i) (bound : ∀ i, d i ≤ n)
    (exact : ∀ j : ℤ, j < n → (c.cochain X).ExactAt j) :
    flen ((c.cochain X).homology n) =
      (-1)^n * ∑ i, (-1)^(d i) * flen (X.obj i) := by
  rw [← c.flen_euler X h n d deg bound]
  refine SharedCat.flen_top _ (.cell c X h) ?_ _ ?_ exact
  · exact term_zero _ _ _ (fun i => by rw [deg]; omega)
  · exact term_zero _ _ _ (fun i => by rw [deg]; have := bound i; omega)

end Cells

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitsProfile
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Equational criterion applied to spectral weight vectors

Flatness for p-torsion equations means that scalar implications
between constraints (linear conditions modulo digit rectangles or
similar balls) are still valid on a vector with coordinates in the digit
algebra. This is used on the vector of projected weights in **one cell**,
in place of a fiber module construction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading

open TensorProduct

variable {p : ℕ} [Fact p.Prime]
variable {S : Type*} [CommRing S] [Algebra (AinfC p) S]
local notation "R" => AinfC p
variable {X : Type}

/-- Vector in the span of the given submodule. -/
def Contained (w : X → S) (U : Submodule R (X → R)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → X → R) (t : ι → S),
    (∀ i, w i = ∑ j, a j i • t j) ∧ ∀ j, a j ∈ U

variable {w : X → S} {U V : Submodule (AinfC p) (X → AinfC p)}

lemma Contained.mono (h : Contained w U) (le : U ≤ V) : Contained w V := by
  obtain ⟨_,_,_,_,hw,hu⟩ := h
  exact ⟨_,_,_,_,hw,fun j => le (hu j)⟩

variable [Finite X]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]

lemma contained_top (w : X → S) : Contained w (⊤ : Submodule R _) := by
  classical
  let := Fintype.ofFinite X
  exact ⟨X,inferInstance,fun j => Pi.single j 1, w, by simp [Pi.single_apply], by simp⟩

private lemma tensor_expand {ι : Type} [Fintype ι] {a : ι → X → R} {t : ι → S}
    (hw : ∀ i, w i = ∑ j, a j i • t j) (y : X → M) :
    (∑ᶠ i, y i ⊗ₜ[R] w i) = ∑ j, combine p y (a j) ⊗ₜ[R] t j := by
  let := Fintype.ofFinite X
  simp_rw [hw, combine_apply, finsum_eq_sum_of_fintype, tmul_sum, sum_tmul,
    tmul_smul, smul_tmul']
  rw [Finset.sum_comm]

lemma Contained.tensor_zero (y : X → M)
    (h : Contained w (LinearMap.ker (combine p y))) :
    ∑ᶠ i, y i ⊗ₜ[R] w i = 0 := by
  obtain ⟨_,_,_,_,hw,hy⟩ := h
  rw [tensor_expand hw]
  exact Finset.sum_eq_zero fun j _ => by rw [LinearMap.mem_ker.mp (hy j),zero_tmul]

lemma Torsion.quotient {V : Submodule R M} (hv : Torsion p V) :
    ∃ k : ℕ, ∀ z : M ⧸ V, (p : R)^k • z = 0 := by
  obtain ⟨k,hk⟩ := hv
  refine ⟨k,fun z => ?_⟩
  obtain ⟨b,rfl⟩ := V.mkQ_surjective z
  rw [← map_smul,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact hk b

variable (flat : DigitFlat p (AinfC p) S)
include flat

private lemma intersect (h : Contained w U)
    (hk : ∃ k : ℕ, ∀ z : M, (p : R)^k • z = 0)
    (y : X → M) (he : ∑ᶠ i, y i ⊗ₜ[R] w i = 0) :
    Contained w (U ⊓ LinearMap.ker (combine p y)) := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨ι,_,a,t,hw,hu⟩ := h
  rw [tensor_expand hw] at he
  obtain ⟨n,b,r,ht,hb⟩ := flat k _ _ hk he
  refine ⟨Fin n,inferInstance,fun l => ∑ j, b j l • a j,r, ?_,fun l => ⟨?_,?_⟩⟩
  · intro i
    simp_rw [hw,ht,Finset.smul_sum,Finset.sum_apply,Finset.sum_smul,Pi.smul_apply,
      smul_eq_mul, smul_smul]
    rw [Finset.sum_comm]
    simp [mul_comm]
  · exact U.sum_mem fun j _ => U.smul_mem _ (hu j)
  · simp [hb]

lemma contained_iff (hk : ∃ k : ℕ, ∀ z : M, (p : R)^k • z = 0) (y : X → M) :
    Contained w (LinearMap.ker (combine p y)) ↔ ∑ᶠ i, y i ⊗ₜ[R] w i = 0 :=
  ⟨fun h => h.tensor_zero y, fun he =>
    (intersect flat (contained_top w) hk y he).mono inf_le_right⟩

lemma contained_inf (hv : Torsion p V) (hu : Contained w U) (hv' : Contained w V) :
    Contained w (U ⊓ V) := by
  classical
  let y i := V.mkQ (Pi.single i 1)
  have e : LinearMap.ker (combine p y) = V := by rw [combine_of_linear,Submodule.ker_mkQ]
  rw [← e]
  exact intersect flat hu hv.quotient y (Contained.tensor_zero y (by rw [e]; exact hv'))

lemma contained_finset_inf {ι : Type} (s : Finset ι) {U : ι → Submodule R (X → R)}
    (h : ∀ i, Torsion p (U i)) :
    Contained w (s.inf U) ↔ ∀ i ∈ s, Contained w (U i) := by
  classical
  refine ⟨fun hh i hi => hh.mono (Finset.inf_le hi), ?_⟩
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact fun _ => contained_top w
  | insert i s _ ih =>
    rw [Finset.inf_insert, inf_comm]
    exact fun hg => contained_inf flat (h i) (ih fun j hj => hg j (by simp [hj])) (hg i (by simp))

lemma contained_iInf {ι : Type} [Finite ι] {U : ι → Submodule R (X → R)}
    (h : ∀ i, Torsion p (U i)) :
    Contained w (⨅ i, U i) ↔ ∀ i, Contained w (U i) := by
  let := Fintype.ofFinite ι
  simpa [Finset.inf_eq_iInf] using contained_finset_inf flat (w := w) Finset.univ h

lemma contained_tensor {V : Submodule R M}
    (hv : Torsion p V) (y : X → M) :
    Contained w (V.comap (combine p y)) ↔ ∑ᶠ i, V.mkQ (y i) ⊗ₜ[R] w i = 0 := by
  classical
  have e : V.mkQ.comp (combine p y) = combine p (fun i => V.mkQ (y i)) :=
    linear_ext (by simp)
  have ker := congrArg LinearMap.ker e
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at ker
  rw [ker]
  exact contained_iff flat hv.quotient _

lemma contained_ideal {I : Ideal R} (hi : Torsion p I) (y : X → R) :
    Contained w (Submodule.comap (combine p y) I) ↔
      (∑ᶠ i, y i • w i) ∈ I.map (algebraMap R S) := by
  let := Fintype.ofFinite X
  rw [contained_tensor flat hi, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← (quotTensorEquivQuotSMul S I).map_eq_zero_iff, map_sum]
  change (∑ i, quotTensorEquivQuotSMul S I (Ideal.Quotient.mk I (y i) ⊗ₜ[R] w i)) = 0 ↔ _
  simp_rw [quotTensorEquivQuotSMul_mk_tmul]
  change (∑ i, (I • (⊤ : Submodule R S)).mkQ (y i • w i)) = 0 ↔ _
  rw [← map_sum, ← LinearMap.mem_ker, Submodule.ker_mkQ, Ideal.smul_top_eq_map]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading

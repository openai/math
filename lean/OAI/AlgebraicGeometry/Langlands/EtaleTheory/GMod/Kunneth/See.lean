module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded

/-! # Extracting a Künneth coefficient -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GMod.Kunneth

open TensorProduct

variable {K : Type} [CommRing K] {A B C : GMod K} {f : A.Bilin B C} {i j n : ℕ}

def see (h : Kunneth f) (e : i+j=n) : C n →ₗ[K] A i ⊗[K] B j :=
  LinearMap.proj (R:=K) (φ := fun s : Split n => A s.i ⊗[K] B s.j) ⟨i,j,e⟩ ∘ₗ
    (h.equiv n).symm.toLinearMap

lemma see_self (h : Kunneth f) (e : i+j=n) (x y) :
    h.see e (f e x y) = x ⊗ₜ y := by
  rw [← h.equiv_tmul]
  simp [see,tmul]

lemma see_other (h : Kunneth f) (e : i+j=n) {a b} (ne : b ≠ j) (l : a+b=n) (x y) :
    h.see e (f l x y) = 0 := by
  have k : (⟨i,j,e⟩ : Split n) ≠ ⟨a,b,l⟩ := fun eq => ne (congrArg Split.j eq.symm)
  rw [← h.equiv_tmul]
  simp [see,tmul,k]

lemma sees (h : Kunneth f) {x y : C n}
    (k : ∀ {i j} (e : i+j=n), h.see e x = h.see e y) : x = y :=
  (h.equiv n).symm.injective (funext fun s => k s.eq)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GMod.Kunneth

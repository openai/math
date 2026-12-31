module

public import OAI.NumberTheory.Langlands.Permit
public import OAI.NumberTheory.Langlands.FPi
public import OAI.ArithmeticGeometry.Langlands.Word.Card
public import OAI.NumberTheory.Langlands.Hub
import OAI.ArithmeticGeometry.Langlands.Word.Structure

/-!
# Free-word alphabets
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.WordFree

open ArithmeticGeometry.Langlands

variable {ℓ k : ℕ} {X Y : ALab finiteKit}

lemma via (h : WordFree ℓ k Y) (e : X ≃+ Y) : WordFree ℓ k X := by
  obtain ⟨ι,hι,⟨f⟩⟩ := h
  exact ⟨ι,hι,⟨e.trans f⟩⟩

lemma prod (hx : WordFree ℓ k X) (hy : WordFree ℓ k Y) :
    WordFree ℓ k (X.prod Y) := by
  obtain ⟨ι,hι,⟨e⟩⟩ := hx
  obtain ⟨κ,hκ,⟨f⟩⟩ := hy
  let Z := ZMod (ℓ ^ k)
  let g : (ι ⊕ κ → Z) ≃+ (ι → Z) × (κ → Z) :=
    ⟨Equiv.sumArrowEquivProdArrow ..,fun _ _ => rfl⟩
  exact ⟨ι ⊕ κ,inferInstance,⟨(e.prodCongr f).trans g.symm⟩⟩

lemma fpi {ι : Type} [Finite ι] {A : ι → ALab finiteKit}
    (h : ∀ i, WordFree ℓ k (A i)) : WordFree ℓ k (ALab.fpi A) := by
  choose J hJ hf using h
  let Z := ZMod (ℓ ^ k)
  let g : (Sigma J → Z) ≃+ ((i : ι) → J i → Z) :=
    ⟨Equiv.piCurry (fun i (_ : J i) => Z),fun _ _ => rfl⟩
  exact ⟨Sigma J,Fintype.ofFinite _,⟨(AddEquiv.piCongrRight fun i => (hf i).some).trans g.symm⟩⟩

lemma pi (h : WordFree ℓ k X) (ι : Type) [Finite ι] :
    WordFree ℓ k (.ofFinite (ι → X)) :=
  fpi (A := fun _ : ι => X) (_root_.Function.const _ h)

lemma word (D : Hub) (k : ℕ) :
    WordFree D.ℓ k (.ofFinite (D.W k)) :=
  ⟨_,inferInstanceAs (Fintype (Fin (absDegree D.K))),⟨(Word.coordEquiv D.K k).toAddEquiv⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.WordFree

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Dinner


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

variable [Length.Complete C] [Length.Multiplicative C] [SymmetricCategory C]

theorem Ready.table (h : Ready W f) (A : Type) [Infinite A] : Nonempty (Table W A) := by
  exact dinner h A

theorem Ready.menu (h : Ready W f) (I : Type) [Fintype I] : Nonempty (Menu W I) := by
  obtain ⟨t⟩ := h.table (I ⊕ ℕ)
  exact ⟨t.menu Function.Embedding.inl⟩

lemma Ready.system (h : Ready W f) [Fintype I] : Nonempty (System W f I) := by
  obtain ⟨m⟩ := h.menu I
  let S := m.sys (fun _ => h.top)
  exact ⟨⟨S.R, by simpa [Ready.top] using S.stat, S.rect⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic

module

public import OAI.NumberTheory.Langlands.DG.DGShrink
public import OAI.NumberTheory.Langlands.DG.Enh

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Strictification of enhanced functors: API.
-/

open CategoryTheory

/-- Strictification theorem. -/
class StrictifyLaw : Prop where
  strictify {C D : DGCat.{0}} [Stable C] [Stable D] (F : Enh C D) :
    ∃ (R : DGCat.{0}) (p : Strict R C) (q : Strict R D),
      Stable R ∧ p.QEquiv ∧ q.Fib ∧ Nonempty (F.comp p.enh ≅ q.enh)

/-- Strictification on a small source, also for a large target (without fibration). -/
theorem DGCat.Obj.strictify [StrictifyLaw]
    {C : DGCat.{0}} {D : DGCat} [Stable C] [Stable D] (F : Enh C D) :
    ∃ (R : DGCat.{0}) (p : Strict R C) (q : Strict R D),
      Stable R ∧ p.QEquiv ∧ Nonempty (F.comp p.enh ≅ q.enh) := by
  obtain ⟨D',ι,F,s,_,rfl⟩ := Diag.factor_small F
  obtain ⟨R,p,q,s',hp,_,⟨e⟩⟩ := StrictifyLaw.strictify F
  refine ⟨R,p,ι.comp q,s',hp,?_⟩
  rw [← Strict.post_comp,Strict.comp_enh,Strict.enh_comp]
  exact ⟨(ι.post R.bar).h.mapIso e⟩

end OAI.NumberTheory.Langlands.DG

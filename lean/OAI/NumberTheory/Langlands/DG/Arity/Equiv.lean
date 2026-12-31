module

public import OAI.NumberTheory.Langlands.DG.Arity.Generators

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits




section

variable {C : Type*} {D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.IsEquivalence]

theorem equiv_sum : SumPres F := by
  intro I x y j s z
  let A : F ⊣ F.asEquivalence.inverse := F.asEquivalence.toAdjunction
  have e : Equiv.piCongrRight (fun i => A.homEquiv (x i) z)
        ∘ (fun f => fun i => F.map (j i) ≫ f)
      = (fun f => fun i => j i ≫ f) ∘ A.homEquiv y z :=
    funext fun _ => funext fun i => A.homEquiv_naturality_left ..
  rw [← (Equiv.piCongrRight (fun i => A.homEquiv (x i) z)).bijective.of_comp_iff',e]
  exact (s _).comp (A.homEquiv ..).bijective

end

variable {C : DGCat} {D : DGCat} (F : Strict C D) [F.h.IsEquivalence]

theorem reflects_iso {X : D.Obj} {Y : C.Obj} (e : X ≅ F.obj Y) :
    F.Reflects e.hom :=
  fun Z => e.symm.homFromEquiv.bijective.comp (show Function.Bijective (fun f : Y ⟶ Z => F.h.map f) from ⟨F.h.map_injective,F.h.map_surjective⟩)

theorem FinSupp.back {X : D.Obj} {Y : C.Obj} (k : FinSupp X) (e : X ≅ F.obj Y) :
    FinSupp Y :=
  k.reflect (reflects_iso F e) (equiv_sum F.h)


variable [Stable C]

theorem FinSupp.shift {X : C.Obj} (k : FinSupp X) (n : ℤ) :
    FinSupp (C.triCat.shift X n) := by
  obtain ⟨e⟩ := C.triCat.shift_add X n (-n)
  rw [add_neg_cancel,TriCat.shift_zero] at e
  exact k.back (C.shiftF (-n)) (e ≪≫ (C.shift _ _).tri_iso.some.symm)

end Arity
end OAI.NumberTheory.Langlands.DG

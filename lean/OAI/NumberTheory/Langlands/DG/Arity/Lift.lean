module

public import OAI.NumberTheory.Langlands.DG.Arity.Generators

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {C : DGCat} [Stable C]


variable {X Y Z W : C.Obj}

def PostIso (W : C.Obj) (f : X ⟶ Y) : Prop := Function.Bijective (fun x : W ⟶ X => x ≫ f)

/-- If f injective from the loop probe, every map from W to its cone
comes via Y. -/
theorem lift {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : C.triCat.tri f g) {U : C.Obj} (s : C.triCat.susp U W)
    (inj : ∀ h : U ⟶ X, h ≫ f = 0 → h = 0) (k : W ⟶ Z) :
    ∃ p, p ≫ g = k := by
  obtain ⟨q,tq⟩ := DGCat.Tri.full t
  have a : C.triCat.tri g q := tq.rotate.tri
  have b : C.triCat.tri q (-C.S.map f) := tq.rotate.rotate.tri
  have z : q ≫ C.S.map f = 0 := by simpa using b.comp
  obtain ⟨e⟩ := (C.susp_S U).iso s
  obtain ⟨h,d⟩ := C.S.map_surjective (e.hom ≫ k ≫ q)
  have n : h ≫ f = 0 := C.S.map_injective (by
    rw [Functor.map_comp,d,C.S.map_zero,Category.assoc,Category.assoc,z,comp_zero,comp_zero])
  apply a.lift
  rw [← cancel_epi e.hom,← d,inj h n,C.S.map_zero,comp_zero]

theorem cone_orth {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : C.triCat.tri f g) (h : ∀ n, PostIso (C.triCat.shift W n) f) : Orth W Z := by
  refine (orth_left _ _).mpr (fun n => ?_)
  have z (k : C.triCat.shift W n ⟶ Z) : k = 0 := by
    obtain ⟨p,rfl⟩ := lift t (C.triCat.susp_shift' W n)
      (fun _ e => (h _).1 (e.trans (zero_comp ..).symm)) k
    obtain ⟨q,rfl⟩ := (h n).2 p
    rw [Category.assoc,t.comp,comp_zero]
  exact ⟨fun a b => (z a).trans (z b).symm⟩

theorem CompactGen.iso {I : Type} {G : I → C.Obj} (k : CompactGen G) (f : X ⟶ Y)
    (h : ∀ i n, PostIso (C.triCat.shift (G i) n) f) : IsIso f := by
  obtain ⟨_,_,t⟩ := C.triCat.cone f
  exact t.iso₁ (k.detect _ (fun i => cone_orth t (h i)))

end Arity
end OAI.NumberTheory.Langlands.DG

module

public import OAI.NumberTheory.Langlands.DG.Arity.Approx

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


variable {C : DGCat} [Stable C] {G : I → C.Obj}

/-- Probes and their shifts. -/
def shifts (G : I → C.Obj) (p : I × ℤ) : C.Obj := C.triCat.shift (G p.1) p.2

theorem shifts_compact (h : ∀ i, FinSupp (G i)) (p) : FinSupp (shifts G p) :=
  (h p.1).shift p.2

namespace Approx

variable {D : DGCat} {F : C.Obj ⥤ D.Obj} {Y : C.Obj} {X : D.Obj} {u : F.obj Y ⟶ X}

theorem iso (a : Approx (shifts G) F u) (k : CompactGen G)
    {Z} {v : F.obj Z ⟶ X} (b : Approx (shifts G) F v) {m : Y ⟶ Z}
    (e : F.map m ≫ v = u) : IsIso m := by
  apply k.iso
  intro i n
  have h : (fun f : shifts G (i,n) ⟶ Z => F.map f ≫ v) ∘ (fun g => g ≫ m) =
      (fun g => F.map g ≫ u) := funext (fun g => by
        rw [Function.comp_apply,F.map_comp,Category.assoc,e])
  exact ((b (i,n)).of_comp_iff' _).mp (h.symm ▸ a (i,n))

variable [HasCoproducts.{0} C.Obj] [Stable D] [F.Additive]

theorem surj (a : Approx (shifts G) F u) (k : CompactGen G)
    (s : SumPres F) (e : Exact F) {Z} (v : F.obj Z ⟶ X) :
    ∃ f : Z ⟶ Y, F.map f ≫ u = v := by
  let W : Bool → C.Obj := fun | false => Y | true => Z
  let q : ∀ i, F.obj (W i) ⟶ X := fun | false => u | true => v
  obtain ⟨T,w,_,b,h⟩ := over s e Closed.top (fun _ => trivial) (shifts_compact k.compact)
    W (fun _ => trivial) q
  obtain ⟨i,hi⟩ : ∃ i : Y ⟶ T, F.map i ≫ w = u := h false
  obtain ⟨j,hj⟩ : ∃ j : Z ⟶ T, F.map j ≫ w = v := h true
  have := a.iso k b hi
  refine ⟨j ≫ inv i,?_⟩
  rw [← hi,← Category.assoc,← F.map_comp,Category.assoc,IsIso.inv_hom_id,Category.comp_id,hj]

theorem bijective (a : Approx (shifts G) F u) (k : CompactGen G)
    (s : SumPres F) (e : Exact F) (Z) :
    Function.Bijective (fun f : Z ⟶ Y => F.map f ≫ u) := by
  refine ⟨?_,a.surj k s e⟩
  intro f g h
  have z : F.map (f-g) ≫ u = 0 := by
    rw [F.map_sub,Preadditive.sub_comp,sub_eq_zero]; exact h

  obtain ⟨T,q,t⟩ := C.triCat.cone (f-g)
  obtain ⟨w,r⟩ := (e t).desc z
  obtain ⟨p,rfl⟩ := a.surj k s e w
  rw [← Category.assoc,← F.map_comp] at r
  have := a.iso k a r
  apply sub_eq_zero.mp
  rw [← cancel_mono (q ≫ p),← Category.assoc,t.comp,zero_comp,zero_comp]

end Approx

/-- Brown for strict functors. -/
theorem CompactGen.brown [HasCoproducts.{0} C.Obj] (k : CompactGen G)
    {D : DGCat} [Stable D] {F : Strict C D} (s : SumPres F.h) (X) :
    F.HasCoreflection X := by
  obtain ⟨_,_,_,a⟩ := Approx.absolute s F.exact Closed.top (fun _ => trivial)
    (shifts_compact k.compact) X
  exact ⟨_,_,a.bijective k s F.exact⟩

end Arity
end OAI.NumberTheory.Langlands.DG

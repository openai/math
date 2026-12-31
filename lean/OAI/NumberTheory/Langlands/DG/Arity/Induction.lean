module

public import OAI.NumberTheory.Langlands.DG.Arity.Brown
public import OAI.NumberTheory.Langlands.DG.Arity.Idempotent

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


variable {C : DGCat} [Stable C] [HasCoproducts.{0} C.Obj]
  {G : I → C.Obj} {P : C.Obj → Prop}

theorem cellular (g : ∀ i, FinSupp (G i)) (c : Closed P)
    (p : ∀ i n, P (C.triCat.shift (G i) n)) (X : C.Obj) :
    ∃ Y, ∃ f : Y ⟶ X, P Y ∧ ∀ i n, PostIso (C.triCat.shift (G i) n) f := by
  obtain ⟨Y,f,h,a⟩ := Approx.absolute (F := 𝟭 C.Obj)
    (fun {_ _ _ _} s => s) (fun {_ _ _ _ _} t => t)
    c (G := shifts G) (fun _ => p ..) (shifts_compact g) X
  exact ⟨Y,f,h,fun i n => a (i,n)⟩

theorem CompactGen.all (k : CompactGen G) (c : Closed P)
    (p : ∀ i n, P (C.triCat.shift (G i) n)) (X) : P X := by
  obtain ⟨Y,f,h,a⟩ := cellular k.compact c p X
  have := k.iso f a
  exact c.iso (asIso f) h

theorem Closed.retract (c : Closed P) {X Y} (i : Y ⟶ X) (p : X ⟶ Y) (w : i ≫ p = 𝟙 Y)
    (h : P X) : P Y := by
  have he : (p ≫ i) ≫ p ≫ i = p ≫ i := by
    rw [Category.assoc,← Category.assoc i,w,Category.id_comp]
  obtain ⟨Z,j,q,t,e,a⟩ := split_idem (C := C.triCat) (sigma_sums (fun _ => X)) (p ≫ i) he
  have s := c.sigma (fun _ : ℕ => X) (fun _ => h)
  refine c.iso ⟨j ≫ p,i ≫ q,?_,?_⟩ (c.cone a s s)
  · rw [Category.assoc,← Category.assoc p,← e,Category.assoc,t,Category.comp_id,t]
  · rw [Category.assoc,← Category.assoc q,e,Category.assoc,w,Category.comp_id,w]

theorem localize (g : ∀ i, FinSupp (G i)) (c : Closed P)
    (p : ∀ i n, P (C.triCat.shift (G i) n)) (X : C.Obj)
    (h : ∀ Z, (∀ i, Orth (G i) Z) → Subsingleton (X ⟶ Z)) : P X := by
  obtain ⟨Y,f,y,a⟩ := cellular g c p X
  obtain ⟨Z,q,t⟩ := C.triCat.cone f
  have := h Z (fun i => cone_orth t (a i))
  obtain ⟨i,w⟩ := t.lift (show 𝟙 X ≫ q = 0 from Subsingleton.elim ..)
  exact c.retract i f w y

end Arity
end OAI.NumberTheory.Langlands.DG

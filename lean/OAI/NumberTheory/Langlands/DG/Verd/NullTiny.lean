module

public import OAI.NumberTheory.Langlands.DG.DGCat.YonedaRep
public import OAI.NumberTheory.Langlands.DG.DGCat.OpStable
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.TriCat.StableImage
public import OAI.NumberTheory.Langlands.DG.Arity.Induction
public import OAI.NumberTheory.Langlands.DG.Arity.Tiny

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Verd

open _root_.CategoryTheory Limits DGCat Vec _root_.OAI.NumberTheory.Langlands.DG.Left Arity

variable {C D : DGCat.{0}}

variable {P : C.Obj → Prop}

variable [Stable C]

theorem reverse {X Y Z : C.op.Obj} (h : C.op.triCat.ext X Y Z) :
    C.triCat.ext Z.unop Y.unop X.unop := by
  obtain ⟨_,_,t⟩ := h
  exact ⟨_,_,Tri.unop t⟩

theorem stable_op (p : C.triCat.Stable P) :
    C.op.triCat.Stable (fun X => P X.unop) where
  zero := p.via_zero (by
    rw [IsZero.iff_id_eq_zero]
    have h := (IsZero.iff_id_eq_zero _).mp (isZero_zero C.op.Obj)
    exact h)
  mid e x z := p.mid (reverse e) z x
  left e y z := p.right (reverse e) z y
  right e x y := p.left (reverse e) y x

theorem slide {B : TriCat} {q : B → Prop} (s : B.Stable q) {X} (x : q X) :
    ∀ n, q (B.shift X n) :=
  TriCat.shift_ind (by rwa [TriCat.shift_zero]) (fun n =>
    (s.susp (B.susp_shift X n)).symm)

theorem factor_gen {B : DGCat} [Stable B] [HasCoproducts.{0} B.Obj]
    (p : C.triCat.Stable P) (F : Strict C B) [F.h.Full]
    (k : ∀ X, F.h.essImage X → FinSupp X)
    {Y : B.Obj} (h : ∀ Z, (∀ X, P X → Orth (F.obj X) Z) → Subsingleton (Y ⟶ Z))
    {X} (f : F.obj X ⟶ Y) :
    ∃ T, P T ∧ ∃ a : X ⟶ T, ∃ b, F.h.map a ≫ b = f := by
  let E := F.h.essImage
  let S := TriCat.image (C := C.triCat) (D := B.triCat) F.h P
  have s : B.triCat.Stable S := p.image F.exact
  have c : Closed (Tiny E S) := tiny_closed F.exact.stable_essImage s
    (by rintro _ ⟨T,_,i⟩; exact ⟨T,i⟩) k
  have t : Tiny E S Y := by
    apply localize (G := fun i : Subtype P => F.obj i.val) (fun _ => k _ ⟨_,⟨.refl _⟩⟩) c
    · intro i n _ _ g
      exact ⟨_,g,𝟙 _, slide s ⟨_,i.property,⟨.refl _⟩⟩ n, Category.comp_id _⟩
    · exact fun Z r => h Z (fun T ht => r ⟨T,ht⟩)
  obtain ⟨_,a,b,⟨T,pT,⟨e⟩⟩,rfl⟩ := t ⟨_,⟨.refl _⟩⟩ f
  obtain ⟨u,d⟩ := F.h.map_surjective (a ≫ e.inv)
  refine ⟨_,pT,u,e.hom ≫ b,?_⟩
  rw [d,Category.assoc,e.inv_hom_id_assoc]

theorem factor_op {B : DGCat} [Stable B] [HasCoproducts.{0} B.Obj]
    (p : C.triCat.Stable P) (F : Strict C.op B) [F.h.Full]
    (k : ∀ X, F.h.essImage X → FinSupp X)
    {Y : B.Obj} (h : ∀ Z, (∀ X, P X → Orth (F.obj X.op) Z) → Subsingleton (Y ⟶ Z))
    {X : C.Obj} (f : F.obj X.op ⟶ Y) :
    ∃ T, P T ∧ ∃ a : T ⟶ X, ∃ b, F.h.map (C.opHom a) ≫ b = f := by
  obtain ⟨T,pT,a,b,e⟩ := factor_gen (stable_op p) F k
    (fun Z r => h Z (fun X => r X.op)) f
  exact ⟨T.unop,pT,C.unopHom a,b,e⟩

end Verd
end OAI.NumberTheory.Langlands.DG

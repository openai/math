module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.CategoryTheory.Langlands.FBZoom.ZoomTensor

/-! # Tensoring limiting bounded maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open CategoryTheory.Langlands.FBZoom

namespace Place
variable {R : Arith} [SlopeTensor R] (w : Place R) [w.Central]
  {A A' B B' : R.Bundle}

/-- Formal tensor comparison (typed for the zoom criterion). -/
abbrev formalMI (A B : R.Bundle) : MulId (w.formal A) (w.formal B) (w.formal (A.tensor B)) :=
  w.formalMul A.obj B.obj

@[instance_reducible] def lTensor (f : w.Lhom A A') (g : w.Lhom B B') :
    w.Lhom (A.tensor B) (A'.tensor B') := f ⊗ₐ g

theorem toBF_lTensor (f : w.Lhom A A') (g : w.Lhom B B') :
    w.toBF (w.lTensor f g) =
    mulB (w.formalMI A B) (w.formalMI A' B') (w.toBF f) (w.toBF g) :=
  bounded_tensor f g

end Place

namespace PlaceBridge

open CategoryTheory.Langlands

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  {A B A' B' : ∀ i, (R i).Bundle} {X X' Y Y' : S.Bundle}
  (a : Bridge p A X) (a' : Bridge p A' X') (b : Bridge p B Y) (b' : Bridge p B' Y')
  (m : GoodModel p)

theorem mor_tailMul_inv (d : ℝ) :
    (br.reduceFrame m (a.tensor b) (-d) 0).mor
      ((br.reduceFrame m a (-d) 0).tensor (br.reduceFrame m b (-d) 0))
      (fun i => ((v i).tailMul d (A i).obj (B i).obj).inv) =
      (w.tailMul d X.obj Y.obj).inv := by
  apply (w.cutTail_epic d (X.tensor Y).obj).cancel.mp
  refine Eq.trans ?_ (w.cut_tailMul_inv ..).symm
  rw [← br.cutTail_mor (a.tensor b) m, ← GoodBridge.mor_seq]
  -- stage composites simplify
  suffices h : ∀ i, (v i).cutTail d ((A i).tensor (B i)).obj ≫ₐ
      ((v i).tailMul d (A i).obj (B i).obj).inv =
      (v i).cutTail d (A i).obj ⊗ₐ (v i).cutTail d (B i).obj by
    simp only [h]
    rw [Bridge.good_tensor, GoodBridge.mor_tMap, br.cutTail_mor, br.cutTail_mor]
  exact fun i => (v i).cut_tailMul_inv ..

theorem mor_tailMul_hom (d : ℝ) :
    ((br.reduceFrame m a (-d) 0).tensor (br.reduceFrame m b (-d) 0)).mor
      (br.reduceFrame m (a.tensor b) (-d) 0)
      (fun i => ((v i).tailMul d (A i).obj (B i).obj).hom) =
      (w.tailMul d X.obj Y.obj).hom := by
  have h : (br.reduceFrame m (a.tensor b) (-d) 0).morIso
      ((br.reduceFrame m a (-d) 0).tensor (br.reduceFrame m b (-d) 0))
      (fun i => ((v i).tailMul d (A i).obj (B i).obj).symm) =
      (w.tailMul d X.obj Y.obj).symm := IsoA.ext (br.mor_tailMul_inv ..)
  exact congrArg IsoA.inv h

variable [GoodModelAPI]

theorem mor_tailMul (d : ℝ)
    (f : ∀ i, Mor ((v i).tail d (A i).obj) ((v i).tail d (A' i).obj))
    (g : ∀ i, Mor ((v i).tail d (B i).obj) ((v i).tail d (B' i).obj)) :
    br.mor (a := -d) (b := 0) (c := -d) (d := 0) (a.tensor b) (a'.tensor b')
      (fun i => ((v i).tailMul d (A i).obj (B i).obj).inv ≫ₐ
        f i ⊗ₐ g i ≫ₐ ((v i).tailMul d (A' i).obj (B' i).obj).hom) =
    (w.tailMul d X.obj Y.obj).inv ≫ₐ
      br.mor a a' f ⊗ₐ br.mor b b' g ≫ₐ
      (w.tailMul d X'.obj Y'.obj).hom := by
  unfold mor
  rw [← br.mor_tailMul_inv a b p.model, ← br.mor_tailMul_hom a' b' p.model,
    ← GoodBridge.mor_tMap, ← GoodBridge.mor_seq, ←GoodBridge.mor_seq]

variable [∀ i, SlopeTensor (R i)] [SlopeTensor S] [∀ i, (v i).Central] [w.Central]

theorem formalMor_tensor
    (f : ∀ i, Mor ((v i).formal (A i)) ((v i).formal (A' i)))
    (g : ∀ i, Mor ((v i).formal (B i)) ((v i).formal (B' i))) :
    br.formalMor (a.tensor b) (a'.tensor b') (fun i =>
      mulI ((v i).formalMI (A i) (B i)) ((v i).formalMI (A' i) (B' i)) (f i) (g i)) =
    mulI (w.formalMI X Y) (w.formalMI X' Y') (br.formalMor a a' f) (br.formalMor b b' g) :=
  FB.ext fun d => br.mor_tailMul a a' b b' d
    (fun i => (Langlands.win d).map (f i)) (fun i => (Langlands.win d).map (g i))

variable {br a a' b b'}

theorem LMaps.lTensor {f F g G} (hf : br.LMaps a a' f F) (hg : br.LMaps b b' g G) :
    br.LMaps (a.tensor b) (a'.tensor b') (fun i => (v i).lTensor (f i) (g i))
      (w.lTensor F G) := by
  simp only [LMaps,Place.toBF_lTensor]
  exact FBZoom.Maps.tensor (z := br.formalZoom)
    (a := ⟨_,_,a⟩) (a' := ⟨_,_,a'⟩) (b := ⟨_,_,b⟩) (b' := ⟨_,_,b'⟩)
    (c := ⟨_,_,a.tensor b⟩) (c' := ⟨_,_,a'.tensor b'⟩)
    (fun i => (v i).formalMI (A i) (B i)) (w.formalMI X Y)
    (fun i => (v i).formalMI (A' i) (B' i)) (w.formalMI X' Y')
    (br.formalMor_tensor a a' b b') (br.formalMor_tensor a a b b) hf.zoom hg.zoom

theorem LMaps.tensor {f F g G} (hf : br.LMaps a a' f F) (hg : br.LMaps b b' g G) :
    br.LMaps (a.tensor b) (a'.tensor b') (fun i => f i ⊗ₐ g i) (F ⊗ₐ G) :=
  hf.lTensor hg

end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

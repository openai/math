module
public import OAI.NumberTheory.BSD.C06.Transfer.Shape
import OAI.NumberTheory.BSD.C06.Transfer.Free.Tensor
import OAI.NumberTheory.BSD.C06.Transfer.Structure

/-!
# Existence of transfer shapes
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer.Free
open Cat Cat.SMC
open ShaFiniteness

abbrev Atom (N : Stage) : SMC :=
  Lin (Tile.smc ℚ) N.smc

abbrev Book (N : Stage) : AddSeed :=
  Mat.seed (Atom N)

variable {N C : Stage}

@[implicit_reducible] def pair (a : Tile ℚ) (X : N.Obj) : (Atom N).Obj :=
  (Lin.incl (Tile.smc ℚ) N.smc).obj (a,X)

def rep (D : Diagram N C) :
    Lin.Rep (Tile.smc ℚ) N.smc C.smc where
  obj X := D.obj X.1 X.2
  map f := D.map f.1 f.2
  map_id _ := D.map_id ..
  map_comp _ _ := D.map_comp ..
  map_add _ _ _ := D.map_add ..

variable [N.Tensor]

variable (N) in
def build : Shape N :=
  .ofFunctor (Book N) ((Mat.embed _).comp (Lin.incl _ _))
    (by
      intro X Y f g h
      exact congrArg Mat.single (Lin.incl_add (X := X) (Y := Y) f g h))

omit [N.Tensor] in
theorem small [h : N.Bounded] : (Book N).EssSmall := by
  obtain ⟨I,R,hR⟩ := h.skeleton
  apply Mat.small (fun p : Tile ℚ × I => pair p.1 (R p.2))
  rintro ⟨a,X⟩
  obtain ⟨i,⟨e⟩⟩ := hR X
  refine ⟨(a,i),⟨?_⟩⟩
  exact (Lin.incl (Tile.smc ℚ) N.smc).mapIso
    (X := (a,X)) (Y := (a,R i)) (isoProd (.refl _) e.toSMC)

theorem sheet (d : (build N).S.Obj) : Nonempty ((build N).Sheet d) := by
  change Mat.Family (Atom N) at d
  exact ⟨{ I := d.I
           a := fun i => (d.get i).1
           X := fun i => (d.get i).2
           bip := Mat.bip d }⟩

theorem hasSum {I : Type} [Fintype I] (a : I → Tile ℚ) (X : I → N.Obj) :
    ∃ d, Nonempty ((build N).S.Biproduct d (fun i => (build N).atom (a i) (X i))) := by
  let d : Mat.Family (Atom N) := { I := I, get := fun i => pair (a i) (X i) }
  exact ⟨d, ⟨Mat.bip d⟩⟩

theorem lift (D : Diagram N C) :
    ∃ (M : (build N).S.Model C) (t : ∀ a X, M.obj ((build N).atom a X) ≅ₒ D.obj a X),
      ∀ {a b X Y} (f : a.Edge b) (φ : X ⟶ₒ Y),
        (t b Y).hom ∘ₒ M.map ((build N).map f φ) = D.map f φ ∘ₒ (t a X).hom := by
  refine ⟨Mat.model (Lin.extend (rep D)),
    fun a X => Mat.modelIso (Lin.extend (rep D)) (pair a X), ?_⟩
  intro a b X Y f φ
  have h := Mat.modelIso_nat (Lin.extend (rep D))
    ((Lin.incl (Tile.smc ℚ) N.smc).map (X := (a,X)) (Y := (b,Y)) (f,φ))
  rw [Lin.extend_map] at h
  exact h

omit [N.Tensor] in
theorem natural (M L : (Book N).Model C)
    (t : ∀ A : (Atom N).Obj, M.obj (Mat.one A) ⟶ₒ L.obj (Mat.one A))
    (h : ∀ {A B : (Shape.pairs N).Obj} (f : A ⟶ˢ B),
      t ((Lin.incl _ _).obj B) ∘ₒ M.map (Mat.single ((Lin.incl _ _).map f)) =
        L.map (Mat.single ((Lin.incl _ _).map f)) ∘ₒ t ((Lin.incl _ _).obj A))
    {A B : (Atom N).Obj} (f : A ⟶ˢ B) :
    t B ∘ₒ M.map (Mat.single f) = L.map (Mat.single f) ∘ₒ t A := by
  induction f using Lin.induction with
  | zero =>
      change t B ∘ₒ M.map 0 = L.map 0 ∘ₒ t A
      rw [M.map_zero, L.map_zero, Stage.Obj.Hom.comp_zero, Stage.Obj.Hom.zero_comp]
  | add g f hg hf =>
      erw [Mat.single_add, M.map_add, L.map_add, Stage.Obj.Hom.comp_add,
        Stage.Obj.Hom.add_comp, hg, hf]
  | basis f => exact h f

theorem free [N.Bounded] : (build N).Free where
  small := small
  sheet := sheet
  hasSum := hasSum
  lift := lift
  liftTrans {C} M L t h := by
    change (Book N).Model C at M L
    obtain ⟨u, hu⟩ := Mat.liftTrans M L (fun A => t A.1 A.2)
      (natural M L (fun A => t A.1 A.2) (fun f => h f.1 f.2))
    exact ⟨u, fun a X => hu (pair a X)⟩
  liftIso {C} M L t h := by
    change (Book N).Model C at M L
    obtain ⟨u, hu⟩ := Mat.liftIso M L (fun A => t A.1 A.2)
      (natural M L (fun A => (t A.1 A.2).hom) (fun f => h f.1 f.2))
    exact ⟨u, fun a X => hu (pair a X)⟩

public theorem hasShape : HasShape :=
  ⟨fun N => ⟨build N, free⟩⟩

end OAI.NumberTheory.BSD.Transfer.Free

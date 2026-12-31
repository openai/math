module

public import OAI.NumberTheory.Langlands.DG.VerticalAction
public import OAI.NumberTheory.Langlands.DG.Strict.Trans
public import OAI.NumberTheory.Langlands.DG.Lin

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    {D : DGCat}

namespace lin

variable (obj : C → D.Obj) (map : ∀ {X Y : C}, (X ⟶ Y) → D.Z (obj X) (obj Y))
    (add : ∀ {X Y} (f g : X ⟶ Y), map (f+g) = map f + map g)

include add in
def chain {X Y : C} : Chain ((lin C).hom (lin.obj C X) (lin.obj C Y))
    (D.hom (obj X) (obj Y)) :=
  let a : (X ⟶ Y) →+ D.Z (obj X) (obj Y) :=
    { toFun := map
      map_zero' := by simpa using add (0 : X ⟶ Y) 0
      map_add' := add }
  let m : (lin C).hom (lin.obj C X) (lin.obj C Y) →ₗ[ℚ] D.hom (obj X) (obj Y) :=
    (D.Z _ _).subtype.comp a.toRatLinearMap
  { val := m
    deg := by
      intro n x h
      by_cases e : x = 0
      · rw [e,map_zero]
        exact Deg.zero ..
      rw [h.unique (deg ..) e]
      exact (map x).2.1
    d := by
      intro x
      rw [d,map_zero]
      exact (map x).2.2 }

@[instance_reducible]
def strict (id : ∀ X, map (𝟙 X) = D.zid _)
    (comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = D.zcomp (map g) (map f)) :
    Strict (lin C) D where
  obj := obj
  map := chain obj map add

  map_id X := congrArg Subtype.val (id X)
  map_comp g f := congrArg Subtype.val (comp f g)

end lin

/-- Family of strict functors parameterized by an ordinary category. -/
structure ActionLin (C : Type) [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (B D : DGCat) where
  obj : C → Strict B D
  map : ∀ {X Y : C}, (X ⟶ Y) → (obj X).Trans (obj Y)
  map_id X b : (map (𝟙 X)).app b = D.zid _
  map_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) b :
    (map (f ≫ g)).app b = D.zcomp ((map g).app b) ((map f).app b)
  map_add {X Y} (f g : X ⟶ Y) b :
    (map (f+g)).app b = (map f).app b + (map g).app b

namespace ActionLin

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    {B : DGCat} (s : ActionLin A B D)

@[instance_reducible]
def flip (b : B.Obj) : Strict (lin A) D :=
  lin.strict (fun X => (s.obj X).obj b) (fun f => (s.map f).app b)
    (fun f g => s.map_add f g b) (fun X => s.map_id X b) (fun f g => s.map_comp f g b)


theorem flip_nat {b c} {n} {f : B.hom b c} (_ : Deg n f) {i j k}
    {a : (lin A).hom i j} (da : Deg k a) :
    D.comp ((s.obj j).map f) ((s.flip b).map a) =
      sign (n*k) • D.comp ((s.flip c).map a) ((s.obj i).map f) := by
  by_cases e : a = 0
  · simp [e]
  rw [da.unique (lin.deg ..) e, mul_zero,sign_zero,one_smul]
  exact ((s.map (X := i) (Y := j) a).nat f).symm

@[instance_reducible]
def action : VerticalAction B (lin A).bar D where
  obj b := (s.flip b).enh
  map i := (s.obj i).map
  map_id i := (s.obj i).map_id
  map_comp i := (s.obj i).map_comp
  nat df _ _ _ _ da := by
    rw [Strict.enh_on,Strict.enh_on]
    exact s.flip_nat df ((lin A).eta.deg_on da)

@[instance_reducible]
def strict : Strict B (lin A ⇉ D) := s.action.strict

theorem vert_comp (i) :
    (vert D (K := (lin A).bar) i).comp s.strict = s.obj i :=
  Strict.ext (fun _ => rfl) (fun f => heq_of_eq (s.action.vert_map f i))

end ActionLin
end OAI.NumberTheory.Langlands.DG

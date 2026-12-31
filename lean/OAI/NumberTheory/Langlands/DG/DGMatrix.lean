module

public import OAI.NumberTheory.Langlands.DG.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-! Matrices of graded spaces: horizontal (path) tensor product. -/

abbrev GMat (I : Type) := I → I → Gr

namespace GMat

variable {I : Type}

abbrev prod (A B : GMat I) : GMat I :=
  fun i k => Gr.duo (fun j => A j k) (B i)

local infixr:70 " ⊙ " => prod

def join {A B : GMat I} {i j k : I} :
    A j k →ₗ[ℚ] B i j →ₗ[ℚ] (A ⊙ B) i k :=
  Gr.joinDuo (fun j => A j k) (B i) j

section
variable {A B : GMat I} {i k : I}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def fold (f : ∀ j, A j k →ₗ[ℚ] B i j →ₗ[ℚ] V) : (A ⊙ B) i k →ₗ[ℚ] V :=
  Gr.foldDuo f

theorem fold_join (f : ∀ j, A j k →ₗ[ℚ] B i j →ₗ[ℚ] V) (j x y) :
    fold f (join x y) = f j x y :=
  Gr.fold_joinDuo f j x y

@[elab_as_elim]
theorem induction {motive : (A ⊙ B) i k → Prop} (u : (A ⊙ B) i k)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (join : ∀ j p (x : A j k), Deg p x → ∀ q (y : B i j), Deg q y → motive (join x y)) :
    motive u :=
  Gr.duo_induction (motive := motive) u zero join add

theorem deg_join {j p q} {x : A j k} {y : B i j} (hx : Deg p x) (hy : Deg q y) :
    Deg (p+q) (join x y) :=
  Gr.deg_joinDuo (A := fun j => A j k) (B := B i) j hx hy

end

abbrev Maps (A B : GMat I) := ∀ i j, A i j →ₗ[ℚ] B i j

def map2 {A B C D : GMat I} (f : Maps A C) (g : Maps B D) : Maps (A ⊙ B) (C ⊙ D) :=
  fun _ _ => fold (fun _ => join.compl₁₂ (f _ _) (g _ _))

theorem map2_join {A B C D : GMat I} (f : Maps A C) (g : Maps B D) {i j k}
    (x : A j k) (y : B i j) :
    map2 f g i k (join x y) = join (f j k x) (g i j y) := by
  rw [map2,fold_join]
  rfl

def ident (A : GMat I) : Maps A A := fun _ _ => LinearMap.id

def assoc (A B C : GMat I) : Maps ((A ⊙ B) ⊙ C) (A ⊙ (B ⊙ C)) :=
  fun _ _ => fold (fun _ => fold (fun _ =>
    LinearMap.llcomp ℚ _ _ _ ∘ₗ join |>.compl₂ join))

theorem assoc_join {A B C : GMat I} {i j k l}
    (x : A k l) (y : B j k) (z : C i j) :
    assoc A B C i l (join (join x y) z) = join x (join y z) := by
  rw [assoc,fold_join,fold_join]
  rfl

end GMat

namespace PreShape

open GMat

variable (K : PreShape)

abbrev mat : GMat K.Obj := fun i j => K.edge i j

local infixr:70 " ⊙ " => GMat.prod

def dlt : Maps K.mat (K.mat ⊙ K.mat) :=
  fun _ _ => K.delta.val

theorem join_mat {i j k} (x : K.mat j k) (y : K.mat i j) :
    K.join x y = GMat.join x y := rfl

abbrev tripleL : Maps (K.mat ⊙ K.mat) ((K.mat ⊙ K.mat) ⊙ K.mat) :=
  map2 K.dlt (ident _)

abbrev tripleR : Maps (K.mat ⊙ K.mat) (K.mat ⊙ (K.mat ⊙ K.mat)) :=
  map2 (ident _) K.dlt

def coassocForm (A : GMat K.Obj) (δ : Maps A (A ⊙ A)) : Prop :=
  ∀ {i l : K.Obj} {V : Type} [AddCommGroup V] [Module ℚ V]
    (u v : (A ⊙ A) i l →ₗ[ℚ] V)
    (g : ∀ j, (A ⊙ A) j l →ₗ[ℚ] A i j →ₗ[ℚ] V)
    (h : ∀ k, A k l →ₗ[ℚ] (A ⊙ A) i k →ₗ[ℚ] V),
    (∀ j x y, u (GMat.join x y) = g j (δ j l x) y) →
    (∀ k x y, v (GMat.join x y) = h k x (δ i k y)) →
    (∀ j k x y z, g j (GMat.join x y) z = h k x (GMat.join y z)) →
    ∀ a, u (δ i l a) = v (δ i l a)

theorem coassoc_iff : K.Coassoc ↔
    ∀ i j a,
      assoc K.mat K.mat K.mat i j (K.tripleL i j (K.dlt i j a)) =
        K.tripleR i j (K.dlt i j a) := by
  change K.coassocForm K.mat K.dlt ↔ _
  constructor

  · intro h i j a
    refine h (assoc _ _ _ i j ∘ₗ K.tripleL i j) (K.tripleR i j)
      (fun _ => LinearMap.compr₂ GMat.join (assoc _ _ _ i j)) (fun _ => GMat.join)
      ?_ ?_ ?_ a
    · intro _ x y
      rw [LinearMap.comp_apply,tripleL,map2_join]
      rfl
    · intro _ x y
      rw [tripleR,map2_join]
      rfl
    · exact fun _ _ x y z => assoc_join x y z
  · intro p i j V _ _ u v g h hu hv t a
    have u' (x) : u x = fold g (K.tripleL i j x) := by
      induction x using GMat.induction with
      | zero => simp
      | add _ _ a b => rw [map_add,a,b,map_add,map_add]
      | join => rw [hu,tripleL,map2_join,fold_join]; rfl
    have v' (x) : v x = fold h (K.tripleR i j x) := by
      induction x using GMat.induction with
      | zero => simp
      | add _ _ a b => rw [map_add,a,b,map_add,map_add]
      | join => rw [hv,tripleR,map2_join,fold_join]; rfl
    rw [u',v', ← p]
    generalize K.tripleL i j _ = z
    induction z using GMat.induction with
    | zero => simp
    | add _ _ a b => rw [map_add,a,b,map_add,map_add]
    | join _ _ x hx =>
      clear hx
      induction x using GMat.induction with
      | zero => simp
      | add _ _ a b => rw [map_add,LinearMap.add_apply,map_add,a,b,map_add,map_add]
      | join => rw [assoc_join,fold_join,fold_join,t]

end PreShape
end OAI.NumberTheory.Langlands.DG

module

public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.IsBCBasis

/-! # Free quasi-coherent module -/

@[expose] public section

open CategoryTheory

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k}

/-- The free quasi-coherent module with basis indexed by `ι`. -/
abbrev free (X : Space k) (ι : Type) : QC X where
  obj {A} _ := ModuleCat.of A (ι →₀ A)
  map {A B _ _} φ _ := finsuppOver ι (φ.hom : A →+* B)
  map_add' φ _ := (finsuppOver ι φ.hom.toRingHom).map_add
  map_smul' φ _ := (finsuppOver ι φ.hom.toRingHom).map_smulₛₗ
  map_id _ _ := Finsupp.ext fun _ => rfl
  map_map _ _ _ _ _ := Finsupp.ext fun _ => rfl
  isBC' _ _ := isBC_finsuppOver

variable {ι : Type} {A B : CommAlgCat.{0} k}

lemma free_obj (x : X A) :
    (free X ι).obj x = ModuleCat.of A (ι →₀ A) := rfl

lemma free_map {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (v : ι →₀ A) :
    (free X ι).map φ h v = finsuppOver ι φ.hom.toRingHom v := rfl

lemma pull_free (f : X ⟶ Y) :
    (pull f).obj (free Y ι) = free X ι := rfl

/-- Generating sections. -/
def freeGen (X : Space k) (i : ι) : (free X ι).Sec where
  eval _ := Finsupp.single i 1
  naturality φ h := by rw [free_map, finsuppOver_single, map_one]

lemma eval_freeGen (x : X A) (i : ι) :
    (freeGen X i).eval x = Finsupp.single i 1 := rfl

def freeBasis (ι : Type) (x : X A) : Module.Basis ι A ((free X ι).obj x) :=
  Finsupp.basisSingleOne

lemma freeBasis_apply (x : X A) (i : ι) :
    freeBasis ι x i = (freeGen X i).eval x := rfl

variable {M N : QC X}

lemma free_hom_ext {f g : free X ι ⟶ M}
    (h : ∀ i, Sec.map f (freeGen X i) = Sec.map g (freeGen X i)) : f = g := by
  apply hom_ext
  intro A x
  have : f.appL x = g.appL x :=
    (freeBasis ι x).ext (fun i => congrArg (fun s => Sec.eval s x) (h i))
  exact DFunLike.congr_fun this

/-- A hom out of a free module, specified by sections of the target. -/
def freeLift (s : ι → M.Sec) : free X ι ⟶ M :=
  Hom.mk' (fun {A} x => (freeBasis ι x).constr A (fun i => (s i).eval x)) (by
    intro A B x y φ h
    let f := (freeBasis ι x).constr A (fun i => (s i).eval x)
    let g := (freeBasis ι y).constr B (fun i => (s i).eval y)
    suffices g.comp ((free X ι).mapL φ h) = (M.mapL φ h).comp f from DFunLike.congr_fun this
    apply (freeBasis ι x).ext
    intro i
    unfold f g
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis,
      freeBasis_apply, mapL_apply, mapL_apply, Sec.naturality, Sec.naturality,
      ← freeBasis_apply, Module.Basis.constr_basis])

lemma freeLift_appL (s : ι → M.Sec) (x : X A) :
    (freeLift s).appL x = (freeBasis ι x).constr A (fun i => (s i).eval x) := rfl

@[simp] lemma freeLift_app (s : ι → M.Sec) (x : X A) (i : ι) :
    (freeLift s).app x ((freeGen X i).eval x) = (s i).eval x :=
  (freeBasis ι x).constr_basis A (fun j => (s j).eval x) i

@[simp] lemma freeLift_gen (s : ι → M.Sec) (i : ι) :
    Sec.map (freeLift s) (freeGen X i) = s i :=
  Sec.ext (fun _ x => freeLift_app s x i)

lemma freeLift_comp (s : ι → M.Sec) (g : M ⟶ N) :
    freeLift s ≫ g = freeLift (fun i => Sec.map g (s i)) :=
  free_hom_ext (by simp)

lemma freeLift_map_gen (f : free X ι ⟶ M) :
    freeLift (fun i => Sec.map f (freeGen X i)) = f :=
  free_hom_ext (by simp)

lemma freeLift_freeGen : freeLift (ι := ι) (freeGen X) = 𝟙 _ :=
  free_hom_ext (by simp)

lemma pull_freeGen (f : X ⟶ Y) (i : ι) :
    Sec.pull f (freeGen Y i) = freeGen X i := rfl

lemma pull_freeLift (f : Y ⟶ X) (s : ι → M.Sec) :
    (pull f).map (freeLift s) = freeLift (fun i => Sec.pull f (s i)) := rfl

/-- Universal property. -/
def freeHomEquiv (ι : Type) (M : QC X) :
    (free X ι ⟶ M) ≃ₗ[k] (ι → M.Sec) where
  toFun f i := Sec.map f (freeGen X i)
  invFun := freeLift
  left_inv := freeLift_map_gen
  right_inv _ := funext (freeLift_gen _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma freeHomEquiv_apply (f : free X ι ⟶ M) (i) :
    freeHomEquiv ι M f i = Sec.map f (freeGen X i) := rfl

@[simp] lemma freeHomEquiv_symm_apply (s : ι → M.Sec) :
    (freeHomEquiv ι M).symm s = freeLift s := rfl

end OAI.NumberTheory.Langlands.AG.QC

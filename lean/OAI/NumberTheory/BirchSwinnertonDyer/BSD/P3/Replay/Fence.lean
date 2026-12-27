module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Indices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Banner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Milnor
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# Fence and fiber completion

A fence has vertices and edges, with arrows
`V n → E n ← V (n+1)`. The smaller shape than an inverse sequence
allows `FinitePast`, while still letting us form a limit complex
(fiber of difference). This functor preserves quasi-isomorphisms.

Here we develop that on `Grid`s, preserving vertical matches:
`unfence` and `VMatch.unfence`. Also a criterion `Complete` for
a diagram to compute the completion of a fenced one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common

namespace Fence

lemma le {x y : Fence} (f : x ⟶ y) : y.n ≤ x.n := by
  cases f <;> simp [n]

instance : FinitePast Fence where
  finite x := by
    have : {y | Nonempty (y ⟶ x)}.Finite := by
      have s : Set.Finite {x, V x.n, V (x.n+1)} := by simp
      apply s.subset
      rintro y ⟨f⟩
      cases f <;> simp [n]
    exact this.to_subtype

variable {R : Type} [CommRing R]

abbrev Sys (R : Type) [CommRing R] := ChDiagram Fence (Modules R)

abbrev box (R : Type) [CommRing R] (v : ℕ → Fence) :
    Sys R ⥤ CochainComplex (Modules R) ℤ where
  obj X := piComplex fun i ↦ X.obj (v i)
  map f := piComplex.map fun i ↦ f.app (v i)
  map_id _ := rfl
  map_comp _ _ := rfl

def diff (R : Type) [CommRing R] : box R V ⟶ box R E where
  app X := zigzagDiff (fun i ↦ X.map (.left i)) (fun i ↦ X.map (.right i))
  naturality _ _ f :=
    zigzagDiff_natural _ _ _ _ _ _
      (fun i ↦ (f.naturality (.left i)).symm)
      (fun i ↦ (f.naturality (.right i)).symm)

attribute [local instance] Abelian.hasFiniteBiproducts
open CochainComplex.mappingFiber


def fold (R : Type) [CommRing R] : Sys R ⥤ CochainComplex (Modules R) ℤ where
  obj X := mappingFiber ((diff R).app X)
  map f := map _ _ _ _ ((diff R).naturality f)
  map_id _ := mappingFiber.map_id _
  map_comp f g := mappingFiber.map_comp _ _ _ _ ((diff R).naturality f) _ _ _
    ((diff R).naturality g)

instance : (fold R).Additive :=
  ⟨fun {_ _ f g} ↦ mappingFiber.map_add _ _ _ _ ((diff R).naturality f) _ _
    ((diff R).naturality g)⟩


lemma fold_quasi {X Y : Sys R} (f : X ⟶ Y) (h : ∀ x, QuasiIso (f.app x)) :
    QuasiIso ((fold R).map f) := by
  have hb (v : ℕ → Fence) : QuasiIso ((box R v).map f) :=
    piComplex.map_quasiIso _ (fun i ↦ h (v i))
  exact quasiIso_map _ _ _ _ ((diff R).naturality f)


private lemma box_zero (X : Sys R) (k : ℤ) (v : ℕ → Fence)
    (h : ∀ x, IsZero ((X.obj x).X k)) :
    IsZero (((box R v).obj X).X k) :=
  ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun _ _ ↦ funext fun i ↦
      (ModuleCat.isZero_iff_subsingleton.mp (h (v i))).elim ..⟩


lemma fold_zero (X : Sys R) (k : ℤ)
    (h : ∀ x i, i ≤ k → IsZero ((X.obj x).X i)) :
    IsZero (((fold R).obj X).X k) :=
  (IsZero.iff_id_eq_zero _).mpr <|
    mappingFiber.hom_ext ((diff R).app X) (k-1) (sub_add_cancel ..)
      ((box_zero _ _ _ (fun x ↦ h x _ le_rfl)).eq_of_tgt ..)
      ((box_zero _ _ _ (fun x ↦ h x _ (by omega))).eq_of_tgt ..)


/-- Complete for the fence. -/
def CompleteOne (A : CochainComplex (Modules R) ℤ) (X : Sys R)
    (q : ∀ i, A ⟶ X.obj (V i)) : Prop :=
  IsSES (piComplex.lift q) ((diff R).app X)

namespace CompleteOne

variable {A B : CochainComplex (Modules R) ℤ} {X Y : Sys R}
  {q : ∀ i, A ⟶ X.obj (V i)} {r : ∀ i, B ⟶ Y.obj (V i)}

def cmp (h : CompleteOne A X q) : A ⟶ (fold R).obj X :=
  kernelMap _ _ (IsSES.toExactPair h).zero

lemma quasi (h : CompleteOne A X q) : QuasiIso h.cmp :=
  quasiIso_kernelMap _ _ h

lemma natural (h : CompleteOne A X q) (k : CompleteOne B Y r)
    (a : A ⟶ B) (f : X ⟶ Y)
    (w : ∀ i, a ≫ r i = q i ≫ f.app (V i)) :
    a ≫ k.cmp = h.cmp ≫ (fold R).map f :=
  kernelMap_natural _ _ _ _ _ _ _ _ _ (piComplex.hom_ext w) ((diff R).naturality f)

end CompleteOne

end Fence


open Fence


section

variable (J : Type*) [Category* J] (R : Type) [CommRing R]

abbrev splitFence :
    CochainComplex (J × Fence ⥤ Modules R) ℤ ⥤ J ⥤ Sys R :=
  send _ _ ⋙ Functor.curry

instance : (splitFence J R).Additive := ⟨by intros; rfl⟩

/-- Apply a functor pointwise on columns. -/
def foldGrid (F : Sys R ⥤ CochainComplex (Modules R) ℤ) [F.Additive] :
    Grid (J × Fence) (Modules R) ⥤ Grid J (Modules R) :=
  (splitFence J R ⋙ post J F ⋙ pack J _).mapHomologicalComplex _

/-- Fiber completion, columnwise. -/
abbrev unfence := foldGrid J R (fold R)
end

variable {J : Type*} [Category* J] {R : Type} [CommRing R]
  {X Y : Grid (J × Fence) (Modules R)} {a : J → ℤ}

lemma Gate.unfence (h : Gate (a ∘ Prod.fst) X) :
    Gate a ((unfence J R).obj X) := by
  intro j i k b
  exact fold_zero (((splitFence J R).obj (X.X i)).obj j) k
    (fun x n hn ↦ h (j,x) i n (b.imp id (lt_of_le_of_lt hn)))

section
variable (F : Sys R ⥤ CochainComplex (Modules R) ℤ) [F.Additive]

lemma Vert.foldGrid (q : ∀ {x y : Sys R} (f : x ⟶ y), (∀ t, QuasiIso (f.app t)) → QuasiIso (F.map f))
    {f : X ⟶ Y} (h : Vert f) : Vert ((foldGrid J R F).map f) := by
  intro i
  rw [quasiIso_iff_evaluation]
  exact fun j ↦ q (((splitFence J R).map (f.f i)).app j)
    (fun x ↦ (quasiIso_iff_evaluation _).mp (h i) (j,x))


variable (A : Grid J (Modules R)) (X)

lemma compareGrid
    (c : ∀ i j, (A.X i).asFunctor.obj j ⟶ F.obj (((splitFence J R).obj (X.X i)).obj j))
    (quasi : ∀ i j, QuasiIso (c i j))
    (nat : ∀ i {j k} (f : j ⟶ k), (A.X i).asFunctor.map f ≫ c i k =
      c i j ≫ F.map (((splitFence J R).obj (X.X i)).map f))
    (chain : ∀ i l j, ((send J _).map (A.d i l)).app j ≫ c l j =
      c i j ≫ F.map (((splitFence J R).map (X.d i l)).app j)) :
    ∃ f : A ⟶ (foldGrid J R F).obj X, Vert f := by
  let col (i : ℤ) : (A.X i).asFunctor ⟶ ((splitFence J R).obj (X.X i)) ⋙ F :=
    ⟨c i,fun {_ _} f ↦ nat i f⟩
  have d (i l : ℤ) :
      ((send J _).map (A.d i l)) ≫ col l =
        col i ≫ Functor.whiskerRight ((splitFence J R).map (X.d i l)) F :=
    NatTrans.ext (funext (chain i l))
  refine ⟨{
    f i := (pack J _).map (col i)
    comm' i l _ := (congrArg (pack J _).map (d i l)).symm
  }, ?_⟩
  exact fun i ↦ (quasiIso_iff_evaluation _).mpr (fun j ↦ quasi i j)

end


lemma Vert.unfence {f : X ⟶ Y} (h : Vert f) :
    Vert ((unfence J R).map f) :=
  h.foldGrid (fold R) fold_quasi

lemma VMatch.unfence (h : VMatch (a ∘ Prod.fst) X Y) :
    VMatch a ((unfence J R).obj X) ((unfence J R).obj Y) := by
  obtain ⟨Z,f,g,hZ,hf,hg⟩ := h.middle
  exact ⟨h.left.unfence, h.right.unfence, _, _, _, hZ.unfence, hf.unfence, hg.unfence⟩


/-- Completion property. -/
def Complete (A : Grid J (Modules R)) (X : Grid (J × Fence) (Modules R)) : Prop :=
  ∃ f : A ⟶ (unfence J R).obj X, Vert f

lemma VMatch.complete (h : VMatch (a ∘ Prod.fst) X Y) {A : Grid J (Modules R)}
    (c : Complete A X) (ha : Gate a A) :
    VMatch a A ((Replay.unfence J R).obj Y) := by
  obtain ⟨f,hf⟩ := c
  exact h.unfence.transLeft f hf ha


/-- Criterion for completion, from a compatible family of cones. -/
lemma complete (A : Grid J (Modules R)) (X : Grid (J × Fence) (Modules R))
    (q : ∀ i j n, (A.X i).asFunctor.obj j ⟶ (X.X i).asFunctor.obj (j,V n))
    (full : ∀ i j, CompleteOne ((A.X i).asFunctor.obj j)
      (((splitFence J R).obj (X.X i)).obj j) (q i j))
    (natural : ∀ i {j k} (f : j ⟶ k) n, (A.X i).asFunctor.map f ≫ q i k n =
      q i j n ≫ (X.X i).asFunctor.map (Prod.mkHom f (𝟙 (V n))))
    (chain : ∀ i l j n, ((send J _).map (A.d i l)).app j ≫ q l j n =
      q i j n ≫ ((send _ _).map (X.d i l)).app (j,V n)) :
    Complete A X :=
  compareGrid X (fold R) A (fun i j ↦ (full i j).cmp) (fun i j ↦ (full i j).quasi)
    (fun i {j k} f ↦ (full i j).natural (full i k) _ _ (natural i f))
    (fun i l j ↦ (full i j).natural (full l j) _ _ (chain i l j))

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer

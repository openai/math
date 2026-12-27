module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceRead
public import Mathlib.Algebra.Homology.Additive

/-!
# Reading wired cochains

Here, given a recipe to read the wired cochains at each star
(compatible with star restriction, satisfying the alternating deletion
formula), we use the universal property of formal faces to read them
there. Hence the evaluation chain map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {n m : Node} {live : Set ℝ}
  {K C D : Type*} [Category* K] [Preadditive K]
  [Category* C] [Preadditive C]
  [Category* D]

structure Reading (W : K ⥤ C) (A : CochainComplex K ℤ) (X : n.Site live ⥤ C) where
  neg {i : ℤ} : i < 0 → IsZero (A.X i)
  read (a : n.Site live) {j : ℕ} (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    W.obj (A.X j) ⟶ X.obj a
  natural {a b : n.Site live} (v : a ⟶ b)
      {j : ℕ} (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    read a u hu ≫ X.map v = read b u (fun k => (leOfHom v).1 (hu k))
  d (a : n.Site live) {j : ℕ} (u : Fin (j+2) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    W.map (A.d j ↑(j+1)) ≫ read a u hu =
      ∑ k : Fin (j+2), ((-1 : ℤ) ^ k.val) • read a (u ∘ k.succAbove) (fun _ => hu _)

namespace Reading

variable {W : K ⥤ C} {A : CochainComplex K ℤ} {X : n.Site live ⥤ C}
  {F : C ⥤ D} (r : Reading W A X) (P : Fold F X)
  {j : ℕ}

lemma exists_face (s : Finset ℝ) (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ s) :
    ∃ f : F.obj (W.obj (A.X j)) ⟶ P.faces.obj s,
      ∀ a ha, f ≫ P.proj a ha = F.map (r.read a u (fun k => ha (hu k))) := by
  refine P.limit.postExists ⟨_,hu 0⟩ _ ?_
  intro a b v ha
  change _ ≫ F.map (X.map v) = _
  rw [← F.map_comp, r.natural]

def face (s : Finset ℝ) (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ s) :
    F.obj (W.obj (A.X j)) ⟶ P.faces.obj s :=
  (r.exists_face P s u hu).choose

@[reassoc]
lemma face_proj (s : Finset ℝ) (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ s) (a ha) :
    r.face P s u hu ≫ P.proj a ha = F.map (r.read a u (fun k => ha (hu k))) :=
  (r.exists_face P s u hu).choose_spec a ha

@[reassoc]
lemma res {s t : Finset ℝ} (h : s ⊆ t)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ s) :
    r.face P s u hu ≫ P.faces.map (homOfLE h) = r.face P t u (fun k => h (hu k)) := by
  refine P.hom_ext fun a ha => ?_
  rw [Category.assoc, P.res_proj, r.face_proj, r.face_proj]

variable [Preadditive D] [F.Additive]

lemma d_face (s : Finset ℝ) (u : Fin (j+2) → ℝ) (hu : ∀ k, u k ∈ s) :
    F.map (W.map (A.d j ↑(j+1))) ≫ r.face P s u hu =
      ∑ k : Fin (j+2), ((-1 : ℤ) ^ k.val) •
        r.face P s (u ∘ k.succAbove) (fun _ => hu _) := by
  refine P.hom_ext fun a ha => ?_
  rw [Category.assoc, r.face_proj, ← F.map_comp, r.d, F.map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.zsmul_comp, r.face_proj, F.map_zsmul]

variable [W.Additive]

def faceRead : FaceRead (((W ⋙ F).mapHomologicalComplex _).obj A) P.faces where
  neg h := F.map_isZero (W.map_isZero (r.neg h))
  read s _ u hu := r.face P s u hu
  res h _ u hu := r.res P h u hu
  d s _ u hu := r.d_face P s u hu

variable [HasFiniteBiproducts D]

def eval (J : Finset ℝ) :
    ((W ⋙ F).mapHomologicalComplex _).obj A ⟶ (faceCochain (-1) J).obj P.faces :=
  (r.faceRead P).eval J

@[reassoc]
lemma eval_π (J : Finset ℝ) (s : Faces J) (h : s.val.card = j+1) :
    (r.eval P J).f j ≫ faceCochain.π (-1) J P.faces j s =
      r.face P s.val (FaceRead.vertices s.val h) (FaceRead.mem _ _) :=
  (r.faceRead P).eval_π J s h

@[reassoc]
lemma eval_res {J J' : Finset ℝ} (h : J' ⊆ J) :
    r.eval P J ≫ (faceRes (-1) h).app P.faces = r.eval P J' :=
  (r.faceRead P).eval_res h

variable {Y : m.Site live ⥤ C}

lemma eval_square {B : CochainComplex K ℤ} {W' : K ⥤ C} [W'.Additive]
    (r' : Reading W' B Y) (Q : Fold F Y) (h : n ≤ m)
    (f : X ⟶ (narrow h).obj Y)
    (v : ((W ⋙ F).mapHomologicalComplex _).obj A ⟶
      ((W' ⋙ F).mapHomologicalComplex _).obj B)
    (hread : ∀ (a : n.Site live) {i : ℕ} (u : Fin (i+1) → ℝ) hu,
      F.map (r.read a u hu ≫ f.app a) =
        v.f i ≫ F.map (r'.read (upSite h a) u hu))
    (J : Finset ℝ) :
    r.eval P J ≫ (faceCochain (-1) J).map (P.map Q h f) = v ≫ r'.eval Q J := by
  refine (r.faceRead P).eval_natural _ _ _ _ fun s i u hu => ?_
  refine Q.hom_ext_narrow h fun a ha => ?_
  rw [Category.assoc, Category.assoc, P.map_proj]
  erw [r.face_proj_assoc _ _ _ hu, r'.face_proj _ _ _ hu, ← F.map_comp]
  exact hread ..

@[reassoc]
lemma eval_natural {B : CochainComplex K ℤ} (r' : Reading W B Y)
    (Q : Fold F Y) (h : n ≤ m) (f : X ⟶ (narrow h).obj Y) (b : A ⟶ B)
    (hread : ∀ (a : n.Site live) {i : ℕ} (u : Fin (i+1) → ℝ) hu,
      r.read a u hu ≫ f.app a = W.map (b.f i) ≫ r'.read (upSite h a) u hu)
    (J : Finset ℝ) :
    r.eval P J ≫ (faceCochain (-1) J).map (P.map Q h f) =
      ((W ⋙ F).mapHomologicalComplex _).map b ≫ r'.eval Q J := by
  refine r.eval_square _ _ _ _ _ _ ?_ J
  intro a i u hu
  rw [hread, F.map_comp]
  rfl

@[reassoc]
lemma eval_wire {W' : K ⥤ C} [W'.Additive]
    (r' : Reading W' A Y) (Q : Fold F Y) (h : n ≤ m)
    (f : X ⟶ (narrow h).obj Y) (w : W ⟶ W')
    (hread : ∀ (a : n.Site live) {i : ℕ} (u : Fin (i+1) → ℝ) hu,
      r.read a u hu ≫ f.app a = w.app _ ≫ r'.read (upSite h a) u hu)
    (J : Finset ℝ) :
    r.eval P J ≫ (faceCochain (-1) J).map (P.map Q h f) =
      ((Functor.whiskerRight w F).mapHomologicalComplex _).app A ≫ r'.eval Q J := by
  refine r.eval_square _ _ _ _ _ _ ?_ J
  intro a i u hu
  rw [hread, F.map_comp]
  rfl

end Reading

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

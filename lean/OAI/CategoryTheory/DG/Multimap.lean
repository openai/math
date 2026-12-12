import OAI.CategoryTheory.DG.IndexedTensor

/-!
Morphisms out of a finite tensor product admit reindexing and substitution. Evaluation on lax
monoidal families detects their equality.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory

universe w v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I J K : Type} {X : I → C} {Y Z : C} {F : LaxLabels.{w} C}

namespace Multimap

/-- Tensor object. -/
abbrev tensorObj [Finite I] (X : I → C) : C :=
  (IndexedTensor.choose X).diagram.obj Set.univ

end Multimap

structure Multimap [Finite I] (X : I → C) (Y : C) where
  hom : Multimap.tensorObj X ⟶ Y

namespace Multimap
variable [Finite I]

/-- Operation as a linear expression. -/
def supportedMap (q : Multimap X Y) : SupportedMap (IndexedTensor.choose X).diagram Y :=
  ⟨Set.univ, q.hom⟩

theorem ext {q q' : Multimap X Y} (h : q.hom = q'.hom) : q = q' := by
  cases q; cases q'; congr

def eval (q : Multimap X Y) (F : LaxLabels.{w} C) (a : ∀ i, F.obj (X i)) : F.obj Y :=
  q.supportedMap.eval ((IndexedTensor.choose X).input a)

@[scoped simp] theorem supportedMap_eval (q : Multimap X Y)
    (a : F.Input (IndexedTensor.choose X).diagram) :
    q.supportedMap.eval a = q.eval F (fun i => ((IndexedTensor.choose X).var i).eval a) := by
  rw [eval, IndexedTensor.input_eta]

theorem ext_eval {q q' : Multimap X Y}
    (h : ∀ (F : LaxLabels.{v} C) (a : ∀ i, F.obj (X i)), q.eval F a = q'.eval F a) :
    q = q' := by
  apply ext
  apply SubsetDiagram.ext_eval
  intro G a
  change q.supportedMap.eval _ = q'.supportedMap.eval _
  simp only [supportedMap_eval]
  exact h G _

def post (q : Multimap X Y) (f : Y ⟶ Z) : Multimap X Z := ⟨q.hom ≫ f⟩

@[scoped simp] theorem post_hom (q : Multimap X Y) (f : Y ⟶ Z) :
    (q.post f).hom = q.hom ≫ f := rfl

@[scoped simp] theorem post_eval (q : Multimap X Y) (f : Y ⟶ Z)
    (F : LaxLabels.{w} C) (a : ∀ i, F.obj (X i)) :
    (q.post f).eval F a = F.map f (q.eval F a) :=
  F.map_comp q.hom f _

def ofSupportedMap (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (h : q.support = Set.univ) :
    Multimap X Y :=
  ⟨q.atSupport h⟩

@[scoped simp] theorem ofSupportedMap_eval (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (h : q.support = Set.univ) (F : LaxLabels.{w} C) (a : ∀ i, F.obj (X i)) :
    (ofSupportedMap q h).eval F a = q.eval ((IndexedTensor.choose X).input a) :=
  (q.eval_atSupport h _).symm

section
variable {R : SubsetDiagram J C} (q : Multimap X Y) (p : ∀ i, SupportedMap R (X i))

def substituteSupported (h : SupportedMap.DisjointSupports p) : SupportedMap R Y :=
  (IndexedTensor.choose X).substitute p h q.supportedMap

@[scoped simp] theorem substituteSupported_support (h : SupportedMap.DisjointSupports p) :
    (q.substituteSupported p h).support = ⋃ i, (p i).support := by
  simp [substituteSupported, supportedMap]

@[scoped simp] theorem substituteSupported_eval (h : SupportedMap.DisjointSupports p)
    (a : F.Input R) :
    (q.substituteSupported p h).eval a = q.eval F (fun i => (p i).eval a) :=
  (IndexedTensor.choose X).substitute_eval p h q.supportedMap a

end

def var [Subsingleton I] (X : I → C) (i : I) : Multimap X (X i) :=
  ofSupportedMap ((IndexedTensor.choose X).var i) (by ext j; simp [Subsingleton.elim j i])

@[scoped simp] theorem var_eval [Subsingleton I] (i : I)
    (F : LaxLabels.{w} C) (a : ∀ i, F.obj (X i)) :
    (var X i).eval F a = a i := by
  simp [var]

section
variable {T : I → C}

/-- Tensor of arrows. -/
abbrev tensorMap (f : ∀ i, T i ⟶ X i) : tensorObj T ⟶ tensorObj X :=
  ((IndexedTensor.choose T).map (IndexedTensor.choose X) f).app Set.univ

def pre (q : Multimap X Y) (f : ∀ i, T i ⟶ X i) : Multimap T Y := ⟨tensorMap f ≫ q.hom⟩

@[scoped simp] theorem pre_eval (q : Multimap X Y) (f : ∀ i, T i ⟶ X i)
    (F : LaxLabels.{w} C) (a : ∀ i, F.obj (T i)) :
    (q.pre f).eval F a = q.eval F (fun i => F.map (f i) (a i)) := by
  change (q.supportedMap.pre ((IndexedTensor.choose T).map _ f)).eval
    ((IndexedTensor.choose T).input a) = _
  simp

end

def realize (q : Multimap X Y) (B : IndexedTensor X) : B.diagram.obj Set.univ ⟶ Y :=
  (B.map (IndexedTensor.choose X) (fun _ => 𝟙 _)).app _ ≫ q.hom

@[scoped simp] theorem realize_eval (q : Multimap X Y) (B : IndexedTensor X)
    (a : F.Input B.diagram) :
    F.map (q.realize B) (a.get Set.univ) =
      q.eval F (fun i => (B.var i).eval a) := by
  change (q.supportedMap.pre (B.map _ (fun _ => 𝟙 _))).eval a = _
  simp

def ofRealize (B : IndexedTensor X) (f : B.diagram.obj Set.univ ⟶ Y) : Multimap X Y :=
  ⟨((IndexedTensor.choose X).map B (fun _ => 𝟙 _)).app _ ≫ f⟩

@[scoped simp] theorem ofRealize_eval (B : IndexedTensor X) (f : B.diagram.obj Set.univ ⟶ Y)
    (F : LaxLabels.{w} C) (a : ∀ i, F.obj (X i)) :
    (ofRealize B f).eval F a = F.map f ((B.input a).get Set.univ) := by
  let q : SupportedMap B.diagram Y := ⟨_, f⟩
  change (q.pre ((IndexedTensor.choose X).map B (fun _ => 𝟙 _))).eval
    ((IndexedTensor.choose X).input a) = q.eval (B.input a)
  simp

section
variable [Finite J] {T : J → C} {r : I → J}

def localize (r : I → J) (hr : Function.Injective r)
    (q : Multimap (fun i => T (r i)) Y) : SupportedMap (IndexedTensor.choose T).diagram Y :=
  q.substituteSupported (fun i => (IndexedTensor.choose T).var (r i))
    (fun _ _ hij => (IndexedTensor.choose T).var_decompose (fun e => hij (hr e)))

@[scoped simp] theorem localize_support (hr : Function.Injective r)
    (q : Multimap (fun i => T (r i)) Y) :
    (localize r hr q).support = Set.range r := by
  ext j
  set_option backward.isDefEq.respectTransparency false in simp [localize, eq_comm]

@[scoped simp] theorem localize_eval (hr : Function.Injective r)
    (q : Multimap (fun i => T (r i)) Y) (a : F.Input (IndexedTensor.choose T).diagram) :
    (localize r hr q).eval a =
      q.eval F (fun i => ((IndexedTensor.choose T).var (r i)).eval a) := by
  erw [localize, substituteSupported_eval]

end

variable [Finite K] {T : K → C} {L : I → Type} [∀ i, Finite (L i)]
variable (q : Multimap X Y)

abbrev Split (r : ∀ i, L i → K) :=
  Function.Bijective (fun w : (i : I) × L i => r w.1 w.2)

variable (r : ∀ i, L i → K)
  (p : ∀ i, Multimap (fun j => T (r i j)) (X i))

omit [Finite I] [Finite K] [∀ i, Finite (L i)] in
theorem inj (h : Split r) (i : I) : Function.Injective (r i) := by
  intro x y e
  exact eq_of_heq (Sigma.mk.inj (h.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨i, y⟩) e)).2

def subst (h : Split r) : Multimap T Y := by
  refine ofSupportedMap (q.substituteSupported (fun i => localize (T := T) (r i) (inj r h i) (p i))
      ?_) ?_
  · intro i j hij
    simp only [localize_support]
    rw [Set.disjoint_left]
    rintro k ⟨x, rfl⟩ ⟨y, e⟩
    exact hij (congrArg Sigma.fst (h.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) e.symm))
  · set_option backward.isDefEq.respectTransparency false in simp only [substituteSupported_support, localize_support]
    ext k
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨⟨i, x⟩, e⟩ := h.2 k
    exact ⟨i, x, e⟩

@[scoped simp] theorem subst_eval (h : Split r)
    (F : LaxLabels.{w} C) (a : ∀ k, F.obj (T k)) :
    (q.subst r p h).eval F a =
      q.eval F (fun i => (p i).eval F (fun j => a (r i j))) := by
  set_option backward.isDefEq.respectTransparency false in simp [subst]

end Multimap
namespace Multimap

/-- Identification of a one-letter tensor with the letter. -/
def single [Finite I] [Subsingleton I] (X : I → C) (i : I) :
    tensorObj X ≅ X i :=
  eqToIso (congrArg (IndexedTensor.choose X).diagram.obj
    (show Set.univ = ({i} : Set I) from by ext j; simp [Subsingleton.elim j i]))
  ≪≫ (IndexedTensor.choose X).singletonIso i

theorem single_var [Finite I] [Subsingleton I] (i : I) :
    (single X i).hom = (var X i).hom := rfl

@[scoped simp] theorem single_hom_eval [Finite I] [Subsingleton I]
    (i : I) (a : ∀ i, F.obj (X i)) :
    F.map (single X i).hom (((IndexedTensor.choose X).input a).get Set.univ) = a i := by
  rw [single_var]
  exact var_eval i F a

theorem single_inv_eval [Finite I] [Subsingleton I]
    (i : I) (a : ∀ i, F.obj (X i)) :
    F.map (single X i).inv (a i) = ((IndexedTensor.choose X).input a).get Set.univ :=
  F.map_injective (single X i).hom (by simp)

section
variable {U : Unit → C}

def unary (q : Multimap U Y) : U () ⟶ Y :=
  (single U ()).inv ≫ q.hom

@[scoped simp] theorem unary_eval (q : Multimap U Y) (a : F.obj (U ())) :
    F.map q.unary a = q.eval F (fun _ => a) := by
  rw [unary, F.map_comp, single_inv_eval () (a := fun _ => a)]
  rfl

@[scoped simp] theorem post_unary (q : Multimap U Y) (f : Y ⟶ Z) :
    (q.post f).unary = q.unary ≫ f := by
  simp [unary]

end

section
variable {B : Bool → C}

abbrev binaryFamily {B : Bool → Sort*} (x : B false) (y : B true) : ∀ i, B i :=
  Bool.rec x y

private theorem splitBool : DisjointUnion (Set.univ : Set Bool) {false} {true} := by
  constructor
  · simp
  · ext i; cases i <;> simp

def binaryFamilyIso (B : Bool → C) : tensorObj B ≅ B false ⊗ B true :=
  ((IndexedTensor.choose B).assemble splitBool).symm ≪≫
    (MonoidalCategory.tensorIso ((IndexedTensor.choose B).singletonIso false)
        ((IndexedTensor.choose B).singletonIso true))

@[scoped simp] theorem binaryFamilyIso_hom_eval (a : ∀ i, F.obj (B i)) :
    F.map (binaryFamilyIso B).hom (((IndexedTensor.choose B).input a).get Set.univ) =
      F.pair (a false) (a true) := by
  change F.map ((IndexedTensor.choose B).diagram.decompose splitBool ≫
    (((IndexedTensor.choose B).singletonIso false).hom ⊗ₘ ((IndexedTensor.choose B).singletonIso true).hom)) _ = _
  rw [F.map_comp, LaxLabels.Input.decompose, F.map_tensor]
  change F.pair (((IndexedTensor.choose B).var false).eval _)
      (((IndexedTensor.choose B).var true).eval _) = _
  simp

@[scoped simp] theorem binaryFamilyIso_inv_eval (x : F.obj (B false)) (y : F.obj (B true)) :
    F.map (binaryFamilyIso B).inv (F.pair x y) =
      ((IndexedTensor.choose B).input (binaryFamily x y)).get Set.univ :=
  F.map_injective (binaryFamilyIso B).hom (by simp)

def binary (q : Multimap B Y) : B false ⊗ B true ⟶ Y :=
  (binaryFamilyIso B).inv ≫ q.hom

@[scoped simp] theorem binary_eval (q : Multimap B Y)
    (x : F.obj (B false)) (y : F.obj (B true)) :
    F.map q.binary (F.pair x y) = q.eval F (binaryFamily x y) := by
  rw [binary, F.map_comp, binaryFamilyIso_inv_eval]
  rfl

@[scoped simp] theorem post_binary (q : Multimap B Y) (f : Y ⟶ Z) :
    (q.post f).binary = q.binary ≫ f := by
  simp [binary]

end

theorem atom_ext {f g : Y ⟶ Z}
    (h : ∀ (F : LaxLabels.{v} C) (x : F.obj Y), F.map f x = F.map g x) :
    f = g := by
  rw [← cancel_epi (single (fun _ : Unit => Y) ()).hom]
  apply SubsetDiagram.ext_eval
  intro F a
  rw [F.map_comp, F.map_comp]
  exact h _ _

theorem pair_ext {A : C} {f g : A ⊗ Y ⟶ Z}
    (h : ∀ (F : LaxLabels.{v} C) (x : F.obj A) (y : F.obj Y),
      F.map f (F.pair x y) = F.map g (F.pair x y)) :
    f = g := by
  let B : Bool → C := binaryFamily A Y
  suffices (binaryFamilyIso B).hom ≫ f = (binaryFamilyIso B).hom ≫ g from (cancel_epi _).mp this
  apply SubsetDiagram.ext_eval
  intro F a
  rw [← (IndexedTensor.choose B).input_eta a, F.map_comp, F.map_comp, binaryFamilyIso_hom_eval]
  exact h ..

@[scoped simp] theorem pre_unary {U V : Unit → C} (q : Multimap U Y)
    (f : ∀ i, V i ⟶ U i) : (q.pre f).unary = f () ≫ q.unary := by
  apply atom_ext
  intros
  simp

@[scoped simp] theorem pre_binary {A B : Bool → C} (q : Multimap B Y)
    (f : ∀ i, A i ⟶ B i) :
    (q.pre f).binary = (f false ⊗ₘ f true) ≫ q.binary := by
  apply pair_ext
  intro F x y
  simp
  congr 1
  funext i
  cases i <;> rfl

/-- All linear expressions are generated by variables, unit, pair and post. -/
@[elab_as_elim]
theorem induction [Finite I] (B : IndexedTensor X)
    {motive : ∀ {A : C}, SupportedMap B.diagram A → Prop}
    (slot : ∀ i, motive (B.var i))
    (neutral : motive (.unit B.diagram))
    (pair : ∀ {A D} (q : SupportedMap B.diagram A) (r : SupportedMap B.diagram D) d,
      motive q → motive r → motive (q.pair r d))
    (post : ∀ {A D} (q : SupportedMap B.diagram A) (f : A ⟶ D),
      motive q → motive (q.post f))
    (q : SupportedMap B.diagram Y) : motive q := by
  have key : ∀ s hs u,
      B.PackedOn (fun i (_ : i ∈ (Set.univ : Set I)) => B.var i) s hs u → motive u := by
    intro s hs u h
    induction h with
    | empty => exact post _ _ neutral
    | single i => exact post _ _ (slot i)
    | pair _ _ _ _ d h k => exact post _ _ (pair _ _ d h k)
  rw [← B.var_substitute q]
  unfold IndexedTensor.substitute
  apply post
  apply key _ (Set.subset_univ _)
  exact B.packedOn ..

end Multimap

end

end OAI.CategoryTheory.DG

/-! Reindex tensor powers. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory

universe w v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I J K : Type} {X : I → C} {Y Z : C} {F : LaxLabels.{w} C}

variable [Finite I] [Finite J] {T : J → C}

namespace Multimap

/-- Use slots according to a permutation. -/
def reindex (e : I ≃ J) (q : Multimap (fun i => T (e i)) Y) : Multimap T Y :=
  ofSupportedMap (localize e e.injective q) (by simp)

@[scoped simp] lemma reindex_eval (e : I ≃ J) (q : Multimap (fun i => T (e i)) Y)
    (F : LaxLabels.{w} C) (x : ∀ j, F.obj (T j)) :
    (reindex e q).eval F x = q.eval F (fun i => x (e i)) := by
  simp [reindex]

def universal (A : IndexedTensor X) : Multimap X (A.diagram.obj Set.univ) :=
  ofRealize A (𝟙 _)

@[scoped simp] lemma universal_eval (A : IndexedTensor X) (F : LaxLabels.{w} C)
    (x : ∀ i, F.obj (X i)) :
    (universal A).eval F x = (A.input x).get Set.univ := by
  simp [universal]

lemma top_ext (A : IndexedTensor X) {f g : A.diagram.obj Set.univ ⟶ Y}
    (h : ∀ (F : LaxLabels.{v} C) (x : ∀ i, F.obj (X i)),
      F.map f ((A.input x).get Set.univ) = F.map g ((A.input x).get Set.univ)) :
    f = g := by
  apply SubsetDiagram.ext_eval
  intro F a
  rw [← A.input_eta a]
  exact h ..

variable (A : IndexedTensor X) (B : IndexedTensor T) (e : J ≃ I) (g : ∀ j, X (e j) ≅ T j)

def perm : A.diagram.obj Set.univ ⟶ B.diagram.obj Set.univ :=
  (reindex e ((universal B).pre (fun j => (g j).hom))).realize A

lemma perm_eval (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.map (perm A B e g) ((A.input x).get Set.univ) =
      (B.input (fun j => F.map (g j).hom (x (e j)))).get Set.univ := by
  simp [perm]

private def invFamily (i : I) : T (e.symm i) ≅ X i :=
  (g _).symm ≪≫ eqToIso (congrArg X (e.apply_symm_apply i))

omit [Finite I] in
lemma map_eqToHom_apply (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) {i j : I} (h : i = j) :
    F.map (eqToHom (congrArg X h)) (x i) = x j := by
  subst j
  simp

omit [Finite I] [Finite J] in
private lemma invFamily_map (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) (i : I) :
    F.map (invFamily e g i).hom (F.map (g (e.symm i)).hom (x _)) = x i := by
  rw [invFamily]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [F.map_comp]
  simp
  exact map_eqToHom_apply F x (e.apply_symm_apply i)

private lemma perm_inv :
    perm A B e g ≫ perm B A e.symm (invFamily e g) = 𝟙 _ := by
  apply top_ext
  intro F x
  rw [F.map_comp, perm_eval, perm_eval, F.map_id]
  simp only [invFamily_map e g F x]

instance : IsIso (perm A B e g) := by
  refine ⟨⟨_, perm_inv A B e g, ?_⟩⟩
  generalize hf : perm A B e g = f
  have h := perm_inv A B e g
  rw [hf] at h
  rw [← comp_id f, ← perm_inv B A e.symm (invFamily e g), ← assoc f, h, id_comp]

end Multimap

end

end OAI.CategoryTheory.DG

/-! Commuting squares of operations, vertical composition and inverses. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory

universe w v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I J K : Type} {X : I → C} {Y Z : C} {F : LaxLabels.{w} C}

variable [Finite I] {X' X'' : I → C} {Y' Y'' : C}

namespace Multimap

def CommSquare (q : Multimap X Y) (r : Multimap X' Y') (f : ∀ i, X i ⟶ X' i) (g : Y ⟶ Y') : Prop :=
  q.post g = r.pre f

namespace CommSquare

variable {q : Multimap X Y} {r : Multimap X' Y'} {s : Multimap X'' Y''}
  {f : ∀ i, X i ⟶ X' i} {g : Y ⟶ Y'} {f' : ∀ i, X' i ⟶ X'' i} {g' : Y' ⟶ Y''}

lemma eval (e : q.CommSquare r f g) (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.map g (q.eval F x) = r.eval F (fun i => F.map (f i) (x i)) := by
  rw [← post_eval, e, pre_eval]

lemma of_eval (e : ∀ (F : LaxLabels.{v} C) (x : ∀ i, F.obj (X i)),
    F.map g (q.eval F x) = r.eval F (fun i => F.map (f i) (x i))) :
    q.CommSquare r f g := by
  apply ext_eval
  intro F x
  rw [post_eval, pre_eval]
  exact e F x

lemma id (q : Multimap X Y) : q.CommSquare q (fun _ => 𝟙 _) (𝟙 _) := by
  apply of_eval
  intros
  simp

lemma comp (e : q.CommSquare r f g) (e' : r.CommSquare s f' g') :
    q.CommSquare s (fun i => f i ≫ f' i) (g ≫ g') := by
  apply of_eval
  intro F x
  simp only [F.map_comp, e.eval, e'.eval]

@[reassoc] lemma unary {U V : Unit → C} {p : Multimap U Y} {r : Multimap V Y'}
    {u : ∀ i, U i ⟶ V i} (e : p.CommSquare r u g) :
    p.unary ≫ g = u () ≫ r.unary := by
  rw [← post_unary, e, pre_unary]

@[reassoc] lemma binary {A B : Bool → C} {p : Multimap A Y} {r : Multimap B Y'}
    {u : ∀ i, A i ⟶ B i} (e : p.CommSquare r u g) :
    p.binary ≫ g = (u false ⊗ₘ u true) ≫ r.binary := by
  rw [← post_binary, e, pre_binary]

end CommSquare
end Multimap

namespace SupportedMap

/-- Evaluate on atomic inputs. -/
abbrev evalLabels (q : SupportedMap (IndexedTensor.choose X).diagram Y) (F : LaxLabels.{w} C)
    (x : ∀ i, F.obj (X i)) : F.obj Y :=
  q.eval ((IndexedTensor.choose X).input x)

def CommSquare (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (r : SupportedMap (IndexedTensor.choose X').diagram Y')
    (f : ∀ i, X i ⟶ X' i) (g : Y ⟶ Y') : Prop :=
  q.post g = r.pre ((IndexedTensor.choose X).map (IndexedTensor.choose X') f)

namespace CommSquare

variable {q : SupportedMap (IndexedTensor.choose X).diagram Y}
  {r : SupportedMap (IndexedTensor.choose X').diagram Y'}
  {s : SupportedMap (IndexedTensor.choose X'').diagram Y''}
  {f : ∀ i, X i ⟶ X' i} {g : Y ⟶ Y'} {f' : ∀ i, X' i ⟶ X'' i} {g' : Y' ⟶ Y''}

lemma support (e : q.CommSquare r f g) : q.support = r.support :=
  congrArg SupportedMap.support e

lemma eval (e : q.CommSquare r f g) (a : F.Input (IndexedTensor.choose X).diagram) :
    F.map g (q.eval a) =
      r.evalLabels F (fun i => F.map (f i) (((IndexedTensor.choose X).var i).eval a)) := by
  rw [← post_eval, e, pre_eval, IndexedTensor.push_map]

lemma evalLabels (e : q.CommSquare r f g) (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    F.map g (q.evalLabels F x) = r.evalLabels F (fun i => F.map (f i) (x i)) := by
  simp [SupportedMap.evalLabels, e.eval]

lemma of_evalLabels (e : ∀ (F : LaxLabels.{v} C) (x : ∀ i, F.obj (X i)),
    F.map g (q.evalLabels F x) = r.evalLabels F (fun i => F.map (f i) (x i))) :
    q.CommSquare r f g := by
  apply ext_eval
  intro F a
  rw [post_eval, pre_eval, IndexedTensor.push_map]
  simpa only [SupportedMap.evalLabels, IndexedTensor.input_eta] using
    e F (fun i => ((IndexedTensor.choose X).var i).eval a)

lemma id (q : SupportedMap (IndexedTensor.choose X).diagram Y) :
    q.CommSquare q (fun _ => 𝟙 _) (𝟙 _) := by
  apply of_evalLabels
  intros
  simp

lemma comp (e : q.CommSquare r f g) (e' : r.CommSquare s f' g') :
    q.CommSquare s (fun i => f i ≫ f' i) (g ≫ g') := by
  apply of_evalLabels
  intro F x
  simp only [F.map_comp, e.evalLabels, e'.evalLabels]

lemma reverse (e : q.CommSquare r f g) {b : ∀ i, X' i ⟶ X i} {d : Y' ⟶ Y}
    (bf : ∀ i, b i ≫ f i = 𝟙 _) (gd : g ≫ d = 𝟙 _) :
    r.CommSquare q b d := by
  apply of_evalLabels
  intro F x
  have h := e.evalLabels F (fun i => F.map (b i) (x i))
  simp only [← F.map_comp, bf, F.map_id] at h
  rw [← h, ← F.map_comp, gd, F.map_id]

lemma inv (e : q.CommSquare r f g) [∀ i, IsIso (f i)] [IsIso g] :
    r.CommSquare q (fun i => inv (f i)) (inv g) :=
  e.reverse (fun _ => IsIso.inv_hom_id _) (IsIso.hom_inv_id _)

end CommSquare
end SupportedMap

end

end OAI.CategoryTheory.DG

/-! Evaluation of expressions on letters. -/

namespace OAI.CategoryTheory.DG.SupportedMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

universe w v u
variable {I J : Type} [Finite I] [Finite J]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X : I → C} {Y Z : C} {F : LaxLabels.{w} C}

lemma ext_evalLabels {q r : SupportedMap (IndexedTensor.choose X).diagram Y}
    (h : ∀ (F : LaxLabels.{v} C) (x : ∀ i, F.obj (X i)), q.evalLabels F x = r.evalLabels F x) :
    q = r := by
  apply ext_eval
  intro F a
  simpa only [evalLabels, IndexedTensor.input_eta] using h F
    (fun i => ((IndexedTensor.choose X).var i).eval a)

lemma evalLabels_congr (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    {x y : ∀ i, F.obj (X i)} (h : ∀ i ∈ q.support, x i = y i) :
    q.evalLabels F x = q.evalLabels F y := by
  apply (IndexedTensor.choose X).eval_congr
  simpa

lemma var_evalLabels (i : I) (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    ((IndexedTensor.choose X).var i).evalLabels F x = x i := by
  simp [evalLabels]

lemma post_evalLabels (q : SupportedMap (IndexedTensor.choose X).diagram Y) (f : Y ⟶ Z)
    (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X i)) :
    (q.post f).evalLabels F x = F.map f (q.evalLabels F x) :=
  post_eval ..

lemma sub_evalLabels {D : J → C} (w : ∀ i, SupportedMap (IndexedTensor.choose D).diagram (X i))
    (a : DisjointSupports w) (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (F : LaxLabels.{w} C) (x : ∀ j, F.obj (D j)) :
    ((IndexedTensor.choose X).substitute w a q).evalLabels F x =
      q.evalLabels F (fun i => (w i).evalLabels F x) :=
  (IndexedTensor.choose X).substitute_eval ..

lemma pre_evalLabels {X' : I → C} (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (f : ∀ i, X' i ⟶ X i) (F : LaxLabels.{w} C) (x : ∀ i, F.obj (X' i)) :
    (q.pre ((IndexedTensor.choose X').map (IndexedTensor.choose X) f)).evalLabels F x =
      q.evalLabels F (fun i => F.map (f i) (x i)) := by
  simp [evalLabels, IndexedTensor.push_map]

end

end OAI.CategoryTheory.DG.SupportedMap

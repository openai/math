module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Bilateral
public import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# The pro-object via elementary limits

After a test functor on bilateral prefixes to an additive category,
and evaluated on an arbitrary object of that category, we have
an inverse system of abelian groups for each PCat object.
The limit is additive functorial on PCat by stable cuts.
Equivariance is just commutation with an operation on the limit groups,
checked with all test objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

namespace PCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}
variable {A : Type*} [Category* A] [Preadditive A]

namespace Shadow

variable (E : b.Bil.Cat ⥤ A) (T : A)

def group (X : PCat b) : AddSubgroup (∀ m, T ⟶ E.obj (X.pObj m)) where
  carrier := { x | ∀ ⦃m n⦄, n ≤ m → x m ≫ E.map (X.pπ m n) = x n }
  add_mem' hx hy _ _ h := by simp [hx h, hy h]
  zero_mem' _ _ _ := by simp
  neg_mem' hx _ _ h := by simp [hx h]

def obj (X : PCat b) : AddCommGrpCat := .of (group E T X)

variable {E T} {X Y Z : PCat b}

def get (x : obj E T X) (m : ℕ+) : T ⟶ E.obj (X.pObj m) := x.1 m

lemma ext {x y : obj E T X} (h : ∀ m, get x m = get y m) : x = y :=
  Subtype.ext (funext h)

lemma compat (x : obj E T X) {m n : ℕ+} (h : n ≤ m) :
    get x m ≫ E.map (X.pπ m n) = get x n :=
  x.2 h


@[simp] lemma get_add (x y : obj E T X) (m : ℕ+) :
    get (x+y) m = get x m + get y m := rfl

@[simp] lemma get_zero (m : ℕ+) : get (0 : obj E T X) m = 0 := rfl

def seed (E : b.Bil.Cat ⥤ A) (X : PCat b) (m : ℕ+) :
    obj E (E.obj (X.pObj m)) X :=
  ⟨fun n => E.map (X.pπ m n), fun _ _ hn => by rw [← E.map_comp, pπ_pπ _ hn]⟩

@[simp] lemma get_seed (X : PCat b) (m : ℕ+) :
    get (seed E X m) m = 𝟙 _ := by
  change E.map _ = _
  rw [pπ_self, E.map_id]

section

variable [b.Simple]

def i (f : X ⟶ Y) (n : ℕ+) : ℕ+ := (f.exists_pStable n).choose

lemma i_spec (f : X ⟶ Y) (n : ℕ+) : PStable (i f n) n f :=
  (f.exists_pStable n).choose_spec

def component (f : X ⟶ Y) (x : obj E T X) (n : ℕ+) :
    T ⟶ E.obj (Y.pObj n) :=
  get x (i f n) ≫ E.map (f.pCut (i f n) n)

lemma component_eq (f : X ⟶ Y) (x : obj E T X) {m n : ℕ+} (hf : PStable m n f) :
    component f x n = get x m ≫ E.map (f.pCut m n) := by
  unfold component
  rw [← compat x (le_max_left _ m), Category.assoc, ← E.map_comp, (i_spec f n).π_cut,
    ← compat x (le_max_right (i f n) m), Category.assoc, ← E.map_comp, hf.π_cut]


variable (E T)

def map (f : X ⟶ Y) : obj E T X ⟶ obj E T Y := AddCommGrpCat.ofHom {
  toFun x := ⟨component f x, fun m n h => by
    rw [component_eq f x (i_spec f m), component_eq f x ((i_spec f m).mono le_rfl h),
      Category.assoc, ← E.map_comp, pCut_pπ _ h]⟩
  map_zero' := by
    refine ext fun n => ?_
    change component f 0 n = 0
    simp [component]
  map_add' x y := by
    refine ext fun n => ?_
    change component f (x+y) n = component f x n + component f y n
    exact Preadditive.add_comp _ _ _ (get x _) (get y _) _ }

variable {E T}

lemma get_map (f : X ⟶ Y) (x : obj E T X) {m n : ℕ+} (hf : PStable m n f) :
    get (map E T f x) n = get x m ≫ E.map (f.pCut m n) :=
  component_eq f x hf


variable (E T)

/-- Shadows: evaluate after a test, then Hom and limit. -/
@[instance_reducible] def functor : PCat b ⥤ AddCommGrpCat where
  obj := obj E T
  map := map E T
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun x => ext fun n => ?_
    rw [get_map _ _ (pStable_id X n), pCut_id, pπ_self, E.map_id, Category.comp_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ext fun n => ?_
    obtain ⟨m,hg⟩ := g.exists_pStable n
    obtain ⟨_,hf⟩ := f.exists_pStable m
    change _ = get (map E T g (map E T f x)) n
    rw [get_map _ _ (hf.comp hg), get_map _ _ hg, get_map _ _ hf,
      Category.assoc, ← E.map_comp, hg.cut_comp]


instance [E.Additive] : (functor E T).Additive where
  map_add {X Y f g} := by
    change map E T (f+g) = map E T f + map E T g
    refine ConcreteCategory.hom_ext _ _ fun x => ext fun n => ?_
    obtain ⟨m,hf⟩ := f.exists_pStable n
    obtain ⟨m',hg⟩ := g.exists_pStable n
    have H := hf.mono (le_max_left _ m') le_rfl
    have K := hg.mono (le_max_right m _) le_rfl
    change _ = get (map E T f x) n + get (map E T g x) n
    rw [get_map _ _ (H.add K), get_map _ _ H, get_map _ _ K,
      pCut_add, E.map_add, Preadditive.comp_add]

end

variable (T)

/-- Operator on each shadow. -/
def act (α : PAction E X) : obj E T X ⟶ obj E T X := AddCommGrpCat.ofHom {
  toFun x := ⟨fun m => get x m ≫ α.op m, fun m n h => by
    rw [Category.assoc, α.compat h, ← Category.assoc, compat _ h]⟩
  map_zero' := ext (fun _ => Limits.zero_comp)
  map_add' x y := ext (fun _ => Preadditive.add_comp _ _ _ (get x _) (get y _) _) }

variable {T}

lemma get_act (α : PAction E X) (x : obj E T X) (m : ℕ+) :
    get (act T α x) m = get x m ≫ α.op m := rfl


variable [b.Simple] {α : PAction E X} {β : PAction E Y} {f : X ⟶ Y}

lemma inter_iff :
    α.Inter β f ↔ ∀ T, act T α ≫ map E T f = map E T f ≫ act T β := by
  constructor
  · intro h T
    refine ConcreteCategory.hom_ext _ _ fun x => ext fun n => ?_
    obtain ⟨m,hf⟩ := f.exists_pStable n
    change get (map E T f (act T α x)) n = get (act T β (map E T f x)) n
    have he := h hf
    unfold PAction.InterAt at he
    rw [get_map _ _ hf, get_act, get_act, get_map _ _ hf,
      Category.assoc, he, Category.assoc]
  · intro h m n hf
    let x := seed E X m
    have h' : get (map E _ f (act _ α x)) n = get (act _ β (map E _ f x)) n :=
      congrArg (fun k : obj E _ X ⟶ obj E _ Y => get (k x) n) (h _)
    rw [get_map _ _ hf, get_act, get_act, get_map _ _ hf] at h'
    simpa [x, PAction.InterAt] using h'

end Shadow


namespace PAction

variable [b.Simple] {E : b.Bil.Cat ⥤ A} {X Y Z : PCat b}
  {α : PAction E X} {β : PAction E Y} {γ : PAction E Z}
  {f : X ⟶ Y} {g : Y ⟶ Z}

def act (α : PAction E X) (T : A) : (Shadow.functor E T).obj X ⟶ (Shadow.functor E T).obj X :=
  Shadow.act T α

lemma inter_iff :
    α.Inter β f ↔ ∀ T, α.act T ≫ (Shadow.functor E T).map f =
      (Shadow.functor E T).map f ≫ β.act T :=
  Shadow.inter_iff

namespace Inter

lemma square (hf : α.Inter β f) (T : A) :
    α.act T ≫ (Shadow.functor E T).map f =
      (Shadow.functor E T).map f ≫ β.act T :=
  inter_iff.mp hf T

protected lemma id (α : PAction E X) : α.Inter α (𝟙 X) := by simp [inter_iff]

lemma comp (hf : α.Inter β f) (hg : β.Inter γ g) :
    α.Inter γ (f ≫ g) := by
  refine inter_iff.mpr (fun T => ?_)
  rw [Functor.map_comp, ← Category.assoc, hf.square, Category.assoc, hg.square,
    Category.assoc]


lemma inv (F : X ≅ Y) (hf : α.Inter β F.hom) : β.Inter α F.inv := by
  refine inter_iff.mpr fun T => ?_
  rw [← cancel_mono ((Shadow.functor E T).map F.hom)]
  rw [Category.assoc, ← Functor.map_comp, F.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id,
    Category.assoc, hf.square, ← Category.assoc, ← Functor.map_comp, F.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

variable [E.Additive]

lemma zero (α : PAction E X) (β : PAction E Y) : α.Inter β 0 := by simp [inter_iff]

lemma add (hf : α.Inter β f) {f' : X ⟶ Y} (hf' : α.Inter β f') : α.Inter β (f+f') := by
  simp [inter_iff, hf.square, hf'.square]

lemma neg (hf : α.Inter β f) : α.Inter β (-f) := by simp [inter_iff, hf.square]

end Inter
end PAction
end PCat
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer

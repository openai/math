module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.PP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
Finite powers in an abelian category. Interpretation of PP formulas
as cuts in a power. Identifying this interpretation with the one via
Freyd–Mitchell lets us do ensuing calculations on tuples of elements
where convenient, while retaining e.g. categorical length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat FM

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P2.Purify

variable {C : Type*} [Category* C] [Abelian C]

def Power (X : C) (I : Type) [Finite I] := ⨁ (fun _ : I => X)
abbrev PCut (X : C) (I : Type) [Finite I] := Subobject (Power X I)

variable {X Y Z : C} {I J K : Type} [Finite I] [Finite J] [Finite K]

namespace Power

def pack : (I → El X) ≃ₗ[R C] El (Power X I) := tuple _

def π (X : C) (i : I) : Power X I ⟶ X := biproduct.π _ i

def ι (X : C) (i : I) : X ⟶ Power X I := biproduct.ι (fun _ => X) i

def lift (f : I → (Y ⟶ X)) : Y ⟶ Power X I := biproduct.lift f

@[reassoc (attr := simp)]
theorem lift_π (f : I → (Y ⟶ X)) (i : I) : lift f ≫ π X i = f i :=
  biproduct.lift_π f i

theorem hom_ext {f g : Y ⟶ Power X I} (h : ∀ i, f ≫ π X i = g ≫ π X i) :
    f = g := biproduct.hom_ext _ _ h

theorem ext {x y : El (Power X I)} (h : ∀ i, ap (π X i) x = ap (π X i) y) :
    x = y := biproduct_ext h

@[simp] theorem pack_symm_apply (x : El (Power X I)) (i : I) :
    pack.symm x i = ap (π X i) x := rfl

@[simp] theorem ap_π_pack (x : I → El X) (i : I) :
    ap (π X i) (pack x) = x i := congrFun (pack.symm_apply_apply x) _

@[simp] theorem pack_eta (x : El (Power X I)) :
    pack (fun i => ap (π X i) x) = x := pack.apply_symm_apply _

@[simp] theorem ap_lift (f : I → (Y ⟶ X)) (x : El Y) :
    ap (lift f) x = pack (fun i => ap (f i) x) := ap_biproduct_lift ..

/-- Coordinatewise map. -/
def map (I : Type) [Finite I] (f : X ⟶ Y) : Power X I ⟶ Power Y I :=
  biproduct.map fun _ => f

@[reassoc (attr := simp)] theorem map_π (f : X ⟶ Y) (i : I) :
    map I f ≫ π Y i = π X i ≫ f := biproduct.map_π (fun _ => f) i

@[simp] theorem ap_map_pack (f : X ⟶ Y) (x : I → El X) :
    ap (map I f) (pack x) = pack (fun i => ap f (x i)) := ap_map_tuple (fun _ => f) x

@[simp] theorem map_id (X : C) (I : Type) [Finite I] : map I (𝟙 X) = 𝟙 _ := by
  apply hom_ext; simp

theorem map_comp (I : Type) [Finite I] (f : X ⟶ Y) (g : Y ⟶ Z) :
    map I (f ≫ g) = map I f ≫ map I g := by
  apply hom_ext; simp

instance (f : X ⟶ Y) [Mono f] : Mono (map I f) := by
  change Mono (biproduct.map fun _ : I => f)
  infer_instance

instance (f : X ⟶ Y) [Epi f] : Epi (map I f) := by
  change Epi (biproduct.map fun _ : I => f)
  infer_instance

/-- Reindex variables. -/
def select (X : C) (f : I → J) : Power X J ⟶ Power X I := lift fun i => π X (f i)

@[reassoc (attr := simp)] theorem select_π (X : C) (f : I → J) (i : I) :
    select X f ≫ π X i = π X (f i) := lift_π ..

@[simp] theorem ap_select_pack (f : I → J) (x : J → El X) :
    ap (select X f) (pack x) = pack (fun i => x (f i)) := by simp [select]

end Power

/-- Interpretation on elements of a label's subobject. -/
def group (A : Subobject X) : AddSubgroup (El X) :=
  (submodule A).toAddSubgroup

@[simp] theorem mem_group {A : Subobject X} {x : El X} :
    x ∈ group A ↔ x ∈ A := Iff.rfl

namespace PCut

open Power

/-- Read a cut as a subgroup of the tuples. -/
def rows (A : PCut X I) : Rows (El X) I :=
  (group A).comap pack.toLinearMap.toAddMonoidHom

lemma mem_rows {A : PCut X I} {x : I → El X} : x ∈ rows A ↔ pack x ∈ A := Iff.rfl

lemma pack_mem {A : PCut X I} {x : I → El X} : pack x ∈ A ↔ x ∈ rows A := Iff.rfl

theorem le_rows {A B : PCut X I}
    (h : ∀ {x}, x ∈ rows A → x ∈ rows B) : A ≤ B := by
  rw [FM.le_iff]
  rintro x
  obtain ⟨x, rfl⟩ := pack.surjective x
  exact h

theorem rows_ext {A B : PCut X I}
    (h : ∀ x, x ∈ rows A ↔ x ∈ rows B) : A = B :=
  le_antisymm (le_rows fun {_} => (h _).mp) (le_rows fun {_} => (h _).mpr)

@[simp] theorem rows_le_rows {A B : PCut X I} : rows A ≤ rows B ↔ A ≤ B :=
  ⟨le_rows, fun h _ hx => mem_of_le h hx⟩

@[simp] theorem rows_eq_rows {A B : PCut X I} : rows A = rows B ↔ A = B := by
  simp only [le_antisymm_iff, rows_le_rows]

@[simp] theorem rows_top : rows (⊤ : PCut X I) = ⊤ := by
  ext; simp [mem_rows]

@[simp] theorem rows_bot : rows (⊥ : PCut X I) = ⊥ := by
  ext; simp [mem_rows]

@[simp] theorem rows_inf (A B : PCut X I) :
    rows (A ⊓ B) = rows A ⊓ rows B := by
  ext; simp [mem_rows]

@[simp] theorem rows_sup (A B : PCut X I) :
    rows (A ⊔ B) = rows A ⊔ rows B := by
  ext x
  rw [mem_rows, FM.mem_sup, AddSubgroup.mem_sup]
  simp [(Power.pack (X := X) (I := I)).surjective.exists, mem_rows, ← map_add]

def label (i : I) (A : Subobject X) : PCut X I := A.pull (π X i)

def add (X : C) (i j k : I) : PCut X I := kernelSubobject (π X i + π X j - π X k)

def pullVar (f : I → J) (A : PCut X I) : PCut X J := A.pull (select X f)
def pushVar (f : I → J) (A : PCut X J) : PCut X I := A.push (select X f)

@[simp] theorem rows_label (i : I) (A : Subobject X) :
    rows (label i A) = Rows.label i (group A) := by
  ext; simp [label, mem_rows]

@[simp] theorem rows_add (i j k : I) :
    rows (add X i j k) = Rows.add i j k := by
  ext; simp [add, mem_rows, sub_eq_zero]

@[simp] theorem rows_pullVar (f : I → J) (A : PCut X I) :
    rows (pullVar f A) = Rows.pull f (rows A) := by
  ext; simp [pullVar, mem_rows]

@[simp] theorem rows_pushVar (f : I → J) (A : PCut X J) :
    rows (pushVar f A) = Rows.push f (rows A) := by
  ext; simp [pushVar, mem_rows, (pack (X := X) (I := J)).surjective.exists]

@[simp] theorem mem_rows_pull_map {f : X ⟶ Y} {A : PCut Y I} {x : I → El X} :
    x ∈ rows (A.pull (Power.map I f)) ↔ (fun i => ap f (x i)) ∈ rows A := by
  simp [mem_rows]

@[simp] theorem mem_rows_push_map {f : X ⟶ Y} {A : PCut X I} {y : I → El Y} :
    y ∈ rows (A.push (Power.map I f)) ↔
      ∃ x ∈ rows A, (fun i => ap f (x i)) = y := by
  simp [mem_rows, (pack (X := X) (I := I)).surjective.exists]

end PCut

namespace Fml

variable {L : Type*}

@[simp] def eval (s : L → Subobject X) {I : Type} [Finite I] :
    Fml L I → PCut X I
  | top => ⊤
  | label i l => PCut.label i (s l)
  | add i j k => PCut.add X i j k
  | inf a b => a.eval s ⊓ b.eval s
  | sup a b => a.eval s ⊔ b.eval s
  | pull f a => PCut.pullVar f (a.eval s)
  | push f a => PCut.pushVar f (a.eval s)

@[simp] theorem eval_map {L' : Type*} (a : Fml L I)
    (f : L → L') (s : L' → Subobject X) :
    (a.map f).eval s = a.eval (s ∘ f) := by
  induction a <;> simp [*]

theorem rows_eval (a : Fml L I) (s : L → Subobject X) :
    PCut.rows (a.eval s) = a.rows (group ∘ s) := by
  induction a <;> simp [*]

/-- Naturality of PP formulas, requiring only the labels used in them. -/
theorem Uses.eval_le_pull {p : L → Prop} {a : Fml L I} (h : a.Uses p)
    {s : L → Subobject X} {t : L → Subobject Y}
    (f : X ⟶ Y) (hf : ∀ l, p l → s l ≤ (t l).pull f) :
    a.eval s ≤ (a.eval t).pull (Power.map I f) := by
  apply PCut.le_rows
  intro x hx
  rw [rows_eval] at hx
  rw [PCut.mem_rows_pull_map, rows_eval]
  exact h.map_mem (ap f) (fun l hl _ hy => (mem_pull ..).mp (mem_of_le (hf l hl) hy)) hx

theorem Uses.eval_mono {p : L → Prop} {a : Fml L I} (h : a.Uses p)
    {s t : L → Subobject X} (hle : ∀ l, p l → s l ≤ t l) :
    a.eval s ≤ a.eval t := by
  apply PCut.le_rows
  intro x hx
  rw [rows_eval] at *
  exact h.map_mem (AddMonoidHom.id _) (fun l hl _ => mem_of_le (hle l hl)) hx

theorem Uses.eval_congr {p : L → Prop} {a : Fml L I} (h : a.Uses p)
    {s t : L → Subobject X} (he : ∀ l, p l → s l = t l) :
    a.eval s = a.eval t :=
  le_antisymm (h.eval_mono fun l hl => (he l hl).le)
    (h.eval_mono fun l hl => (he l hl).ge)

theorem Uses.eval_pi_iff {p : L → Prop} {a : Fml L I} (h : a.Uses p)
    {κ : Type*} {Y : κ → C}
    {s : L → Subobject X} {t : (k : κ) → L → Subobject (Y k)}
    (e : El X ≃+ ((k : κ) → El (Y k)))
    (he : ∀ l, p l → ∀ x, x ∈ s l ↔ ∀ k, e x k ∈ t k l) {x : I → El X} :
    x ∈ PCut.rows (a.eval s) ↔
      ∀ k, (fun i => e (x i) k) ∈ PCut.rows (a.eval (t k)) := by
  simp only [rows_eval]
  exact h.rows_pi_iff e he

end Fml

end BSD.P2.Purify

end OAI.NumberTheory.BirchSwinnertonDyer

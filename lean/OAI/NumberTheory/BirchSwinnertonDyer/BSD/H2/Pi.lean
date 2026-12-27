module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rig
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Families of arrays

`piRig` combines a nonempty family of rigs using tuples of constant count.
The arrows are pointwise on grade; only zero between grades.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory

namespace BSD.H2

variable {I : Type}

structure MatrixRows (G : I → Rig) where
  obj : ∀ i, G i
  const : ∀ i j, cnt (obj i) = cnt (obj j)

namespace MatrixRows

variable {G : I → Rig}

instance : CoeFun (MatrixRows G) (fun _ => ∀ i, G i) where coe := obj

def count [Nonempty I] (A : MatrixRows G) : ℕ := cnt (A (Classical.arbitrary I))

theorem prop [Nonempty I] (A : MatrixRows G) (i : I) : cnt (A i) = A.count := A.const i _

def Rel (A B : MatrixRows G) : Prop := ∀ i, Gd (A i) (B i)

def homSubgroup (A B : MatrixRows G) : AddSubgroup (∀ i, A i ⟶ B i) where
  carrier := { f | Rel A B ∨ f = 0 }
  zero_mem' := .inr rfl
  add_mem' := by rintro _ _ (h | rfl); exact fun _ => .inl h; rw [zero_add]; exact id
  neg_mem' := by rintro _ (h | rfl); exact .inl h; exact .inr neg_zero

instance : Category (MatrixRows G) where
  Hom A B := homSubgroup A B
  id A := ⟨fun _ => 𝟙 _, .inl (fun _ => .refl _)⟩
  comp f g := ⟨fun i => f.1 i ≫ g.1 i, by
    rcases f.2 with h | h
    · rcases g.2 with k | k
      · exact .inl (fun i => (h i).trans (k i))
      · rw [k]
        right; funext; simp
    · rw [h]
      right; funext; simp⟩
  id_comp _ := Subtype.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Subtype.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Category.assoc ..)

variable {A B C D : MatrixRows G}

theorem ext {f g : A ⟶ B} (h : ∀ i, f.1 i = g.1 i) : f = g := Subtype.ext (funext h)

instance : Preadditive (MatrixRows G) where
  homGroup A B := inferInstanceAs (AddCommGroup (homSubgroup A B))
  add_comp := by intros; exact ext fun _ => Preadditive.add_comp ..
  comp_add := by intros; exact ext fun _ => Preadditive.comp_add ..

@[instance_reducible] def mkIso (e : ∀ i, A i ≅ B i) : A ≅ B where
  hom := ⟨fun i => (e i).hom, .inl (fun i => gd_iso (e i))⟩
  inv := ⟨fun i => (e i).inv, .inl (fun i => (gd_iso (e i)).symm)⟩
  hom_inv_id := ext fun i => (e i).hom_inv_id
  inv_hom_id := ext fun i => (e i).inv_hom_id

@[instance_reducible] def eval (G : I → Rig) (i : I) : MatrixRows G ⥤ G i where
  obj A := A i
  map f := f.1 i

@[instance_reducible] def tensor (A B : MatrixRows G) : MatrixRows G :=
  ⟨fun i => A i ⊗ B i, by intro i j; rw [cnt_tensor, cnt_tensor, A.const i j, B.const i j]⟩

instance : MonoidalCategory (MatrixRows G) where
  tensorObj := tensor
  tensorUnit := ⟨fun i => 𝟙_ (G i), by simp⟩
  whiskerLeft A _ _ f := ⟨fun i => A i ◁ f.1 i, by
    rcases f.2 with h | h
    · exact .inl (fun i => (h i).left _)
    · rw [h]; right; funext; simp⟩
  whiskerRight f C := ⟨fun i => f.1 i ▷ C i, by
    rcases f.2 with h | h
    · exact .inl (fun i => (h i).right _)
    · rw [h]; right; funext; simp⟩
  tensorHom f g := ⟨fun i => f.1 i ⊗ₘ g.1 i, by
    rcases f.2 with h | h
    · rcases g.2 with k | k
      · exact .inl (fun i => (h i).tensor (k i))
      · rw [k]; right; funext; simp [tensorHom_def]
    · rw [h]; right; funext; simp [tensorHom_def]⟩
  associator _ _ _ := mkIso (fun _ => α_ _ _ _)
  leftUnitor _ := mkIso (fun _ => λ_ _)
  rightUnitor _ := mkIso (fun _ => ρ_ _)
  tensorHom_def := by intros; exact ext (fun _ => tensorHom_def ..)
  id_tensorHom_id := by intros; exact ext (fun _ => id_tensorHom_id ..)
  tensorHom_comp_tensorHom := by intros; exact ext (fun _ => tensorHom_comp_tensorHom ..)
  whiskerLeft_id := by intros; exact ext (fun _ => whiskerLeft_id ..)
  id_whiskerRight := by intros; exact ext (fun _ => id_whiskerRight ..)
  associator_naturality := by intros; exact ext (fun _ => associator_naturality ..)
  leftUnitor_naturality := by intros; exact ext (fun _ => leftUnitor_naturality ..)
  rightUnitor_naturality := by intros; exact ext (fun _ => rightUnitor_naturality ..)
  pentagon := by intros; exact ext (fun _ => pentagon ..)
  triangle := by intros; exact ext (fun _ => triangle ..)

open BraidedCategory SymmetricCategory in
instance : SymmetricCategory (MatrixRows G) where
  braiding _ _ := mkIso (fun _ => β_ _ _)
  braiding_naturality_right := by intros; exact ext (fun _ => braiding_naturality_right ..)
  braiding_naturality_left := by intros; exact ext (fun _ => braiding_naturality_left ..)
  hexagon_forward := by intros; exact ext (fun _ => hexagon_forward ..)
  hexagon_reverse := by intros; exact ext (fun _ => hexagon_reverse ..)
  symmetry := by intros; exact ext (fun _ => symmetry ..)

open MonoidalPreadditive in
instance : MonoidalPreadditive (MatrixRows G) where
  whiskerLeft_zero := by intros; exact ext (fun _ => whiskerLeft_zero ..)
  whiskerLeft_add := by intros; exact ext (fun _ => whiskerLeft_add ..)
  zero_whiskerRight := by intros; exact ext (fun _ => zero_whiskerRight ..)
  add_whiskerRight := by intros; exact ext (fun _ => add_whiskerRight ..)

@[instance_reducible] def frame (s : ∀ i, SumFrame (A i) (B i) (C i)) : SumFrame A B C where
  inl := ⟨fun i => (s i).inl, .inl (fun i => (s i).gd₁)⟩
  inr := ⟨fun i => (s i).inr, .inl (fun i => (s i).gd₂)⟩
  fst := ⟨fun i => (s i).fst, .inl (fun i => (s i).gd₁.symm)⟩
  snd := ⟨fun i => (s i).snd, .inl (fun i => (s i).gd₂.symm)⟩
  inl_fst := ext fun i => (s i).inl_fst
  inl_snd := ext fun i => (s i).inl_snd
  inr_fst := ext fun i => (s i).inr_fst
  inr_snd := ext fun i => (s i).inr_snd
  total := ext fun i => (s i).total

end MatrixRows

variable [Nonempty I]

open MatrixRows in
@[instance_reducible] def piRig (G : I → Rig) : Rig where
  Ob := MatrixRows G
  count := count
  pos' A := by rw [← A.prop (Classical.arbitrary _)]; exact cnt_pos _
  mul' A B := cnt_tensor (A _) (B _)
  unit' := cnt_unit _
  iso' {A B} e := by
    let i := Classical.arbitrary I
    rw [← A.prop i, ← B.prop i]
    exact cnt_iso ((eval G i).mapIso e)
  rel := Rel
  equiv' := ⟨fun _ _ => .refl _, fun h i => (h i).symm, fun h k i => (h i).trans (k i)⟩
  single' A := by
    choose B g c using fun i => gd_bare (A i)
    exact ⟨⟨B, by simp [c]⟩, g, c _⟩
  sum' {A B} g := by
    choose C h using fun i => (g i).sum
    let s := fun i => (h i).some
    have hc (i) : cnt (C i) = A.count + B.count := by rw [(s i).cnt_eq, A.prop, B.prop]
    exact ⟨⟨C, by simp [hc]⟩, hc _, ⟨frame s⟩⟩
  has_iso' g h := ⟨mkIso fun i => ((g i).iso (by rw [prop, prop, h])).some⟩
  nz' A h :=
    rig_id_ne_zero (A (Classical.arbitrary _)) (congrArg (fun f => f.1 (Classical.arbitrary _)) h)
  sparse' f hf := f.2.resolve_right (fun h => hf (Subtype.ext h))

variable {G : I → Rig} {A B C : piRig G}

instance : CoeFun (piRig G) (fun _ => ∀ i, G i) where coe := MatrixRows.obj

@[instance_reducible] def piObj (a : ∀ i, G i) (n : ℕ) (h : ∀ i, cnt (a i) = n) : piRig G :=
  ⟨a, by simp [h]⟩

@[simp] theorem piObj_apply (a : ∀ i, G i) (n h i) : piObj a n h i = a i := rfl

@[simp] theorem cnt_piObj (a : ∀ i, G i) (n h) : cnt (piObj a n h) = n := h _

@[simp] theorem piRig_cnt (A : piRig G) (i) : cnt (A i) = cnt A := MatrixRows.prop A i

theorem piRig_gd : Gd A B ↔ ∀ i, Gd (A i) (B i) := Iff.rfl

@[simp] theorem piRig_tensor (A B : piRig G) (i) : (A ⊗ B) i = A i ⊗ B i := rfl

@[simp] theorem piRig_unit (G : I → Rig) (i) : (𝟙_ (piRig G)) i = 𝟙_ (G i) := rfl

/-- Strict projection from the rig of families. -/
@[instance_reducible] def piEval (G : I → Rig) (i : I) : piRig G ⥤ G i := MatrixRows.eval G i

@[simp] theorem piEval_obj (A : piRig G) (i) : (piEval G i).obj A = A i := rfl

instance (G : I → Rig) (i) : (piEval G i).Additive where map_add := by intros; rfl

set_option backward.isDefEq.respectTransparency false in
instance (G : I → Rig) (i) : (piEval G i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

instance (G : I → Rig) (i) : (piEval G i).Braided where
  braided A B := by
    change 𝟙 _ ≫ (β_ (A i) (B i)).hom = (β_ (A i) (B i)).hom ≫ 𝟙 _
    simp

open Functor.Monoidal

theorem piEval_μ (A B : piRig G) (i) :
    μIso (piEval G i) A B = Iso.refl (A i ⊗ B i) := rfl

theorem piEval_ε (G : I → Rig) (i) :
    εIso (piEval G i) = Iso.refl (𝟙_ (G i)) := rfl

theorem piRig_ext {f g : A ⟶ B} (h : ∀ i, (piEval G i).map f = (piEval G i).map g) :
    f = g := MatrixRows.ext h

@[instance_reducible] def piHom (g : Gd A B) (f : ∀ i, A i ⟶ B i) : A ⟶ B := ⟨f, .inl g⟩

@[instance_reducible] def piIso (e : ∀ i, A i ≅ B i) : A ≅ B := MatrixRows.mkIso e

@[instance_reducible]
def piFrame (s : ∀ i, SumFrame (A i) (B i) (C i)) : SumFrame A B C :=
  MatrixRows.frame s

theorem piEval_piHom (g : Gd A B) (f : ∀ i, A i ⟶ B i) (i) :
    (piEval G i).map (piHom g f) = f i := rfl

theorem piEval_piIso (e : ∀ i, A i ≅ B i) (i) :
    (piEval G i).mapIso (piIso e) = e i := rfl

theorem piEval_piFrame (s : ∀ i, SumFrame (A i) (B i) (C i)) (i) :
    (piFrame s).image (piEval G i) = s i := rfl

/-! ## Coordinated functors -/

variable {D : Type*}

structure PiLift [Category D] (F : ∀ i, D ⥤ G i) where
  count : D → ℕ
  prop (i A) : cnt ((F i).obj A) = count A
  sparse {A B : D} (f : A ⟶ B) :
    (∀ i, Gd ((F i).obj A) ((F i).obj B)) ∨ ∀ i, (F i).map f = 0

namespace PiLift

variable [Category D] {F : ∀ i, D ⥤ G i} (L : PiLift F)

@[instance_reducible] def lift : D ⥤ piRig G where
  obj A := piObj _ (L.count A) (fun i => L.prop i A)
  map f := ⟨fun i => (F i).map f, (L.sparse f).imp_right fun h => funext h⟩
  map_id _ := piRig_ext (fun i => (F i).map_id _)
  map_comp _ _ := piRig_ext (fun i => (F i).map_comp ..)

instance [Preadditive D] [∀ i, (F i).Additive] : L.lift.Additive where
  map_add := by intros; exact piRig_ext fun i => (F i).map_add ..

theorem cnt_lift (A : D) : cnt (L.lift.obj A) = L.count A := L.prop _ _

variable [MonoidalCategory D]

open Functor.LaxMonoidal

instance [∀ i, (F i).Monoidal] : L.lift.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := piIso fun i => εIso (F i)
      μIso := fun A B => piIso fun i => μIso (F i) A B
      μIso_hom_natural_left := by intros; exact piRig_ext fun i => μ_natural_left (F i) ..
      μIso_hom_natural_right := by intros; exact piRig_ext fun i => μ_natural_right (F i) ..
      associativity := by intros; exact piRig_ext fun i => associativity (F i) ..
      left_unitality := by intros; exact piRig_ext fun i => left_unitality (F i) ..
      right_unitality := by intros; exact piRig_ext fun i => right_unitality (F i) .. }

instance [BraidedCategory D] [∀ i, (F i).Braided] : L.lift.Braided where
  braided _ _ := piRig_ext fun i => Functor.LaxBraided.braided (F := F i) ..

theorem eval_μ [∀ i, (F i).Monoidal] (A B : D) (i) :
    (piEval G i).mapIso (μIso L.lift A B) = μIso (F i) A B := rfl

theorem eval_ε [∀ i, (F i).Monoidal] (i) :
    (piEval G i).mapIso (εIso L.lift) = εIso (F i) := rfl

end PiLift

abbrev piLabel [Groupoid D] (F : ∀ i, D ⥤ G i)
    (h : ∀ i A, cnt ((F i).obj A) = 1) : D ⥤ piRig G :=
  PiLift.lift (F := F) {
    count := fun _ => 1
    prop := h
    sparse := fun f => .inl fun i => gd_iso ((F i).mapIso (asIso f)) }

abbrev piLift {H : Rig} (F : ∀ i, H ⥤ G i) [∀ i, (F i).Additive]
    (h : ∀ i A, cnt ((F i).obj A) = cnt A) : H ⥤ piRig G :=
  PiLift.lift (F := F) {
    count := cnt
    prop := h
    sparse := fun f => by
      by_cases hf : f = 0
      · subst f
        exact .inr fun i => (F i).map_zero ..
      exact .inl fun i => (gd_of_ne_zero hf).map (F i) }

abbrev piDiagonal (I : Type) [Nonempty I] (H : Rig) : H ⥤ piRig (fun _ : I => H) :=
  piLift (fun _ => 𝟭 H) (fun _ _ => rfl)

theorem piDiagonal_μ (I : Type) [Nonempty I] (H : Rig) (A B : H) :
    μIso (piDiagonal I H) A B = Iso.refl ((piDiagonal I H).obj (A ⊗ B)) := rfl

theorem piDiagonal_ε (I : Type) [Nonempty I] (H : Rig) :
    εIso (piDiagonal I H) = Iso.refl ((piDiagonal I H).obj (𝟙_ H)) := rfl

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Model

/-!
# Finely filtered spaces

We're using exact levels: morphisms preserve them, strict exact sequences
will be exact on each one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

structure Space (G : Grid) (P : Probe.{u}) where
  sort : Type (u+1)
  [group : AddCommGroup sort]
  [action : DistribMulAction (Op G P) sort]
  level : ℝ → AddSubgroup sort
  mono : Monotone level
  op (a) (u : Op G P) {x} : x ∈ level a → u • x ∈ level a
  bounded (x) : ∃ a, x ∈ level a
  separation (x) : (∀ a, x ∈ level a) → x = 0

attribute [instance] Space.group Space.action

instance : CoeSort (Space G P) (Type (u+1)) := ⟨Space.sort⟩

variable {X Y Z : Space G P} {a b : ℝ} {ξ η : X}

def Level (a : ℝ) (x : X) : Prop := x ∈ X.level a

namespace Level

theorem mono (h : Level a ξ) (le : a ≤ b) : Level b ξ := X.mono le h

@[simp] theorem zero : Level a (0 : X) := (X.level a).zero_mem

theorem neg (h : Level a ξ) : Level a (-ξ) := (X.level a).neg_mem h

theorem add (h : Level a ξ) (k : Level a η) : Level a (ξ+η) := (X.level a).add_mem h k

theorem sub (h : Level a ξ) (k : Level a η) : Level a (ξ-η) := (X.level a).sub_mem h k

theorem op (h : Level a ξ) (u : Op G P) : Level a (u • ξ) := X.op a u h

theorem all_iff : (∀ a, Level a ξ) ↔ ξ = 0 := ⟨X.separation ξ, by rintro rfl _; exact zero⟩

end Level

theorem exists_level (ξ : X) : ∃ a, Level a ξ := X.bounded ξ

namespace Space

structure Valid (f : X →+ Y) : Prop where
  level {a : ℝ} {ξ : X} : Level a ξ → Level a (f ξ)
  op (u : Op G P) (ξ : X) : f (u • ξ) = u • f ξ

def good (X Y : Space G P) : AddSubgroup (X →+ Y) where
  carrier := {f | Valid f}
  zero_mem' := ⟨fun _ => Level.zero, by simp⟩
  add_mem' := by
    rintro f g ⟨h,i⟩ ⟨k,l⟩
    exact ⟨fun a => (h a).add (k a), by simp [i,l,smul_add]⟩
  neg_mem' := by
    rintro f ⟨h,i⟩
    exact ⟨fun a => (h a).neg, by simp [i]⟩

instance : Category (Space G P) where
  Hom X Y := good X Y
  id X := ⟨AddMonoidHom.id _, fun h => h, fun _ _ => rfl⟩
  comp f g :=
    let hf : Valid f.1 := f.2
    let hg : Valid g.1 := g.2
    ⟨g.1.comp f.1, fun h => hg.level (hf.level h),
      by simp [hf.op,hg.op]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : FunLike (X ⟶ Y) X Y where
  coe f := f.1
  coe_injective _ _ h := @Subtype.ext _ (· ∈ good X Y) _ _ (DFunLike.coe_injective h)

instance : AddMonoidHomClass (X ⟶ Y) X Y where
  map_zero f := map_zero f.1
  map_add f := map_add f.1

end Space

@[ext] theorem germ_ext {f g : X ⟶ Y} (h : ∀ ξ, f ξ = g ξ) : f = g :=
  DFunLike.ext _ _ h

instance : Preadditive (Space G P) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.good Y))
  add_comp _ _ _ _ _ h := germ_ext fun _ => map_add h _ _
  comp_add _ _ _ _ _ _ := rfl

theorem app_congr {f g : X ⟶ Y} (h : f = g) (ξ) : f ξ = g ξ := h ▸ rfl

@[simp] theorem id_app (ξ : X) : (𝟙 X) ξ = ξ := rfl
@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (ξ) : (f ≫ g) ξ = g (f ξ) := rfl
@[simp] theorem zero_app (ξ : X) : (0 : X ⟶ Y) ξ = 0 := rfl
@[simp] theorem add_app (f g : X ⟶ Y) (ξ) : (f+g) ξ = f ξ + g ξ := rfl
@[simp] theorem neg_app (f : X ⟶ Y) (ξ) : (-f) ξ = -(f ξ) := rfl
@[simp] theorem sub_app (f g : X ⟶ Y) (ξ) : (f-g) ξ = f ξ - g ξ := rfl

theorem Level.map (h : Level a ξ) (f : X ⟶ Y) : Level a (f ξ) :=
  Space.Valid.level f.2 h

@[simp] theorem app_op (f : X ⟶ Y) (u : Op G P) (ξ) : f (u • ξ) = u • f ξ :=
  Space.Valid.op f.2 ..

@[simp] theorem inv_self_app (f : X ⟶ Y) [IsIso f] (η) : f (inv f η) = η := by
  rw [← comp_app,IsIso.inv_hom_id,id_app]

@[simp] theorem self_inv_app (f : X ⟶ Y) [IsIso f] (ξ) : inv f (f ξ) = ξ := by
  rw [← comp_app,IsIso.hom_inv_id,id_app]

@[simp] theorem iso_inv_hom_app (f : X ≅ Y) (η) : f.hom (f.inv η) = η := by
  rw [← comp_app,f.inv_hom_id,id_app]
@[simp] theorem iso_hom_inv_app (f : X ≅ Y) (ξ) : f.inv (f.hom ξ) = ξ := by
  rw [← comp_app,f.hom_inv_id,id_app]

/-! ## Strict maps -/

def Reflects (f : X ⟶ Y) : Prop := ∀ ⦃a ξ⦄, Level a (f ξ) → Level a ξ

def Covers (f : X ⟶ Y) : Prop := ∀ ⦃a η⦄, Level a η → ∃ ξ, Level a ξ ∧ f ξ = η

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Reflects.inj (hf : Reflects f) : Function.Injective f := by
  intro ξ η e
  refine sub_eq_zero.mp (Level.all_iff.mp (fun _ => hf ?_))
  simp [e]

theorem Reflects.comp (hf : Reflects f) (hg : Reflects g) : Reflects (f ≫ g) :=
  fun _ _ h => hf (hg h)

theorem reflects_iso (f : X ⟶ Y) [IsIso f] : Reflects f :=
  fun _ _ h => by simpa using h.map (inv f)

theorem Covers.surj (hf : Covers f) : Function.Surjective f := by
  intro η
  obtain ⟨a,h⟩ := exists_level η
  obtain ⟨ξ,_,e⟩ := hf h
  exact ⟨ξ,e⟩

theorem Covers.comp (hf : Covers f) (hg : Covers g) : Covers (f ≫ g) :=
  fun _ _ h => let ⟨_,k,e⟩ := hg h; let ⟨ξ,j,p⟩ := hf k; ⟨ξ,j,(congrArg g p).trans e⟩

theorem covers_iso (f : X ⟶ Y) [IsIso f] : Covers f :=
  fun _ _ h => ⟨_,h.map (inv f),inv_self_app ..⟩

theorem Reflects.lift (hf : Reflects f) (k : Z ⟶ Y)
    (h : ∀ ζ, k ζ ∈ Set.range f) : ∃ l : Z ⟶ X, l ≫ f = k := by
  choose p hp using h
  let l : Z →+ X := AddMonoidHom.mk' p (fun _ _ => hf.inj (by simp [hp]))
  have e : ∀ ζ, f (l ζ) = k ζ := hp
  refine ⟨⟨l, ?_, ?_⟩,germ_ext e⟩
  · exact fun h => hf (by rw [e]; exact h.map k)
  · exact fun _ _ => hf.inj (by simp [e])

theorem Reflects.mono (hf : Reflects f) : Mono f :=
  ⟨fun _ _ h => germ_ext fun ξ => hf.inj (app_congr h ξ)⟩

theorem Reflects.iso (hf : Reflects f) (s : Function.Surjective f) : IsIso f := by
  obtain ⟨l,e⟩ := hf.lift (𝟙 _) fun _ => s _
  have := hf.mono
  exact ⟨l, by rw [← cancel_mono f,Category.assoc,e]; simp, e⟩

theorem Covers.desc (hf : Covers f) (k : X ⟶ Z)
    (h : ∀ x, f x = 0 → k x = 0) : ∃ l : Y ⟶ Z, f ≫ l = k := by
  choose p hp using hf.surj
  have e (x) : k (p (f x)) = k x :=
    sub_eq_zero.mp (by rw [← map_sub]; exact h _ (by simp [hp]))
  let l : Y →+ Z := AddMonoidHom.mk' (fun y => k (p y)) (by
    intro y z
    obtain ⟨a,rfl⟩ := hf.surj y
    obtain ⟨b,rfl⟩ := hf.surj z
    rw [← map_add,e,e,e,map_add])
  have el (x) : l (f x) = k x := e x
  refine ⟨⟨l, ?_, ?_⟩,germ_ext el⟩
  · intro _ _ h
    obtain ⟨x,hx,rfl⟩ := hf h
    rw [el]
    exact hx.map k
  · intro u y
    obtain ⟨x,rfl⟩ := hf.surj y
    rw [← app_op,el,el,app_op]

/-- Strict exactness: exact on each level. -/
structure Runs (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero : f ≫ g = 0
  fill ⦃a : ℝ⦄ ⦃η : Y⦄ : Level a η → g η = 0 → ∃ ξ, Level a ξ ∧ f ξ = η

theorem Runs.app {f : X ⟶ Y} {g : Y ⟶ Z} (h : Runs f g) (ξ) : g (f ξ) = 0 :=
  app_congr h.zero ξ

theorem Reflects.runs {f : X ⟶ Y} (h : Reflects f) (Z : Space G P) :
    Runs (0 : Z ⟶ X) f :=
  ⟨by simp, fun _ _ _ e => ⟨0,Level.zero,h.inj (by simp [e])⟩⟩

theorem Covers.runs {f : X ⟶ Y} (h : Covers f) (Z : Space G P) :
    Runs f (0 : Y ⟶ Z) :=
  ⟨by simp, fun _ _ l _ => h l⟩

theorem Runs.range (h : Runs f g) {y} (hy : g y = 0) : y ∈ Set.range f := by
  obtain ⟨_,l⟩ := exists_level y
  obtain ⟨x,_,e⟩ := h.fill l hy
  exact ⟨x,e⟩

structure SeqOK (f : X ⟶ Y) (g : Y ⟶ Z) : Prop extends Runs f g where
  left : Reflects f
  right : Covers g

/-! ## Cycle kernels -/

def Kernel (f : X ⟶ Y) : Space G P :=
  letI : DistribMulAction (Op G P) f.val.ker :=
    { smul := fun u x => ⟨u • x.val, show f (u • x.val) = 0 by rw [app_op,show f x.val = 0 from x.2, smul_zero]⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _)
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add ..) }
  { sort := f.val.ker
    level := fun a => (X.level a).comap f.val.ker.subtype
    mono := fun _ _ h _ l => X.mono h l
    op := fun a u _ h => X.op a u h
    bounded := fun x => X.bounded x.val
    separation := fun _ h => Subtype.ext (X.separation _ h) }

def toTerm (f : X ⟶ Y) : Kernel f ⟶ X :=
  ⟨f.val.ker.subtype, fun h => h, fun _ _ => rfl⟩

theorem reflects_toTerm (f : X ⟶ Y) : Reflects (toTerm f) := fun _ _ l => l

theorem runs_toTerm (f : X ⟶ Y) : Runs (toTerm f) f where
  zero := germ_ext (fun x => x.2)
  fill _ x l z := ⟨⟨x,z⟩,l,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

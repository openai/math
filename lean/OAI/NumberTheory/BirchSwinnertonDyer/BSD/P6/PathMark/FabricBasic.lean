module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.All
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
# Fabrics

Fields with a local validity predicate; a concrete calculus
for certain coherent sheaves in PathMark.
To represent a supported cubical cycle by bundles, we resolve its
objects simultaneously. The calculus also gives exact sequences
for projection and a splitting rule for finite flat transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark

/-- Fields on complex points with a sheaf-like validity predicate.
A morphism is pointwise linear preserving validity.
Fibers need not be spanned by valid sections. -/
structure Fabric (X : QP ℚ) where
  fiber : X.space.All → Type
  [addFiber : ∀ x, AddCommGroup (fiber x)]
  [modFiber : ∀ x, Module ℂ (fiber x)]
  Valid : (∀ x, fiber x) → X.space.All → Prop
  event {v x} : Valid v x → ∀ᶠ y in 𝓝 x, Valid v y
  cong {v w x} : Valid v x → (∀ᶠ y in 𝓝 x, v y = w y) → Valid w x
  zero (x) : Valid 0 x
  add {v w x} : Valid v x → Valid w x → Valid (v + w) x
  smul {r v x} : AlgAt r x → Valid v x → Valid (r • v) x

namespace Fabric

attribute [instance] Fabric.addFiber Fabric.modFiber

variable {X : QP ℚ}

/-- Raw field. -/
abbrev Raw (F : Fabric X) := ∀ x, F.fiber x

@[ext] structure Hom (F G : Fabric X) where
  atPt : ∀ x, F.fiber x →ₗ[ℂ] G.fiber x
  valid' {v x} : F.Valid v x → G.Valid (fun y ↦ atPt y (v y)) x

instance : Category (Fabric X) where
  Hom := Hom
  id _ := ⟨fun _ ↦ .id, fun h ↦ h⟩
  comp f g := ⟨fun x ↦ (g.atPt x).comp (f.atPt x), fun h ↦ g.valid' (f.valid' h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {F G H : Fabric X}
variable {x : X.space.All} {v w : F.Raw}

@[simp] theorem id_atPt (x) : (𝟙 F : F ⟶ F).atPt x = LinearMap.id := rfl

@[simp] theorem comp_atPt (f : F ⟶ G) (g : G ⟶ H) (x) :
    (f ≫ g).atPt x = g.atPt x ∘ₗ f.atPt x := rfl

theorem hom_ext {f g : F ⟶ G} (h : ∀ x v, f.atPt x v = g.atPt x v) : f = g :=
  Hom.ext (funext fun x ↦ LinearMap.ext (h x))

/-- Apply to a raw field. -/
def Hom.act (f : F ⟶ G) : F.Raw →ₗ[X.space.All → ℂ] G.Raw where
  toFun v x := f.atPt x (v x)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun x ↦ map_smul (f.atPt x) _ _

theorem Hom.valid (f : F ⟶ G) (hv : F.Valid v x) : G.Valid (f.act v) x := f.valid' hv

theorem act_apply (f : F ⟶ G) (v) (x) : f.act v x = f.atPt x (v x) := rfl

@[simp] theorem comp_act (f : F ⟶ G) (g : G ⟶ H) (v) :
    (f ≫ g).act v = g.act (f.act v) := rfl

variable (F) in
theorem neg (hv : F.Valid v x) : F.Valid (-v) x := by
  simpa using F.smul AlgAt.one.neg hv

variable (F) in
theorem sub (hv : F.Valid v x) (hw : F.Valid w x) : F.Valid (v - w) x := by
  rw [sub_eq_add_neg]; exact F.add hv (F.neg hw)

variable (F) in
theorem sum {ι : Type*} {s : Finset ι} {a : ι → F.Raw}
    (h : ∀ i ∈ s, F.Valid (a i) x) : F.Valid (∑ i ∈ s, a i) x :=
  Finset.sum_induction a (fun u ↦ F.Valid u x) (fun _ _ ↦ F.add) (F.zero _) h

/-- No nonzero valid sections. -/
def Null (F : Fabric X) : Prop :=
  ∀ ⦃x v⦄, F.Valid v x → v x = 0

/-- On valid germs, injective. -/
def Thin (f : F ⟶ G) : Prop :=
  ∀ ⦃x v⦄, F.Valid v x → (∀ᶠ y in 𝓝 x, f.act v y = 0) → ∀ᶠ y in 𝓝 x, v y = 0

/-- On valid germs, surjective. -/
def Thick (f : F ⟶ G) : Prop :=
  ∀ ⦃x w⦄, G.Valid w x → ∃ v, F.Valid v x ∧ ∀ᶠ y in 𝓝 x, f.act v y = w y

/-- Isomorphism on valid germs. -/
def Clean (f : F ⟶ G) : Prop :=
  Thin f ∧ Thick f

/-- Short exact, on valid germs. In particular no requirement
that composition is literally zero. -/
structure Short (f : F ⟶ G) (g : G ⟶ H) : Prop where
  thin : Thin f
  thick : Thick g
  cancel : ∀ ⦃x v⦄, F.Valid v x → (f ≫ g).act v x = 0
  lift : ∀ ⦃x w⦄, G.Valid w x → (∀ᶠ y in 𝓝 x, g.act w y = 0) →
    ∃ v, F.Valid v x ∧ ∀ᶠ y in 𝓝 x, f.act v y = w y

variable {ι : Type} [Fintype ι]

structure GeneratesAt (F : Fabric X) (s : ι → F.Raw) (x : X.space.All) : Prop where
  valid : ∀ i, F.Valid (s i) x
  spans : ∀ ⦃v⦄, F.Valid v x → ∃ a : ι → X.space.All → ℂ, (∀ i, AlgAt (a i) x) ∧
    ∀ᶠ y in 𝓝 x, ∑ i, a i y • s i y = v y

structure FrameAt (F : Fabric X) (s : ι → F.Raw) (x : X.space.All) : Prop extends
    F.GeneratesAt s x where
  independent : ∀ a : ι → X.space.All → ℂ, (∀ i, AlgAt (a i) x) →
    (∀ᶠ y in 𝓝 x, ∑ i, a i y • s i y = 0) → ∀ i, ∀ᶠ y in 𝓝 x, a i y = 0

/-- Locally finitely generated. -/
def Co (F : Fabric X) : Prop :=
  ∀ x, ∃ (ι : Type) (_ : Fintype ι) (s : ι → F.Raw),
    ∀ᶠ y in 𝓝 x, F.GeneratesAt s y

/-- Locally free finite. -/
def Pack (F : Fabric X) : Prop :=
  ∀ x, ∃ (ι : Type) (_ : Fintype ι) (s : ι → F.Raw),
    ∀ᶠ y in 𝓝 x, F.FrameAt s y

theorem Pack.co (h : F.Pack) : F.Co := by
  intro x
  obtain ⟨_,_,s,hs⟩ := h x
  exact ⟨_,_,s,hs.mono fun _ k ↦ k.toGeneratesAt⟩

theorem Null.pack (h : F.Null) : F.Pack := by
  refine fun x ↦ ⟨Empty,inferInstance,0,.of_forall fun y ↦ ?_⟩
  refine ⟨⟨fun i ↦ Empty.elim i, ?_⟩, fun _ _ _ i ↦ Empty.elim i⟩
  exact fun _ hv ↦ ⟨0,fun i ↦ Empty.elim i,(F.event hv).mono fun _ hy ↦ by simp [h hy]⟩

theorem Thin.ext (f : F ⟶ G) (h : Thin f) (hv : F.Valid v x) (hw : F.Valid w x)
    (e : ∀ᶠ y in 𝓝 x, f.act v y = f.act w y) :
    ∀ᶠ y in 𝓝 x, v y = w y := by
  simpa [sub_eq_zero] using h (F.sub hv hw) (by simpa [sub_eq_zero] using e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric

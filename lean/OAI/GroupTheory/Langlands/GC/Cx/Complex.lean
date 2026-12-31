module

public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Elementary nonnegative cochain complexes

Concrete nonnegative cochain complexes of abelian groups. This low-overhead API
is intended for element arguments in continuous group cohomology.
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

/-- Nonnegative cochain complex of abelian groups. -/
structure Cx where
  X : ℕ → Type
  [instX : ∀ i, AddCommGroup (X i)]
  d : ∀ i, X i →+ X (i+1)
  d_d : ∀ i x, d (i+1) (d i x) = 0

attribute [instance] Cx.instX
attribute [simp] Cx.d_d

namespace Cx

variable (C : Cx) (i : ℕ)

abbrev cycles : AddSubgroup (C.X i) := (C.d i).ker

@[expose] def boundaries : (i : ℕ) → AddSubgroup (C.X i)
  | 0 => ⊥
  | i+1 => (C.d i).range

theorem mem_boundaries_zero (x : C.X 0) : x ∈ C.boundaries 0 ↔ x = 0 := Iff.rfl

theorem mem_boundaries_succ (x : C.X (i+1)) :
    x ∈ C.boundaries (i+1) ↔ ∃ y, C.d i y = x := Iff.rfl

theorem boundaries_le : C.boundaries i ≤ C.cycles i := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    rintro _ ⟨x, rfl⟩
    exact C.d_d i x

/-- Cohomology. -/
def H : Type := C.cycles i ⧸ (C.boundaries i).addSubgroupOf (C.cycles i)

@[no_expose] instance : AddCommGroup (C.H i) := by unfold H; infer_instance

/-- Take the class of a cycle. -/
def π : C.cycles i →+ C.H i := QuotientAddGroup.mk' _

theorem π_surjective : Function.Surjective (C.π i) :=
  QuotientAddGroup.mk'_surjective _

theorem π_eq_zero (x : C.cycles i) : C.π i x = 0 ↔ x.1 ∈ C.boundaries i :=
  QuotientAddGroup.eq_zero_iff _

variable {i}

/-- Class of a cycle, or zero for noncycles (for simpler dependent rewriting). -/
def cls (x : C.X i) : C.H i := by
  classical
  exact if h : C.d i x = 0 then C.π i ⟨x,h⟩ else 0

theorem cls_of_cycle {x : C.X i} (h : C.d i x = 0) :
    C.cls x = C.π i ⟨x,h⟩ := by
  simp only [cls, dite_eq_left h]

theorem cls_val (z : C.cycles i) : C.cls z.1 = C.π i z :=
  C.cls_of_cycle z.2

theorem exists_cls (a : C.H i) : ∃ x, C.d i x = 0 ∧ C.cls x = a := by
  obtain ⟨z, rfl⟩ := C.π_surjective _ a
  exact ⟨z, z.2, C.cls_val _⟩

@[simp] theorem cls_zero : C.cls (i := i) 0 = 0 :=
  (C.cls_val 0).trans (map_zero _)

theorem cls_add {x y : C.X i} (hx : C.d i x = 0) (hy : C.d i y = 0) :
    C.cls (x+y) = C.cls x + C.cls y := by

  rw [C.cls_of_cycle hx, C.cls_of_cycle hy, ← map_add]
  rw [← cls_val]; rfl

theorem cls_sub {x y : C.X i} (hx : C.d i x = 0) (hy : C.d i y = 0) :
    C.cls (x-y) = C.cls x - C.cls y := by
  rw [C.cls_of_cycle hx, C.cls_of_cycle hy, ← map_sub]
  rw [← cls_val]; rfl

theorem cls_neg {x : C.X i} (hx : C.d i x = 0) : C.cls (-x) = -C.cls x := by
  rw [C.cls_of_cycle hx, ← map_neg]
  rw [← cls_val]; rfl

theorem cls_eq_zero {x : C.X i} (hx : C.d i x = 0) :
    C.cls x = 0 ↔ x ∈ C.boundaries i := by
  rw [C.cls_of_cycle hx, π_eq_zero]

@[simp] theorem cls_d (x : C.X i) : C.cls (C.d i x) = 0 :=
  (C.cls_eq_zero (C.d_d _ _)).mpr ⟨x, rfl⟩

theorem cls_eq {x y : C.X i} (hx : C.d i x = 0) (hy : C.d i y = 0) :
    C.cls x = C.cls y ↔ x-y ∈ C.boundaries i := by
  rw [← sub_eq_zero, ← C.cls_sub hx hy, cls_eq_zero]
  rw [map_sub, hx, hy, sub_self]

variable {C} {M : Type} [AddCommGroup M]

/-- Construct an additive homomorphism on cohomology by a formula on cycles. -/
def lift (f : C.cycles i →+ M) (h : ∀ x, x.1 ∈ C.boundaries i → f x = 0) :
    C.H i →+ M := QuotientAddGroup.lift _ f fun x hx ↦ h x hx

theorem lift_π (f : C.cycles i →+ M) (h) (x) :
    lift f h (C.π i x) = f x := QuotientAddGroup.lift_mk' _ (fun y hy ↦ h y hy) _

theorem lift_cls (f : C.cycles i →+ M) (h) {x} (hx : C.d i x = 0) :
    lift f h (C.cls x) = f ⟨x,hx⟩ := by
  rw [cls_of_cycle C hx, lift_π]

/-- Variant of `lift` that avoids cycle subtyping. -/
def mkLift (f : C.X i → M)
    (ha : ∀ x y, C.d i x = 0 → C.d i y = 0 → f (x+y) = f x + f y)
    (hb : ∀ x, x ∈ C.boundaries i → f x = 0) :
    C.H i →+ M :=
  lift (AddMonoidHom.mk' (fun x ↦ f x.1) fun x y ↦ ha _ _ x.2 y.2)
    fun x h ↦ hb x h

theorem mkLift_cls (f : C.X i → M) (ha hb) {x} (hx : C.d i x = 0) :
    mkLift f ha hb (C.cls x) = f x :=
  lift_cls _ _ hx

/-- Map of nonnegative cochain complexes. -/
structure Hom (C D : Cx) where
  f : ∀ i, C.X i →+ D.X i
  comm : ∀ i x, D.d i (f i x) = f (i+1) (C.d i x)

variable {D E : Cx}

theorem Hom.cycle (φ : Hom C D) {x} (hx : C.d i x = 0) : D.d i (φ.f i x) = 0 := by
  rw [φ.comm, hx, map_zero]

theorem Hom.boundary (φ : Hom C D) {x} (hx : x ∈ C.boundaries i) :
    φ.f i x ∈ D.boundaries i := by
  cases i with
  | zero =>
    rw [mem_boundaries_zero] at *
    exact hx ▸ map_zero _

  | succ i =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨_, φ.comm i x⟩

/-- Induced map on cohomology. -/
def Hom.h (φ : Hom C D) (i : ℕ) : C.H i →+ D.H i :=
  mkLift (fun x ↦ D.cls (φ.f i x))
    (by
      intro x y hx hy
      rw [map_add, D.cls_add (φ.cycle hx) (φ.cycle hy)])
    fun _ hx ↦
      (D.cls_eq_zero (φ.cycle (C.boundaries_le _ hx))).2 (φ.boundary hx)

theorem Hom.h_cls (φ : Hom C D) {x} (hx : C.d i x = 0) :
    φ.h i (C.cls x) = D.cls (φ.f i x) :=
  mkLift_cls _ _ _ hx

theorem Hom.h_ext (φ ψ : Hom C D) (eq : ∀ x, φ.f i x = ψ.f i x) :
    φ.h i = ψ.h i := by
  ext y
  obtain ⟨x,hx,rfl⟩ := C.exists_cls y
  rw [φ.h_cls hx, ψ.h_cls hx, eq]

theorem Hom.h_id (φ : Hom C C) (hid : ∀ x, φ.f i x = x) (y) :
    φ.h i y = y := by
  obtain ⟨x,hx,rfl⟩ := C.exists_cls y
  rw [φ.h_cls hx, hid]

theorem Hom.h_comp (φ : Hom C D) (ψ : Hom D E) (η : Hom C E)
    (eq : ∀ x, ψ.f i (φ.f i x) = η.f i x) (y) :
    ψ.h i (φ.h i y) = η.h i y := by
  obtain ⟨x,hx,rfl⟩ := C.exists_cls y
  rw [φ.h_cls hx, ψ.h_cls (φ.cycle hx), η.h_cls hx, eq]

theorem Hom.h_add (φ ψ η : Hom C D)
    (eq : ∀ x, φ.f i x + ψ.f i x = η.f i x) (y) :
    φ.h i y + ψ.h i y = η.h i y := by
  obtain ⟨x,hx,rfl⟩ := C.exists_cls y
  rw [φ.h_cls hx, ψ.h_cls hx, η.h_cls hx, ← D.cls_add (φ.cycle hx) (ψ.cycle hx), eq]

theorem Hom.h_zero (φ : Hom C D) (hz : ∀ x, φ.f i x = 0) (y) : φ.h i y = 0 := by
  obtain ⟨x,hx,rfl⟩ := C.exists_cls y
  rw [φ.h_cls hx, hz, cls_zero]

@[expose] def Hom.id (C : Cx) : Hom C C where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl

@[expose] def Hom.comp (ψ : Hom D E) (φ : Hom C D) : Hom C E where
  f i := (ψ.f i).comp (φ.f i)
  comm i x := by
    rw [AddMonoidHom.comp_apply, ψ.comm, φ.comm]
    rfl

@[simp] theorem Hom.id_f (x) : (id C).f i x = x := rfl
@[simp] theorem Hom.comp_f (ψ : Hom D E) (φ : Hom C D) (x) :
    (ψ.comp φ).f i x = ψ.f i (φ.f i x) := rfl

@[simp] theorem Hom.id_h (y) : (id C).h i y = y := h_id _ (fun _ ↦ rfl) _
@[simp] theorem Hom.comp_h (ψ : Hom D E) (φ : Hom C D) (y) :
    (ψ.comp φ).h i y = ψ.h i (φ.h i y) := (h_comp φ ψ _ (fun _ ↦ rfl) _).symm

end Cx

end OAI.GroupTheory.Langlands.GC

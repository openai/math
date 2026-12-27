module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The union of the element modules of a sheet

For `S : Sheet I C`, the Freyd–Mitchell element modules identify with
submodules in their directed union `S.Union`. This gives access both
to element arguments and to operator rings on this union.

More particularly `S.Patch` is the lattice of bounded representable
submodules (those arising from subobjects at some stage). A subobject `A`
at one stage gives the patch `S.put A`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

universe w v u

variable {I : Type w} [SemilatticeInf I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : Sheet I C) {i j : I}

private def inclEl (i j : I) (h : i ≤ j) :
    El (S.obj i) →ₗ[R C] El (S.obj j) := ap (S.incl h)

private instance : DirectedSystem (fun i => El (S.obj i))
    (fun i j h => S.inclEl i j h) where
  map_self i x := by simp [inclEl]
  map_map i j k h k' x := by rw [inclEl, inclEl, inclEl, ← ap_comp, incl_trans]

variable [IsDirectedOrder I] [Nonempty I]

/-- Direct limit of the element modules, bundled. -/
def unionModule : ModuleCat.{max w v u} (R C) :=
  ModuleCat.of _ (DirectLimit (fun i => El (S.obj i)) S.inclEl)

/-- Direct limit of the element modules. -/
@[expose] def Union : Type (max w v u) := S.unionModule

instance : AddCommGroup S.Union := S.unionModule.isAddCommGroup
instance : Module (R C) S.Union := S.unionModule.isModule

def emb (i : I) : El (S.obj i) →ₗ[R C] S.Union :=
  DirectLimit.Module.of _ _ _ S.inclEl i

theorem emb_injective (i : I) : Function.Injective (S.emb i) := by
  intro x y e
  obtain ⟨j, h, _, he⟩ := Quotient.exact e
  exact injective_ap (S.incl h) he

@[simp] theorem emb_inj {x y : El (S.obj i)} : S.emb i x = S.emb i y ↔ x = y :=
  (S.emb_injective i).eq_iff

@[simp] theorem emb_incl (h : i ≤ j) (x : El (S.obj i)) :
    S.emb j (ap (S.incl h) x) = S.emb i x :=
  DirectLimit.Module.of_f (f := S.inclEl) (hij := h)

theorem exists_emb (x : S.Union) : ∃ i y, S.emb i y = x :=
  DirectLimit.induction _ (fun i y => ⟨i, y, rfl⟩) x

section lift

variable {M : Type*} [AddCommMonoid M] [Module (R C) M]
variable (f : ∀ i, El (S.obj i) →ₗ[R C] M)
variable (hf : ∀ i j (h : i ≤ j) x, f j (ap (S.incl h) x) = f i x)

def lift (hf : ∀ i j (h : i ≤ j) x, f j (ap (S.incl h) x) = f i x) :
    S.Union →ₗ[R C] M :=
  DirectLimit.Module.lift _ _ _ S.inclEl f hf

@[simp] theorem lift_emb (i : I) (x : El (S.obj i)) :
    S.lift f hf (S.emb i x) = f i x := by exact rfl

theorem ext_union {f g : S.Union →ₗ[R C] M}
    (h : ∀ i x, f (S.emb i x) = g (S.emb i x)) : f = g :=
  LinearMap.ext (by intro y; obtain ⟨i, x, rfl⟩ := S.exists_emb y; exact h i x)

end lift

@[expose] section

/-- A representable submodule in the union. -/
structure Patch where
  sub : Submodule (R C) S.Union
  representable : ∃ (i : I) (A : Subobject (S.obj i)), sub = (FM.submodule A).map (S.emb i)

namespace Patch

variable {S}

theorem sub_injective : Function.Injective (sub (S := S)) := by
  rintro ⟨U, _⟩ ⟨V, _⟩ (e : U = V)
  cases e
  rfl

instance : SetLike S.Patch S.Union where
  coe U := U.sub
  coe_injective := SetLike.coe_injective.comp sub_injective

@[simp] theorem mem_sub (U : S.Patch) (x : S.Union) : x ∈ U.sub ↔ x ∈ U := Iff.rfl

instance : PartialOrder S.Patch := .ofSetLike _ _

@[simp] theorem sub_le_sub {U V : S.Patch} : U.sub ≤ V.sub ↔ U ≤ V := Iff.rfl

@[ext] theorem ext {U V : S.Patch} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

instance : AddSubgroupClass S.Patch S.Union where
  add_mem {U} := U.sub.add_mem
  zero_mem U := U.sub.zero_mem
  neg_mem {U} := U.sub.neg_mem

instance : SMulMemClass S.Patch (R C) S.Union where
  smul_mem {U} r _ := U.sub.smul_mem r

end Patch

def put (A : Subobject (S.obj i)) : S.Patch :=
  ⟨(FM.submodule A).map (S.emb i), i, A, rfl⟩

def span (i : I) : S.Patch := S.put (i := i) ⊤

theorem sub_put (A : Subobject (S.obj i)) :
    (S.put A).sub = (FM.submodule A).map (S.emb i) := rfl

@[simp] theorem put_top (i) : S.put (i := i) ⊤ = S.span i := rfl

theorem exists_put (U : S.Patch) : ∃ (i : I) (A : Subobject (S.obj i)), S.put A = U := by
  obtain ⟨i, A, h⟩ := U.representable
  exact ⟨i, A, Patch.sub_injective h.symm⟩

theorem mem_put (x : S.Union) (A : Subobject (S.obj i)) :
    x ∈ S.put A ↔ ∃ y ∈ A, S.emb i y = x := Iff.rfl

theorem mem_span (x : S.Union) (i : I) : x ∈ S.span i ↔ ∃ y, S.emb i y = x := by
  rw [span, mem_put]; simp

@[simp] theorem emb_mem_put (x : El (S.obj i)) (A : Subobject (S.obj i)) :
    S.emb i x ∈ S.put A ↔ x ∈ A := by simp [mem_put]

@[simp] theorem emb_mem_span (x : El (S.obj i)) :
    S.emb i x ∈ S.span i := (S.mem_span _ _).mpr ⟨_, rfl⟩

@[simp] theorem sub_span (i : I) : (S.span i).sub = LinearMap.range (S.emb i) := by
  ext
  exact S.mem_span _ _

@[simp] theorem put_le_put {A B : Subobject (S.obj i)} :
    S.put A ≤ S.put B ↔ A ≤ B := by
  rw [← Patch.sub_le_sub, sub_put, sub_put,
    Submodule.map_le_map_iff_of_injective (S.emb_injective i), OrderEmbedding.le_iff_le]

theorem put_mono : Monotone (S.put (i := i)) := fun _ _ => S.put_le_put.mpr

@[simp] theorem put_inj {A B : Subobject (S.obj i)} :
    S.put A = S.put B ↔ A = B := by simp [le_antisymm_iff]

@[simp] theorem put_le_span (A : Subobject (S.obj i)) :
    S.put A ≤ S.span i := S.put_mono le_top

@[simp] theorem put_push (h : i ≤ j) (A : Subobject (S.obj i)) :
    S.put (A.push (S.incl h)) = S.put A := by
  ext
  simp only [mem_put, mem_push]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (S.emb_incl h x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, S.emb_incl h x⟩

@[simp] theorem put_cut (h : i ≤ j) :
    S.put (S.cut h) = S.span i := by
  have hcut : S.cut h = (⊤ : Subobject (S.obj i)).push (S.incl h) := by
    rw [cut_eq_image, FM.ext_iff]
    simp
  rw [hcut, put_push, put_top]

theorem span_mono : Monotone S.span := by
  intro i j h
  rw [← S.put_cut h]; apply put_le_span

theorem exists_put₂ (U V : S.Patch) :
    ∃ (i : I) (A B : Subobject (S.obj i)), S.put A = U ∧ S.put B = V := by
  obtain ⟨i, A, rfl⟩ := S.exists_put U
  obtain ⟨j, B, rfl⟩ := S.exists_put V
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  exact ⟨k, _, _, S.put_push hi A, S.put_push hj B⟩

namespace Patch

variable {S}

instance : Min S.Patch := ⟨fun U V => ⟨U.sub ⊓ V.sub, by
  obtain ⟨i, A, B, rfl, rfl⟩ := S.exists_put₂ U V
  exact ⟨i, A ⊓ B, by rw [sub_put, sub_put, submodule_inf,
    Submodule.map_inf _ (S.emb_injective _)]⟩⟩⟩

instance : Max S.Patch := ⟨fun U V => ⟨U.sub ⊔ V.sub, by
  obtain ⟨i, A, B, rfl, rfl⟩ := S.exists_put₂ U V
  exact ⟨i, A ⊔ B, by rw [sub_put, sub_put, submodule_sup, Submodule.map_sup]⟩⟩⟩

instance : Lattice S.Patch :=
  sub_injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : OrderBot S.Patch where
  bot := ⟨⊥, by
    obtain ⟨i⟩ : Nonempty I := inferInstance
    exact ⟨i, ⊥, by simp⟩⟩
  bot_le U := (bot_le : (⊥ : Submodule _ _) ≤ U.sub)

variable (U V : S.Patch)

@[simp] theorem sub_inf : (U ⊓ V).sub = U.sub ⊓ V.sub := rfl
@[simp] theorem sub_sup : (U ⊔ V).sub = U.sub ⊔ V.sub := rfl
@[simp] theorem sub_bot : (⊥ : S.Patch).sub = ⊥ := rfl

instance : IsModularLattice S.Patch :=
  ⟨fun {X} Y {Z} h => IsModularLattice.sup_inf_le_assoc_of_le Y.sub (show X.sub ≤ Z.sub from h)⟩

@[simp] theorem mem_inf (x) : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem mem_sup (x) : x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x := by
  rw [← mem_sub, sub_sup, Submodule.mem_sup]
  rfl

@[simp] theorem mem_bot (x) : x ∈ (⊥ : S.Patch) ↔ x = 0 := Iff.rfl

end Patch

@[simp] theorem put_bot (i) : S.put (i := i) ⊥ = ⊥ := by
  apply Patch.sub_injective; simp [sub_put]

@[simp] theorem put_inf (A B : Subobject (S.obj i)) : S.put (A ⊓ B) = S.put A ⊓ S.put B := by
  apply Patch.sub_injective; simp [sub_put, Submodule.map_inf _ (S.emb_injective _)]

@[simp] theorem put_sup (A B : Subobject (S.obj i)) : S.put (A ⊔ B) = S.put A ⊔ S.put B := by
  apply Patch.sub_injective; simp [sub_put]

@[simp] theorem span_inf (i j) : S.span (i ⊓ j) = S.span i ⊓ S.span j := by
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  simpa using congrArg S.put (S.meet hi hj).symm

theorem exists_unput (i) (U : S.Patch) :
    ∃ A : Subobject (S.obj i), ∀ x, x ∈ A ↔ S.emb i x ∈ U := by
  obtain ⟨j, A, rfl⟩ := S.exists_put U
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  rw [← S.put_push hj A]
  exact ⟨(A.push (S.incl hj)).pull (S.incl hi), fun x => by
    rw [mem_pull, ← S.emb_incl hi, emb_mem_put]⟩

/-- Restrict a patch to a stage. -/
def unput (i) (U : S.Patch) : Subobject (S.obj i) := (S.exists_unput i U).choose

@[simp] theorem mem_unput (U : S.Patch) (x : El (S.obj i)) :
    x ∈ S.unput i U ↔ S.emb i x ∈ U :=
  (S.exists_unput i U).choose_spec x

@[simp] theorem put_unput (i) (U : S.Patch) :
    S.put (S.unput i U) = U ⊓ S.span i := by
  ext x
  rw [mem_put, Patch.mem_inf, mem_span]
  constructor
  · rintro ⟨y, h, rfl⟩
    exact ⟨(S.mem_unput U y).mp h, y, rfl⟩
  · rintro ⟨h, y, rfl⟩
    exact ⟨y, (S.mem_unput U y).mpr h, rfl⟩

@[simp] theorem unput_put (A : Subobject (S.obj i)) : S.unput i (S.put A) = A := by
  rw [FM.ext_iff]; simp

theorem put_unput_of_le {U : S.Patch} (h : U ≤ S.span i) :
    S.put (S.unput i U) = U := by rw [put_unput, inf_eq_left.mpr h]

theorem put_le_iff {A : Subobject (S.obj i)} {U : S.Patch} :
    S.put A ≤ U ↔ A ≤ S.unput i U := by
  rw [← put_le_put, put_unput]
  simp

@[simp] theorem unput_bot (i) : S.unput i ⊥ = ⊥ := by rw [← put_inj]; simp

theorem unput_mono (i) : Monotone (S.unput i) :=
  (show GaloisConnection S.put (S.unput i) from fun _ _ => S.put_le_iff).monotone_u

@[simp] theorem unput_inf (i) (U V : S.Patch) :
    S.unput i (U ⊓ V) = S.unput i U ⊓ S.unput i V := by rw [FM.ext_iff]; simp

theorem unput_sup_of_le {U V : S.Patch} (h : U ≤ S.span i) :
    S.unput i (U ⊔ V) = S.unput i U ⊔ S.unput i V := by
  rw [← put_inj, put_sup, put_unput, put_unput_of_le _ h, put_unput,
    sup_inf_assoc_of_le _ h]

@[simp] theorem pull_unput (h : i ≤ j) (U : S.Patch) :
    (S.unput j U).pull (S.incl h) = S.unput i U := by rw [FM.ext_iff]; simp

theorem unput_span (h : i ≤ j) : S.unput j (S.span i) = S.cut h :=
  (S.put_cut h) ▸ S.unput_put _

/-- Subobjects at a stage identify with all patches below its span. -/
def putEquiv (i) : Subobject (S.obj i) ≃o Set.Iic (S.span i) where
  toFun A := ⟨S.put A, S.put_le_span A⟩
  invFun U := S.unput i U
  left_inv := S.unput_put
  right_inv U := Subtype.ext (S.put_unput_of_le U.2)
  map_rel_iff' := S.put_le_put

section lift

variable {M : Sort*} (f : ∀ i, Subobject (S.obj i) → M)

def liftPatch (U : S.Patch) : M :=
  f _ (S.exists_put U).choose_spec.choose

theorem liftPatch_put (hf : ∀ i j (h : i ≤ j) A, f j (A.push (S.incl h)) = f i A)
    (A : Subobject (S.obj i)) : S.liftPatch f (S.put A) = f i A := by
  let j := (S.exists_put (S.put A)).choose
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  rw [liftPatch, ← hf _ _ hj, ← hf _ _ hi]
  congr 1
  rw [← put_inj, put_push, put_push]
  exact (S.exists_put (S.put A)).choose_spec.choose_spec

end lift

theorem exists_le_span (U : S.Patch) : ∃ i, U ≤ S.span i := by
  obtain ⟨i, A, rfl⟩ := S.exists_put U
  exact ⟨i, S.put_le_span A⟩

theorem exists_put₃ (U V W : S.Patch) :
    ∃ (i : I) (A B D : Subobject (S.obj i)), S.put A = U ∧ S.put B = V ∧ S.put D = W := by
  obtain ⟨i, h⟩ := S.exists_le_span (U ⊔ V ⊔ W)
  simp only [sup_le_iff] at h
  exact ⟨i, _, _, _, S.put_unput_of_le h.1.1, S.put_unput_of_le h.1.2, S.put_unput_of_le h.2⟩

theorem exists_put_finite {α : Type*} [Finite α] (U : α → S.Patch) :
    ∃ (i : I) (A : α → Subobject (S.obj i)), ∀ a, S.put (A a) = U a := by
  let := Fintype.ofFinite α
  obtain ⟨i, h⟩ := S.exists_le_span (Finset.univ.sup U)
  exact ⟨i, fun a => S.unput i (U a), fun a =>
    S.put_unput_of_le ((Finset.le_sup (Finset.mem_univ a)).trans h)⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet

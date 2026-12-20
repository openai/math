module
public import OAI.NumberTheory.EllipticRank.Oracle.AutoInt
public import OAI.NumberTheory.RankCircuits.NSA.Sections

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

/-!
# Extending contexts

For work on arbitrary internal types, e.g. rich families
in Low Path. Adapts the legality library (`ISigma`, `ISections`).
-/

universe u v w

/-- Internal dependent family (including its type family), without explicit packing. -/
def Boxed {I : Obj} {D : I → Obj} (x : ∀ i, D i) :=
  IsInternal (fun i => ibox (x i))

variable {I : Obj.{u}} {D : I → Obj.{v}}

theorem IsInternal.opack_apply {J : Obj} {f : I → J} (h : IsInternal f) (i : I) :
    opack f i = f i := ipack_apply_of_internal h i

@[internal] def IsInternal.sec (h : IsInternal D) (x : ISections D) (i : I) : D i :=
  itransport _ _ (h.opack_apply i) (deval (B := opack D) x i)

theorem IsInternal.sec_ext (h : IsInternal D) {x y : ISections D}
    (e : ∀ i, h.sec x i = h.sec y i) : x = y := by
  refine darr_ext (B := opack D) fun i => ibox_inj ?_
  simpa [sec] using congrArg ibox (e i)

variable {x : ∀ i, D i}

theorem Boxed.family (hx : Boxed x) : IsInternal D := by
  have k : IsInternal (fun i => Dyn.type (ibox (x i))) :=
    IsInternal.comp (by is_internal) hx
  simpa using k

@[internal] def Boxed.code (hx : Boxed x) : ISections D :=
  Dyn.unpack (opack D) (opack fun i => ibox (x i)) fun i => by
    rw [IsInternal.opack_apply hx, hx.family.opack_apply, Dyn.type_ibox]

@[simp] theorem IsInternal.sec_code (h : IsInternal D) (hx : Boxed x) (i : I) :
    h.sec hx.code i = x i := by
  apply ibox_inj
  unfold sec Boxed.code
  rw [ibox_itransport, Dyn.unpack_apply, IsInternal.opack_apply hx]

theorem Boxed.sections (hx : Boxed x) :
    ∃ y : ISections D, ∃ h : IsInternal D, x = h.sec y :=
  ⟨hx.code, hx.family, funext fun _ => (IsInternal.sec_code ..).symm⟩

theorem IsInternal.boxed {J : Obj} {f : I → J} (h : IsInternal f) : Boxed f := by
  obtain ⟨_,rfl⟩ := h
  unfold Boxed
  is_internal

theorem Boxed.internal {J : Obj} {f : I → J} (h : Boxed f) : IsInternal f := by
  obtain ⟨_,_,rfl⟩ := h.sections
  is_internal

theorem Boxed.pull (hx : Boxed x) {J : Obj} {u : J → I} (hu : IsInternal u) :
    Boxed (fun j => x (u j)) :=
  IsInternal.comp hx hu

theorem Legal.isBoxed [Testable I] (hx : Legal x) : Boxed x :=
  hx.boxed.internal

theorem Boxed.legal (hx : Boxed x) : Legal x := by
  obtain ⟨_,rfl⟩ := hx.family
  obtain ⟨_,_,rfl⟩ := hx.sections
  legal

/-! ## Extending a context -/

/-- Extend the context by an index of family type D. -/
@[internal] def Extend (D : I → Obj.{v}) : Obj := ISigma (opack D)

@[internal] def Extend.index (p : Extend D) : I := ISigma.fst (A := opack D) p

namespace IsInternal

open Extend

@[internal] def slot (h : IsInternal D) (p : Extend D) : D (index p) :=
  itransport _ _ (h.opack_apply (index p)) (ISigma.snd p)

@[internal] def pair (h : IsInternal D) (i : I) (k : D i) : Extend D :=
  ISigma.mk i (itransport _ _ (h.opack_apply i).symm k)

@[simp] theorem index_pair (h : IsInternal D) (i : I) (k : D i) : index (h.pair i k) = i := by
  obtain ⟨_,rfl⟩ := h
  standardize; rfl

@[simp] theorem boxed_slot_pair (h : IsInternal D) (i : I) (k : D i) :
    ibox (h.slot (h.pair i k)) = ibox k := by
  obtain ⟨_,rfl⟩ := h
  standardize; rfl

theorem slot_pair (h : IsInternal D) (i : I) (k : D i) :
    (⟨index (h.pair i k), h.slot (h.pair i k)⟩ : Σ j, D j) = ⟨i,k⟩ := by
  let aux {i j : I} {x : D i} {y : D j} (h : i = j) (e : ibox x = ibox y) :
      (⟨i,x⟩ : Σ j, D j) = ⟨j,y⟩ := by subst j; rw [ibox_inj e]
  apply aux (index_pair ..) (boxed_slot_pair ..)

theorem apply_pair (h : IsInternal D) {β : Sort w} (f : ∀ i, D i → β)
    (i : I) (k : D i) :
    f (index (h.pair i k)) (h.slot (h.pair i k)) = f i k :=
  congrArg (fun p : Σ j, D j => f p.1 p.2) (slot_pair ..)

@[simp] theorem pair_slot (h : IsInternal D) (p : Extend D) :
    h.pair (index p) (h.slot p) = p := by
  obtain ⟨_,rfl⟩ := h
  standardize; rfl

theorem boxed_slot (h : IsInternal D) : Boxed h.slot := by
  obtain ⟨_,rfl⟩ := h
  unfold Boxed
  is_internal

theorem index_internal (h : IsInternal D) : IsInternal (index (D := D)) := by
  obtain ⟨_,rfl⟩ := h
  is_internal

theorem pair_internal (h : IsInternal D) {J : Obj} {f : J → I} (hf : IsInternal f)
    {k : ∀ j, D (f j)} (hk : Boxed k) :
    IsInternal (fun j => h.pair (f j) (k j)) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := hf
  obtain ⟨_,_,rfl⟩ := hk.sections
  is_internal

variable (h : IsInternal D) {E : ∀ i, D i → Sort w}

/-- Currying across context extension (dependent). -/
def curry (f : ∀ p : Extend D, E (index p) (h.slot p)) (i : I) (k : D i) : E i k :=
  cast (h.apply_pair E i k) (f (h.pair i k))

@[simp] theorem curry_slot (f : ∀ p : Extend D, E (index p) (h.slot p)) (p : Extend D) :
    h.curry f (index p) (h.slot p) = f p := by
  apply eq_of_heq
  unfold curry
  apply (cast_heq _ _).trans
  rw [pair_slot]

theorem forall_slot (R : ∀ i, D i → Prop) :
    (∀ i k, R i k) ↔ (∀ p : Extend D, R (index p) (h.slot p)) :=
  ⟨fun g _ => g _ _, fun g i k => (h.apply_pair R i k).mp (g _)⟩

theorem internal_slot_pull {J N : Obj} {F : ∀ i, D i → N}
    (hF : IsInternal (fun p : Extend D => F (index p) (h.slot p)))
    {u : J → I} (hu : IsInternal u) {k : ∀ j, D (u j)} (hk : Boxed k) :
    IsInternal (fun j => F (u j) (k j)) := by
  simpa only [Function.comp_def, h.apply_pair F] using
    IsInternal.comp hF (h.pair_internal hu hk)

theorem boxed_slot_pull {J : Obj} {F : ∀ i, D i → Obj.{w}} {y : ∀ i k, F i k}
    (hF : Boxed (fun p : Extend D => y (index p) (h.slot p)))
    {u : J → I} (hu : IsInternal u) {k : ∀ j, D (u j)} (hk : Boxed k) :
    Boxed (fun j => y (u j) (k j)) :=
  h.internal_slot_pull (F := fun i k => ibox (y i k)) hF hu hk

include h in
theorem testable_extend [Testable I] [hD : ∀ i, Testable (D i)] : Testable (Extend D) := by
  have : ∀ i, Testable (ieval (opack D) i) := fun i => by rw [h.opack_apply]; exact hD i
  exact testable_sigma _ _

end IsInternal

end OAI.NumberTheory.RankCircuits.NSA

module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Subobjects and concrete coordinates

Subobjects are the actual subgroups of elements arising as ranges. We give them
the ordinary subgroup lattice operations, admitting membership computations.
We fix *choices* of object and quotient for each subobject.

* `S : Sb X`.
* `f.range`, `f.ker`.
* `S.obj`, `S.quot`, `S.incl`, `S.proj`; `S.short`.
* `f.push`, `f.pull`.
* `F.sub S` the image of S in F X.
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac

@[expose] public section

variable {C : Ac} [Abel C] {X Y Z : C}

namespace bip

/-- Pair two elements into an element of the biproduct. -/
def pair (x : El X) (y : El Y) : El (bip X Y) := inl.act x + inr.act y

@[simp] theorem fst_pair (x : El X) (y : El Y) : fst.act (pair x y) = x := by
  unfold pair
  rw [Mor.map_add, ← Mor.seq_apply, ← Mor.seq_apply _ _ y]
  simp

@[simp] theorem snd_pair (x : El X) (y : El Y) : snd.act (pair x y) = y := by
  unfold pair
  rw [Mor.map_add, ← Mor.seq_apply, ← Mor.seq_apply _ _ y]
  simp

@[simp] theorem pair_eta (p : El (bip X Y)) : pair (fst.act p) (snd.act p) = p := by
  unfold pair
  rw [← Mor.seq_apply, ← Mor.seq_apply _ inr, ← Mor.add_apply, total, Mor.aid_apply]

@[simp] theorem pair_zero_zero (X Y : C) :
    pair (0 : El X) (0 : El Y) = 0 := by simp [pair]

@[simp] theorem lift_apply (f : Mor X Y) (g : Mor X Z) (x : El X) :
    lift f g x = pair (f x) (g x) := by simp [lift, pair]

@[simp] theorem desc_apply (f : Mor Y X) (g : Mor Z X) (p : El (bip Y Z)) :
    desc f g p = f (fst.act p) + g (snd.act p) := by simp [desc]

end bip

theorem Mor.exists_ker (f : Mor X Y) :
    ∃ (K : C) (i : Mor K X), i.Monic ∧ ExactA i f :=
  Abel.good.hasKer f

theorem Mor.exists_coker (f : Mor X Y) :
    ∃ (Q : C) (p : Mor Y Q), p.Epic ∧ ExactA f p :=
  Abel.good.hasCoker f

/-- A condition defining a subobject (positive-primitive). -/
def IsSb (s : El X → Prop) : Prop :=
  ∃ (Y : C) (f : Mor Y X), ∀ x, s x ↔ ∃ y, f y = x

/-- Subobjects of X. -/
structure Sb (X : C) where
  has : El X → Prop
  isSb : IsSb has

instance : Membership (El X) (Sb X) := ⟨Sb.has⟩

@[ext] theorem Sb.ext {S T : Sb X} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  cases S
  cases T
  congr
  exact funext fun x => propext (h x)

instance : PartialOrder (Sb X) where
  le S T := ∀ ⦃x⦄, x ∈ S → x ∈ T
  le_refl _ := fun _ h => h
  le_trans _ _ _ h g := fun _ a => g (h a)
  le_antisymm _ _ h g := Sb.ext fun _ => ⟨fun a => h a, fun a => g a⟩

namespace Mor

def range (f : Mor X Y) : Sb Y :=
  ⟨fun y => ∃ x, f x = y, X, f, fun _ => .rfl⟩

theorem mem_range {f : Mor X Y} {y} : y ∈ f.range ↔ ∃ x, f x = y := .rfl

theorem isSb_ker (f : Mor X Y) : IsSb (fun x => f x = 0) := by
  obtain ⟨K, i, _, h⟩ := f.exists_ker
  exact ⟨K, i, h⟩

def ker (f : Mor X Y) : Sb X := ⟨_, f.isSb_ker⟩

@[simp] theorem mem_ker {f : Mor X Y} {x} : x ∈ f.ker ↔ f x = 0 := .rfl

end Mor

namespace Sb

theorem exists_range (S : Sb X) : ∃ (Y : C) (f : Mor Y X), f.range = S := by
  obtain ⟨Y, f, hf⟩ := S.isSb
  exact ⟨Y, f, Sb.ext fun x => (hf x).symm⟩

structure Presentation (S : Sb X) where
  obj : C
  quot : C
  incl : Mor obj X
  proj : Mor X quot
  short : ShortExactA incl proj
  range_incl : incl.range = S

theorem exists_presentation (S : Sb X) : Nonempty (Presentation S) := by
  obtain ⟨Y, f, rfl⟩ := S.exists_range
  obtain ⟨Q, p, hp, he⟩ := f.exists_coker
  obtain ⟨K, i, hi, he'⟩ := p.exists_ker
  exact ⟨K, Q, i, p, ⟨hi, he', hp⟩, Sb.ext fun x => (he' x).symm.trans (he x)⟩

noncomputable opaque presentation (S : Sb X) : Presentation S :=
  Classical.choice S.exists_presentation

/-- A chosen object for this subobject. -/
noncomputable def obj (S : Sb X) : C := S.presentation.obj

/-- A chosen quotient. -/
noncomputable def quot (S : Sb X) : C := S.presentation.quot

noncomputable def incl (S : Sb X) : Mor S.obj X := S.presentation.incl
noncomputable def proj (S : Sb X) : Mor X S.quot := S.presentation.proj

theorem short (S : Sb X) : ShortExactA S.incl S.proj := S.presentation.short

@[simp] theorem range_incl (S : Sb X) : S.incl.range = S := S.presentation.range_incl

theorem mem_iff {S : Sb X} {x} : x ∈ S ↔ ∃ y, S.incl y = x :=
  iff_of_eq (congrArg (x ∈ ·) S.range_incl.symm)

@[simp] theorem incl_mem (S : Sb X) (y : El S.obj) : S.incl y ∈ S :=
  mem_iff.mpr ⟨y, rfl⟩

@[simp] theorem proj_eq_zero {S : Sb X} {x} : S.proj x = 0 ↔ x ∈ S :=
  (S.short.exact x).trans mem_iff.symm

@[simp] theorem ker_proj (S : Sb X) : S.proj.ker = S := Sb.ext fun _ => proj_eq_zero

theorem incl_monic (S : Sb X) : S.incl.Monic := S.short.monic
theorem proj_epic (S : Sb X) : S.proj.Epic := S.short.epic

@[simp] theorem zero_mem (S : Sb X) : (0 : El X) ∈ S := proj_eq_zero.mp S.proj.map_zero

theorem add_mem (S : Sb X) {x y} (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S := by
  apply proj_eq_zero.mp
  rw [Mor.map_add, proj_eq_zero.mpr hx, proj_eq_zero.mpr hy, add_zero]

theorem neg_mem (S : Sb X) {x} (hx : x ∈ S) : -x ∈ S := by
  apply proj_eq_zero.mp
  rw [Mor.map_neg, proj_eq_zero.mpr hx, neg_zero]

theorem sub_mem (S : Sb X) {x y} (hx : x ∈ S) (hy : y ∈ S) : x - y ∈ S := by
  rw [sub_eq_add_neg]
  exact S.add_mem hx (S.neg_mem hy)

end Sb

theorem IsSb.congr {s t : El X → Prop} (h : IsSb s) (hh : ∀ x, s x ↔ t x) : IsSb t := by
  rw [← funext fun x => propext (hh x)]
  exact h

namespace Mor

theorem isSb_push (f : Mor X Y) (S : Sb X) :
    IsSb (fun y => ∃ x ∈ S, f x = y) := by
  refine ⟨S.obj, S.incl ≫ₐ f, fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := Sb.mem_iff.mp hx
    exact ⟨z, seq_apply ..⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, S.incl_mem z, (seq_apply ..).symm⟩

theorem isSb_pull (f : Mor X Y) (T : Sb Y) :
    IsSb (fun x => f x ∈ T) := by
  refine (f ≫ₐ T.proj).isSb_ker.congr ?_
  simp

def push (f : Mor X Y) (S : Sb X) : Sb Y := ⟨_, f.isSb_push S⟩
def pull (f : Mor X Y) (T : Sb Y) : Sb X := ⟨_, f.isSb_pull T⟩

theorem mem_push {f : Mor X Y} {S : Sb X} {y} :
    y ∈ f.push S ↔ ∃ x ∈ S, f x = y := .rfl

@[simp] theorem mem_pull {f : Mor X Y} {T : Sb Y} {x} :
    x ∈ f.pull T ↔ f x ∈ T := .rfl

end Mor

namespace Sb

theorem isSb_sup (S T : Sb X) :
    IsSb (fun x => ∃ y ∈ S, ∃ z ∈ T, y + z = x) := by
  refine ⟨_, bip.desc S.incl T.incl, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := mem_iff.mp hy
    obtain ⟨b, rfl⟩ := mem_iff.mp hz
    exact ⟨bip.pair a b, by simp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, S.incl_mem _, _, T.incl_mem _, (bip.desc_apply ..).symm⟩

theorem isSb_inf (S T : Sb X) : IsSb (fun x => x ∈ S ∧ x ∈ T) := by
  refine (bip.lift S.proj T.proj).isSb_ker.congr fun x => ?_
  rw [bip.lift_apply, ← proj_eq_zero, ← proj_eq_zero]
  constructor
  · intro h
    constructor
    · simpa using congrArg (fun p => bip.fst.act p) h
    · simpa using congrArg (fun p => bip.snd.act p) h
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

instance : Lattice (Sb X) where
  sup S T := ⟨_, S.isSb_sup T⟩
  inf S T := ⟨_, S.isSb_inf T⟩
  le_sup_left _ T := fun x h => ⟨x, h, 0, T.zero_mem, add_zero x⟩
  le_sup_right S _ := fun x h => ⟨0, S.zero_mem, x, h, zero_add x⟩
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ h g := fun _ a => ⟨h a, g a⟩
  sup_le _ _ U h g := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact U.add_mem (h hx) (g hy)

theorem mem_sup {S T : Sb X} {x} :
    x ∈ S ⊔ T ↔ ∃ y ∈ S, ∃ z ∈ T, y + z = x := .rfl

@[simp] theorem mem_inf {S T : Sb X} {x} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := .rfl

instance : BoundedOrder (Sb X) where
  top := ⟨fun _ => True, (0 : Mor X X).isSb_ker.congr (by simp)⟩
  bot := ⟨fun x => x = 0, (aid X).isSb_ker.congr (by simp)⟩
  le_top _ := fun _ _ => .intro
  bot_le S := by
    intro x h
    change x = 0 at h
    exact h.symm ▸ S.zero_mem

@[simp] theorem mem_top (x : El X) : x ∈ (⊤ : Sb X) := True.intro

@[simp] theorem mem_bot {x : El X} : x ∈ (⊥ : Sb X) ↔ x = 0 := .rfl

/-- Product subobject. -/
def prod (S : Sb X) (T : Sb Y) : Sb (bip X Y) :=
  bip.fst.pull S ⊓ bip.snd.pull T

@[simp] theorem mem_prod {S : Sb X} {T : Sb Y} {p} :
    p ∈ S.prod T ↔ bip.fst.act p ∈ S ∧ bip.snd.act p ∈ T := .rfl

end Sb

theorem Mor.isSb_graph (f : Mor X Y) :
    IsSb (fun p : El (bip X Y) => f (bip.fst.act p) = bip.snd.act p) := by
  refine (bip.fst ≫ₐ f - bip.snd : Mor (bip X Y) Y).isSb_ker.congr ?_
  simp [sub_eq_zero]

def Mor.graph (f : Mor X Y) : Sb (bip X Y) := ⟨_, f.isSb_graph⟩

@[simp] theorem Mor.mem_graph {f : Mor X Y} {p} :
    p ∈ f.graph ↔ f (bip.fst.act p) = bip.snd.act p := .rfl

variable {D : Ac} [Abel D]

/-- Apply an additive functor to a subobject, taking image (even if not exact). -/
noncomputable def AF.sub (F : AF C D) (S : Sb X) : Sb (F X) :=
  (F.map S.incl).range

end

end OAI.NumberTheory.Langlands

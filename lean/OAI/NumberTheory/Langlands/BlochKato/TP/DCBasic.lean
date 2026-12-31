module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob

@[expose] public section

noncomputable section

open Function

/-!
# Lightweight concrete complexes

Represent a complex by a single module of cochains with square-zero differential
and a family of grading projectors. No direct sum/product finiteness or separation
is required: to pass to ordinary complexes take homogeneous parts.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- Differential and grading operators for a complex. This is a separate
structure so that in concrete constructors we can expose the carrier reducibly,
without requiring all data to be reducible. -/
structure DCData {R : Type} [Ring R] (ob : Ob R) where
  d : ob →ₗ[R] ob
  p : ℤ → ob →ₗ[R] ob
  dd : ∀ x, d (d x) = 0
  pp : ∀ i j x, p i (p j x) = if i = j then p i x else 0
  dp : ∀ i x, d (p i x) = p (i+1) (d x)

/-- Complex with grading operators `p`; shifts and totalizations need no casts. -/
structure DC (R : Type) [Ring R] where
  ob : Ob R
  ops : DCData ob

namespace DC

variable {R : Type} [Ring R]

instance : CoeSort (DC R) Type := ⟨fun X ↦ X.ob⟩

-- The `no_index` annotations are a simp hint. In `X.d x`, don't index the carrier
-- in implicit arguments of the coercion: otherwise patterns get indexed by the
-- unreduced `X.ob.carrier` projections and don't match goals where simp has already
-- reduced these (e.g. product carrier in a cone).
def d (X : DC R) : (no_index (X : Type)) →ₗ[R] (no_index (X : Type)) := X.ops.d
def p (X : DC R) : ℤ → ((no_index (X : Type)) →ₗ[R] (no_index (X : Type))) := X.ops.p

@[simp] theorem dd (X : DC R) (x : X) : X.d (X.d x) = 0 := X.ops.dd x

theorem pp (X : DC R) (i j : ℤ) (x : X) :
    X.p i (X.p j x) = if i = j then X.p i x else 0 := X.ops.pp i j x

theorem dp (X : DC R) (i : ℤ) (x : X) :
    X.d (X.p i x) = X.p (i+1) (X.d x) := X.ops.dp i x

@[simp] theorem pp_self (X : DC R) (i : ℤ) (x : X) : X.p i (X.p i x) = X.p i x := by
  rw [X.pp, ite_eq_left rfl]

theorem pd (X : DC R) (i : ℤ) (x : X) : X.p i (X.d x) = X.d (X.p (i-1) x) := by
  rw [X.dp, sub_add_cancel]

theorem p_cycle (X : DC R) (i : ℤ) {x : X} (h : X.d x = 0) : X.d (X.p i x) = 0 := by
  rw [X.dp, h, map_zero]

/-- Homogeneous part. -/
def part (X : DC R) (i : ℤ) : Submodule R X where
  carrier := {x | X.p i x = x}
  zero_mem' := map_zero _
  add_mem' {x y} (hx : _ = x) (hy : _ = y) := show X.p i _ = _ from by rw [map_add, hx, hy]
  smul_mem' c x (hx : _ = x) := show X.p i _ = _ from by rw [map_smul, hx]

@[simp] theorem mem_part {X : DC R} {i : ℤ} {x : X} : x ∈ X.part i ↔ X.p i x = x := .rfl

/-- Map of complexes. -/
structure Hom (X Y : DC R) where
  f : (no_index (X : Type)) →ₗ[R] (no_index (Y : Type))
  d_f : ∀ x, Y.d (f x) = f (X.d x)
  p_f : ∀ i x, Y.p i (f x) = f (X.p i x)

attribute [simp] Hom.d_f Hom.p_f

scoped infixr:25 " ⟶d " => Hom

variable {W X Y Z : DC R}

theorem Hom.ext {f g : X ⟶d Y} (e : f.f = g.f) : f = g := by
  cases f
  cases g
  cases e
  rfl

@[ext] theorem Hom.ext_apply {f g : X ⟶d Y} (e : ∀ x, f.f x = g.f x) : f = g :=
  Hom.ext (LinearMap.ext e)

def id (X : DC R) : X ⟶d X := ⟨.id, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

def Hom.comp (g : Y ⟶d Z) (f : X ⟶d Y) : X ⟶d Z :=
  ⟨g.f.comp f.f, by simp, by simp⟩

instance : Zero (X ⟶d Y) := ⟨⟨0, by simp, by simp⟩⟩

@[simp] theorem id_f (X : DC R) : X.id.f = .id := rfl

namespace Hom

@[simp] theorem comp_f (g : Y ⟶d Z) (f : X ⟶d Y) :
    (g.comp f).f = g.f.comp f.f := rfl

@[simp] theorem zero_f : (0 : X ⟶d Y).f = 0 := rfl

theorem comp_assoc (h : Y ⟶d Z) (g : X ⟶d Y) (f : W ⟶d X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_id (f : X ⟶d Y) : f.comp X.id = f := rfl

@[simp] theorem id_comp (f : X ⟶d Y) : Y.id.comp f = f := rfl

@[simp] theorem comp_zero (f : X ⟶d Y) : f.comp (0 : W ⟶d X) = 0 := by ext; simp

@[simp] theorem zero_comp (f : X ⟶d Y) : (0 : Y ⟶d Z).comp f = 0 := by ext; simp

theorem cycle (f : X ⟶d Y) {x : X} (h : X.d x = 0) : Y.d (f.f x) = 0 := by
  rw [f.d_f, h, map_zero]

theorem homog (f : X ⟶d Y) {x : X} {i : ℤ} (h : X.p i x = x) : Y.p i (f.f x) = f.f x := by
  rw [f.p_f, h]

def part (f : X ⟶d Y) (i : ℤ) : X.part i →ₗ[R] Y.part i :=
  f.f.restrict (fun _ hx ↦ f.homog hx)

@[simp] theorem val_part (f : X ⟶d Y) (i : ℤ) (x : X.part i) : (f.part i x).1 = f.f x := rfl

def inv (f : X ⟶d Y) (h : Bijective f.f) : Y ⟶d X := by
  let g : Y →ₗ[R] X := (LinearEquiv.ofBijective _ h).symm
  have t (y) : f.f (g y) = y := (LinearEquiv.ofBijective _ h).apply_symm_apply y
  exact ⟨g, fun y ↦ h.1 (by rw [← f.d_f, t, t]), fun i y ↦ h.1 (by rw [← f.p_f, t, t])⟩

@[simp] theorem inv_f_f (f : X ⟶d Y) (h : Bijective f.f) (x : X) :
    (f.inv h).f (f.f x) = x := (LinearEquiv.ofBijective _ h).symm_apply_apply x

@[simp] theorem f_inv_f (f : X ⟶d Y) (h : Bijective f.f) (y : Y) :
    f.f ((f.inv h).f y) = y := (LinearEquiv.ofBijective _ h).apply_symm_apply y

@[simp] theorem inv_comp (f : X ⟶d Y) (h : Bijective f.f) :
    (f.inv h).comp f = X.id := by ext; simp

@[simp] theorem comp_inv (f : X ⟶d Y) (h : Bijective f.f) :
    f.comp (f.inv h) = Y.id := by ext; simp

end Hom

/-- Partwise short exact sequence. -/
structure Short (f : X ⟶d Y) (g : Y ⟶d Z) : Prop where
  part (i : ℤ) : SES (f.part i) (g.part i)

/-- Often exactness holds on total cochains. -/
theorem Short.ofSES {f : X ⟶d Y} {g : Y ⟶d Z} (h : SES f.f g.f) : Short f g := by
  constructor
  intro i
  constructor
  · exact fun _ _ e ↦ Subtype.ext (h.inj (congrArg Subtype.val e))
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (h.ex y.1).mp (congrArg Subtype.val hy)
      refine ⟨⟨X.p i x, X.pp_self i x⟩, Subtype.ext ?_⟩
      change f.f (X.p i x) = _
      rw [← f.p_f, hx]
      exact y.2
    · rintro ⟨x, rfl⟩; exact Subtype.ext (h.zero x)
  · intro z
    obtain ⟨y, hy⟩ := h.surj z.1
    refine ⟨⟨Y.p i y, Y.pp_self i y⟩, Subtype.ext ?_⟩
    change g.f (Y.p i y) = _
    rw [← g.p_f, hy]
    exact z.2

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Cohomology and the class of a cochain

`X.cls i x` discards non-degree-i parts of cycles. The `mkH` presentation
is also exposed for lifting maps.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

def cycles (X : DC R) (i : ℤ) : Submodule R X := X.part i ⊓ LinearMap.ker X.d

@[simp] theorem mem_cycles {X : DC R} {i : ℤ} {x : X} :
    x ∈ X.cycles i ↔ X.p i x = x ∧ X.d x = 0 := .rfl

def boundaries (X : DC R) (i : ℤ) : Submodule R (X.cycles i) :=
  (LinearMap.range X.d).comap (X.cycles i).subtype

@[simp] theorem mem_boundaries {X : DC R} {i : ℤ} {x : X.cycles i} :
    x ∈ X.boundaries i ↔ ∃ y, X.d y = x := .rfl

/-- Ordinary cohomology. -/
def H (X : DC R) (i : ℤ) : Ob R := Ob.of R (X.cycles i ⧸ X.boundaries i)

def mkH (X : DC R) (i : ℤ) : X.cycles i →ₗ[R] X.H i := (X.boundaries i).mkQ

theorem mkH_surjective (X : DC R) (i : ℤ) : Surjective (X.mkH i) :=
  (X.boundaries i).mkQ_surjective

theorem mkH_eq_zero (X : DC R) (i : ℤ) (x : X.cycles i) :
    X.mkH i x = 0 ↔ x ∈ X.boundaries i := Submodule.Quotient.mk_eq_zero _

section
variable {A : Type} [AddCommGroup A] [Module R A]

def liftH (X : DC R) (i : ℤ) (f : X.cycles i →ₗ[R] A)
    (h : X.boundaries i ≤ LinearMap.ker f) : X.H i →ₗ[R] A :=
  (X.boundaries i).liftQ f h

@[simp] theorem liftH_mkH (X : DC R) (i : ℤ) (f : X.cycles i →ₗ[R] A)
    (h : X.boundaries i ≤ LinearMap.ker f) (x : X.cycles i) :
    X.liftH i f h (X.mkH i x) = f x := rfl

end

open Classical in
/-- Degree-`i` class of a cycle; zero for noncycles. -/
def cls (X : DC R) (i : ℤ) (x : X) : X.H i :=
  if h : X.d x = 0 then X.mkH i ⟨X.p i x, X.pp_self i x, X.p_cycle i h⟩ else 0

section cls
variable (X : DC R)

theorem cls_of (i : ℤ) {x : X} (h : X.d x = 0) :
    X.cls i x = X.mkH i ⟨X.p i x, X.pp_self i x, X.p_cycle i h⟩ := dite_eq_left h

theorem cls_val (i : ℤ) (x : X.cycles i) : X.cls i x = X.mkH i x := by
  rw [X.cls_of i x.2.2]
  exact congrArg _ (Subtype.ext x.2.1)

theorem exists_cls {i : ℤ} (a : X.H i) :
    ∃ x, X.p i x = x ∧ X.d x = 0 ∧ X.cls i x = a := by
  obtain ⟨x, rfl⟩ := X.mkH_surjective i a
  exact ⟨x, x.2.1, x.2.2, X.cls_val i x⟩

theorem cls_p (i : ℤ) {x : X} (h : X.d x = 0) : X.cls i (X.p i x) = X.cls i x := by
  rw [X.cls_of i (X.p_cycle i h), X.cls_of i h]
  exact congrArg _ (Subtype.ext (X.pp_self i x))

theorem cls_add (i : ℤ) {x y : X} (hx : X.d x = 0) (hy : X.d y = 0) :
    X.cls i (x + y) = X.cls i x + X.cls i y := by
  rw [X.cls_of i (by simp [hx, hy] : X.d (x + y) = 0), X.cls_of i hx, X.cls_of i hy,
    ← map_add (X.mkH i)]
  exact congrArg _ (Subtype.ext (map_add _ x y))

theorem cls_smul (i : ℤ) (c : R) {x : X} (h : X.d x = 0) :
    X.cls i (c • x) = c • X.cls i x := by
  rw [X.cls_of i (by simp [h] : X.d (c • x) = 0), X.cls_of i h, ← map_smul (X.mkH i)]
  exact congrArg _ (Subtype.ext (map_smul _ c x))

@[simp] theorem cls_neg (i : ℤ) (x : X) : X.cls i (-x) = - X.cls i x := by
  by_cases h : X.d x = 0
  · simpa using X.cls_smul i (-1) h
  · simp [cls, h]

theorem cls_sub (i : ℤ) {x y : X} (hx : X.d x = 0) (hy : X.d y = 0) :
    X.cls i (x - y) = X.cls i x - X.cls i y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, cls_add _ _ hx (by simp [hy]), cls_neg]

theorem cls_eq_zero_p (i : ℤ) {x : X} (h : X.d x = 0) :
    X.cls i x = 0 ↔ ∃ y, X.d y = X.p i x := by
  rw [X.cls_of i h, X.mkH_eq_zero]; rfl

theorem cls_eq_zero {i : ℤ} {x : X} (hp : X.p i x = x) (h : X.d x = 0) :
    X.cls i x = 0 ↔ ∃ y, X.d y = x := by rw [X.cls_eq_zero_p i h, hp]

@[simp] theorem cls_d (i : ℤ) (x : X) : X.cls i (X.d x) = 0 :=
  (X.cls_eq_zero_p i (X.dd _)).mpr ⟨_, (X.pd _ _).symm⟩

@[simp] theorem cls_zero (i : ℤ) : X.cls i 0 = 0 := by simpa only [map_zero] using X.cls_d i 0

/-- Homogeneous primitive. -/
theorem exists_primitive (i : ℤ) {j : ℤ} (hij : i + 1 = j) {x : X}
    (hp : X.p j x = x) (h : X.d x = 0) (h0 : X.cls j x = 0) :
    ∃ y, X.p i y = y ∧ X.d y = x := by
  obtain ⟨y, hy⟩ := (X.cls_eq_zero hp h).mp h0
  exact ⟨X.p i y, X.pp_self i y, by rw [X.dp, hij, hy, hp]⟩

end cls

variable {X Y Z : DC R}

namespace Hom

def cycles (f : X ⟶d Y) (i : ℤ) : X.cycles i →ₗ[R] Y.cycles i :=
  f.f.restrict fun _ hx ↦ ⟨f.homog hx.1, f.cycle hx.2⟩

@[simp] theorem cycles_val (f : X ⟶d Y) (i : ℤ) (x : X.cycles i) :
    (f.cycles i x).1 = f.f x := rfl

def H (f : X ⟶d Y) (i : ℤ) : X.H i →ₗ[R] Y.H i :=
  X.liftH i ((Y.mkH i).comp (f.cycles i)) <| by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkH_eq_zero, mem_boundaries, cycles_val]
    obtain ⟨a, ha⟩ := mem_boundaries.mp hx
    exact ⟨f.f a, by rw [d_f, ha]⟩

@[simp] theorem H_mkH (f : X ⟶d Y) (i : ℤ) (x : X.cycles i) :
    f.H i (X.mkH i x) = Y.mkH i (f.cycles i x) := rfl

theorem H_cls (f : X ⟶d Y) (i : ℤ) {x : X} (h : X.d x = 0) :
    f.H i (X.cls i x) = Y.cls i (f.f x) := by
  rw [X.cls_of i h, H_mkH, Y.cls_of i (f.cycle h)]
  exact congrArg _ (Subtype.ext (f.p_f i x).symm)

@[simp] theorem comp_H (g : Y ⟶d Z) (f : X ⟶d Y) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  ext a; obtain ⟨x, rfl⟩ := X.mkH_surjective i a; rfl

@[simp] theorem zero_H (i : ℤ) : (0 : X ⟶d Y).H i = 0 := by
  ext a
  obtain ⟨x, -, h, rfl⟩ := X.exists_cls a
  rw [H_cls _ _ h]; simp

end Hom

@[simp] theorem id_H (X : DC R) (i : ℤ) : X.id.H i = .id := by
  ext a; obtain ⟨x, rfl⟩ := X.mkH_surjective i a; rfl

@[simp] theorem Hom.inv_H_H (f : X ⟶d Y) (h : Bijective f.f) (i : ℤ) (a : X.H i) :
    (f.inv h).H i (f.H i a) = a := by rw [← LinearMap.comp_apply, ← comp_H]; simp

@[simp] theorem Hom.H_inv_H (f : X ⟶d Y) (h : Bijective f.f) (i : ℤ) (a : Y.H i) :
    f.H i ((f.inv h).H i a) = a := by rw [← LinearMap.comp_apply, ← comp_H]; simp

/-- Quasi-isomorphism. -/
def Hom.Quasi (f : X ⟶d Y) : Prop := ∀ i, Bijective (f.H i)

theorem Hom.quasi_of_bijective (f : X ⟶d Y) (h : Bijective f.f) : f.Quasi :=
  fun i ↦ ⟨LeftInverse.injective (f.inv_H_H h i), RightInverse.surjective (f.H_inv_H h i)⟩

theorem Hom.Quasi.comp {f : X ⟶d Y} {g : Y ⟶d Z} (hg : g.Quasi) (hf : f.Quasi) :
    (g.comp f).Quasi := by
  intro i; rw [Hom.comp_H]; exact (hg i).comp (hf i)

/-- Vanishing in degree i. -/
abbrev Van (X : DC R) (i : ℤ) : Prop := Subsingleton (X.H i)

theorem van_iff (X : DC R) (i : ℤ) :
    X.Van i ↔ ∀ x, X.p i x = x → X.d x = 0 → ∃ y, X.d y = x := by
  constructor
  · intro hv x hp hx; exact (X.cls_eq_zero hp hx).mp (hv.elim _ _)
  · intro h
    suffices ∀ a : X.H i, a = 0 from ⟨fun a b ↦ (this a).trans (this b).symm⟩
    intro a; obtain ⟨x, hp, hx, rfl⟩ := X.exists_cls a
    exact (X.cls_eq_zero hp hx).mpr (h x hp hx)

theorem van_of (X : DC R) (i : ℤ) (h : ∀ x, X.p i x = 0) : X.Van i := by
  rw [van_iff]
  intro x hp _
  exact ⟨0, by rw [map_zero, ← hp, h]⟩

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Products and zero padding
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

variable {ι : Type}

def piData (X : ι → DC R) : DCData (Ob.of R (∀ h, X h)) where
  d := LinearMap.pi fun h ↦ (X h).d.comp (LinearMap.proj h)
  p i := LinearMap.pi fun h ↦ ((X h).p i).comp (LinearMap.proj h)
  dd x := funext fun h ↦ (X h).dd _
  pp i j x := by
    split_ifs with e <;> funext h
    · subst j; exact (X h).pp_self _ _
    · simpa only [ite_eq_right e] using! (X h).pp i j (x h)
  dp i x := funext fun h ↦ (X h).dp _ _

/-- Product of complexes. -/
abbrev pi (X : ι → DC R) : DC R := ⟨_, piData X⟩

@[simp] theorem pi_d (X : ι → DC R) (x : pi X) (h : ι) :
    (pi X).d x h = (X h).d (x h) := rfl

@[simp] theorem pi_p (X : ι → DC R) (i : ℤ) (x : pi X) (h : ι) :
    (pi X).p i x h = (X h).p i (x h) := rfl

def eval (X : ι → DC R) (i : ι) : pi X ⟶d X i :=
  ⟨.proj i, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem eval_f (X : ι → DC R) (i : ι) (x : pi X) :
    (eval X i).f x = x i := rfl

def piLift {Y : DC R} {X : ι → DC R} (f : ∀ i, Y ⟶d X i) :
    Y ⟶d pi X :=
  ⟨.pi (fun i ↦ (f i).f), fun _ ↦ funext fun i ↦ (f i).d_f _,
    fun _ _ ↦ funext fun i ↦ (f i).p_f _ _⟩

@[simp] theorem piLift_f {Y : DC R} {X : ι → DC R} (f : ∀ i, Y ⟶d X i)
    (x : Y) (i) : (piLift f).f x i = (f i).f x := rfl

variable {p q : Prop}

/-- Partial family extended by zero. -/
abbrev pad (X : p → DC R) : DC R := pi (fun h : PLift p ↦ X h.down)

def padEval (X : p → DC R) (h : p) : pad X ⟶d X h := eval _ ⟨h⟩

def padIn (X : p → DC R) (h : p) : X h ⟶d pad X := piLift (fun _ ↦ (X h).id)

theorem subsingleton_pad (X : p → DC R) (h : ¬p) : Subsingleton (pad X) :=
  ⟨fun _ _ ↦ funext fun k ↦ (h k.down).elim⟩

@[simp] theorem padEval_f (X : p → DC R) (h : p) (x : pad X) :
    (padEval X h).f x = x ⟨h⟩ := rfl

@[simp] theorem padIn_f (X : p → DC R) (h : p) (x : X h) (k : PLift p) :
    (padIn X h).f x k = x := rfl

theorem padEval_bijective (X : p → DC R) (h : p) : Bijective (padEval X h).f :=
  ⟨fun _ _ e ↦ funext fun _ ↦ e, fun y ↦ ⟨_, show (padEval X h).f (fun _ ↦ y) = _ from rfl⟩⟩

open Classical in
def padMap (X : p → DC R) (Y : q → DC R) (f : ∀ h k, X h ⟶d Y k) :
    pad X ⟶d pad Y :=
  if h : p then (piLift fun k : PLift q ↦ (f h k.down).comp (padEval X h))
  else 0

theorem padMap_f {X : p → DC R} {Y : q → DC R} (f : ∀ h k, X h ⟶d Y k)
    (h : p) (k : q) (x : pad X) :
    (padMap X Y f).f x ⟨k⟩ = (f h k).f (x ⟨h⟩) := by simp [padMap, h]

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

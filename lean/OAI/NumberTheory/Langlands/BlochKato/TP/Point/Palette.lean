module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import Mathlib.Algebra.Module.PUnit
import Mathlib.Basic.ENNReal.Operations

/-!
# Palette for the small abelian category

Preparations for `Point.Ac`. A small universe containing a designated
type and closed under products, subtypes and quotients. Inside this
palette of types we shall have a linear abelian category of
finite-length Stone objects.

`Action` describes extra (commutative) scalars commuting with
the point-action. Operations: binary product, zero, subtype, quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

namespace ac

/-! Type codes. -/

inductive Shape
  | var
  | unit
  | prod (a b : Shape)
  | sub (a : Shape)
  | quot (a : Shape)

/-- Decode a shape into labels and types indexed by labels. -/
abbrev Shape.eval (V : Type) : Shape → ((D : Type) × (D → Type)) :=
  Shape.rec
    ⟨Unit, fun _ => V⟩
    ⟨Unit, fun _ => Unit⟩
    (fun _ _ a b => ⟨a.1 × b.1, fun l => a.2 l.1 × b.2 l.2⟩)
    (fun _ a => ⟨(l : a.1) × (a.2 l → Prop), fun l => Subtype l.2⟩)
    (fun _ a => ⟨(l : a.1) × Setoid (a.2 l), fun l => Quotient l.2⟩)

/-- Type code built over the variable `V`. -/
structure Ty (V : Type) where
  shape : Shape
  label : (shape.eval V).1

namespace Ty

variable {V : Type}

abbrev type (t : Ty V) : Type := (t.shape.eval V).2 t.label

abbrev var (V : Type) : Ty V := ⟨.var, ()⟩

abbrev unit (V : Type) : Ty V := ⟨.unit, ()⟩

abbrev prod (t s : Ty V) : Ty V := ⟨.prod t.shape s.shape, (t.label, s.label)⟩

abbrev sub (t : Ty V) (P : t.type → Prop) : Ty V := ⟨.sub t.shape, ⟨t.label, P⟩⟩

abbrev quot (t : Ty V) (p : Setoid t.type) : Ty V := ⟨.quot t.shape, ⟨t.label, p⟩⟩

end Ty

/-! Additional scalars. -/

section

variable (k R X Y Z : Type) [CommRing k] [Ring R]
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R X] [Module R Y] [Module R Z]

structure Action where
  act : k → X →ₗ[R] X
  add : ∀ c d x, act (c + d) x = act c x + act d x
  mul : ∀ c d x, act (c * d) x = act c (act d x)
  one : ∀ x, act 1 x = x

namespace Action

variable {k R X Y Z}

instance : CoeFun (Action k R X) (fun _ => k → X →ₗ[R] X) := ⟨Action.act⟩

variable (a : Action k R X) (b : Action k R Y) (d : Action k R Z)

/-- Intertwining maps form a subgroup. -/
def hom : AddSubgroup (X →ₗ[R] Y) where
  carrier := {f | ∀ c x, f (a c x) = b c (f x)}
  zero_mem' c _ := (map_zero (b c)).symm
  add_mem' := by
    intro f g hf hg c x
    rw [LinearMap.add_apply, hf c x, hg c x, LinearMap.add_apply, map_add]
  neg_mem' := by
    intro f hf c x
    rw [LinearMap.neg_apply, hf c x, LinearMap.neg_apply, map_neg]

theorem id_mem : LinearMap.id ∈ a.hom a :=
  fun _ _ => rfl

theorem comp_mem {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z}
    (hf : f ∈ a.hom b) (hg : g ∈ b.hom d) :
    g.comp f ∈ a.hom d := by
  intro c x
  rw [LinearMap.comp_apply, hf c x, hg c (f x), LinearMap.comp_apply]

theorem act_mem (c : k) : a c ∈ a.hom a := by
  intro d x
  rw [← a.mul, ← a.mul, mul_comm]

theorem inverse {f : X →ₗ[R] Y} (hf : f ∈ a.hom b) (hb : Function.Bijective f) :
    ∃ g ∈ b.hom a, (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  let e := LinearEquiv.ofBijective f hb
  refine ⟨e.symm.toLinearMap, ?_, e.symm_apply_apply, e.apply_symm_apply⟩
  intro c y
  obtain ⟨x, rfl⟩ := hb.2 y
  rw [← hf c x]
  change e.symm (e _) = a c (e.symm (e _))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable (k R X) in
/-- The usual source of actions. -/
def ofSMul [Module k X] [SMulCommClass k R X] : Action k R X where
  act c :=
    { toFun := (c • ·)
      map_add' := smul_add c
      map_smul' := smul_comm c }
  add := add_smul
  mul := mul_smul
  one := one_smul k

/-- Action on product. -/
def prod : Action k R (X × Y) where
  act c := (a c).prodMap (b c)
  add c d x := Prod.ext (a.add c d x.1) (b.add c d x.2)
  mul c d x := Prod.ext (a.mul c d x.1) (b.mul c d x.2)
  one x := Prod.ext (a.one x.1) (b.one x.2)

theorem fst_mem : LinearMap.fst R X Y ∈ (a.prod b).hom a := fun _ _ => rfl

theorem snd_mem : LinearMap.snd R X Y ∈ (a.prod b).hom b := fun _ _ => rfl

theorem inl_mem : LinearMap.inl R X Y ∈ a.hom (a.prod b) :=
  fun c _ => Prod.ext rfl (map_zero (b c)).symm

theorem inr_mem : LinearMap.inr R X Y ∈ b.hom (a.prod b) :=
  fun c _ => Prod.ext (map_zero (a c)).symm rfl

/-- Stable submodule. -/
def Holds (A : Submodule R X) : Prop := ∀ (c : k) ⦃x⦄, x ∈ A → a c x ∈ A

theorem ker {f : X →ₗ[R] Y} (hf : f ∈ a.hom b) : a.Holds f.ker := by
  intro c x hx
  rw [LinearMap.mem_ker] at *
  rw [hf c x, hx, map_zero]

theorem range {f : X →ₗ[R] Y} (hf : f ∈ a.hom b) : b.Holds f.range := by
  rintro c _ ⟨x, rfl⟩
  exact ⟨_, hf c x⟩

variable (A : Submodule R X)

/-- Action on submodule. -/
def sub (h : a.Holds A) : Action k R A where
  act c := (a c).restrict (h c)
  add c d x := Subtype.ext (a.add c d x)
  mul c d x := Subtype.ext (a.mul c d x)
  one x := Subtype.ext (a.one x)

theorem subtype_mem (h : a.Holds A) : A.subtype ∈ (a.sub A h).hom a :=
  fun _ _ => rfl

/-- Action on quotient. -/
def quot (h : a.Holds A) : Action k R (X ⧸ A) where
  act c := A.mapQ A (a c) (h c)
  add := by
    rintro c d ⟨x⟩
    exact congrArg A.mkQ (a.add c d x)
  mul := by
    rintro c d ⟨x⟩
    exact congrArg A.mkQ (a.mul c d x)
  one := by
    rintro ⟨x⟩
    exact congrArg A.mkQ (a.one x)

theorem mkQ_mem (h : a.Holds A) : A.mkQ ∈ a.hom (a.quot A h) :=
  fun _ _ => rfl

end Action

end

/-! Objects in the palette. -/

variable (E : Point) (k V : Type) [CommRing k]

structure Obj where
  ty : Ty V
  [group : AddCommGroup ty.type]
  [mod : Module E.R ty.type]
  act₀ : Action k E.R ty.type
  stone₀ : E.Stone ty.type
  fin₀ : E.length ty.type ≠ ⊤

namespace Obj

variable {E k V} (X Y : Obj E k V)

def type : Type := X.ty.type

instance : AddCommGroup X.type := X.group

instance : Module E.R X.type := X.mod

def action : Action k E.R X.type := X.act₀

theorem stone : E.Stone X.type := X.stone₀

theorem fin : E.length X.type ≠ ⊤ := X.fin₀

variable (E k V) in
def zero : Obj E k V :=
  @Obj.mk _ _ _ _ (.unit V) (inferInstance : AddCommGroup Unit)
    (inferInstance : Module E.R Unit)
    (.ofSMul k E.R Unit)
    (show E.Stone Unit from Stone.subsingleton)
    (show E.length Unit ≠ ⊤ from (E.length_subsingleton _).trans_ne bot_ne_top)

def prod : Obj E k V :=
  @Obj.mk _ _ _ _ (X.ty.prod Y.ty) (inferInstance : AddCommGroup (X.type × Y.type))
    (inferInstance : Module E.R (X.type × Y.type))
    (show Action k E.R (X.type × Y.type) from X.action.prod Y.action)
    (show E.Stone (X.type × Y.type) from X.stone.prod Y.stone) (by
      change E.length (X.type × Y.type) ≠ ⊤
      rw [E.length_prod]
      exact ENNReal.add_ne_top.mpr ⟨X.fin, Y.fin⟩)

variable (A : Submodule E.R X.type)

def sub (ha : X.action.Holds A) (hc : E.Compact (A : Set X.type)) : Obj E k V :=
  @Obj.mk _ _ _ _ (X.ty.sub (fun x : X.type => x ∈ A))
    (inferInstance : AddCommGroup A) (inferInstance : Module E.R A)
    (show Action k E.R A from X.action.sub A ha)
    (show E.Stone A from X.stone.submodule hc)
    (show E.length A ≠ ⊤ from ne_top_of_le_ne_top X.fin (E.length_submodule_le A))

def quot (ha : X.action.Holds A) (hc : E.Compact (A : Set X.type)) : Obj E k V :=
  @Obj.mk _ _ _ _ (X.ty.quot A.quotientRel)
    (inferInstance : AddCommGroup (X.type ⧸ A)) (inferInstance : Module E.R (X.type ⧸ A))
    (show Action k E.R (X.type ⧸ A) from X.action.quot A ha)
    (show E.Stone (X.type ⧸ A) from X.stone.module_quotient hc)
    (show E.length (X.type ⧸ A) ≠ ⊤ from ne_top_of_le_ne_top X.fin (E.length_quotient_le A))

end Obj
end ac

end OAI.NumberTheory.Langlands.BlochKato.TP.Point

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Palette
public import OAI.NumberTheory.Langlands.AbelLength
import Mathlib.Basic.ENNReal.Real

/-!
# The measured abelian category of finite-length Stone modules

Adapter to the Abel API. Over a concrete
point, and with additional scalars. Useful to apply e.g. P2 abstract
results to ordinary modules.

## Use

* `E.ac k V : Ac`. `[CommRing k]`. Palette of types generated
  by `V`, e.g. subtypes of `V`. (See Palette.)
* Each object carries modules over `E.R` and `k`, commuting.
  Morphisms are all functions linear for both. Concrete elements
  `El`; `bip` by `Prod`.
* `El` is **semireducible**. To reason concretely about elements,
  use explicit type ascriptions on terms; to cross the abstraction
  boundary use `change`.
* API in namespace `Point.ac`. `pack` builds an object from type code
  and structure; `packSub` from a Stone finite-length submodule of
  `V` stable under extra scalars.
* The extra scalars are accessible via `action X c x` and
  `scalar c X : Mor X X`.
* `morMk X Y` builds morphisms. `linear` forgets to linear maps,
  `intertwine` for intertwining.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable (E : Point) (k V : Type) [CommRing k]

namespace ac.Obj

variable {E k V} {X Y : Obj E k V}

abbrev Hom (X Y : Obj E k V) : Type :=
  X.action.hom Y.action

theorem hom_ext {f g : Hom X Y} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (LinearMap.ext h)

def fst : Hom (X.prod Y) X :=
  show ↥((X.action.prod Y.action).hom X.action) from ⟨_, X.action.fst_mem Y.action⟩

def snd : Hom (X.prod Y) Y :=
  show ↥((X.action.prod Y.action).hom Y.action) from ⟨_, X.action.snd_mem Y.action⟩

def inl : Hom X (X.prod Y) :=
  show ↥(X.action.hom (X.action.prod Y.action)) from ⟨_, X.action.inl_mem Y.action⟩

def inr : Hom Y (X.prod Y) :=
  show ↥(Y.action.hom (X.action.prod Y.action)) from ⟨_, X.action.inr_mem Y.action⟩

end ac.Obj

open ac

/-- Finite-length Stone modules with commuting action of `k`. -/
def ac : Ac where
  Carrier := Obj E k V
  Hom := Obj.Hom
  id X := ⟨_, X.action.id_mem⟩
  seq := fun {X Y Z} f g =>
    ⟨_, X.action.comp_mem Y.action Z.action f.property g.property⟩
  id_seq _ := Obj.hom_ext fun _ => rfl
  seq_id _ := Obj.hom_ext fun _ => rfl
  seq_assoc _ _ _ := Obj.hom_ext fun _ => rfl
  add_seq _ _ g := Obj.hom_ext fun _ => map_add g.val _ _
  seq_add _ _ _ := Obj.hom_ext fun _ => rfl
  zero := Obj.zero E k V
  id_zero := Obj.hom_ext fun _ => rfl
  plus := Obj.prod
  fst := Obj.fst
  snd := Obj.snd
  inl := Obj.inl
  inr := Obj.inr
  inl_fst _ _ := Obj.hom_ext fun _ => rfl
  inl_snd _ _ := Obj.hom_ext fun _ => rfl
  inr_fst _ _ := Obj.hom_ext fun _ => rfl
  inr_snd _ _ := Obj.hom_ext fun _ => rfl
  total X Y := Obj.hom_ext fun p =>
    let q : X.type × Y.type := p
    show ((q.1, 0) + (0, q.2)) = q from Prod.ext (add_zero _) (zero_add _)

namespace ac

variable {E k V}

/-- Unwrap an object, for the model construction. -/
def unwrap (X : E.ac k V) : Obj E k V := X

/-- Unwrap a morphism. -/
def morph {X Y : E.ac k V} (f : Mor X Y) : (unwrap X).Hom (unwrap Y) := f

variable (E k V) in
def model : ModelA (E.ac k V) where
  El X := (unwrap X).type
  act f := (morph f).val.toAddMonoidHom
  act_aid _ := rfl
  act_seq _ _ _ := rfl
  act_add _ _ _ := rfl

namespace Obj

variable {X Y : Obj E k V}

private theorem hasKer (f : X.Hom Y) :
    ∃ (K : Obj E k V) (i : K.Hom X), Function.Injective i.val ∧
      ∀ x, f.val x = 0 ↔ ∃ y, i.val y = x := by
  have hk := X.action.ker Y.action f.property
  have hc := X.stone.ker Y.stone f.val
  refine ⟨X.sub _ hk hc, ⟨_, X.action.subtype_mem _ hk⟩, ?_, ?_⟩
  · exact (Subtype.val_injective (p := fun x => x ∈ f.val.ker))
  · intro x
    change f.val x = 0 ↔ ∃ y : f.val.ker, y.val = x
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

private theorem hasCoker (f : X.Hom Y) :
    ∃ (Q : Obj E k V) (p : Y.Hom Q), Function.Surjective p.val ∧
      ∀ y, p.val y = 0 ↔ ∃ x, f.val x = y := by
  have hk := X.action.range Y.action f.property
  have hc := X.stone.linear_range f.val
  refine ⟨Y.quot _ hk hc, ⟨_, Y.action.mkQ_mem _ hk⟩, ?_, ?_⟩
  · exact f.val.range.mkQ_surjective
  · exact fun _ => Submodule.Quotient.mk_eq_zero f.val.range

end Obj

variable {X Y Z : E.ac k V}

theorem mor_ext {f g : Mor X Y} (h : ∀ x, (morph f).val x = (morph g).val x) : f = g :=
  show morph f = morph g from Obj.hom_ext h

theorem good : (model E k V).Good :=
  {
    faithful := fun _ _ h => mor_ext h
    hasKer := fun f => Obj.hasKer (morph f)
    hasCoker := fun f => Obj.hasCoker (morph f)
    reflects := by
      intro X Y f hf
      obtain ⟨g, hg, hl, hr⟩ := (unwrap X).action.inverse (unwrap Y).action (morph f).property hf
      exact ⟨(⟨g, hg⟩ : (unwrap Y).Hom (unwrap X)), mor_ext hl, mor_ext hr⟩
  }

instance : Abel (E.ac k V) where
  model := model E k V
  good := good

instance : Module E.R (El X) :=
  inferInstanceAs (Module E.R (unwrap X).type)

def action (X : E.ac k V) : Action k E.R (El X) :=
  (unwrap X).action

theorem stone (X : E.ac k V) : E.Stone (El X) := (unwrap X).stone

theorem fin (X : E.ac k V) : E.length (El X) ≠ ⊤ := (unwrap X).fin

/-- Underlying linear map. -/
def linear (f : Mor X Y) : El X →ₗ[E.R] El Y :=
  (morph f).val

@[simp] theorem linear_apply (f : Mor X Y) (x : El X) : linear f x = f x := rfl

theorem intertwine (f : Mor X Y) (c : k) (x : El X) :
    f (action X c x) = action Y c (f x) :=
  (morph f).property c x

/-- Underlying linear map respects scalars. -/
theorem linear_map_smul (f : Mor X Y) (r : E.R) (x : El X) : f (r • x) = r • f x :=
  (linear f).map_smul r x

section

variable (X Y) (f : El X →ₗ[E.R] El Y)
  (h : ∀ c x, f (action X c x) = action Y c (f x))

/-- Construct a morphism from a linear map commuting with extra scalars. -/
def morMk (h : ∀ c x, f (action X c x) = action Y c (f x)) : Mor X Y :=
  (⟨f, h⟩ : (unwrap X).Hom (unwrap Y))

theorem morMk_apply (x : El X) : morMk X Y f h x = f x := rfl

theorem linear_morMk : linear (morMk X Y f h) = f := rfl

end

def scalar (c : k) (X : E.ac k V) : Mor X X :=
  morMk X X (action X c) ((action X).act_mem c)

theorem scalar_apply (c : k) (x : El X) : scalar c X x = action X c x := rfl

theorem scalar_add (c d : k) (X : E.ac k V) :
    scalar (c + d) X = scalar c X + scalar d X :=
  Mor.ext (fun x => (action X).add c d x)

theorem scalar_mul (c d : k) (X : E.ac k V) :
    scalar (c * d) X = scalar c X ≫ₐ scalar d X := by
  rw [mul_comm]
  exact Mor.ext (fun x => (action X).mul d c x)

theorem scalar_one (X : E.ac k V) : scalar 1 X = aid X :=
  Mor.ext (fun x => (action X).one x)

theorem scalar_natural (c : k) (f : Mor X Y) :
    scalar c X ≫ₐ f = f ≫ₐ scalar c Y :=
  Mor.ext (fun x => intertwine f c x)

theorem length_zero : E.length (El (0 : E.ac k V)) = 0 :=
  E.length_subsingleton Unit

theorem length_add {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    (E.length (El Y)).toReal = (E.length (El X)).toReal + (E.length (El Z)).toReal := by
  have he : (linear f).range = (linear g).ker := Submodule.ext fun y => (h.exact y).symm
  rw [E.length_exact (linear f) (linear g) h.monic he h.epic,
    ENNReal.toReal_add (fin X) (fin Z)]

theorem faithful (X : E.ac k V) (h : (E.length (El X)).toReal = 0) : aid X = 0 := by
  have : Subsingleton (El X) :=
    (stone X).subsingleton_of_length_eq_zero
      (((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (fin X))
  exact Mor.ext (fun _ => Subsingleton.elim _ _)

instance : Measured (E.ac k V) where
  len := {
    toFun := fun X => (E.length (El X)).toReal
    zero := by rw [length_zero, ENNReal.toReal_zero]
    add := length_add
    nonneg := fun _ => ENNReal.toReal_nonneg
  }
  faithful := faithful

theorem len_eq (X : E.ac k V) :
    len (E.ac k V) X = (E.length (El X)).toReal := rfl

theorem len_sb (S : Sb X) :
    (len (E.ac k V)).sb S = (E.h {x : El X | x ∈ S} {0}).toReal := by
  let f := linear S.incl
  have he : {x : El X | x ∈ S} = (f.range : Set (El X)) := Set.ext fun _ => Sb.mem_iff
  rw [he, ← E.length_submodule, E.length_range_of_injective f S.incl_monic]
  rfl

theorem len_rk (f : Mor X Y) :
    (len (E.ac k V)).rk f = (E.length (linear f).range).toReal := by
  rw [E.length_submodule]
  exact len_sb f.range

/-- Binary pairing computes up to the additive identities. -/
theorem pair_eq (x : El X) (y : El Y) :
    bip.pair x y = ((x, y) : El (bip X Y)) :=
  show ((x, 0) + (0, y) : El X × El Y) = (x, y) from Prod.ext (add_zero _) (zero_add _)

/-- Construct an object from a module whose type is coded by `t`.
For general `t`, may need explicit structure arguments
since typeclass search won't see the module. -/
def pack (t : Ty V) [AddCommGroup t.type] [Module E.R t.type]
    (a : Action k E.R t.type) (s : E.Stone t.type) (h : E.length t.type ≠ ⊤) :
    E.ac k V :=
  Obj.mk t a s h

section

variable [AddCommGroup V] [Module E.R V]

/-- Package a submodule of the ambient, with extra scalars
acting on the submodule. -/
def packAct (A : Submodule E.R V) (a : Action k E.R A)
    (s : E.Stone A) (h : E.length A ≠ ⊤) :
    E.ac k V :=
  @pack _ _ _ _ ((Ty.var V).sub (· ∈ A)) (inferInstance : AddCommGroup A)
    (inferInstance : Module E.R A) a s h

variable (k) [Module k V] [SMulCommClass k E.R V]

/-- Package a submodule of the ambient, inheriting the extra scalars. -/
def packSub (A : Submodule E.R V) (ha : ∀ (c : k) ⦃x⦄, x ∈ A → c • x ∈ A)
    (s : E.Stone A) (h : E.length A ≠ ⊤) :
    E.ac k V :=
  packAct A ((Action.ofSMul k E.R V).sub A ha) s h

theorem packSub_len (A : Submodule E.R V) (ha s h) :
    len (E.ac k V) (packSub k A ha s h) = (E.length A).toReal := rfl

/-- On a packed submodule, the scalar endomorphism computes
definitionally on underlying values. -/
theorem packSub_scalar (A : Submodule E.R V) (ha s h) (c : k) (x : A) :
    A.subtype (scalar c (packSub k A ha s h) x) = c • (x : V) := rfl

/-- Example constructing morphisms between packed submodules. -/
def packSub_map (A B : Submodule E.R V) (ha sa fa hb sb fb)
    (f : A →ₗ[E.R] B)
    (hf : ∀ (c : k) (x y : A), (y : V) = c • (x : V) → (f y : V) = c • (f x : V)) :
    Mor (packSub k A ha sa fa) (packSub k B hb sb fb) :=
  morMk _ _ f fun c x => show (_ : B) = _ from Subtype.ext (hf c x _ rfl)

end

end ac

end OAI.NumberTheory.Langlands.BlochKato.TP.Point

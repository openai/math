module

public import Mathlib.Order.Filter.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Germs for a varying family of modules

Use one fixed scalar ring; keep it in the type to make scalar actions
unambiguous (here we don't need an action of varying scalars).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter

variable {J : Type} (O : Type) [CommRing O] (F : Filter J)
  (X : J → Type) [∀ j, AddCommGroup (X j)] [∀ j, Module O (X j)]

structure Model where
  V : Type
  [add : AddCommGroup V]
  [mod : Module O V]
  proj : (∀ j, X j) →ₗ[O] V
  surj : Function.Surjective proj
  eq (x y) : proj x = proj y ↔ ∀ᶠ j in F, x j = y j

attribute [instance] Model.add Model.mod

opaque model : Model O F X := by
  let S : Submodule O (∀ j, X j) :=
    { carrier := {x | ∀ᶠ j in F, x j = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := fun hx hy => (hx.and hy).mono fun _ h =>
        add_eq_zero_iff_eq_neg.mpr (by rw [h.1, h.2, neg_zero])
      smul_mem' := fun c _ hx => hx.mono fun _ h => smul_eq_zero_of_right c h }
  refine { V := (∀ j, X j) ⧸ S
           proj := S.mkQ
           surj := S.mkQ_surjective
           eq := fun x y => ?_ }
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact eventually_congr (Eventually.of_forall fun _ => sub_eq_zero)

abbrev G := (model O F X).V

variable {X}

def cls : (∀ j, X j) →ₗ[O] G O F X := (model O F X).proj

theorem cls_surj : Function.Surjective (cls O F (X := X)) :=
  (model O F X).surj

theorem cls_eq {x y : ∀ j, X j} : cls O F x = cls O F y ↔ ∀ᶠ j in F, x j = y j :=
  (model O F X).eq x y

@[elab_as_elim]
theorem cls_ind {motive : G O F X → Prop} (h : ∀ x, motive (cls O F x)) (v) :
    motive v := by
  obtain ⟨x, rfl⟩ := cls_surj O F v
  exact h x

variable {O F}

/-- Representative via choice. -/
def repr (v : G O F X) : ∀ j, X j := (cls_surj O F v).choose

theorem repr_spec (v : G O F X) : cls O F (repr v) = v := (cls_surj O F v).choose_spec

variable {S : Type} [CommRing S] {σ : O →+* S}
  {Y : Type} [AddCommGroup Y] [Module S Y]

def descend (f : (∀ j, X j) →ₛₗ[σ] Y)
    (congr : ∀ {x y}, (∀ᶠ j in F, x j = y j) → f x = f y) :
    G O F X →ₛₗ[σ] Y where
  toFun v := f (repr v)
  map_add' v w := by
    rw [← map_add]
    exact congr ((cls_eq O F).mp (by rw [repr_spec, map_add, repr_spec, repr_spec]))
  map_smul' c v := by
    rw [← f.map_smulₛₗ]
    exact congr ((cls_eq O F).mp (by rw [repr_spec, map_smul, repr_spec]))

theorem descend_cls (f : (∀ j, X j) →ₛₗ[σ] Y) (congr) (x) :
    descend (F := F) f congr (cls O F x) = f x :=
  congr ((cls_eq O F).mp (repr_spec _))

end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Taking germs of operators
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter

namespace Ultra

variable {J O S : Type} [CommRing O] [CommRing S] (F : Filter J) {σ : O →+* S}
  {X Y : J → Type} [∀ j, AddCommGroup (X j)] [∀ j, Module O (X j)]
  [∀ j, AddCommGroup (Y j)] [∀ j, Module S (Y j)]

/-- Apply a family of operators. -/
def lift₁ (f : ∀ j, X j →ₛₗ[σ] Y j) : G O F X →ₛₗ[σ] G S F Y :=
  descend ((cls S F).comp
    { toFun x j := f j (x j)
      map_add' x y := funext fun j => map_add (f j) (x j) (y j)
      map_smul' c x := funext fun j => (f j).map_smulₛₗ c (x j) })
    (fun h => (cls_eq S F).mpr (h.mono fun j hj => congrArg (f j) hj))

theorem lift₁_cls (f : ∀ j, X j →ₛₗ[σ] Y j) (x) :
    lift₁ F f (cls O F x) = cls S F (fun j => f j (x j)) := by
  rw [lift₁, descend_cls]
  rfl

/-- Application by a germ of operators. -/
def arrow :
    G S F (fun j => X j →ₛₗ[σ] Y j) →ₗ[S] (G O F X →ₛₗ[σ] G S F Y) :=
  descend
    { toFun := lift₁ F
      map_add' f g := by
        ext v
        obtain ⟨x, rfl⟩ := cls_surj O F v
        rw [LinearMap.add_apply, lift₁_cls, lift₁_cls, lift₁_cls, ← map_add]
        rfl
      map_smul' c f := by
        ext v
        obtain ⟨x, rfl⟩ := cls_surj O F v
        rw [LinearMap.smul_apply, lift₁_cls, lift₁_cls, ← map_smul]
        rfl }
    (by
      intro f g h
      change lift₁ F f = lift₁ F g
      ext v
      obtain ⟨x, rfl⟩ := cls_surj O F v
      rw [lift₁_cls, lift₁_cls]
      exact (cls_eq S F).mpr (h.mono fun j hj => congrArg (· (x j)) hj))

theorem arrow_cls (f : ∀ j, X j →ₛₗ[σ] Y j) :
    arrow F (cls S F f) = lift₁ F f := by
  rw [arrow, descend_cls]
  rfl

variable {Z : J → Type} [∀ j, AddCommGroup (Z j)] [∀ j, Module S (Z j)]

def lift₂ (f : ∀ j, X j →ₛₗ[σ] Y j →ₗ[S] Z j) :
    G O F X →ₛₗ[σ] G S F Y →ₗ[S] G S F Z :=
  (arrow F).comp (lift₁ F f)

theorem lift₂_cls (f : ∀ j, X j →ₛₗ[σ] Y j →ₗ[S] Z j) (x y) :
    lift₂ F f (cls O F x) (cls S F y) = cls S F (fun j => f j (x j) (y j)) := by
  rw [lift₂, LinearMap.comp_apply, lift₁_cls, arrow_cls, lift₁_cls]

variable {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module S (W j)]

def lift₃ (f : ∀ j, X j →ₛₗ[σ] Y j →ₗ[S] Z j →ₗ[S] W j) :
    G O F X →ₛₗ[σ] G S F Y →ₗ[S] G S F Z →ₗ[S] G S F W :=
  (LinearMap.llcomp S _ _ _ (arrow F)).comp (lift₂ F f)

theorem lift₃_cls (f : ∀ j, X j →ₛₗ[σ] Y j →ₗ[S] Z j →ₗ[S] W j) (x y z) :
    lift₃ F f (cls O F x) (cls S F y) (cls S F z) =
      cls S F (fun j => f j (x j) (y j) (z j)) := by
  change arrow F (lift₂ F f _ _) _ = _
  rw [lift₂_cls, arrow_cls, lift₁_cls]

end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price

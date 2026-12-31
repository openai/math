module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Color
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Substitutions on labels and colors

Equivariance for labels is expressed using `Label.act` (we do not provide
a new global scalar action instance, as labels already have pointwise
actions via coefficients). For colors we give a global module instance,
assuming stability of the noise.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- A ring with substitutions. -/
class Label.Stage (E : Point) (R : Type) [CommRing R] [Module E.R R] : Prop where
  one : ∀ m : E.M, m • (1 : R) = 1
  mul : ∀ (m : E.M) (x y : R), m • (x*y) = (m • x) * (m • y)

variable (E : Point) {R S : Type} [CommRing R] [CommRing S]
variable [Module E.R R] [Module E.R S] [Label.Stage E R] [Label.Stage E S]

namespace Label

variable {α β γ : Type*}

/-- Ring substitution. -/
@[expose] def subst (R : Type) [CommRing R] [Module E.R R] [Stage E R] (m : E.M) : R →+* R where
  toFun x := m • x
  map_one' := Stage.one m
  map_mul' := Stage.mul m
  map_zero' := smul_zero m
  map_add' := smul_add m

/-- Action on labels, by substitution on the ambient ring. -/
@[expose] def act (m : E.M) (x : Label R α) : Label R α :=
  push (subst E R m) x

@[simp] theorem cell_act (m : E.M) (x : Label R α) (a : α) :
    cell (act E m x) a = m • cell x a :=
  cell_push _ _ _

@[simp] theorem one_act (x : Label R α) : act E 1 x = x :=
  cell_ext fun a => by rw [cell_act, one_smul]

theorem mul_act (m n : E.M) (x : Label R α) :
    act E (m*n) x = act E m (act E n x) :=
  cell_ext fun a => by rw [cell_act, cell_act, cell_act, mul_smul]

theorem act_map (m : E.M) (x : Label R α) (f : α → β) :
    act E m (x.map f) = (act E m x).map f := rfl

theorem act_map₂ (m : E.M) (x : Label R α) (y : Label R β) (f : α → β → γ) :
    act E m (map₂ f x y) = map₂ f (act E m x) (act E m y) := rfl

@[simp] theorem act_const (m : E.M) (a : α) :
    act E m (const R a) = const R a := rfl

theorem act_push (m : E.M) (f : R →+* S) (hf : E.Equivar f) (x : Label R α) :
    act E m (push f x) = push f (act E m x) :=
  cell_ext fun a => by rw [cell_act, cell_push, cell_push, cell_act, hf]

theorem act_zero [Zero α] (m : E.M) :
    act E m (0 : Label R α) = 0 := rfl

theorem act_add [Add α] (m : E.M) (x y : Label R α) :
    act E m (x+y) = act E m x + act E m y := rfl

theorem act_sub [Sub α] (m : E.M) (x y : Label R α) :
    act E m (x-y) = act E m x - act E m y := rfl

theorem smul_lookup (m : E.M) (x : Label R R) :
    m • lookup R x = lookup R ((act E m x).map (m • ·)) :=
  map_lookup (subst E R m) x

theorem smul_lookup_map (m : E.M) (x : Label R α) (f : α → R) :
    m • lookup R (x.map f) = lookup R ((act E m x).map (fun a => m • f a)) :=
  smul_lookup ..

theorem Meas.act {A : Subring R} {x : Label R α} (hx : Meas A x)
    (ha : E.Stable (A : Set R)) (m : E.M) : Meas A (Label.act E m x) := by
  intro i
  rw [cell_act]
  exact ha m (hx _)

/-- For use via `letI`, not globally. -/
abbrev action (R : Type) [CommRing R] [Module E.R R] [Stage E R] (α : Type*) :
    MulAction E.M (Label R α) where
  smul := act E
  one_smul := one_act E
  mul_smul := mul_act E

end Label

/-- Substitution stability of the noise subring. -/
class Color.Safe (E : Point) {R : Type} [CommRing R] [Module E.R R] (Q : Subring R) : Prop where
  stable : E.Stable (Q : Set R)

namespace Color

open Label

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {Q : Subring R} [Safe E Q]

/-- Additive action map, for constructing the module instance. -/
def applySubst (m : E.M) : Color Q G →+ Color Q G :=
  move (subst E R m) (fun _ hx => Safe.stable m hx)

private theorem apply_of (m : E.M) (x : Label R G) :
    applySubst E m (of Q x) = of Q (act E m x) :=
  move_of _ _ x

/-- Internal: action on colors. -/
abbrev actionAux : DistribMulAction E.M (Color Q G) where
  smul m := applySubst E m
  one_smul z := by
    change applySubst E 1 z = z
    obtain ⟨x,rfl⟩ := of_surjective Q z
    rw [apply_of, one_act]
  mul_smul m n z := by
    change applySubst E (m*n) z = applySubst E m (applySubst E n z)
    obtain ⟨x,rfl⟩ := of_surjective Q z
    rw [apply_of, apply_of, apply_of, mul_act]
  smul_zero m := (applySubst E m).map_zero
  smul_add m := (applySubst E m).map_add

instance : Module E.R (Color Q G) :=
  letI : DistribMulAction E.M (Color Q G) := actionAux E
  E.module _

theorem of_act (m : E.M) (x : Label R G) :
    of Q (act E m x) = m • of Q x :=
  (apply_of E m x).symm

theorem equivar_of :
    letI := Label.action E R G
    E.Equivar (of (G := G) Q) :=
  fun m x => of_act E m x

theorem equivar_map (f : G →+ H) : E.Equivar (map Q f) := by
  intro m z
  obtain ⟨x,rfl⟩ := of_surjective Q z
  rw [← of_act, map_of, map_of, ← of_act, act_map]

theorem part_stable {A : Subring R} (ha : E.Stable (A : Set R)) :
    E.Stable (part Q A G : Set (Color Q G)) := by
  intro m z hz
  obtain ⟨x,hx,rfl⟩ := mem_part.mp hz
  exact mem_part.mpr ⟨_,hx.act E ha m, of_act E m x⟩

theorem equivar_move {Q' : Subring S} [Safe E Q']
    (f : R →+* S) (hf : E.Equivar f) (h : Q ≤ Q'.comap f) :
    E.Equivar (move (G := G) f h) := by
  intro m z
  obtain ⟨x,rfl⟩ := of_surjective Q z
  rw [← of_act, move_of, move_of, ← of_act, act_push E _ f hf]

variable (Q)

/-- Linear change of coefficients. -/
@[expose] def mapLinear (f : G →+ H) : Color Q G →ₗ[E.R] Color Q H where
  __ := map Q f
  map_smul' a x := by
    change map Q f (a • x) = a • map Q f x
    induction a using Point.R.induction with
    | gen m => exact equivar_map E f m x
    | zero => rw [zero_smul, map_zero, zero_smul]
    | neg a ih => rw [neg_smul, map_neg, ih, neg_smul]
    | add a b i j => rw [add_smul, map_add, i, j, add_smul]

@[simp] theorem mapLinear_apply (f : G →+ H) (x : Color Q G) :
    mapLinear E Q f x = map Q f x := rfl

end Color

end OAI.NumberTheory.Langlands.BlochKato.TP

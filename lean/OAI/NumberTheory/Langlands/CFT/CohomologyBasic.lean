module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Multiplicative low-degree group cohomology

Concrete cocycles in degrees one and two for class field theory. We use ordinary
(not necessarily normalized) inhomogeneous cocycles. Actions are explicit; the
same coefficient group is often considered with several different actions.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

@[expose] section

/-- A multiplicative group module structure. -/
abbrev Act (G A : Type) [Group G] [CommGroup A] := G →* Monoid.End A

variable {G A : Type} [Group G] [CommGroup A] (ρ : Act G A)

theorem act_one (a : A) : ρ 1 a = a := by rw [map_one]; rfl

theorem act_mul (g h : G) (a : A) : ρ (g * h) a = ρ g (ρ h a) := by rw [map_mul]; rfl

theorem act_inv_act (g : G) (a : A) : ρ g⁻¹ (ρ g a) = a := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : G) (a : A) : ρ g (ρ g⁻¹ a) = a := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_injective (g : G) : Function.Injective (ρ g) :=
  (show Function.LeftInverse (ρ g⁻¹) (ρ g) from act_inv_act ρ g).injective

/-- Crossed homomorphism (1-cocycle). -/
def IsCrossed (x : G → A) : Prop := ∀ g h, x (g * h) = x g * ρ g (x h)

/-- Every crossed homomorphism is principal. -/
def VanH1 : Prop := ∀ x, IsCrossed ρ x → ∃ a, ∀ g, x g = ρ g a / a

/-- 2-cocycle identity. -/
def IsCocycle (z : G → G → A) : Prop :=
  ∀ g h i, z g h * z (g * h) i = ρ g (z h i) * z g (h * i)

/-- Subgroup of 2-cocycles. -/
def Z2 : Subgroup (G → G → A) where
  carrier := {z | IsCocycle ρ z}
  one_mem' := by intro g h i; simp only [Pi.one_apply, map_one]
  mul_mem' := by
    intro x y hx hy g h i
    simp only [Pi.mul_apply, map_mul]
    rw [mul_mul_mul_comm, hx, hy, mul_mul_mul_comm]
  inv_mem' := by
    intro x hx g h i
    simp only [Pi.inv_apply, map_inv, ← mul_inv, hx g h i]

/-- 2-coboundary homomorphism. -/
def delta : (G → A) →* Z2 ρ where
  toFun f := ⟨fun g h => f g * ρ g (f h) / f (g * h), by
    intro g h i
    dsimp only
    rw [act_mul, mul_assoc g, map_div, map_mul]
    calc
      _ = f g * ρ g (f h) * ρ g (ρ h (f i)) / f (g * (h * i)) := by
        rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel]
      _ = _ := by
        rw [mul_comm (f g) (ρ g (f (h * i))), ← mul_div_assoc, ← mul_assoc _ (ρ g (f (h * i)))]
        rw [div_mul_cancel, mul_comm _ (f g), mul_assoc]
    ⟩
  map_one' := by
    apply Subtype.ext
    funext g h
    simp
  map_mul' x y := by
    apply Subtype.ext
    funext g h
    simp only [Pi.mul_apply, map_mul]
    rw [mul_mul_mul_comm, ← div_mul_div_comm]
    rfl

theorem delta_apply (f : G → A) (g h : G) :
    (delta ρ f).val g h = f g * ρ g (f h) / f (g * h) := rfl

variable {G' A' : Type} [Group G'] [CommGroup A'] (ρ' : Act G' A')

/-- Compatibility for the map on cohomology contravariant in the group and
covariant in the coefficients. -/
def Equivariant (f : G' →* G) (i : A →* A') : Prop :=
  ∀ g a, i (ρ (f g) a) = ρ' g (i a)

def zmap (f : G' →* G) (i : A →* A') (he : Equivariant ρ ρ' f i) : Z2 ρ →* Z2 ρ' where
  toFun z := ⟨fun g h => i (z.val (f g) (f h)), by
    intro g h k
    dsimp only
    rw [map_mul f, map_mul f, ← he, ← map_mul, z.property, map_mul]⟩
  map_one' := Subtype.ext <| funext fun _ => funext fun _ => map_one i
  map_mul' _ _ := Subtype.ext <| funext fun _ => funext fun _ => map_mul i _ _

theorem zmap_delta (f : G' →* G) (i : A →* A') (he : Equivariant ρ ρ' f i) (x : G → A) :
    zmap ρ ρ' f i he (delta ρ x) = delta ρ' (fun g => i (x (f g))) := by
  apply Subtype.ext
  funext g h
  change i (x (f g) * ρ (f g) (x (f h)) / x (f g * f h)) = _
  rw [delta_apply, map_div, map_mul, he, ← map_mul f]

end

variable {G A : Type} [Group G] [CommGroup A] (ρ : Act G A)

/-- The second cohomology group, i.e. cocycles modulo coboundaries. -/
def H2 : Type := Z2 ρ ⧸ (delta ρ).range

instance : CommGroup (H2 ρ) := inferInstanceAs (CommGroup (Z2 ρ ⧸ (delta ρ).range))

namespace H2

/-- Cohomology class of a cocycle. -/
def mk : Z2 ρ →* H2 ρ := QuotientGroup.mk' _

theorem mk_surjective : Function.Surjective (mk ρ) := QuotientGroup.mk'_surjective _

theorem mk_eq_one (z : Z2 ρ) : mk ρ z = 1 ↔ ∃ f, delta ρ f = z := QuotientGroup.eq_one_iff z

@[simp] theorem mk_delta (f : G → A) : mk ρ (delta ρ f) = 1 :=
  (mk_eq_one ρ _).2 ⟨f, rfl⟩

/-- Out of `H2` by a homomorphism trivial on coboundaries. -/
def lift {B : Type*} [Group B] (f : Z2 ρ →* B) (hf : ∀ x, f (delta ρ x) = 1) : H2 ρ →* B :=
  QuotientGroup.lift _ f (by rintro _ ⟨x, rfl⟩; exact hf x)

@[simp] theorem lift_mk {B : Type*} [Group B] (f : Z2 ρ →* B) (hf) (z : Z2 ρ) :
    lift ρ f hf (mk ρ z) = f z := by rfl

variable {G' A' : Type} [Group G'] [CommGroup A'] (ρ' : Act G' A')
  (f : G' →* G) (i : A →* A') (he : Equivariant ρ ρ' f i)

/-- Map induced on second cohomology by a compatible pair. -/
def map : H2 ρ →* H2 ρ' :=
  lift ρ ((mk ρ').comp (zmap ρ ρ' f i he)) (by intro x; rw [MonoidHom.comp_apply,
    zmap_delta, mk_delta])

@[simp] theorem map_mk (z : Z2 ρ) :
    map ρ ρ' f i he (mk ρ z) = mk ρ' (zmap ρ ρ' f i he z) := by rfl

theorem map_id (x : H2 ρ) :
    map ρ ρ (.id _) (.id _) (by intro _ _; rfl) x = x := by
  obtain ⟨z, rfl⟩ := mk_surjective ρ x
  rfl

theorem map_comp {G'' A'' : Type} [Group G''] [CommGroup A''] (ρ'' : Act G'' A'')
    (f' : G'' →* G') (i' : A' →* A'') (he' : Equivariant ρ' ρ'' f' i')
    (x : H2 ρ) :
    map ρ' ρ'' f' i' he' (map ρ ρ' f i he x) =
    map ρ ρ'' (f.comp f') (i'.comp i) (by
      intro g a; change i' (i (ρ (f (f' g)) a)) = _; rw [he, he']; rfl) x := by
  obtain ⟨z, rfl⟩ := mk_surjective ρ x
  rfl

end H2

end OAI.NumberTheory.Langlands.CFT

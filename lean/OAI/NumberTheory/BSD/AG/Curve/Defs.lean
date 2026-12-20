module
public import OAI.NumberTheory.BSD.AG.Space.Basic
public import OAI.NumberTheory.RankCircuits.EC.Atlas

/-!
# Curve and additive spaces

* `Smooth E A`: good base for our short curve.
* `Curve E`: the elliptic curve as a space (on good bases; extended
  by zero). See `Curve.CoordAPI` for the weighted model.
* `AddSpace`: additive group structure (including on `Curve E`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {A B : Type} [CommRing A] [CommRing B]
variable {S T : Space} {R : LR}

/-- Additive group structure at local ring points; the group operations
preserve plots. Gives the pointwise group structure on `Hom` into the
space. -/
class AddSpace (T : Space) where
  [group : ∀ R, AddCommGroup (T R)]
  plot_zero : ∀ {A : Type} [CommRing A], T.plot (0 : Family T A)
  plot_add : ∀ {A : Type} [CommRing A] {x y : Family T A},
    T.plot x → T.plot y → T.plot (x+y)
  plot_neg : ∀ {A : Type} [CommRing A] {x : Family T A},
    T.plot x → T.plot (-x)

attribute [implicit_reducible] AddSpace.group
attribute [instance] AddSpace.group

section Add
variable [AddSpace T]

namespace AddSpace

def plots (T : Space) [AddSpace T] (A : Type) [CommRing A] :
    AddSubgroup (Family T A) where
  carrier := {x | T.plot x}
  zero_mem' := plot_zero
  add_mem' := plot_add
  neg_mem' := plot_neg

theorem plot_sub {x y : Family T A} (hx : T.plot x) (hy : T.plot y) :
    T.plot (x-y) := (plots T A).sub_mem hx hy


theorem plot_nsmul {x : Family T A} (hx : T.plot x) (n : ℕ) :
    T.plot (n • x) := (plots T A).nsmul_mem hx n

theorem plot_zsmul {x : Family T A} (hx : T.plot x) (n : ℤ) :
    T.plot (n • x) := (plots T A).zsmul_mem hx n

end AddSpace

namespace Hom

def addSubgroup (S T : Space) [AddSpace T] : AddSubgroup (∀ R, S R → T R) where
  carrier := {f | ∀ {A : Type} [CommRing A] {x : Family S A},
    S.plot x → T.plot (fun R i => f R (x R i))}
  zero_mem' := fun _ => AddSpace.plot_zero
  add_mem' := by
    intro f g hf hg A _ x hx
    exact AddSpace.plot_add (hf hx) (hg hx)
  neg_mem' := by
    intro f hf A _ x hx
    exact AddSpace.plot_neg (hf hx)

def equivAddSubgroup (S T : Space) [AddSpace T] : Hom S T ≃ addSubgroup S T where
  toFun f := ⟨@f.app, @f.plot⟩
  invFun f := {app := f.val _, plot := @f.property}
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Hom S T) := (equivAddSubgroup S T).addCommGroup

@[simp] theorem zero_apply (x : S R) : (0 : Hom S T) x = 0 := rfl

@[simp] theorem add_apply (f g : Hom S T) (x : S R) :
    (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : Hom S T) (x : S R) :
    (-f) x = - f x := rfl


@[simp] theorem sub_apply (f g : Hom S T) (x : S R) :
    (f - g) x = f x - g x := rfl

@[simp] theorem nsmul_apply (n : ℕ) (f : Hom S T) (x : S R) :
    (n • f) x = n • f x := rfl

@[simp] theorem zsmul_apply (n : ℤ) (f : Hom S T) (x : S R) :
    (n • f) x = n • f x := rfl

def evalAdd (x : S R) : Hom S T →+ T R where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evalAdd_apply (x : S R) (f : Hom S T) :
    evalAdd x f = f x := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Hom S T) (x : S R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (evalAdd x) f s

def precompAdd {U : Space} (g : Hom U S) : Hom S T →+ Hom U T where
  toFun f := f.comp g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem precompAdd_apply {U : Space} (g : Hom U S) (f : Hom S T) :
    precompAdd g f = f.comp g := rfl

end Hom

end Add

/-- Good coefficient rings for the elliptic curve model here. -/
class Smooth (E : Geo) (A : Type) [CommRing A] : Prop where
  isUnit : IsUnit (6 * (4*(E.a : A)^3 + 27*(E.b : A)^2))

theorem Smooth.map (E : Geo) [Smooth E A] (f : A →+* B) : Smooth E B :=
  ⟨by simpa [map_ofNat] using (Smooth.isUnit (E := E) (A := A)).map f⟩

instance (E : Geo) (K : Type) [Field K] [CharZero K] : Smooth E K :=
  ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num)
    (by exact_mod_cast E.disc))⟩

namespace Curve

/-- Normalized weighted coordinates at a local ring point. Where
`z` is not a unit we use `-y/x = 1`. -/
structure IsCoord (E : Geo) {R : Type} [CommRing R] (z x y : R) : Prop where
  equation : y^2 = x^3 + E.a*x*z^4 + E.b*z^6
  unit : IsUnit z → z = 1
  nonunit : ¬ IsUnit z → IsUnit x ∧ y = -x
  bad : ¬Smooth E R → z = 0

/-- Three families of scalars admit common frames of weights 1, 2, 3.
Switch to a principal neighborhood in order to have such frames. -/
def Framed (z x y : Family (fun R => R) A) : Prop :=
  ∃ a b c : A, ∀ (R : LR) (i : A →+* R), ∃ u : R, IsUnit u ∧
    i a = u * z R i ∧ i b = u^2 * x R i ∧ i c = u^3 * y R i


/-- The weighted model specification, before asking for a group law. -/
structure CoordSpec (E : Geo) (S : Space) (z x y : Val S) : Prop where
  coord {R : LR} (p : S R) : IsCoord E (z p) (x p) (y p)
  surj {R : LR} {a b c : R} (h : IsCoord E a b c) :
    ∃ p : S R, z p = a ∧ x p = b ∧ y p = c
  inj {R : LR} {p q : S R} : z p = z q → x p = x q → y p = y q → p = q
  plot {A : Type} [CommRing A] (p : Family S A) :
    S.plot p ↔ Around A (fun f =>
      Framed (fun R i => z (p.res f R i))
        (fun R i => x (p.res f R i))
        (fun R i => y (p.res f R i)))

/-- Data of an additive space and three coordinates as raw functions. -/
structure Candidate where
  S : Space
  [group : AddSpace S]
  z : Val S
  x : Val S
  y : Val S

attribute [instance] Candidate.group

structure Valid (E : Geo) (c : Candidate) : Prop extends CoordSpec E c.S c.z c.x c.y where
  zero {R : LR} : c.z (0 : c.S R) = 0 ∧ c.x (0 : c.S R) = 1 ∧ c.y (0 : c.S R) = -1

instance : Nonempty Candidate := by
  let S : Space :=
    { pt := fun _ => PUnit
      plot := fun _ => True
      plot_res := by intros; trivial
      locality := by intros; trivial
      through_point := fun _ =>
        ⟨fun _ _ => (), ⟨trivial, rfl⟩, fun _ _ => rfl⟩ }
  let : AddSpace S :=
    { group := fun _ => inferInstanceAs (AddCommGroup PUnit)
      plot_zero := by intros; trivial
      plot_add := by intros; trivial
      plot_neg := by intros; trivial }
  exact ⟨{ S := S, z := 0, x := 1, y := -1 }⟩

/-- Choose an additive model of the curve, unless there is none.
The fallback allows us to define the spaces and group laws independently
of the proofs for build separation; see `CoordAPI` for the obligation. -/
@[irreducible]
def chosen (E : Geo) : Candidate := Classical.epsilon (Valid E)

end Curve

/-- The elliptic curve. Use on points with `Smooth E R`; over bad
base points the space defaults to a point. -/
def Curve (E : Geo) : Space := (Curve.chosen E).S

namespace Curve

instance (E : Geo) : AddSpace (Curve E) := (chosen E).group

def Z (E : Geo) : Val (Curve E) := (chosen E).z
def X (E : Geo) : Val (Curve E) := (chosen E).x
def Y (E : Geo) : Val (Curve E) := (chosen E).y

/-- Normalized weighted coordinates identify `Curve`. The obligation
is discharged by exhibiting an actual candidate. -/
class CoordAPI : Prop where
  spec (E : Geo) : CoordSpec E (Curve E) (Z E) (X E) (Y E)
  Z_zero (E : Geo) {R : LR} : Z E (0 : Curve E R) = 0
  X_zero (E : Geo) {R : LR} : X E (0 : Curve E R) = 1
  Y_zero (E : Geo) {R : LR} : Y E (0 : Curve E R) = -1

attribute [simp] CoordAPI.Z_zero CoordAPI.X_zero CoordAPI.Y_zero

theorem coordAPI_of_exists (h : ∀ E, ∃ c, Valid E c) : CoordAPI := by
  have hc (E : Geo) : Valid E (chosen E) := by
    unfold chosen
    exact Classical.epsilon_spec (h E)
  exact
    { spec E := (hc E).toCoordSpec
      Z_zero E := (hc E).zero.1
      X_zero E := (hc E).zero.2.1
      Y_zero E := (hc E).zero.2.2 }

variable [CoordAPI] {E : Geo}

theorem coord (p : Curve E R) : IsCoord E (Z E p) (X E p) (Y E p) :=
  (CoordAPI.spec E).coord p

theorem surj {a b c : R} (h : IsCoord E a b c) :
    ∃ p : Curve E R, Z E p = a ∧ X E p = b ∧ Y E p = c :=
  (CoordAPI.spec E).surj h

theorem ext {p q : Curve E R} :
    Z E p = Z E q → X E p = X E q → Y E p = Y E q → p = q :=
  (CoordAPI.spec E).inj

end Curve
end OAI.NumberTheory.BSD.AG

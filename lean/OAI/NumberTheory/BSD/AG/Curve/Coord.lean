module
public import OAI.NumberTheory.BSD.AG.Curve.Defs

/-!
# Weighted coordinates

Constructor `Curve.mk` and representation relation `Curve.HasRep` in
arbitrary frames, with specialization over rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {A B : Type} [CommRing A] [CommRing B] {E : Geo}

/-- Change of weighted coordinates. -/
def Rescale (z x y z' x' y' : A) : Prop :=
  ∃ u : A, IsUnit u ∧ z = u*z' ∧ x = u^2*x' ∧ y = u^3*y'

namespace Rescale

variable {z x y z' x' y' z'' x'' y'' : A}

theorem refl (z x y : A) : Rescale z x y z x y :=
  ⟨1, by simp⟩

theorem trans (h : Rescale z x y z' x' y') (h' : Rescale z' x' y' z'' x'' y'') :
    Rescale z x y z'' x'' y'' := by
  obtain ⟨u, hu, rfl, rfl, rfl⟩ := h
  obtain ⟨v, hv, rfl, rfl, rfl⟩ := h'
  exact ⟨u*v, hu.mul hv, by simp [mul_pow, mul_assoc]⟩

theorem symm (h : Rescale z x y z' x' y') : Rescale z' x' y' z x y := by
  obtain ⟨u, hu, rfl, rfl, rfl⟩ := h
  exact ⟨u⁻¹ʳ, hu.ringInverse, by simp [← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel u hu]⟩

theorem map (h : Rescale z x y z' x' y') (f : A →+* B) :
    Rescale (f z) (f x) (f y) (f z') (f x') (f y') := by
  obtain ⟨u, hu, rfl, rfl, rfl⟩ := h
  exact ⟨f u, hu.map _, by simp⟩

theorem isUnit_z (h : Rescale z x y z' x' y') : IsUnit z ↔ IsUnit z' := by
  obtain ⟨u, hu, rfl, -⟩ := h
  exact hu.mul_left_iff

theorem isUnit_x (h : Rescale z x y z' x' y') : IsUnit x ↔ IsUnit x' := by
  obtain ⟨u, hu, -, rfl, -⟩ := h
  exact (hu.pow _).mul_left_iff

theorem isUnit_y (h : Rescale z x y z' x' y') : IsUnit y ↔ IsUnit y' := by
  obtain ⟨u, hu, -, -, rfl⟩ := h
  exact (hu.pow _).mul_left_iff

theorem z_zero (h : Rescale z x y z' x' y') : z = 0 ↔ z' = 0 := by
  obtain ⟨u, hu, rfl, -⟩ := h
  rw [show u * z' = 0 ↔ u * z' = u * 0 by simp]
  exact ⟨hu.mul_left_cancel, congrArg _⟩

end Rescale

/-- Weighted coordinates at one local ring point in any frame.
The disjointness condition is stated for local rings. -/
structure IsRaw (E : Geo) (z x y : A) : Prop where
  equation : y^2 = x^3 + E.a*x*z^4 + E.b*z^6
  cover : IsUnit z ∨ IsUnit x
  bad : ¬Smooth E A → z = 0

variable {z x y z' x' y' : A}

theorem IsCoord.raw (h : IsCoord E z x y) : IsRaw E z x y :=
  ⟨h.equation, or_iff_not_imp_left.mpr (fun hz => (h.nonunit hz).1), h.bad⟩

namespace IsRaw

theorem map (h : IsRaw E z x y) (f : A →+* B) :
    IsRaw E (f z) (f x) (f y) where
  equation := by simpa using congrArg f h.equation
  cover := h.cover.imp (fun hz => hz.map _) (fun hx => hx.map _)
  bad hf := by rw [h.bad (fun _ => hf (Smooth.map E f)), map_zero]

theorem rescale (h : IsRaw E z x y) (g : Rescale z x y z' x' y') :
    IsRaw E z' x' y' where
  equation := by
    obtain ⟨u, -, rfl, rfl, rfl⟩ := g.symm
    linear_combination u^6 * h.equation
  cover := h.cover.imp g.isUnit_z.mp g.isUnit_x.mp
  bad hf := g.z_zero.mp (h.bad hf)

theorem isUnit_y [IsLocalRing A] (h : IsRaw E z x y) (hz : ¬IsUnit z) : IsUnit y := by
  have e : y^2 + z * (-(E.a*x*z^3 + E.b*z^5)) = x^3 := by
    linear_combination h.equation
  have hsum := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (e.symm ▸
    (h.cover.resolve_left hz).pow 3 : IsUnit (y^2 + z * (-(E.a*x*z^3 + E.b*z^5))))
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (hsum.resolve_right (fun f => hz (isUnit_of_mul_isUnit_left f)))

theorem coord_of_unit (h : IsRaw E z x y) (hz : z = 1) : IsCoord E z x y :=
  ⟨h.equation, fun _ => hz, fun f => (f (hz ▸ isUnit_one)).elim, h.bad⟩

theorem coord_of_nonunit (h : IsRaw E z x y) (hz : ¬IsUnit z) (hy : y = -x) :
    IsCoord E z x y :=
  ⟨h.equation, fun e => (hz e).elim, fun _ => ⟨h.cover.resolve_left hz, hy⟩, h.bad⟩

theorem exists_coord [IsLocalRing A] (h : IsRaw E z x y) :
    ∃ z' x' y', IsCoord E z' x' y' ∧ Rescale z x y z' x' y' := by
  by_cases hz : IsUnit z
  · have g : Rescale z x y (z⁻¹ʳ*z) (z⁻¹ʳ^2*x) (z⁻¹ʳ^3*y) :=
      .symm ⟨_, hz.ringInverse, rfl, rfl, rfl⟩
    exact ⟨_, _, _, (h.rescale g).coord_of_unit (Ring.inverse_mul_cancel _ hz), g⟩
  · have hx := h.cover.resolve_left hz
    have hy := h.isUnit_y hz
    let u := -x*y⁻¹ʳ
    have hu : IsUnit u := hx.neg.mul hy.ringInverse
    have hu' : u*y = -x := Ring.inverse_mul_cancel_right _ _ hy
    have g : Rescale z x y (u*z) (u^2*x) (u^3*y) :=
      .symm ⟨_, hu, rfl, rfl, rfl⟩
    exact ⟨_, _, _, (h.rescale g).coord_of_nonunit (mt g.isUnit_z.mpr hz)
      (by rw [pow_succ, mul_assoc, hu', mul_neg]), g⟩

end IsRaw

namespace IsCoord

theorem map (h : IsCoord E z x y) (f : A →+* B) [IsLocalHom f] :
    IsCoord E (f z) (f x) (f y) := by
  by_cases hz : IsUnit (f z)
  · exact (h.raw.map f).coord_of_unit (by
      rw [h.unit (IsLocalHom.map_nonunit _ hz), map_one])
  · exact (h.raw.map f).coord_of_nonunit hz (by
      rw [(h.nonunit (fun e => hz (e.map f))).2, map_neg])

theorem zero (E : Geo) (A : Type) [CommRing A] :
    IsCoord E (0 : A) 1 (-1) where
  equation := by simp
  unit h := by
    nontriviality A
    exact (not_isUnit_zero h).elim
  nonunit _ := ⟨isUnit_one, rfl⟩
  bad _ := rfl

theorem of_zero (h : IsCoord E z x y) (hz : z = 0) :
    x = 1 ∧ y = -1 := by
  nontriviality A
  subst z
  obtain ⟨hx, rfl⟩ := h.nonunit not_isUnit_zero
  have hx' : x = 1 := (hx.pow 2).mul_left_cancel (by
    simpa [pow_succ] using h.equation.symm)
  exact ⟨hx', by rw [hx']⟩

theorem scale_one (h : IsCoord E z x y) (h' : IsCoord E z' x' y')
    {u : A} (hu : IsUnit u) (hz : z = u*z') (hx : x = u^2*x') (hy : y = u^3*y') :
    u = 1 := by
  by_cases hz' : IsUnit z'
  · rw [h.unit (hz.symm ▸ hu.mul hz'), h'.unit hz', mul_one] at hz
    exact hz.symm
  · obtain ⟨hx', hy'⟩ := h'.nonunit hz'
    obtain ⟨-, hy₀⟩ := h.nonunit (by rwa [hz, hu.mul_left_iff])
    rw [hy₀, hx, hy', mul_neg, neg_inj] at hy
    exact (hu.pow 2).mul_left_cancel (by
      rw [mul_one, ← pow_succ]; exact hx'.mul_right_cancel hy.symm)

theorem eq (h : IsCoord E z x y) (h' : IsCoord E z' x' y')
    (g : Rescale z x y z' x' y') : z = z' ∧ x = x' ∧ y = y' := by
  obtain ⟨u, hu, hz, hx, hy⟩ := g
  have e := h.scale_one h' hu hz hx hy
  rw [e] at hz hx hy
  simp [hz, hx, hy]

theorem affine [Smooth E A] (h : y^2 = x^3 + E.a*x + E.b) :
    IsCoord E 1 x y := by
  have g : IsRaw E 1 x y :=
    ⟨by simpa using h, Or.inl isUnit_one, by exact fun f => (f ‹_›).elim⟩
  exact g.coord_of_unit rfl

end IsCoord

variable {R : LR}

namespace CoordSpec

variable {S : Space} {z x y : Val S} (h : CoordSpec E S z x y)

include h

theorem exists_rescale {a b c : R} (hr : IsRaw E a b c) :
    ∃ p : S R, Rescale a b c (z p) (x p) (y p) := by
  obtain ⟨a', b', c', hc, hg⟩ := hr.exists_coord
  obtain ⟨p, rfl, rfl, rfl⟩ := h.surj hc
  exact ⟨p, hg⟩

theorem eq {p q : S R} (g : Rescale (z p) (x p) (y p) (z q) (x q) (y q)) : p = q := by
  obtain ⟨hz, hx, hy⟩ := (h.coord p).eq (h.coord q) g
  exact h.inj hz hx hy

theorem plot_of_rescale {p : Family S A} (a b c : A)
    (hp : ∀ (R : LR) (i : A →+* R), Rescale (i a) (i b) (i c) (z (p R i)) (x (p R i)) (y (p R i))) :
    S.plot p := by
  rw [h.plot]
  intro R i
  refine ⟨1, by simp, fun f _ => ?_⟩
  exact ⟨f a, f b, f c, fun R j => hp R (j.comp f)⟩

end CoordSpec

/-- Framing on a local ring and change of base. -/
theorem Framed.rescale {z x y : Family (fun R => R) R} (h : Framed z x y)
    {S : LR} (f : R →+* S) :
    Rescale (f (z R (.id _))) (f (x R (.id _))) (f (y R (.id _)))
      (z S f) (x S f) (y S f) := by
  obtain ⟨a,b,c,g⟩ := h
  exact ((Rescale.symm (g R (.id _))).map f).trans (g S f)

theorem CoordSpec.framed {S : Space} {z x y : Val S} (h : CoordSpec E S z x y)
    {p : Family S R} (hp : S.plot p) :
    Framed (fun R i => z (p R i)) (fun R i => x (p R i)) (fun R i => y (p R i)) := by
  obtain ⟨s,hs,g⟩ := (h.plot p).mp hp R (.id _)
  exact g (.id _) hs

theorem CoordSpec.map {S : Space} {z x y : Val S} (h : CoordSpec E S z x y)
    (p : S R) {T : LR} (f : R →+* T) :
    Rescale (f (z p)) (f (x p)) (f (y p))
      (z (S.map (S := T) f p)) (x (S.map (S := T) f p)) (y (S.map (S := T) f p)) := by
  simpa [Space.map] using (h.framed (S.plot_through p)).rescale f

/-- A point in the indicated weighted coordinates. -/
def HasRep (p : Curve E R) (z x y : R) : Prop :=
  Rescale z x y (Z E p) (X E p) (Y E p)

/-- Point constructor, with arbitrary output when no such point exists. -/
@[irreducible]
def mk (E : Geo) {R : LR} (z x y : R) : Curve E R :=
  Classical.epsilon (fun p => HasRep p z x y)

theorem hasRep (p : Curve E R) : HasRep p (Z E p) (X E p) (Y E p) :=
  Rescale.refl ..

variable {p q : Curve E R} {z x y z' x' y' : R}

theorem HasRep.rescale (h : HasRep p z x y) (g : Rescale z x y z' x' y') :
    HasRep p z' x' y' := g.symm.trans h

variable [CoordAPI]

@[simp]
theorem Z_eq_zero : Z E p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  obtain ⟨hx,hy⟩ := (coord p).of_zero h
  exact ext (by simpa using h) (by simpa using hx) (by simpa using hy)

theorem eq_zero_of_bad (h : ¬Smooth E R) (p : Curve E R) : p = 0 :=
  Z_eq_zero.mp ((coord p).bad h)

theorem exists_hasRep (h : IsRaw E z x y) : ∃ p : Curve E R, HasRep p z x y :=
  (CoordAPI.spec E).exists_rescale h

theorem hasRep_mk (h : IsRaw E z x y) : HasRep (mk E z x y) z x y := by
  unfold mk
  exact Classical.epsilon_spec (exists_hasRep h)

namespace HasRep

theorem raw (h : HasRep p z x y) : IsRaw E z x y :=
  (coord p).raw.rescale (Rescale.symm h)

theorem eq (h : HasRep p z x y) (h' : HasRep q z x y) : p = q :=
  (CoordAPI.spec E).eq ((Rescale.symm h).trans h')

theorem mk_eq (h : HasRep p z x y) : mk E z x y = p :=
  (hasRep_mk h.raw).eq h

theorem zero_iff (h : HasRep p z x y) : p = 0 ↔ z = 0 :=
  ((Rescale.z_zero h).trans Z_eq_zero).symm

theorem coords (h : HasRep p z x y) (hc : IsCoord E z x y) :
    Z E p = z ∧ X E p = x ∧ Y E p = y :=
  (coord p).eq hc (Rescale.symm h)

theorem map (h : HasRep p z x y) {S : LR} (f : R →+* S) :
    HasRep ((Curve E).map (S := S) f p) (f z) (f x) (f y) :=
  (Rescale.map h f).trans ((CoordAPI.spec E).map p f)

end HasRep

theorem coords_mk (h : IsCoord E z x y) :
    Z E (mk E z x y) = z ∧ X E (mk E z x y) = x ∧ Y E (mk E z x y) = y :=
  (hasRep_mk h.raw).coords h

theorem plot_of_hasRep {p : Family (Curve E) A} (z x y : A)
    (h : ∀ (R : LR) (i : A →+* R), HasRep (p R i) (i z) (i x) (i y)) :
    (Curve E).plot p :=
  (CoordAPI.spec E).plot_of_rescale z x y h

theorem framed_of_plot {p : Family (Curve E) R} (hp : (Curve E).plot p) :
    ∃ z x y : R, ∀ (S : LR) (f : R →+* S), HasRep (p S f) (f z) (f x) (f y) :=
  (CoordAPI.spec E).framed hp

theorem plot_iff (p : Family (Curve E) A) :
    (Curve E).plot p ↔ Around A (fun {B} _ f =>
      ∃ z x y : B, ∀ (R : LR) (i : B →+* R), HasRep (p.res f R i) (i z) (i x) (i y)) :=
  (CoordAPI.spec E).plot p

variable {S : LR}

theorem hasRep_map (p : Curve E R) (f : R →+* S) :
    HasRep ((Curve E).map (S := S) f p) (f (Z E p)) (f (X E p)) (f (Y E p)) :=
  (hasRep p).map f

theorem coords_map (p : Curve E R) (f : R →+* S) [IsLocalHom f] :
    Z E ((Curve E).map (S := S) f p) = f (Z E p) ∧
    X E ((Curve E).map (S := S) f p) = f (X E p) ∧
    Y E ((Curve E).map (S := S) f p) = f (Y E p) :=
  (hasRep_map p f).coords ((coord p).map f)

theorem Z_ne (h : p ≠ 0) : Z E p ≠ 0 :=
  mt Z_eq_zero.mp h

theorem Z_one {K : Type} [Field K] {p : Curve E (LR.of K)} (h : p ≠ 0) :
    Z E p = (1 : K) :=
  (coord p).unit (show IsUnit (Z E p : K) from isUnit_iff_ne_zero.mpr (Z_ne h))

end OAI.NumberTheory.BSD.AG.Curve

namespace OAI.NumberTheory.BSD.AG

namespace Space

variable {R S : LR} (X : Space) [AddSpace X]

theorem through_zero : X.through (0 : X R) = 0 :=
  (X.through_point (0 : X R)).unique ⟨X.plot_through _, X.through_id _⟩
    ⟨AddSpace.plot_zero, rfl⟩

theorem through_add (a b : X R) : X.through (a+b) = X.through a + X.through b :=
  (X.through_point _).unique ⟨X.plot_through _, X.through_id _⟩
    ⟨AddSpace.plot_add (X.plot_through _) (X.plot_through _), by simp⟩

def throughAdd : X R →+ Family X R where
  toFun := X.through
  map_zero' := X.through_zero
  map_add' := X.through_add

def mapAdd (f : R →+* S) : X R →+ X S where
  toFun p := X.through p S f
  map_zero' := by rw [through_zero]; rfl
  map_add' a b := by rw [through_add]; rfl

@[simp] theorem mapAdd_apply (f : R →+* S) (a : X R) :
    X.mapAdd (S := S) f a = X.map (S := S) f a := rfl

theorem through_neg (a : X R) : X.through (-a) = -X.through a :=
  map_neg X.throughAdd a

theorem through_sub (a b : X R) : X.through (a-b) = X.through a - X.through b :=
  map_sub X.throughAdd a b

theorem through_nsmul (n : ℕ) (a : X R) : X.through (n • a) = n • X.through a :=
  map_nsmul X.throughAdd n a

theorem through_zsmul (n : ℤ) (a : X R) : X.through (n • a) = n • X.through a :=
  map_zsmul X.throughAdd n a

variable (f : R →+* S)

@[simp] protected theorem map_zero : X.map (S := S) f (0 : X R) = 0 :=
  map_zero (X.mapAdd (R := R) (S := S) f)

@[simp] protected theorem map_add (a b : X R) :
    X.map (S := S) f (a+b) = X.map (S := S) f a + X.map (S := S) f b :=
  map_add (X.mapAdd (R := R) (S := S) f) a b

@[simp] protected theorem map_neg (a : X R) :
    X.map (S := S) f (-a) = -X.map (S := S) f a :=
  map_neg (X.mapAdd (R := R) (S := S) f) a

@[simp] protected theorem map_sub (a b : X R) :
    X.map (S := S) f (a-b) = X.map (S := S) f a - X.map (S := S) f b :=
  map_sub (X.mapAdd (R := R) (S := S) f) a b

@[simp] protected theorem map_nsmul (n : ℕ) (a : X R) :
    X.map (S := S) f (n • a) = n • X.map (S := S) f a :=
  map_nsmul (X.mapAdd (R := R) (S := S) f) n a

@[simp] protected theorem map_zsmul (n : ℤ) (a : X R) :
    X.map (S := S) f (n • a) = n • X.map (S := S) f a :=
  map_zsmul (X.mapAdd (R := R) (S := S) f) n a

end Space

open RankCircuits.EC (Geo)

namespace Curve

variable {R S : LR}

theorem map_injective [CoordAPI] (E : Geo) {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective ((Curve E).map (R := R) (S := S) f) := by
  change Function.Injective ((Curve E).mapAdd f)
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact Z_eq_zero.mp (hf (by rw [map_zero]; exact (hasRep_map p f).zero_iff.mp hp))

/-- Inversion corresponds to change of sign of the weight-three coordinate. -/
class NegAPI : Prop where
  neg_rep {E : Geo} {R : LR} {p : Curve E R} {z x y : R} :
    HasRep p z x y → HasRep (-p) z x (-y)

variable [CoordAPI] [NegAPI] {E : Geo} {p : Curve E R}

omit [CoordAPI] in
theorem HasRep.neg {z x y : R} (h : HasRep p z x y) : HasRep (-p) z x (-y) :=
  NegAPI.neg_rep h

theorem coords_neg_unit (hz : IsUnit (Z E p)) :
    Z E (-p) = Z E p ∧ X E (-p) = X E p ∧ Y E (-p) = - Y E p :=
  let h := (hasRep p).neg
  h.coords (h.raw.coord_of_unit ((coord p).unit hz))

theorem coords_neg_nonunit (hz : ¬IsUnit (Z E p)) :
    Z E (-p) = - Z E p ∧ X E (-p) = X E p ∧ Y E (-p) = Y E p := by
  have h : HasRep (-p) (-Z E p) (X E p) (Y E p) :=
    (hasRep p).neg.rescale ⟨-1, by simp [pow_succ]⟩
  exact h.coords (h.raw.coord_of_nonunit (by simpa using hz) ((coord p).nonunit hz).2)

@[simp] theorem X_neg (p : Curve E R) : X E (-p) = X E p := by
  by_cases hz : IsUnit (Z E p)
  · exact (coords_neg_unit hz).2.1
  · exact (coords_neg_nonunit hz).2.1

end Curve

namespace Smooth

variable (E : Geo) (A : Type) [CommRing A]

/-- Denominator for the good-prime locus of this model. -/
def denom (E : Geo) : ℤ := 6 * (4*E.a^3 + 27*E.b^2)

theorem iff_denom : Smooth E A ↔ IsUnit (denom E : A) := by
  unfold denom
  push_cast
  exact ⟨fun h => h.isUnit, fun h => ⟨h⟩⟩

variable [Smooth E A]

theorem isUnit_denom : IsUnit (denom E : A) :=
  (iff_denom E A).mp inferInstance

theorem isUnit_disc : IsUnit (4*(E.a : A)^3 + 27*(E.b : A)^2) :=
  isUnit_of_mul_isUnit_right (Smooth.isUnit (E := E))

include E
theorem six : IsUnit (6 : A) :=
  isUnit_of_mul_isUnit_left (Smooth.isUnit (E := E))

theorem two : IsUnit (2 : A) :=
  isUnit_of_mul_isUnit_left (show IsUnit (2*3 : A) by norm_num; exact six E A)

theorem three : IsUnit (3 : A) :=
  isUnit_of_mul_isUnit_right (show IsUnit (2*3 : A) by norm_num; exact six E A)

theorem baseChange (B : Type) [CommRing B] [Algebra A B] : Smooth E B :=
  map E (algebraMap A B)

end Smooth

theorem Smooth.of_isLocalHom (E : Geo) {A B : Type} [CommRing A] [CommRing B] [Smooth E B]
    (f : A →+* B) [IsLocalHom f] : Smooth E A := by
  rw [Smooth.iff_denom]
  have : IsUnit (f (Smooth.denom E)) := by
    rw [map_intCast]
    exact Smooth.isUnit_denom E B
  exact IsLocalHom.map_nonunit _ this

theorem Smooth.of_good (E : Geo) {p : Nat.Primes} (hp : E.Good p)
    (A : Type) [CommRing A] [CharP A p.val] : Smooth E A := by
  have h6 : ¬ p.val ∣ 6 := by
    rw [show 6 = 2*3 by rfl, p.prop.dvd_mul]
    have := hp.1
    exact not_or_intro
      (fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h)) (by omega))
      (fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h)) (by omega))
  let : Fact p.val.Prime := ⟨p.prop⟩
  have : Smooth E (ZMod p.val) := by
    rw [Smooth.iff_denom, isUnit_iff_ne_zero]
    unfold Smooth.denom
    rw [Int.cast_mul]
    refine mul_ne_zero ?_ ?_ <;> rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    · exact_mod_cast h6
    · exact hp.2
  exact Smooth.map E (ZMod.castHom (dvd_refl p.val) A)

end OAI.NumberTheory.BSD.AG

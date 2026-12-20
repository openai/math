module

public import OAI.RingTheory.AnisotropicPresentation
public import OAI.LinearAlgebra.Unitriangular.Basic

/-!
# Splitting additive characters of retract subgroups

Let a subgroup of the unitriangular group admit a polynomial retraction.
An additive character on the subgroup factors through an anisotropic additive
presentation. Rigidity makes the lifted coordinate map additive and gives a
polynomial section. Consequently its kernel is again a retract subgroup, which
allows descent one coordinate at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.RingTheory.AdditivePolynomial

/-!
## Coordinates and subrings
-/

section

open MvPolynomial

variable {n : ℕ}
variable {A B : Type*} [CommRing A] [CommRing B]

theorem aeval_ofUpper [Algebra A B] (x : UpperIndex n → B) :
    Unitriangular.map (aeval x).toRingHom (ofUpper X : Unitriangular n (MvPolynomial (UpperIndex n) A)) =
      ofUpper x := by
  simp [map_ofUpper, Function.comp_def]

/-- Unitriangular matrices with all entries in the given subring. -/
def framesOver (n : ℕ) (R : Subring A) : Subgroup (Unitriangular n A) :=
  (Unitriangular.map R.subtype).range

theorem mem_framesOver (R : Subring A) (g : Unitriangular n A) :
    g ∈ framesOver n R ↔ ∀ i j, g i j ∈ R := by
  constructor
  · rintro ⟨g, rfl⟩ i j; exact (g i j).property
  · intro h; exact Unitriangular.exists_map _ fun i j => ⟨⟨_, h i j⟩, rfl⟩

end

/-!
## Retract subgroups and characters
-/

section Subgroups

universe u

/-- Subgroup with a polynomial retraction (not necessarily a homomorphism). -/
structure RetractSubgroup (n : ℕ) (k : Type u) [Field k] where
  group (A : Type u) [CommRing A] [Algebra k A] : Subgroup (Unitriangular n A)
  proj {A : Type u} [CommRing A] [Algebra k A] : Unitriangular n A → Unitriangular n A
  proj_mem {A : Type u} [CommRing A] [Algebra k A] (g : Unitriangular n A) :
    proj g ∈ group A
  proj_eq {A : Type u} [CommRing A] [Algebra k A] {g : Unitriangular n A} :
    g ∈ group A → proj g = g
  natural {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (g : Unitriangular n A) :
    map φ.toRingHom (proj g) = proj (map φ.toRingHom g)

variable {n : ℕ} {k : Type u} [Field k]
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
variable {g h : Unitriangular n A} {H : RetractSubgroup n k}

namespace RetractSubgroup

@[simp] theorem proj_one (H : RetractSubgroup n k) : H.proj (1 : Unitriangular n A) = 1 :=
  H.proj_eq (H.group A).one_mem

theorem map_mem (H : RetractSubgroup n k) (φ : A →ₐ[k] B) (hg : g ∈ H.group A) :
    map φ.toRingHom g ∈ H.group B := by
  rw [← H.proj_eq hg, H.natural]
  apply proj_mem

/-- Whole group. -/
def full (n : ℕ) (k : Type u) [Field k] :
    RetractSubgroup n k where
  group _ := ⊤
  proj g := g
  proj_mem _ := trivial
  proj_eq _ := rfl
  natural _ _ := rfl

end RetractSubgroup

/-- A polynomial, additive on the subgroup. -/
structure Character (H : RetractSubgroup n k) where
  val {A : Type u} [CommRing A] [Algebra k A] : Unitriangular n A → A
  val_mul {A : Type u} [CommRing A] [Algebra k A] {g h : Unitriangular n A} :
    g ∈ H.group A → h ∈ H.group A → val (g*h) = val g + val h
  natural {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (g : Unitriangular n A) :
    φ (val g) = val (map φ.toRingHom g)

namespace Character

variable (χ : Character H)

@[simp] theorem val_one : χ.val (1 : Unitriangular n A) = 0 := by
  have h := (H.group A).one_mem
  simpa using χ.val_mul h h

theorem val_inv (hg : g ∈ H.group A) : χ.val g⁻¹ = -χ.val g :=
  eq_neg_of_add_eq_zero_left (by rw [← χ.val_mul ((H.group A).inv_mem hg) hg]; simp)

/-- Image on the subgroup. -/
def image (A : Type u) [CommRing A] [Algebra k A] : AddSubgroup A where
  carrier := χ.val '' H.group A
  zero_mem' := ⟨_, (H.group A).one_mem, χ.val_one⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨_, (H.group A).mul_mem hg hh, χ.val_mul hg hh⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, (H.group A).inv_mem hg, χ.val_inv hg⟩

end Character

variable {p : ℕ} [Fact p.Prime] [CharP k p]
variable {ι : Type*} [Fintype ι] {P : ι → Polynomial k}

/-- Coordinates of a polynomial lift. Evaluating the additive polynomials
on these coordinates recovers the character on the retract subgroup. -/
structure CharacterLift (χ : Character H) (hP : AnisotropicPresentation p P) where
  coords {A : Type u} [CommRing A] [Algebra k A] : Unitriangular n A → ι → A
  map_coords {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (g : Unitriangular n A) :
    φ ∘ coords g = coords (map φ.toRingHom g)
  coords_one {A : Type u} [CommRing A] [Algebra k A] : coords (1 : Unitriangular n A) = 0

  column_coords {A : Type u} [CommRing A] [Algebra k A] {g : Unitriangular n A} :
    g ∈ H.group A → columnMap p hP.additive A (coords g) = χ.val g

/-- A polynomial family in the subgroup on which the character evaluates to
the sum of the additive polynomials. -/
structure PolynomialSlice (χ : Character H) (hP : AnisotropicPresentation p P) where
  slice {A : Type u} [CommRing A] [Algebra k A] : (ι → A) → Unitriangular n A
  map_slice {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (x : ι → A) :
    map φ.toRingHom (slice x) = slice (φ ∘ x)
  slice_zero {A : Type u} [CommRing A] [Algebra k A] : slice (0 : ι → A) = 1
  slice_mem {A : Type u} [CommRing A] [Algebra k A] (x : ι → A) :
    slice x ∈ H.group A
  val_slice {A : Type u} [CommRing A] [Algebra k A] (x : ι → A) :
    χ.val (slice x) = columnMap p hP.additive A x

/-- An additive lift with polynomial right inverse. -/
structure CharacterSplitting (χ : Character H)
    (hP : AnisotropicPresentation p P) extends CharacterLift χ hP, PolynomialSlice χ hP where
  coords_mul {A : Type u} [CommRing A] [Algebra k A] {g h : Unitriangular n A} :
    g ∈ H.group A → h ∈ H.group A → coords (g*h) = coords g + coords h
  coords_slice {A : Type u} [CommRing A] [Algebra k A] (x : ι → A) : coords (slice x) = x

namespace CharacterSplitting

variable {χ : Character H} {hP : AnisotropicPresentation p P} (s : CharacterSplitting χ hP)

theorem coords_inv (hg : g ∈ H.group A) : s.coords g⁻¹ = -s.coords g :=
  eq_neg_of_add_eq_zero_left (by
    rw [← s.coords_mul ((H.group A).inv_mem hg) hg, inv_mul_cancel, s.coords_one])

/-- The kernel of the coordinate map is a retract via the polynomial slice. -/
def ker : RetractSubgroup n k where
  group A := {
    carrier := {g | g ∈ H.group A ∧ s.coords g = 0}
    one_mem' := ⟨(H.group A).one_mem, s.coords_one⟩
    mul_mem' := fun hg hh => ⟨(H.group A).mul_mem hg.1 hh.1, by
      rw [s.coords_mul hg.1 hh.1, hg.2, hh.2, add_zero]⟩
    inv_mem' := fun hg => ⟨(H.group A).inv_mem hg.1, by rw [s.coords_inv hg.1, hg.2, neg_zero]⟩
  }
  proj g := H.proj g * (s.slice (s.coords (H.proj g)))⁻¹
  proj_mem {A} _ _ g :=
    let hm := s.slice_mem (s.coords (H.proj g))
    ⟨(H.group A).mul_mem (H.proj_mem _) ((H.group A).inv_mem hm), by
      rw [s.coords_mul (H.proj_mem _) ((H.group A).inv_mem hm), s.coords_inv hm,
        s.coords_slice, add_neg_cancel]⟩
  proj_eq hg := by rw [H.proj_eq hg.1, hg.2, s.slice_zero, inv_one, mul_one]
  natural φ g := by rw [map_mul, map_inv, s.map_slice, s.map_coords, H.natural]

theorem val_ker (hg : g ∈ s.ker.group A) : χ.val g = 0 := by
  rw [← s.column_coords hg.1, hg.2, map_zero]

theorem coords_over (R : Subalgebra k A) (hg : g ∈ framesOver n R.toSubring)
    (i) : s.coords g i ∈ R := by
  change ∃ g' : Unitriangular n R, map R.val.toRingHom g' = g at hg
  obtain ⟨g', rfl⟩ := hg
  rw [← s.map_coords]
  exact (s.coords g' i).property

theorem slice_over (R : Subalgebra k A) (x : ι → A) (hx : ∀ i, x i ∈ R) :
    s.slice x ∈ framesOver n R.toSubring :=
  ⟨_, s.map_slice R.val (fun i => ⟨_, hx i⟩)⟩

end CharacterSplitting

end Subgroups

/-!
## Splitting a character of a retract subgroup

Use Waring and straightening on the character composed with the
retraction, a polynomial on affine space. The lift to column coordinates
is additive by rigidity.
-/

namespace Character

open MvPolynomial

universe u

variable {n : ℕ} {k : Type u} [Field k]
variable {A : Type u} [CommRing A] [Algebra k A]
variable {H : RetractSubgroup n k} (χ : Character H)
variable {p : ℕ} [Fact p.Prime] [CharP k p] {ι : Type} [Fintype ι] {P : ι → Polynomial k}

/-- Polynomial obtained via the retraction. -/
def poly : MvPolynomial (UpperIndex n) k := χ.val (H.proj (ofUpper X))

theorem aeval_poly (x : UpperIndex n → A) :
    aeval x χ.poly = χ.val (H.proj (ofUpper x)) := by
  rw [poly, χ.natural, H.natural, aeval_ofUpper]

theorem poly_zero : constantCoeff χ.poly = 0 := by
  have := χ.aeval_poly (0 : UpperIndex n → k)
  rw [aeval_zero, ofUpper_zero, H.proj_one, val_one] at this
  exact this

variable {χ}

/-- From presentation, lift via evaluating at universal point. -/
theorem nonempty_lift (hP : AnisotropicPresentation p P) (hp : Presents χ.poly P) :
    Nonempty (CharacterLift χ hP) := by
  classical
  let R := MvPolynomial (UpperIndex n) k
  let L := columnMap p hP.additive R

  obtain ⟨b, hb⟩ : χ.poly ∈ L.range := by
    rw [← aeval_X_left_apply χ.poly]
    exact (hp R L.range).mpr (fun i x => ⟨_, columnMap_single hP.additive i x⟩) _
  refine ⟨{
    coords := fun g => (aeval (upperEquiv g) ∘ b) - (aeval 0 ∘ b)
    map_coords := ?_
    coords_one := by simp [upperEquiv_one]
    column_coords := ?_
  }⟩
  · intro A B _ _ _ _ φ g
    ext i
    simp [upperEquiv_map, comp_aeval_apply, Function.comp_def]
  · intro A _ _ g hg
    change columnMap p hP.additive R b = _ at hb
    rw [map_sub, ← map_columnMap, ← map_columnMap, hb, χ.aeval_poly,
      χ.aeval_poly, ofUpper_upperEquiv, H.proj_eq hg, ofUpper_zero, H.proj_one,
      val_one, sub_zero]

theorem nonempty_slice (hP : AnisotropicPresentation p P) (hp : Presents χ.poly P) :
    Nonempty (PolynomialSlice χ hP) := by
  let R := MvPolynomial ι k
  obtain ⟨b, hb, hval⟩ : columnMap p hP.additive R X ∈ χ.image R := by
    refine (χ.image R).sum_mem fun i _ => (hp R _).mp (fun x => ?_) i _
    rw [χ.aeval_poly]
    exact ⟨_, H.proj_mem _, rfl⟩
  refine ⟨{
    slice := fun x =>
      Unitriangular.map (aeval x).toRingHom b * (Unitriangular.map (aeval 0).toRingHom b)⁻¹
    map_slice := ?_
    slice_zero := by simp
    slice_mem := fun x => (H.group _).mul_mem (H.map_mem _ hb)
      ((H.group _).inv_mem (H.map_mem _ hb))
    val_slice := ?_
  }⟩
  · intro A B _ _ _ _ φ x
    rw [map_mul, map_inv]
    have hm (x : ι → A) : Unitriangular.map φ.toRingHom (Unitriangular.map (aeval x).toRingHom b) =
        Unitriangular.map (aeval (φ ∘ x)).toRingHom b := by
      ext i j; exact comp_aeval_apply x φ (b i j)
    rw [hm, hm, show φ ∘ (0 : ι → A) = 0 from _root_.funext (fun _ => map_zero _)]
  · intro A _ _ x
    have formula (x : ι → A) : χ.val (Unitriangular.map (aeval x).toRingHom b) =
        columnMap p hP.additive A x := by
      rw [← χ.natural, hval, map_columnMap]
      exact congrArg _ (_root_.funext (aeval_X x))
    rw [χ.val_mul (H.map_mem _ hb) ((H.group _).inv_mem (H.map_mem _ hb)),
      χ.val_inv (H.map_mem _ hb), formula, formula, map_zero, neg_zero, add_zero]

variable [Infinite k]

theorem lift_mul {hP : AnisotropicPresentation p P} (a : CharacterLift χ hP)
    {g h : Unitriangular n A} (hg : g ∈ H.group A) (hh : h ∈ H.group A) :
    a.coords (g*h) = a.coords g + a.coords h := by
  let diff {R : Type u} [CommRing R] [Algebra k R] (g h : Unitriangular n R) :=
    a.coords (g*h) - (a.coords g + a.coords h)
  let f {R : Type u} [CommRing R] [Algebra k R] (x : UpperIndex n ⊕ UpperIndex n → R) :=
    diff (H.proj (ofUpper (x ∘ Sum.inl))) (H.proj (ofUpper (x ∘ Sum.inr)))
  suffices f (Sum.elim (upperEquiv g) (upperEquiv h)) = 0 by
    change diff (H.proj (ofUpper (upperEquiv g))) (H.proj (ofUpper (upperEquiv h))) = 0 at this
    rw [ofUpper_upperEquiv, ofUpper_upperEquiv, H.proj_eq hg, H.proj_eq hh] at this
    exact sub_eq_zero.mp this
  refine eq_zero_of_anisotropic_presentation hP f ?_ ?_ ?_ _
  · intro A B _ _ _ _ φ x
    have hn (g h : Unitriangular n A) : φ ∘ diff g h =
        diff (Unitriangular.map φ.toRingHom g) (Unitriangular.map φ.toRingHom h) := by
      dsimp only [diff]
      rw [← map_mul, ← a.map_coords, ← a.map_coords, ← a.map_coords]
      ext; simp
    dsimp only [f]
    rw [hn, H.natural, H.natural, map_ofUpper, map_ofUpper]
    rfl

  · change diff (H.proj (ofUpper (0 : UpperIndex n → k))) (H.proj (ofUpper 0)) = 0
    simp [diff, ofUpper_zero, a.coords_one]
  · intro A _ _ x
    dsimp [f, diff]
    rw [map_sub, map_add, a.column_coords ((H.group A).mul_mem (H.proj_mem _) (H.proj_mem _)),
      a.column_coords (H.proj_mem _), a.column_coords (H.proj_mem _),
      χ.val_mul (H.proj_mem _) (H.proj_mem _), sub_self]

theorem lift_slice {hP : AnisotropicPresentation p P} (a : CharacterLift χ hP) (b : PolynomialSlice χ hP)
    (x : ι → A) : a.coords (b.slice x) = x := by
  refine sub_eq_zero.mp
    (eq_zero_of_anisotropic_presentation hP (fun x => a.coords (b.slice x) - x) ?_ ?_ ?_ x)
  · intro A B _ _ _ _ φ y
    rw [← b.map_slice, ← a.map_coords]
    ext; simp
  · rw [b.slice_zero, a.coords_one, sub_self]
  · intro A _ _ y
    rw [map_sub, a.column_coords (b.slice_mem _), b.val_slice, sub_self]

/-- Every additive character factors through a polynomial lift with a right inverse. -/
theorem exists_splitting (p : ℕ) [Fact p.Prime] [CharP k p] (χ : Character H) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Polynomial k) (hP : AnisotropicPresentation p P),
      Nonempty (CharacterSplitting χ hP) := by
  obtain ⟨ι, _, P, hP, hp⟩ := exists_anisotropicPresentation p χ.poly χ.poly_zero
  obtain ⟨a⟩ := nonempty_lift hP hp
  obtain ⟨b⟩ := nonempty_slice hP hp
  exact ⟨ι, inferInstance, P, hP, ⟨⟨a, b, lift_mul a, lift_slice a b⟩⟩⟩

end Character

end OAI.LinearAlgebra.Unitriangular

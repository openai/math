module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Port
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Local length

Change of rings across a surjection; cyclic modules; basic additivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

open Function Length

variable {R : Type} [CommRing R]

variable {p q : Ideal R} [p.IsPrime]

/-- Shorthand for length at a point. -/
abbrev mass (p : Ideal R) [p.IsPrime] (M : Type) [AddCommGroup M] [Module R M] :=
  gauge p.primeCompl M

section Change

variable {S : Type} [CommRing S] [Algebra R S]
    (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

lemma gauge_change (h : Surjective (algebraMap R S)) (T : Submonoid R) :
    gauge T M = gauge (T.map (algebraMap R S)) M := by
  let L := Localization T
  let U := T.map (algebraMap R S)
  let K := Localization U
  let X := LocalizedModule U M
  let f : L →+* K := IsLocalization.map _ (algebraMap R S)
    (show T ≤ U.comap (algebraMap R S) from fun _ hx => ⟨_, hx, rfl⟩)
  let := f.toAlgebra
  let := Module.compHom X f
  have : IsScalarTower L K X := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R L X := .of_algebraMap_smul fun r x => by
    change f (algebraMap R L r) • x = _
    rw [IsLocalization.map_eq, algebraMap_smul, algebraMap_smul]
  let a : Port T M X := {
    inb := (LocalizedModule.mkLinearMap U M).restrictScalars R
    ok := IsLocalizedModule.restrictScalars T _
      (h := inferInstanceAs (IsLocalizedModule U (LocalizedModule.mkLinearMap U M)))
  }
  exact (a.gauge_eq).trans (Module.length_eq_of_surjective (R := K)
    (IsLocalization.map_surjective_of_surjective T L K h))

lemma change (h : Surjective (algebraMap R S)) (v : Ideal S) [v.IsPrime] :
    mass (v.comap (algebraMap R S)) M = mass v M := by
  change gauge (v.primeCompl.comap (algebraMap R S)) M = _
  rw [gauge_change M h, Submonoid.map_comap_eq_of_surjective h]

end Change

lemma bottom [IsDomain R] : mass (⊥ : Ideal R) R = 1 := by
  rw [mass, Ideal.primeCompl_bot, (Port.scal (nonZeroDivisors R)).gauge_eq]
  exact Module.length_eq_one (FractionRing R) (FractionRing R)

lemma diagonal : mass p (R ⧸ p) = 1 := by
  have h := (change (R ⧸ p) (R := R) (S := R ⧸ p) Ideal.Quotient.mk_surjective ⊥).trans bottom
  have he : Ideal.comap (algebraMap R (R ⧸ p)) ⊥ = p := Ideal.mk_ker
  simpa only [he] using h

lemma off (h : ¬ q ≤ p) : mass p (R ⧸ q) = 0 := by
  obtain ⟨t, ht, htp⟩ := SetLike.not_le_iff_exists.mp h
  exact gauge_zero fun x => ⟨t, htp, by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ht,
      zero_mul]⟩

variable {A : Type} [AddCommGroup A] [Module R A]
variable {B : Type} [AddCommGroup B] [Module R B]
variable {C : Type} [AddCommGroup C] [Module R C]
variable {D : Type} [AddCommGroup D] [Module R D]
variable {E : Type} [AddCommGroup E] [Module R E]
variable {F : Type} [AddCommGroup F] [Module R F]

variable (p)

lemma subsingleton (A : Type) [AddCommGroup A] [Module R A] [Subsingleton A] : mass p A = 0 :=
  gauge_zero fun _ => ⟨1, one_mem _, Subsingleton.elim _ _⟩

lemma le_injective {i : A →ₗ[R] B} (h : Injective i) : mass p A ≤ mass p B :=
  Module.length_le_of_injective _ ((Port.std p.primeCompl _).inject (Port.std _ _) h)

lemma le_surjective {i : A →ₗ[R] B} (h : Surjective i) : mass p B ≤ mass p A :=
  Module.length_le_of_surjective _ ((Port.std p.primeCompl _).onto (Port.std _ _) h)

variable {p} in
lemma not_le (h : mass p (R ⧸ q) = 0) : ¬ q ≤ p := by
  intro le
  have e : mass p (R ⧸ p) ≤ mass p (R ⧸ q) :=
    le_surjective p (Submodule.factor_surjective le)
  simp [h, diagonal] at e

lemma split {i : A →ₗ[R] B} {j : B →ₗ[R] C} (h : Exact i j) :
    mass p B = mass p (LinearMap.range i) + mass p (LinearMap.range j) := by
  rw [← h.linearMap_ker_eq]
  refine gauge_exact p.primeCompl ?_ (LinearMap.ker j).injective_subtype j.surjective_rangeRestrict
  exact fun x => Subtype.ext_iff.trans (j.exact_subtype_ker_map x)

lemma six {i : A →ₗ[R] B} {j : B →ₗ[R] C} {k : C →ₗ[R] D} {l : D →ₗ[R] E} {n : E →ₗ[R] F}
    (a : Injective i) (b : Exact i j) (c : Exact j k) (d : Exact k l) (e : Exact l n)
    (f : Surjective n) :
    mass p A + mass p C + mass p E = mass p B + mass p D + mass p F := by
  have s : Surjective (LinearMap.range n).subtype := fun x => ⟨⟨x, f x⟩, rfl⟩
  have X : mass p A = mass p (LinearMap.range i) :=
    gauge_equiv _ (LinearEquiv.ofInjective i a)
  have Y : mass p (LinearMap.range n) = mass p F :=
    gauge_equiv _ (LinearEquiv.ofBijective _ ⟨(LinearMap.range n).injective_subtype, s⟩)
  rw [X, split p b, split p c, split p d, split p e, Y]
  simp only [add_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

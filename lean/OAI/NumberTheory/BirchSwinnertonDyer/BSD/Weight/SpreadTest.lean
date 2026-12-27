module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrStore

/-!
# Arithmetic test points

Given a base ring A, a test is a specialization from an algebraic fiber
of A to one in positive characteristic via a Frobenius-fixed map
into a valuation ring.

Call a statement generically true for tests if it holds for every test
after shrinking Spec A by a nonzerodivisor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped nonZeroDivisors

namespace BSD.Weight

variable {A B : Type} [CommRing A] [CommRing B]

namespace Spread

structure Test (A : Type) [CommRing A] where
  f : Fr
  a : A →+* f.R
  fix : f.σR.comp a = a

namespace Test

variable (t : Test A)

abbrev gen := t.f.gen.comp t.a

theorem gen_fix : t.f.σ.comp t.gen = t.gen := by
  rw [gen, ← RingHom.comp_assoc, ← t.f.gen_σR, RingHom.comp_assoc, t.fix]

def spec : A →+* t.f.F :=
  (t.f.red.comp t.a).codRestrict t.f.fixedField (by
    intro x
    change t.f.σk (t.f.red (t.a x)) = _
    rw [← RingHom.comp_apply, ← t.f.red_σR, RingHom.comp_apply, ← RingHom.comp_apply t.f.σR, t.fix]
    rfl)

theorem incl_spec : t.f.incl.comp t.spec = t.f.red.comp t.a := rfl

def restrict (i : B →+* A) : Test B :=
  ⟨t.f, t.a.comp i, by rw [← RingHom.comp_assoc, t.fix]⟩

theorem restrict_spec (i : B →+* A) : (t.restrict i).spec = t.spec.comp i := rfl

variable (A)

/-- Filter for shrinking the base. -/
def generic : Filter (Test A) :=
  ⨅ x : A⁰, principal {t | IsUnit (t.a x)}

theorem generic_basis :
    (generic A).HasBasis (fun _ : A⁰ => True) (fun x => {t | IsUnit (t.a x)}) := by
  refine hasBasis_iInf_principal fun x y => ⟨x*y, ?_, ?_⟩
  all_goals
    intro t h
    change IsUnit (t.a (x*y : A)) at h
    rw [map_mul, Commute.isUnit_mul_iff (Commute.all _ _)] at h
  · exact h.1
  · exact h.2

variable {A} [IsDomain A]

theorem generic_iff {P : Test A → Prop} : (∀ᶠ t in generic A, P t) ↔
    ∃ x : A, x ≠ 0 ∧ ∀ t, IsUnit (t.a x) → P t := by
  rw [(generic_basis A).eventually_iff]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, nonZeroDivisors.ne_zero x.property, fun _ h' => h h'⟩,
    fun ⟨x, hx, h⟩ => ⟨⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩, trivial, fun _ => h _⟩⟩

theorem eventually_unit {x : A} (hx : x ≠ 0) : ∀ᶠ t in generic A, IsUnit (t.a x) :=
  generic_iff.mpr ⟨x, hx, fun _ => id⟩

theorem eventually_ne_p [CharZero A] (ℓ : ℕ) [NeZero ℓ] :
    ∀ᶠ t in generic A, ℓ ≠ t.f.p := by
  filter_upwards [eventually_unit (A := A) (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))] with t h
  rw [map_natCast, t.f.isUnit_natCast_iff] at h
  exact fun e => h (dvd_of_eq e.symm)

theorem tendsto_restrict [IsDomain B] (i : A →+* B) (hi : Function.Injective i) :
    Tendsto (fun t : Test B => t.restrict i) (generic B) (generic A) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  obtain ⟨x,hx,h⟩ := generic_iff.mp hs
  exact generic_iff.mpr ⟨i x, (map_ne_zero_iff _ hi).mpr hx, fun _ hu => h _ hu⟩

open IsLocalization

omit [IsDomain A] in
theorem lift_away (B : Type) [CommRing B] [Algebra A B] (x : A) [Away x B]
    (hx : IsUnit (t.a x)) : ∃ u : Test B, u.restrict (algebraMap A B) = t := by
  let a : B →+* _ := Away.lift x hx
  have he : a.comp (algebraMap A B) = t.a := RingHom.ext (Away.lift_eq x hx)
  refine ⟨⟨t.f, a, ?_⟩, ?_⟩
  · apply ringHom_ext (Submonoid.powers x)
    rw [RingHom.comp_assoc, he, t.fix]
  · simp only [restrict, he]

theorem generic_away (B : Type) [CommRing B] [Algebra A B]
    (x : A) (hx : x ≠ 0) [Away x B] {P : Test A → Prop} :
    (∀ᶠ t in generic A, P t) ↔ ∀ᶠ u in generic B, P (u.restrict (algebraMap A B)) := by
  have hn := powers_le_nonZeroDivisors_of_noZeroDivisors hx
  have := isDomain_of_le_nonZeroDivisors B hn
  refine ⟨fun h => (tendsto_restrict _ (IsLocalization.injective B hn)).eventually h, fun h => ?_⟩
  obtain ⟨y,hy,h⟩ := generic_iff.mp h
  obtain ⟨n,z,e⟩ := Away.surj x y
  have hz : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    exact mul_ne_zero hy (pow_ne_zero _ (Away.algebraMap_isUnit x).ne_zero) e
  filter_upwards [eventually_unit hx, eventually_unit hz] with t hx' hz'
  obtain ⟨u,rfl⟩ := t.lift_away B x hx'
  apply h
  change IsUnit (u.a ((algebraMap A B) z)) at hz'
  rw [← e, map_mul, Commute.isUnit_mul_iff (Commute.all _ _)] at hz'
  exact hz'.1

end Test
end Spread

namespace Fr

open Spread

/-- Frobenius test with prescribed generic point. -/
def Ready (f : Fr) (i : A →+* K) :=
  ∃ a : A →+* f.R, f.gen.comp a = i ∧ f.σR.comp a = a

namespace Ready

variable {f : Fr} {i : A →+* K}

@[instance_reducible]
def test (h : f.Ready i) : Test A := ⟨f, h.choose, h.choose_spec.2⟩

theorem test_gen (h : f.Ready i) : h.test.gen = i := h.choose_spec.1

def spec (h : f.Ready i) : A →+* f.F := h.test.spec

theorem restrict (h : f.Ready i) (u : B →+* A) : f.Ready (i.comp u) :=
  ⟨(h.test.restrict u).a, by
    change h.test.gen.comp u = _
    rw [h.test_gen], (h.test.restrict u).fix⟩

theorem restrict_test (h : f.Ready i) (u : B →+* A) :
    (h.restrict u).test.a = h.test.a.comp u := by
  apply RingHom.ext; intro x; apply f.gen_injective
  exact (RingHom.congr_fun (h.restrict u).test_gen x).trans (RingHom.congr_fun h.test_gen (u x)).symm

theorem restrict_spec (h : f.Ready i) (u : B →+* A) :
    (h.restrict u).spec = h.spec.comp u := by
  apply RingHom.ext; intro x; apply f.incl.injective
  exact congrArg f.red (RingHom.congr_fun (h.restrict_test u) x)

end Ready

variable [Algebra.FiniteType ℤ A]

theorem eventually_ready (i : A →+* K) : ∀ᶠ f in filter, f.Ready i :=
  eventually_lift_fixed i

theorem eventually_generic (i : A →+* K) (hi : Function.Injective i)
    {P : Test A → Prop} (h : ∀ᶠ t in Test.generic A, P t) :
    ∀ᶠ f in filter, ∃ h : f.Ready i, P h.test := by
  have := hi.isDomain i
  obtain ⟨x,hx,h⟩ := Test.generic_iff.mp h
  have h' := eventually_unit_lift (i x) ((map_ne_zero_iff _ hi).mpr hx)
  filter_upwards [eventually_ready i, h'] with f hr hu
  exact ⟨hr, h _ (hu _ (RingHom.congr_fun hr.test_gen x))⟩

end Fr
end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer

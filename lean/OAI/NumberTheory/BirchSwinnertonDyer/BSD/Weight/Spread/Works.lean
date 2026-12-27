module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Test.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-!
Property `Works` for the trace induction.

Strong generic trace formula comparing Galois trace with point count,
for tests through arbitrary specializations on a dense open.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter
open BSD.Plate

namespace BSD.Weight.Spread

variable {A B : Type} [CommRing A] [CommRing B]

namespace Test

variable (t : Test A)
variable (ℓ : ℕ) [Fact ℓ.Prime]

def trace (X : QP A) : ℚ_[ℓ] :=
  χ ℓ (X.bc t.gen) (t.symm X)

lemma trace_iso {X Y : QP A} (e : X ≅ Y) :
    t.trace ℓ X = t.trace ℓ Y :=
  χ_iso ℓ ((QP.baseChange t.gen).map e.hom) (t.symm_over e.hom)

def Law (X : QP A) (d : ℕ) : Prop :=
  (t.f.q : ℚ_[ℓ]) ^ d * t.trace ℓ X = t.count X

lemma restrict_law (i : B →+* A) (X : QP B) (d : ℕ) :
    (t.restrict i).Law ℓ X d ↔ t.Law ℓ (X.bc i) d := Iff.rfl

lemma law_iso {X Y : QP A} (e : X ≅ Y) (d : ℕ) :
    t.Law ℓ X d ↔ t.Law ℓ Y d := by
  rw [Law, Law, t.trace_iso _ e, t.count_iso e]

end Test

variable (ℓ : ℕ) [Fact ℓ.Prime]

def Works (X : QP A) (d : ℕ) : Prop :=
  ∀ᶠ t in Test.generic A, t.Law ℓ X d

lemma works_iso {X Y : QP A} (e : X ≅ Y) (d : ℕ) :
    Works ℓ X d ↔ Works ℓ Y d := by
  simp_rw [Works, Test.law_iso _ _ e]

lemma works_away [IsDomain A] (X : QP A) (d : ℕ) {x : A} (hx : x ≠ 0) :
    Works ℓ X d ↔ Works ℓ (X.bc (algebraMap A (Localization.Away x))) d :=
  Test.generic_away (Localization.Away x) _ hx

lemma trace_of_works [Algebra.FiniteType ℤ A]
    (i : A →+* K) (hi : Function.Injective i) (X : QP A) {d : ℕ} (h : Works ℓ X d) :
    ∀ᶠ f in Fr.filter, ∃ ha : f.Ready i,
      (f.q : ℚ_[ℓ]) ^ d * χlocal ℓ (X.bc i) f.g = Nat.card (X.space.pt ha.spec) := by
  filter_upwards [Fr.eventually_generic i hi h,
    Fr.tendsto_g.eventually (eventually_χlocal_fixed ℓ X i)] with f hf he
  obtain ⟨ha,hf⟩ := hf
  have hle : χlocal ℓ (X.bc i) f.g = ha.test.trace ℓ X := by
    rw [← ha.test_gen] at he
    nth_rw 1 [← ha.test_gen]
    exact he ha.test.gen_fix
  exact ⟨ha, by rw [hle]; exact hf⟩

lemma finite_works (X : QP A) (h : X.Dim 0) [IsProper X.space.scheme.hom] :
    Works ℓ X 0 := by
  have : Etale X.space.scheme.hom :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mpr h
  refine Eventually.of_forall fun t => ?_
  rw [Test.Law, pow_zero, one_mul, t.count_fixed]
  exact χ_finite _ _ _ (finite_dim_zero X h t.gen)

open BSD.Common
open scoped nonZeroDivisors

lemma works_zero [IsDomain A] (X : QP A) (h : X.Dim 0) :
    Works ℓ X 0 := by
  have := finite_map_dim_zero _ (h.bc (algebraMap A (FractionRing A)))
  obtain ⟨⟨x,hx⟩,h'⟩ := (spreadable_isProper.obj
    (RingNet.locBase (FractionRing A) A⁰) (X := X.space) (by constructor <;> infer_instance)
    (inferInstanceAs (IsProper (X.bc (algebraMap A (FractionRing A))).space.scheme.hom))).exists
  rw [works_away _ _ _ (nonZeroDivisors.ne_zero hx)]
  exact @finite_works _ _ _ _ _ (h.bc _) h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread

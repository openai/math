module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Triangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrCycl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Galois

/-!
Gysin compatibility and additivity.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing BSD.Plate.QP

namespace BSD.Weight

section

variable (A : Type) [CommRing A] [GalTag A] {f : Fr}
    {X Y U : QP K} {i i' : Y ⟶ X} {j : U ⟶ X} {d : ℕ}
    {s : Step X.space f.σ} {t : Step Y.space f.σ} {u : Step U.space f.σ}

private lemma pb (ht : t.Square s i.hom i'.hom) :
    PB (t.qiso Y).inv i' (i.bc f.σ) (s.qiso X).inv :=
  Sch.PtPullback.of (IsPullback.of_horiz_isIso ⟨congrArg Hom.hom (inv_sq i i' ht).symm⟩)

private lemma swap (f : Fr) : swapGal cx (cx.comp f.σ) = f.g := swapGal_qbar f.g

lemma move_gysin (hi : ClosedCodim i d) (x) :
    move A X f.σ (hi.gysin cx A x) =
      ((cycl A f.g)⁻¹).val ^ d • (hi.bc f.σ).gysin cx A (move A Y f.σ x) := by
  rw [← swap]
  exact hi.gal_gysin (.id K) cx (cx.comp f.σ) A x

lemma relMove_purity (hi : ClosedCodim i d) (c : Complement i j) (x) :
    relMove A j f.σ (hi.purity c cx A x) =
      ((cycl A f.g)⁻¹).val ^ d • (hi.bc f.σ).purity (c.bc f.σ) cx A (move A Y f.σ x) := by
  rw [← swap]
  exact hi.relGal_purity c (.id K) cx (cx.comp f.σ) A x

lemma act_gysin (hi : ClosedCodim i d) (hi' : ClosedCodim i' d)
    (ht : t.Square s i.hom i'.hom) (x) :
    act A X s (hi.gysin cx A x) =
      ((cycl A f.g)⁻¹).val ^ d • hi'.gysin cx A (act A Y t x) := by
  rw [act_apply, move_gysin, (Hom.B_linear _ _ _ _).map_smul,
    (hi.bc f.σ).pull_gysin cx hi' (pb ht)]
  rfl

lemma relAct_purity (hi : ClosedCodim i d) (c : Complement i j)
    (ht : t.Over s i.hom) (hu : u.Over s j.hom) (x) :
    relAct A j hu (hi.purity c cx A x) =
      ((cycl A f.g)⁻¹).val ^ d • hi.purity c cx A (act A Y t x) := by
  rw [relAct_apply, relMove_purity, (relBMap_linear _ _ _ _).map_smul,
    (hi.bc f.σ).pull_purity (c.bc _) cx hi c (pb ht) (inv_sq j j hu)]
  rfl

lemma act_gysin_point (h : X.Dim d) (s : Step X.space f.σ)
    (x : X.space.pt (.id K)) (a : A) :
    act A X s ((point_codim h (QP.const _ x)).gysin cx A (bCnst _ A a)) =
      ((cycl A f.g)⁻¹).val ^ d •
        (point_codim h (QP.const _ (s.run x))).gysin cx A (bCnst _ A a) := by
  let t : Step (QP.trivial K).space f.σ := .ofIso (.refl _)
  have w : t.Square s (QP.const _ x).hom (QP.const _ (s.run x)).hom := by
    apply Step.square_of_run f.bijective_σ
    intro _
    change X.space.map _ _ (s.run x) = s.run (X.space.map _ _ x)
    rw [X.space.map_id, X.space.map_id]
  rw [act_gysin A _ (point_codim h (QP.const _ (s.run x))) w, act_bCnst]

end

theorem χ_complement {f : Fr} {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ f.p)
    {X Y U : QP K} {i : Y ⟶ X} {j : U ⟶ X}
    (h : QP.Complement i j) (hi : QP.ClosedCodim i 1)
    {s : Step X.space f.σ} {t : Step Y.space f.σ} {u : Step U.space f.σ}
    (ht : t.Over s i.hom) (hu : u.Over s j.hom) :
    f.q * χ ℓ X s = χ ℓ Y t + f.q * χ ℓ U u := by
  have eq := str_iso_tw (act_linear ℚ_[ℓ] Y t)
    ((relAct_linear ℚ_[ℓ] j hu).smul (cycl ℚ_[ℓ] f.g).val)
    (hi.purity_linear h cx _ _) (hi.purity_bijective h cx _) (by
      intro x
      rw [DG.Hom.smul_apply, relAct_purity _ hi h ht hu, pow_one, smul_smul,
        Units.mul_inv, one_smul])
  rw [str_smul _ (relAct_linear _ _ _), χ_triangle, f.cycl_q ne, mul_sub] at eq
  exact sub_eq_iff_eq_add.mp eq

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer

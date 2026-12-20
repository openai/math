module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.AdicOne
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LocalSetup
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

variable {B : Base} (v : (curve B).Place)

open LocalPoly

section
variable [LocalSetup]

private lemma inertia_iff (σ : v.G) :
    v.Inertia σ ↔ inertia σ :=
  LocalSetup.inertia_iff (places B v) σ

private lemma geometric_iff (σ : v.G) :
    v.Geometric σ ↔ geomFrob v.q σ :=
  LocalSetup.geometric_iff (places B v) σ

open scoped Curve.Place

lemma setup : v.Setup where
  isAlgClosure := by unfold Curve.Place.bar; infer_instance
  localRing := LocalSetup.localRing (places B v)
  frobenius :=
    let ⟨σ,h⟩ := LocalSetup.exists_lift (places B v)
    ⟨σ, (geometric_iff v σ).mpr h⟩

variable {G : AGp (Sp (curve B).K)} (hG : G.AbVar)

private lemma invSpace_eq (ℓ : ℕ) [Fact ℓ.Prime] :
    v.invSpace (av hG) (A.one ℓ) = invSpace G v.K ℓ := by
  refine Submodule.ext fun x => ⟨fun h σ s => ?_, fun h σ s => ?_⟩
  · exact h σ ((inertia_iff v σ).mpr s)
  · exact h σ ((inertia_iff v σ).mp s)

private lemma poly_iff (P : Polynomial ℚ) :
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : (curve B).K) ≠ 0 →
      v.LocalPolynomial (av hG) (A.one ℓ) P) ↔
    IsLocalPoly G v.K v.q P := by
  constructor
  · refine fun h => ⟨LocalSetup.exists_lift (places B v), fun ℓ _ n => (h ℓ n).finite,
      fun ℓ _ n σ s => ?_⟩
    erw [← invSpace_eq v hG ℓ]
    exact (h ℓ n).determinant σ ((geometric_iff v σ).mpr s)
  · refine fun h ℓ _ n => ⟨h.finite ℓ n, fun σ s => ?_⟩
    rw [invSpace_eq v hG ℓ]
    exact h.detEq ℓ n σ ((geometric_iff v σ).mp s)

lemma locals_iff {G : AGp (Sp B.K)} (hG : G.AbVar)
    (P : (curve B).Place → Polynomial ℚ) :
    LocalPolynomials (B := curve B) A.allPrimes (av hG) P ↔
    BSD.LocalPolynomials B G (fun v => P ((places B).symm v)) :=
  ⟨fun h v => (poly_iff ((places B).symm v) hG _).mp (h _),
    fun h v => (poly_iff v hG (P v)).mpr (h (places B v))⟩

end

lemma continuation_iff (P : (curve B).Place → Polynomial ℚ) (n d : Polynomial ℚ) :
    Continuation P n d ↔ BSD.Continuation B (fun v => P ((places B).symm v)) n d := by
  refine and_congr_right fun _ => exists_congr fun _ =>
    forall_congr' fun s => imp_congr_right fun _ =>
      and_congr ⟨fun h v => h ((places B).symm v), fun h v => h (places B v)⟩
        (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact ((places B).symm.hasProd_iff).symm

open Filter Topology

private lemma leading_of_limit {L : ℂ → ℂ} (m : Meromorphic L) {r : ℕ} {c : ℂ}
    (h : BSD.Leading L r c) : Leading L r c := by
  refine ⟨m, ?_, h⟩
  have a : MeromorphicAt (fun z => L z / (z-1)^r) 1 :=
    (m 1).div ((((analyticAt_id.sub analyticAt_const).pow r).meromorphicAt))
  have d := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero a).mp ⟨c,h⟩
  obtain ⟨g,ag,n,e⟩ := (meromorphicOrderAt_eq_int_iff (n := 0) a).mp d
  rw [← WithTop.coe_natCast]
  refine (meromorphicOrderAt_eq_int_iff (m 1)).mpr ⟨g,ag,n, ?_⟩
  filter_upwards [e, self_mem_nhdsWithin] with z hz ne
  rw [zpow_zero, one_smul] at hz
  rw [zpow_natCast, smul_eq_mul, mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr ne))).mp hz

private lemma mero (q : ℕ) (P : Polynomial ℚ) : Meromorphic (atShift q P) := by
  intro z
  apply AnalyticAt.meromorphicAt
  unfold atShift
  simp only [← Polynomial.coe_aeval_eq_eval]
  apply AnalyticAt.aeval_polynomial
  exact ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).cexp'

lemma leading {r : ℕ} {c : ℂ} {n d : Polynomial ℚ}
    (h : BSD.Leading (BSD.lValue B n d) r c) : Leading (L (curve B) n d) r c :=
  leading_of_limit ((mero _ _).div (mero _ _)) h

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison

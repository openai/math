module

public import OAI.NumberTheory.Langlands.FRep.Recognized
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Closure properties of `TraceOK` and `BigGood`

Those involving Chevalley (semisimplicity of tensor products) are separate.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable {q : ℕ} {v : FinPlace F}

theorem TraceOK.prod (h : X.TraceOK) (h' : V.TraceOK) : (X.prod V).TraceOK :=
  ⟨h.1.prod h'.1, h.2.prod h'.2, h.3.prod h'.3⟩

theorem TraceOK.dual (h : X.TraceOK) : X.dual.TraceOK :=
  ⟨h.1.dual, h.2.dual, h.3.dual⟩

theorem TraceOK.of_subquotient (h : X.TraceOK) (h' : V.IsSubquotient X) : V.TraceOK :=
  ⟨h.1.of_subquotient h', h.2.of_subquotient h', h'.semisimple h.3⟩

theorem traceOK_zero : (0 : FRep (QpBar p) (AbsGal F)).TraceOK :=
  ⟨isContinuous_zero, finitelyRamified_zero, semisimple_zero⟩

theorem traceOK_one : (1 : FRep (QpBar p) (AbsGal F)).TraceOK :=
  ⟨isContinuous_one, finitelyRamified_one, semisimple_one⟩

theorem TraceOK.of_embeds (h : X.TraceOK) (h' : V.Embeds X) : V.TraceOK :=
  h.of_subquotient h'.isSubquotient

theorem Iso.traceOK_iff (h : X.Iso V) : X.TraceOK ↔ V.TraceOK :=
  ⟨fun h' => h'.of_embeds h.symm.embeds, fun h' => h'.of_embeds h.embeds⟩

theorem traceOK_pi {I : Type} [Finite I] {Z : I → FRep (QpBar p) (AbsGal F)}
    (h : ∀ i, (Z i).TraceOK) : (pi Z).TraceOK :=
  ⟨isContinuous_pi fun i => (h i).1,
    finitelyRamified_pi_iff.mpr fun i => (h i).2, (semisimple_pi _).mpr fun i => (h i).3⟩

theorem BigGoodPrime.prod (h : X.BigGoodPrime q) (h' : V.BigGoodPrime q) :
    (X.prod V).BigGoodPrime q :=
  fun w hw => ⟨(h w hw).1, (h w hw).2.prod (h' w hw).2⟩

theorem BigGoodPrime.tensor (h : X.BigGoodPrime q) (h' : V.BigGoodPrime q) :
    (X.tensor V).BigGoodPrime q :=
  fun w hw => ⟨(h w hw).1, (h w hw).2.tensor (h' w hw).2⟩

theorem BigGoodPrime.dual (h : X.BigGoodPrime q) :
    X.dual.BigGoodPrime q :=
  fun w hw => ⟨(h w hw).1, (h w hw).2.dual⟩

theorem BigGoodPrime.of_subquotient (h : X.BigGoodPrime q) (h' : V.IsSubquotient X) :
    V.BigGoodPrime q :=
  fun w hw => ⟨(h w hw).1, (h w hw).2.of_subquotient h'⟩

theorem BigGoodPrime.of_embeds (h : X.BigGoodPrime q) (h' : V.Embeds X) :
    V.BigGoodPrime q :=
  fun w hw => ⟨(h w hw).1, (h w hw).2.of_embeds h'⟩

theorem BigGoodPrime.det (h : X.BigGoodPrime q) :
    (line X.det).BigGoodPrime q :=
  fun w hw => ⟨(h w hw).1, (h w hw).2.det⟩

theorem BigGoodPrime.tensorGenerated (h : X.BigGoodPrime q) (h' : X.TensorGenerated V) :
    V.BigGoodPrime q :=
  fun w hw => ⟨(h w hw).1, (h w hw).2.tensorGenerated h'⟩

theorem Iso.bigGoodPrime_iff (h : X.Iso V) : X.BigGoodPrime q ↔ V.BigGoodPrime q :=
  ⟨fun h' => h'.of_embeds h.symm.embeds, fun h' => h'.of_embeds h.embeds⟩

theorem BigGood.prod (h : X.BigGood v) (h' : V.BigGood v) :
    (X.prod V).BigGood v :=
  BigGoodPrime.prod h h'

theorem BigGood.tensor (h : X.BigGood v) (h' : V.BigGood v) :
    (X.tensor V).BigGood v :=
  BigGoodPrime.tensor h h'

theorem BigGood.dual (h : X.BigGood v) :
    X.dual.BigGood v :=
  BigGoodPrime.dual h

theorem BigGood.of_subquotient (h : X.BigGood v) (h' : V.IsSubquotient X) :
    V.BigGood v :=
  BigGoodPrime.of_subquotient h h'

theorem BigGood.of_embeds (h : X.BigGood v) (h' : V.Embeds X) :
    V.BigGood v :=
  BigGoodPrime.of_embeds h h'

theorem BigGood.det (h : X.BigGood v) :
    (line X.det).BigGood v :=
  BigGoodPrime.det h

theorem BigGood.tensorGenerated (h : X.BigGood v) (h' : X.TensorGenerated V) :
    V.BigGood v :=
  BigGoodPrime.tensorGenerated h h'

theorem Iso.bigGood_iff (h : X.Iso V) : X.BigGood v ↔ V.BigGood v :=
  ⟨fun h' => h'.of_embeds h.symm.embeds, fun h' => h'.of_embeds h.embeds⟩

theorem TraceOK.det (h : X.TraceOK) : (line X.det).TraceOK :=
  ⟨(isContinuous_line_iff _).mpr h.1.continuous_det, h.2.det, semisimple_line _⟩

theorem BigGood.absRamIdx (h : X.BigGood v) : v.absRamIdx = 1 :=
  (h v rfl).1

theorem BigGood.unramifiedAt (h : X.BigGood v) : X.UnramifiedAt v :=
  (h v rfl).2

theorem BigGood.good (h : X.BigGood v) (hp : v.p.val ≠ p) : X.Good v :=
  ⟨hp, h.unramifiedAt⟩

theorem FinitelyRamified.eventually_bigGoodPrime (h : X.FinitelyRamified) :
    ∀ᶠ q in cofinite, X.BigGoodPrime q := by
  have h' : ∀ᶠ v : FinPlace F in cofinite, v.absRamIdx = 1 ∧ X.UnramifiedAt v := by
    apply Eventually.and _ h
    simpa only [FinPlace.ramIdx_rat] using FinPlace.eventually_ramIdx ℚ F
  rw [eventually_cofinite] at h' ⊢
  apply (h'.image fun v => v.p.val).subset
  rintro q hq
  by_contra hn
  exact hq fun v hv => not_not.mp fun e => hn ⟨v, e, hv⟩

theorem tendsto_bigGoodPrime :
    Tendsto (fun v : FinPlace F => v.p.val) cofinite cofinite := by
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  apply hi.tendsto_cofinite.comp
  intro s hs
  exact (mem_cofinite.mp hs).preimage' (f := FinPlace.p) fun p _ => FinPlace.finite_over F p

theorem FinitelyRamified.eventually_bigGood (h : X.FinitelyRamified) :
    ∀ᶠ v in cofinite, X.BigGood v :=
  tendsto_bigGoodPrime.eventually h.eventually_bigGoodPrime

theorem TraceOK.eventually_bigGoodPrime (h : X.TraceOK) : ∀ᶠ q in cofinite, X.BigGoodPrime q :=
  h.2.eventually_bigGoodPrime

theorem TraceOK.eventually_bigGood (h : X.TraceOK) : ∀ᶠ v in cofinite, X.BigGood v :=
  h.2.eventually_bigGood

end OAI.NumberTheory.Langlands.FRep

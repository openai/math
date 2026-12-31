module

public import OAI.NumberTheory.Langlands.FRep.TraceBasic
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.FRep.UnramifiedAt.FrobRes
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Trace conditions under finite extension

At degree-one places restriction preserves the norm; the Frobenius trace does
not change (when unramified downstairs).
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

variable (f : ClosureHom F K)

lemma TraceOK.galRes (h : X.TraceOK) : (X.galRes f).TraceOK :=
  ⟨h.1.galRes f, h.2.galRes f,
    (semisimple_comp_iff_of_finiteIndex X f.galMap.toMonoidHom).mpr h.3⟩

private lemma pull {P : FinPlace F → Prop} (h : ∀ᶠ v in degreeOne F, P v) :
    ∀ᶠ w in degreeOne K, P (w.restrict f.base) ∧ w.inertiaDegOf f.base = 1 := by
  rw [eventually_degreeOne_iff] at h ⊢
  have ht : Tendsto (fun w : FinPlace K => w.restrict f.base) cofinite cofinite :=
    .cofinite_of_finite_preimage_singleton (FinPlace.finite_fiber f.base)
  filter_upwards [ht.eventually h] with w hw hd
  have he := FinPlace.q_pow_inertiaDegOf (v := w.restrict f.base) rfl
  obtain ⟨hq, hi⟩ := w.p.property.pow_eq_iff.mp (he.trans hd)
  exact ⟨hw (by rw [hq, w.p_restrict]), hi⟩

lemma FinitelyRamified.eventually_aFrobTrace_galRes (h : X.FinitelyRamified) :
    ∀ᶠ w in degreeOne K, (X.galRes f).aFrobTrace w = X.aFrobTrace (w.restrict f.base) ∧
      w.q = (w.restrict f.base).q := by
  filter_upwards [pull f (show ∀ᶠ v in degreeOne F, X.UnramifiedAt v from
    degreeOne_le_cofinite h)] with w hw
  constructor
  · rw [aFrobTrace, aFrobTrace, ← sum_roots, ← sum_roots]
    change ((X.galRes f).aFrobRoots w).sum = (X.aFrobRoots _).sum
    simp [hw.1.aFrobRoots_galRes f rfl, hw.2]
  · simpa [hw.2] using (FinPlace.q_pow_inertiaDegOf (v := w.restrict f.base) rfl).symm

lemma SameTrace.galRes (h : X.SameTrace ι Y ι') (hx : X.FinitelyRamified) (hy : Y.FinitelyRamified) :
    (X.galRes f).SameTrace ι (Y.galRes f) ι' := by
  filter_upwards [pull f h, hx.eventually_aFrobTrace_galRes f,
    hy.eventually_aFrobTrace_galRes f] with w hw e e'
  rw [e.1, e'.1]
  exact hw.1

lemma TraceField.galRes (h : X.TraceField ι E) (hx : X.FinitelyRamified) :
    (X.galRes f).TraceField ι E := by
  filter_upwards [pull f h, hx.eventually_aFrobTrace_galRes f] with w hw e
  rw [e.1]
  exact hw.1

lemma TraceGrowth.galRes {m : ℕ} (h : X.TraceGrowth β m) (hx : X.FinitelyRamified) :
    (X.galRes f).TraceGrowth β m := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [pull f h, hx.eventually_aFrobTrace_galRes f] with w hw e
  rw [e.1, e.2]
  exact hw.1

lemma ArithmeticBound.galRes (h : X.ArithmeticBound ι E β) (hx : X.FinitelyRamified) :
    (X.galRes f).ArithmeticBound ι E β :=
  let ⟨m, hm, hg⟩ := h.growth
  arithmeticBound_iff.mpr ⟨h.finite, h.nonneg, h.traceField.galRes f hx, m, hm, hg.galRes f hx⟩

lemma IntegralBound.galRes (h : X.IntegralBound ι E β) (hx : X.FinitelyRamified) :
    (X.galRes f).IntegralBound ι E β :=
  integralBound_iff.mpr ⟨h.finite, h.nonneg, h.traceField.galRes f hx, h.growth.galRes f hx⟩

end OAI.NumberTheory.Langlands.FRep

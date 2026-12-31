module

public import OAI.NumberTheory.Langlands.FRep.Arithmetic
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.TwistMore
import OAI.NumberTheory.Langlands.FRep.TateRamification
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Arithmetic bound after twist: elementary properties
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

lemma ArithmeticBound.arithmetic (h : X.ArithmeticBound ι E β) : X.Arithmetic ι :=
  ⟨0, E, β, by simpa⟩

lemma IntegralBound.arithmetic (h : X.IntegralBound ι E β) : X.Arithmetic ι :=
  h.arithmeticBound.arithmetic

namespace Arithmetic

lemma tate (h : X.Arithmetic ι) (n : ℤ) : (X.tate n).Arithmetic ι := by
  obtain ⟨d, E, β, h⟩ := h
  exact ⟨d - n, E, β, by simpa using h⟩

lemma galRes (h : X.Arithmetic ι) (hx : X.FinitelyRamified) (f : ClosureHom F K) :
    (X.galRes f).Arithmetic ι := by
  obtain ⟨d, E, β, h⟩ := h
  exact ⟨d, E, β, X.galRes_tate d f ▸ h.galRes f (hx.tate _)⟩

lemma transfer (h : X.Arithmetic ι) (ht : X.SameTrace ι Y ι') : Y.Arithmetic ι' :=
  let ⟨_, _, _, b⟩ := h; ⟨_, _, _, b.transfer (ht.tate _)⟩

lemma iso (h : X.Arithmetic ι) (e : X.Iso V) : V.Arithmetic ι :=
  let ⟨_, _, _, b⟩ := h; ⟨_, _, _, b.iso (e.tate _)⟩

lemma eventually_bound (h : X.Arithmetic ι) :
    ∀ᶠ d in atTop, ∃ E β, (X.tate d).ArithmeticBound ι E β := by
  obtain ⟨d, E, β, h⟩ := h
  filter_upwards [eventually_ge_atTop d] with n hn
  exact ⟨E, β + ((n - d : ℤ) : ℝ), by simpa using h.tate (sub_nonneg.mpr hn)⟩

lemma traceField (h : X.Arithmetic ι) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ X.TraceField ι E :=
  let ⟨_, _, _, b⟩ := h; ⟨_, b.finite, (traceField_tate_iff _).mp b.traceField⟩

lemma sameTrace (h : X.Arithmetic ι) : X.SameTrace ι X ι :=
  let ⟨_, _, ht⟩ := h.traceField; ht.sameTrace

lemma prod (h : X.Arithmetic ι) (h' : V.Arithmetic ι) : (X.prod V).Arithmetic ι := by
  obtain ⟨d, ⟨E, β, h⟩, D, γ, h'⟩ := (h.eventually_bound.and h'.eventually_bound).exists
  have := h.finite
  have := h'.finite
  refine ⟨d, E ⊔ D, max β γ, ?_⟩
  rw [FRep.tate, twist_prod]
  exact ((h.extend le_sup_left).mono (le_max_left ..)).prod
    ((h'.extend le_sup_right).mono (le_max_right ..))

lemma tensor (h : X.Arithmetic ι) (h' : V.Arithmetic ι) : (X.tensor V).Arithmetic ι := by
  obtain ⟨d, E, β, h⟩ := h
  obtain ⟨d', D, γ, h'⟩ := h'
  have := h.finite
  have := h'.finite
  refine ⟨d + d', E ⊔ D, β + γ, ?_⟩
  rw [FRep.tate, cycloPow, cycloPowOver_add, ← tensor_twist_twist]
  exact (h.extend le_sup_left).tensor (h'.extend le_sup_right)

end Arithmetic

lemma Arithmetic.change (h : X.Arithmetic ι) (j : AlgClosure ℚ →+* QpBar p) :
    X.Arithmetic j := by
  obtain ⟨d, E, β, h⟩ := h
  obtain ⟨g, hg⟩ := exists_gal_emb j ι
  let f := g.toRingHom.toRatAlgHom
  have := h.finite
  have := IntermediateField.finiteDimensional_map (E := E) f
  refine ⟨d, E.map f, β, h.of_traceField ?_⟩
  filter_upwards [h.traceField] with v hv
  obtain ⟨t, ht, he⟩ := hv
  exact ⟨f t, ⟨t, ht, rfl⟩, he.trans (DFunLike.congr_fun hg.symm t)⟩

lemma arithmetic_zero : Arithmetic (F := F) 0 ι :=
  (integralBound_zero F ι ⊥).arithmetic

lemma arithmetic_one : Arithmetic (F := F) 1 ι :=
  (integralBound_one F ι ⊥).arithmetic

lemma arithmetic_tateLine (d : ℤ) : (tateLine F p d).Arithmetic ι :=
  arithmetic_one.tate d

lemma Arithmetic.withTate (h : X.Arithmetic ι) : X.withTate.Arithmetic ι :=
  h.prod (arithmetic_tateLine _)

lemma SameTrace.withTate (h : X.SameTrace ι Y ι') : X.withTate.SameTrace ι Y.withTate ι' :=
  h.prod (sameTrace_tateLine F ι ι' _)

lemma TraceOK.withTate (h : X.TraceOK) : X.withTate.TraceOK :=
  h.prod (traceOK_tateLine _)

lemma ArithmeticBound.withTate (h : X.ArithmeticBound ι E β) :
    X.withTate.ArithmeticBound ι E (max β 1) := by
  have := h.finite
  have t : (tateLine F p 1).IntegralBound ι E 1 := by
    simpa using integralBound_tateLine F ι E (n := 1) zero_le_one
  exact (h.mono (le_max_left ..)).prod (t.arithmeticBound.mono (le_max_right ..))

section

omit [NumberField F]
lemma TensorGenerated.tateLine_all (h : X.TensorGenerated (tateLine F p 1)) (d : ℤ) :
    X.TensorGenerated (tateLine F p d) := by
  induction d using Int.induction_on with
  | zero => rw [tateLine_zero]; exact .one
  | succ _ ih => exact (ih.tensor h).iso (tateLine_tensor ..)
  | pred _ ih =>
    rw [sub_eq_add_neg]
    exact (ih.tensor (h.dual.iso (dual_tateLine ..))).iso (tateLine_tensor ..)

variable (X)

lemma withTate_self : X.withTate.TensorGenerated X :=
  (tensorGenerated_prod_iff.mp TensorGenerated.self).1

lemma withTate_line (d : ℤ) : X.withTate.TensorGenerated (tateLine F p d) :=
  (tensorGenerated_prod_iff.mp TensorGenerated.self).2.tateLine_all d

lemma withTate_tate (d : ℤ) : X.withTate.TensorGenerated (X.tate d) :=
  X.withTate_self.twist (X.withTate_line d)

lemma tate_withTate (d : ℤ) : (X.tate d).withTate.TensorGenerated X := by
  simpa using (X.tate d).withTate_tate (-d)

end

lemma galRes_withTate (X : FRep (QpBar p) (AbsGal F)) (f : ClosureHom F K) : X.withTate.galRes f = (X.galRes f).withTate := by
  rw [withTate, withTate, galRes_prod, galRes_tateLine]

end OAI.NumberTheory.Langlands.FRep

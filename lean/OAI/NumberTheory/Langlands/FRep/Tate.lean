module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.GeoTate
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.FRep.TateRamification
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Tate twists and first traces
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable (X) (n : ℤ) {v : FinPlace F}

theorem aFrobRoots_tate (hv : v.p.val ≠ p) :
    (X.tate n).aFrobRoots v = (X.aFrobRoots v).map (((v.q : QpBar p) ^ n) * ·) := by
  rw [aFrobRoots, tate, roots_twist, cycloPow, v.cycloPowOver_aFrob hv]
  rfl

theorem aFrobTrace_tate (hv : v.p.val ≠ p) :
    (X.tate n).aFrobTrace v = (v.q : QpBar p) ^ n * X.aFrobTrace v := by
  rw [aFrobTrace, tate, char_twist, cycloPow, v.cycloPowOver_aFrob hv]
  rfl

theorem aFrobRoots_tateLine (hv : v.p.val ≠ p) :
    (tateLine F p n).aFrobRoots v = {(v.q : QpBar p) ^ n} := by
  rw [aFrobRoots, tateLine, roots_line, cycloPow, v.cycloPowOver_aFrob hv]

theorem aFrobTrace_tateLine (hv : v.p.val ≠ p) :
    (tateLine F p n).aFrobTrace v = (v.q : QpBar p) ^ n := by
  rw [aFrobTrace, tateLine, char_line, cycloPow, v.cycloPowOver_aFrob hv]

theorem gFrobRoots_tate (hv : v.p.val ≠ p) :
    (X.tate n).gFrobRoots v = (X.gFrobRoots v).map (((v.q : QpBar p) ^ (-n)) * ·) := by
  rw [gFrobRoots, tate, roots_twist, cycloPow, v.cycloPowOver_gFrob hv]
  rfl

theorem gFrobTrace_tate (hv : v.p.val ≠ p) :
    (X.tate n).gFrobTrace v = (v.q : QpBar p) ^ (-n) * X.gFrobTrace v := by
  rw [gFrobTrace, tate, char_twist, cycloPow, v.cycloPowOver_gFrob hv]
  rfl

theorem gFrobRoots_tateLine (hv : v.p.val ≠ p) :
    (tateLine F p n).gFrobRoots v = {(v.q : QpBar p) ^ (-n)} := by
  rw [gFrobRoots, tateLine, roots_line, cycloPow, v.cycloPowOver_gFrob hv]

theorem gFrobTrace_tateLine (hv : v.p.val ≠ p) :
    (tateLine F p n).gFrobTrace v = (v.q : QpBar p) ^ (-n) := by
  rw [gFrobTrace, tateLine, char_line, cycloPow, v.cycloPowOver_gFrob hv]

variable {X}

theorem TraceOK.tate (h : X.TraceOK) : (X.tate n).TraceOK :=
  ⟨h.1.tate _, h.2.tate _, h.3.twist _⟩

theorem traceOK_tateLine : (tateLine F p n).TraceOK :=
  ⟨isContinuous_tateLine _ _ _, finitelyRamified_tateLine .., semisimple_line _⟩

private theorem ne (p : ℕ) : ∀ᶠ v in degreeOne F, v.p.val ≠ p :=
  (tendsto_bigGoodPrime.eventually (eventually_cofinite_ne p)).degreeOne

variable (F ι ι' E) {n}

theorem sameTrace_tateLine (n : ℤ) :
    (tateLine F p n).SameTrace ι (tateLine F p' n) ι' := by
  filter_upwards [ne p, ne p'] with v hv hv'
  refine ⟨(v.q : AlgClosure ℚ) ^ n, ?_, ?_⟩
  · rw [aFrobTrace_tateLine n hv, map_zpow₀, map_natCast]
  · rw [aFrobTrace_tateLine n hv', map_zpow₀, map_natCast]

theorem traceField_tateLine (n : ℤ) : (tateLine F p n).TraceField ι E := by
  filter_upwards [ne p] with v hv
  refine ⟨(v.q : AlgClosure ℚ) ^ n, E.pow_mem (E.natCast_mem _) _, ?_⟩
  rw [aFrobTrace_tateLine n hv, map_zpow₀, map_natCast]

theorem integralBound_tateLine [FiniteDimensional ℚ E] (hn : 0 ≤ n) :
    (tateLine F p n).IntegralBound ι E n := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine ⟨inferInstance, by positivity, 1, zero_le_one, ?_⟩
  filter_upwards [ne p] with v hv
  refine ⟨(v.q : AlgClosure ℚ) ^ n, pow_mem (E.natCast_mem v.q) n, ?_, ?_, ?_⟩
  · rw [aFrobTrace_tateLine _ hv, map_pow, map_natCast, zpow_natCast]
  · exact (isIntegral_natCast _).pow _
  · rw [Int.cast_natCast, Real.rpow_natCast, one_mul]
    exact (hasAllNorm_natCast _).le.pow n

variable {F ι ι' E}

theorem IntegralBound.tate (h : X.IntegralBound ι E β) (hn : 0 ≤ n) :
    (X.tate n).IntegralBound ι E (β + n) :=
  letI := h.finite
  (h.tensor (integralBound_tateLine F ι E hn)).iso (X.tensor_tateLine n)

theorem ArithmeticBound.tate (h : X.ArithmeticBound ι E β) (hn : 0 ≤ n) :
    (X.tate n).ArithmeticBound ι E (β + n) :=
  letI := h.finite
  (h.tensor (integralBound_tateLine F ι E hn).arithmeticBound).iso (X.tensor_tateLine n)

variable (n)

theorem SameTrace.tate (h : X.SameTrace ι Y ι') :
    (X.tate n).SameTrace ι (Y.tate n) ι' :=
  (h.tensor (sameTrace_tateLine F ι ι' n)).congr (X.tensor_tateLine n) (Y.tensor_tateLine n)

theorem TraceField.tate (h : X.TraceField ι E) : (X.tate n).TraceField ι E :=
  (h.tensor (traceField_tateLine F ι E n)).iso (X.tensor_tateLine n)

theorem sameTrace_tate_iff :
    (X.tate n).SameTrace ι (Y.tate n) ι' ↔ X.SameTrace ι Y ι' :=
  ⟨fun h => by simpa using h.tate (-n), fun h => h.tate _⟩

theorem traceField_tate_iff :
    (X.tate n).TraceField ι E ↔ X.TraceField ι E :=
  ⟨fun h => by simpa using h.tate (-n), fun h => h.tate _⟩

theorem traceOK_tate_iff :
    (X.tate n).TraceOK ↔ X.TraceOK :=
  ⟨fun h => by simpa using h.tate (-n), fun h => h.tate _⟩

end OAI.NumberTheory.Langlands.FRep

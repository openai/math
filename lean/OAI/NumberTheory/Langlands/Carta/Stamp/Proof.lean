module

public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.LocalTateAPI
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.Carta.Stamp.API
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.LocalWeil.FrobTest
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Line
import OAI.NumberTheory.Langlands.Param.FiniteLInd
import OAI.NumberTheory.Langlands.Param.Correction
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.FRep.Continuity
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.FiniteRS.IsMeasure
import OAI.NumberTheory.Langlands.BZ.WhScale
import OAI.NumberTheory.Langlands.BZ.WhittakerBasic
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.ParamBlocks
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.HilbRep.SmBasic

/-!
# Proof of calibration and credentials

* We take the Weil trace and gamma factor from the project LLC (Paper 6).
* For the induction test we combine induction compatibility of `L` and epsilon,
  also from the project.
* To certify integral tests, Tate's functional equation applies in a strip. For adjacent ranks,
  gamma on Weil support agrees with pair gamma (the monodromy correction cancels out). So
  the balanced functional equation applies to give the relation as meromorphic functions;
  continuing the primal integral to one therefore continues the turned integral to signed
  gamma, and we read off both in regions of convergence.
* We give smooth-dual credentials, etc., and deduce the saturation clause by
  taking the Weil parameter itself, extended trivially on SU(2).
* Finally we issue stamps to finite components of cusp representations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta.Stamp

open Langlands

open Langlands.GlobalLanglandsGroup Langlands.BZ Langlands.FiniteRS
open _root_.MeasureTheory Filter _root_.Topology

set_option autoImplicit false

/-! The foundation is provided by our arithmetic definitions and local class field theory. -/

section

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

private theorem conventions : Conventions K where
  borel _ _ _ := ⟨inferInstance, inferInstance⟩
  unip _ := MGL.mem_unip
  block _ := MGL.embedUL_apply _ _
  long := MGL.long_apply
  contra _ := rfl
  simple := MGL.simpleSum_succ
  irred π := by
    rw [SmRep.irred_iff]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · intro h H stable
      exact (h ⟨H, fun g _ h => stable g _ h⟩).imp
        (congrArg SmRep.Sub.toSubmodule) (congrArg SmRep.Sub.toSubmodule)
    · intro h H
      exact (h H.toSubmodule fun g _ h => H.stable g h).imp
        (fun h => SmRep.Sub.toSubmodule_injective h) (fun h => SmRep.Sub.toSubmodule_injective h)
  sm π := by
    refine ⟨π.smVal, π.smVal_injective, π.smVal_ρ, fun w => ?_⟩
    rw [← HilbRep.mem_smSub]
    constructor
    · rintro ⟨v, rfl⟩
      exact v.2
    · exact fun h => ⟨⟨w, h⟩, rfl⟩

open Langlands.LocalWeil

variable [IsUltrametricDist K]

private theorem arithmetic [LocalReciprocity] : Arithmetic K where
  closure := inferInstance
  norm x := norm_algebraMap'' x
  absolute := ⟨IsAbsoluteValue.toAbsoluteValue (norm : AlgClosure K → ℝ), fun _ => rfl⟩
  integers _ := Iff.rfl
  residue := one_lt_resCard K
  finite := absDegree_pos K
  character := ⟨_, stdCharacter_ne_one K⟩
  prolong f := ⟨ClosureHom.of f, rfl⟩
  embedding := (pair_test K).1
  frobenius := by
    obtain ⟨w, hw⟩ := surjective_degree K (.ofAdd 1)
    have h : (degree K w).toAdd = 1 := congrArg Multiplicative.toAdd hw
    refine ⟨w, h, ?_⟩
    simpa [FrobTest] using ((pair_test K).2.2 _ 1).mp ⟨w, rfl, h⟩
  inertia σ := by
    simpa [FrobTest] using (pair_test K).2.2 σ 0
  class_norm w := by
    have h : 0 < (resCard K : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (one_lt_resCard K)
    rw [LocalReciprocity.modulus_classGeom, ntime_apply_na, mul_comm,
      ← Real.rpow_def_of_pos h, Real.rpow_intCast]

variable {K}
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private theorem restriction [LocalReciprocity] (f : ClosureHom K L) (h : Continuous f.base) :
    Restriction f (map f h) where
  finite := f.base.finite_of_continuous_local h
  weil w x := by rw [toGalois_map, f.bar_galMap]
  commute w := LocalReciprocity.classGeom_map f h w

public theorem foundation_of_classField [LocalReciprocity] : Foundation where
  arithmetic K _ _ _ := ⟨arithmetic K, conventions K⟩
  restriction f hf := ⟨_, restriction f hf⟩

end

/-!
We give the gamma calibration apart from Tate's thesis, and relate to gamma factors of pairs.
We proceed directly from properties of the local correspondence in Paper 6, mostly following
arguments there, especially `GlobalLanglandsGroup.ScRec.Correction`.
-/

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private def wg (ψ : AddCharacter K) (P : Param (LocalWeil K)) : MerUnits :=
  weilEpsilon ψ P * ((P.dual.sp 0).L.reflect 1 / (P.sp 0).L)

/-- We read gamma as a function of trace. -/
private def factors : Factors where
  gamma ψ t := wg ψ (Function.invFun Param.char t)

private theorem evalGamma (ψ : AddCharacter K) (P : Param (LocalWeil K)) :
    factors.gamma ψ P.char = wg ψ P := by
  change (wg ψ (Function.invFun Param.char _) : ℂ → ℂ) = _
  rw [Function.leftInverse_invFun Param.char_injective P]

variable {ψ : AddCharacter K} (hψ : ψ ≠ 1)

section

variable [LocalReciprocityGL]
include hψ

private theorem wg_add (P Q : Param (LocalWeil K)) :
    wg ψ (P + Q) = wg ψ P * wg ψ Q := by
  have he := (LocalReciprocityGL.canonical K).isWeilEpsilon hψ
  unfold wg
  rw [he.add, Param.dual_add, Param.add_sp, Param.add_sp, Param.L_add, Param.L_add, map_mul,
    mul_div_mul_comm, mul_mul_mul_comm]

private theorem regular : Regular (factors.gamma ψ) where
  nonzero X h := by
    let P : Param (LocalWeil K) := ⟨X.char, X, h, rfl⟩
    rw [show X.char = P.char from rfl, evalGamma]
    exact ⟨(wg ψ P).meromorphic, (wg ψ P).eventually_ne_zero⟩
  add X Y h h' z := by
    let P : Param (LocalWeil K) := ⟨X.char, X, h, rfl⟩
    let Q : Param (LocalWeil K) := ⟨Y.char, Y, h', rfl⟩
    rw [show X.char = P.char from rfl, show Y.char = Q.char from rfl,
      ← Param.char_add, evalGamma, wg_add hψ, evalGamma, evalGamma]
    exact MerUnits.eventuallyEq_mul _ _ _

private theorem gamma_pair (π τ : BZ.Irr K) :
    factors.gamma ψ ((localRec π).weilPart.char * (localRec τ).weilPart.char) =
      FiniteRS.pairGamma ψ π τ := by
  rw [← Param.char_mul, evalGamma]
  congr 1
  have R := LocalReciprocityGL.isRec K
  rw [wg, FiniteRS.pairGamma_eq, ← Param.weilPart_mul,
    ← Param.monodromyCorrection_mul, ← R.L, ← R.L, R.dual, R.dual, Param.dual_mul,
    ← mul_assoc, ← parameterEpsilon, LocalReciprocityGL.epsilon hψ, mul_div_assoc]

variable [LocalReciprocity]

private theorem gamma_line (χ : LocalChar K) :
    factors.gamma ψ (line χ) = χ.gamma ψ := by
  have h1 : line χ = χ.toParam.char := rfl
  have hL (χ : LocalChar K) : (χ.toParam.sp 0).L = χ.L := by
    rw [Param.L, LocalChar.eulerRoots_sp_zero_toParam, LocalChar.L_finite]; rfl
  rw [h1, evalGamma, LocalChar.gamma_eq, wg,
    ((LocalReciprocityGL.canonical K).isWeilEpsilon hψ).line χ,
    LocalChar.dual_toParam, hL, hL, mul_div_assoc]

end

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

variable (f : ClosureHom K L) (hf : Continuous f.base)

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private theorem induced (χ : LocalChar L) :
    ∃ X, FromLine (LocalWeil.map f hf) χ X ∧
      X.char = (χ.toParam.ind (LocalWeil.map f hf)).char := by
  let x := χ.comp (LocalWeil.classGeom L)
  let y := (Units.coeHom ℂ).comp x.toMonoidHom
  let Y := FRep.line y
  have hY : Y.IsContinuous :=
    (FRep.isContinuous_line_iff _).mpr (Units.continuous_val.comp x.continuous)
  let r := LocalWeil.map f hf
  have hr : Param.GoodInd r := Line.good f hf
  let := hr.finiteIndex
  refine ⟨Y.ind r.toMonoidHom, ?_, ?_⟩
  · refine ⟨hY.ind hr.isOpenEmbedding, LinearMap.pi (Y.indEval _), ?_, ?_, ?_⟩
    · intro a b h
      exact FRep.ind_ext (congrFun h)
    · intro F
      constructor
      · rintro ⟨a, rfl⟩ w g
        exact Y.indEval_mul r.toMonoidHom w g a
      · intro h
        have hF : ∀ w g, F (r w * g) = Y.ρ w (F g) := h
        exact ⟨FRep.indMk F hF, funext (FRep.indEval_mk (X := Y) (f := r.toMonoidHom) F hF)⟩
    · exact fun h a g => Y.indEval_ρ _ _ _ _
  · exact (Param.char_ind_of_char _ hr Y (funext fun w => (FRep.char_line y w).symm)).symm

private theorem div_eval {A B C D : MerUnits} (h : A / B = C / D) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, A s / B s = C s / D s := by
  filter_upwards [B.eventually_ne_zero z, D.eventually_ne_zero z] with s hb hd
  rw [← MerUnits.div_apply _ hb, h, MerUnits.div_apply _ hd]

variable [LocalReciprocityGL]
include hψ hf

private theorem wg_ind {φ : AddCharacter L} (h : Line.Trace ψ φ f)
    (P Q : Param (LocalWeil L)) (hd : P.dim = Q.dim) :
    wg ψ (P.ind (LocalWeil.map f hf)) / wg ψ (Q.ind (LocalWeil.map f hf)) =
      wg φ P / wg φ Q := by
  have g := Line.good f hf
  have c := LocalWeil.compatible_map f hf
  unfold wg
  simp only [Param.dual_ind, ← Param.ind_sp _ g, Param.L_ind _ g c]
  rw [mul_div_mul_comm, LocalReciprocityGL.induction_dim_zero f hf hψ h hd,
    ← mul_div_mul_comm]

variable [LocalReciprocity]

private theorem gamma_inductive : Inductive factors f ψ := by
  obtain ⟨φ, h⟩ := Line.exists_trace ψ f hf
  refine ⟨_, φ, restriction f hf, h.ne_one hf hψ, h, fun χ => ?_⟩
  obtain ⟨X, hx, hx'⟩ := induced f hf χ
  obtain ⟨Y, hy, hy'⟩ := induced f hf 1
  refine ⟨X, Y, hx, hy, ?_⟩
  have eq (χ : LocalChar L) : line χ = χ.toParam.char := rfl
  rw [hx', hy', eq χ, eq 1, evalGamma, evalGamma, evalGamma, evalGamma]
  exact div_eval (wg_ind hψ f hf h _ _ (by simp))

end

/-! The Tate test is provided by local Tate theory in a strip of convergence. -/

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

section

variable [MeasurableSpace K] [BorelSpace K]

private theorem fourier (ψ : AddCharacter K) {f : K → ℂ} (hf : IsLocalSB f) (y : K) :
    Integral ψ.haar (fun x => f x * (ψ (x * y) : ℂ)) (ψ.fourier f y) := by
  have hc := (isLocalSB_iff_of_totallyDisconnected.mp hf).2
  simp_rw [mul_comm (f _)]
  have hi : Integrable f ψ.haar := hf.continuous.integrable_of_hasCompactSupport hc
  exact ⟨AddCharacter.integrable_fourierWith _ hi y, rfl⟩

omit [IsUltrametricDist K] in
private theorem zeta_integral [LocalTateAt K] (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {f : K → ℂ} (hf : IsLocalSB f) (s : ℂ) (hs : 0 < s.re + χ.exponent) :
    Integral μ (fun x => f x * (χ x : ℂ) * (modulus K x : ℂ) ^ s) (χ.zeta μ f s) := by
  have he (x : Kˣ) : (modulus K x : ℂ) ^ s = (LocalChar.normPow K s x : ℂ) := by
    have hx := LocalChar.modulus_pos K x
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, mul_comm]
    rfl
  simp_rw [he]
  exact ⟨LocalTateAt.integrable χ μ hf hs, rfl⟩

end

private theorem tateTest [LocalTateAt K] {ψ : AddCharacter K} (hψ : ψ ≠ 1) (χ : LocalChar K) :
    TateTest ψ χ (χ.gamma ψ) := by
  intro _ _
  let μ : Measure Kˣ := Measure.haar
  obtain ⟨f, hf, he⟩ := LocalTateAt.exists_zetaMer_eq_L χ μ
  have hg := AddCharacter.fourier_sb hψ hf
  obtain ⟨hf₁, hf₂⟩ := isLocalSB_iff_of_totallyDisconnected.mp hf
  obtain ⟨hg₁, hg₂⟩ := isLocalSB_iff_of_totallyDisconnected.mp hg
  refine ⟨ψ.haar, μ, _, _, inferInstance, inferInstance,
    hf₁, hf₂, hg₁, hg₂, fourier ψ hf, fun y => ?_, ?_⟩
  · rw [← AddCharacter.fourier_twice hψ hf]
    exact fourier ψ hg y
  let z : ℂ := ((1 / 2 - χ.exponent : ℝ) : ℂ)
  have ha : ∀ᶠ s : ℂ in 𝓝[≠] z, s.re + χ.exponent ∈ Set.Ioo 0 1 :=
    (Complex.continuous_re.add continuous_const).continuousAt.continuousWithinAt.eventually
      (isOpen_Ioo.mem_nhds (by norm_num [z]))
  refine ⟨z, ?_⟩
  filter_upwards [ha, χ.L.eventually_ne_zero z] with s hs hl
  refine ⟨χ.zeta μ f s, ?_, zeta_integral χ μ hf s hs.1, ?_⟩
  · rw [← LocalTateAt.zetaMer_apply χ μ hf hs.1, he]; exact hl
  · rw [← LocalTateAt.isGamma χ hψ μ inferInstance f hf s hs]
    exact zeta_integral _ μ hg _ (by
      rw [Complex.sub_re, Complex.one_re, LocalChar.exponent_inv, ← sub_eq_add_neg,
        sub_sub, sub_pos]
      exact hs.2)

end

/-! The adjacent test for pair gamma follows from the balanced functional equation. -/

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {m : ℕ}

private theorem generic_iff (π : SmRep (MGL m K)) :
    Generic π ↔ π.Irred ∧ (Irr.ofRep π).Generic := by
  constructor
  · rintro ⟨hi, ψ, hψ, h⟩
    exact ⟨hi, (Irr.generic_ofRep_iff hi hψ).mpr h⟩
  · rintro ⟨hi, h⟩
    have hψ := stdCharacter_ne_one K
    exact ⟨hi, _, hψ, (Irr.generic_ofRep_iff hi hψ).mp h⟩

private theorem tendsto_one_sub :
    Tendsto (fun s => 1 - s) (comap Complex.re atBot) (comap Complex.re atTop) := by
  rw [tendsto_comap_iff, tendsto_atTop]
  intro b
  filter_upwards [tendsto_comap.eventually (eventually_le_atBot (1 - b))] with s hs
  simpa [le_sub_comm] using hs

private theorem adjacentTest [Theory] {ψ : AddCharacter K} (hψ : ψ ≠ 1) (hm : 0 < m)
    {π : SmRep (MGL (m + 1) K)} {τ : SmRep (MGL m K)}
    (hπ : Generic π) (hτ : Generic τ) :
    AdjacentTest ψ π τ (pairGamma ψ (Irr.ofRep π) (Irr.ofRep τ)) := by
  refine ⟨_, Irr.hasCentral_ofRep hτ.1, ?_⟩
  intro _ _
  have hμ := isMeasure_unipLocalQ m K
  obtain ⟨dn, dg, hn, hg, h⟩ := hμ.qhaar
  have B := Theory.balanced .adj hψ ((generic_iff _).mp hπ).2
    ((generic_iff _).mp hτ).2 hm rfl rfl hμ
  obtain ⟨W, hw, V, hv, Φ, hΦ, hi⟩ := B.test
  obtain ⟨I, h₁, h₂⟩ := B.fe hw hv hΦ
  rw [h₁.unique hi, mul_one] at h₂
  refine ⟨dn, dg, _, hn.haar, hg.haar, h, W, ?_, V, ?_, ?_, ?_⟩
  · rw [← Whittaker_congr (Irr.isIso_ofRep hπ.1)]
    exact hw
  · rw [← Whittaker_congr (Irr.isIso_ofRep hτ.1)]
    exact hv
  · exact hi.mono fun s hs => ⟨hs.1, hs.2.2.symm⟩
  · filter_upwards [tendsto_one_sub.eventually h₂] with s hs
    refine ⟨hs.1, hs.2.2.symm.trans ?_⟩
    rw [Mer.reflect_apply, sub_sub_cancel]
    change signedGamma _ _ _ s = _
    rw [signedGamma, MerUnits.const_mul_apply]
    simp

end

/-! We make a sealed book from the local correspondence. -/

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : ℕ}

private def support (π : SmRep (MGL n K)) : LocalWeil K → ℂ :=
  (localRec (Irr.ofRep π)).weilPart.char

omit [LocalFld K] [IsUltrametricDist K] in
private theorem dual_range (π : SmRep (MGL n K)) (f : π →ₗ[ℂ] ℂ) :
    f ∈ Set.range π.eval ↔ ∀ᶠ g in 𝓝 1, ∀ v, f (π.ρ g⁻¹ v) = f v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (π.dual.smooth x).mono fun g hg v => by rw [← π.eval_ρ, hg]
  · intro h
    have h' : ∀ᶠ g in 𝓝 1, π.ρ.dual g f = f := h.mono fun g hg => LinearMap.ext hg
    exact ⟨⟨f, h'⟩, rfl⟩

variable [LocalReciprocityGL]

private theorem represents (π : SmRep (MGL n K)) (h : π.Irred) :
    Represents π (support π) := by
  let P := localRec (Irr.ofRep π)
  have R := LocalReciprocityGL.isRec K
  refine ⟨P.weilPart.rep, P.weilPart.isContinuous_rep, ?_, P.weilPart.char_rep.symm,
    _, Irr.hasCentral_ofRep h, ?_⟩
  · simp [P, R.dim]
  · exact fun w => (P.det_eq_weilPart (w, 1)).symm.trans (R.det _ _)

private theorem dual (π : SmRep (MGL n K)) (h : π.Irred) (w : LocalWeil K) :
    support π.dual w = support π w⁻¹ := by
  rw [support, ← Irr.dual_ofRep h, (LocalReciprocityGL.isRec K).dual, Param.weilPart_dual,
    Param.char_dual]
  rfl

private theorem twist (π τ : SmRep (MGL n K)) (h : π.Irred) (χ : LocalChar K)
    (e : π ≃ₗ[ℂ] τ)
    (he : ∀ g v, τ.ρ g (e v) = (χ (MGL.det g) : ℂ) • e (π.ρ g v)) :
    support τ = support π * line χ := by
  have hi : (π.detTwist χ).IsIso τ := ⟨⟨e, fun g v => (e.map_smul _ _).trans (he g v).symm⟩⟩
  rw [support, ← Irr.ofRep_congr hi, ← Irr.twist_ofRep h, (LocalReciprocityGL.isRec K).twist,
    Param.weilPart_mul, Param.weilPart_sp_zero]
  rfl

variable [Classification K]

private theorem saturated (X : FRep ℂ (LocalWeil K)) (hu : X.UNITARY) :
    ∃ π : SmRep (MGL X.dim K), Generic π ∧ support π = X.char := by
  have hc := hu.isContinuous
  have R := LocalReciprocityGL.isRec K
  obtain ⟨x, hx⟩ := R.bijective.2 ((X.toParam hc).sp 0)
  have hd : x.rank = X.dim := by
    rw [← R.dim x, hx]
    simp
  have ht : x.Tempered := by
    rw [← R.unitary x, hx, Param.unitary_sp]
    exact hu.unitary_toParam
  refine ⟨x.repAt hd, (generic_iff _).mpr ⟨x.irred_repAt hd, ?_⟩, ?_⟩
  · rw [x.ofRep_repAt hd]
    exact ht.generic
  · rw [support, x.ofRep_repAt hd, hx, Param.weilPart_sp_zero]
    rfl

variable [LocalReciprocity] [LocalTate]

private theorem calibrated : Calibrated factors where
  localTest ψ h := by
    refine ⟨regular h, fun χ => ?_⟩
    rw [gamma_line h χ]
    exact tateTest h χ
  descent f hf ψ h := gamma_inductive h f hf

variable [FiniteRS.Theory]

private def book : Book K := ⟨factors, support⟩

private theorem sealed : (book (K := K)).Sealed where
  foundation := foundation_of_classField
  gamma := calibrated
  represents _ π h := represents π h.1
  adjacent hm π τ hπ hτ ψ hψ := by
    change AdjacentTest ψ π τ (factors.gamma ψ (support π * support τ))
    rw [support, support, gamma_pair hψ]
    exact adjacentTest hψ hm hπ hτ
  saturated X _ hc hb := saturated X (X.UNITARY_iff.mpr ⟨hc, hb⟩)
  twist _ π τ hπ _ := twist π τ hπ.1
  dual _ π hπ := ⟨_, _, π.eval_injective, π.eval_ρ, dual_range π, dual π hπ.1⟩

variable (K) in
public theorem exists_book_of_local :
    ∃ b : Book K, b.Sealed ∧
      ∀ {n : ℕ}, 0 < n → ∀ (π : SmRep (MGL n K)), Generic π →
        b.ink π = (localRec (Irr.ofRep π)).weilPart.char :=
  ⟨book, sealed, fun _ _ _ => rfl⟩

end

/-! We obtain credentials for cuspidal parameters. -/

section

public theorem ready_of_ramanujan [HasNonarchAdmissibility] (classify : AllClassification)
    (ram : ∀ (F : Type) [Field F] [NumberField F], Ramanujan F ⊤)
    (available : Available) : Ready := by
  intro F _ _ n _ P v π hπ
  have := classify v.Comp
  have ht : (P.loc v).toIrr.Tempered :=
    (HilbDual.tempered_nonarch _).mp (ram F n le_top P v)
  have eq : Irr.ofRep π.sm = (P.loc v).toIrr := Irr.ofRep_congr hπ.sm
  have hg : Generic π.sm := by
    rw [generic_iff, eq]
    exact ⟨hπ.sm.irred_iff.mpr (P.loc v).sm_irred, ht.generic⟩
  obtain ⟨b, hb, h⟩ := available v.Comp
  refine ⟨b, hb, hg, ?_⟩
  rw [h (NeZero.pos n) π.sm hg, eq]
  rfl

end

end OAI.NumberTheory.Langlands.Carta.Stamp

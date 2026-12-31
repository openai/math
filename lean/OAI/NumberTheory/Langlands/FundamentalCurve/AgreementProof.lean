module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Agreement
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.AnomalyBasic

/-! # From saturation on blocks to the tape clause -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED Renewal

attribute [local instance] InnerProductSpace.complexToReal

private theorem span_mode
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Submodule ℂ E} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {x} (hx : x ∈ W) :
    x ∈ Submodule.span ℝ (Set.range (fun i => (b i).val)) := by
  let j := W.subtype.restrictScalars ℝ
  have eq : Set.range (fun i => (b i).val) = j '' Set.range b :=
    Set.range_comp j b
  rw [eq, ← Submodule.map_span]
  exact ⟨⟨x,hx⟩, by rw [← b.coe_toBasis, b.toBasis.span_eq]; trivial, rfl⟩

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {c : Bool}

section
variable {d : Type} [Fintype d]
variable {v : (d → ℂ) →ₗ[ℂ] m.height s c}
  {F : Parade P L G d}

local notation "V" => m.heightRep s c

private theorem oneMode
    (h : l.RunSetup m)
    (spec : MotionSpectrum m s c)
    (sat : SaturationClaims l m s c)
    (r : F.Realizes l m s v)
    (p : TimeMode G)
    (hp : (V).mode p ⊔ (V).mode p.dual ≤ LinearMap.range v)
    {w} (hw : 0 < w)
    (x y) (hx : v x ∈ ((V).mode p ⊔ (V).mode p.dual : Submodule ℂ (m.height s c))) :
    s.vomega (F.domain w) (F.T w) x y = s.omega (v x) (v y) := by
  let W : Submodule ℂ (m.height s c) := (V).mode p ⊔ (V).mode p.dual
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hp
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ _
  let b := stdOrthonormalBasis ℝ W
  exact sat.omega (fun i => (b i).val)
    b.orthonormal (spec.hasWaves_basis h p b) r (fun i => hp (b i).property)
    x y (span_mode b hx) hw

private theorem sumModes
    (h : l.RunSetup m)
    (spec : MotionSpectrum m s c)
    (sat : SaturationClaims l m s c)
    (r : F.Realizes l m s v)
    {w} (hw : 0 < w)
    (e : Elastic v (s.vomega (F.domain w) (F.T w)))
    (x y) (hx : v x ∈ coveredModes V (LinearMap.range v)) :
    s.vomega (F.domain w) (F.T w) x y = s.omega (v x) (v y) := by
  obtain ⟨B,hB⟩ := e.bilin
  let P (z : m.height s c) := ∃ a, v a = z ∧ B a y = s.omega (v a) (v y)
  have zero : P 0 := ⟨0, by simp⟩
  have add (z u) (hz : P z) (hu : P u) : P (z + u) := by
    obtain ⟨a,rfl,ha⟩ := hz
    obtain ⟨b,rfl,hb⟩ := hu
    exact ⟨a+b, by simp [ha,hb]⟩
  have mem : P (v x) := by
    refine Submodule.iSup_induction (motive := P) _ hx ?_ zero add
    intro p z hz
    refine Submodule.iSup_induction (motive := P) _ hz ?_ zero add
    intro hp u hu
    obtain ⟨a,rfl⟩ := hp hu
    exact ⟨a,rfl,(hB a y).symm.trans (oneMode h spec sat r p hp hw a y hu)⟩
  obtain ⟨a,ha,k⟩ := mem
  rw [← e.eq_left ha, hB, k, ha]

end

public theorem TapeAgreement.of_spectrum
    [Division.Laws] [PencilExtension.{0}]
    [SaturationAPI] [StageAPI] [ParadeAPI]
    (h : l.RunSetup m) (hs : s.Valid)
    (ec : ∃ Λ, R.EC Λ)
    (spec : MotionSpectrum m s c) :
    TapeAgreement l m s c := by
  intro d _ v F r w hw
  have facts := ParadeAPI.facts h hs r.toValid
  have e := (StageAPI.sharp h hs).elastic (m.heightRep s c) v r.toValid r.shift_eq hw
  have skew x y := (facts.vertical hw).vomega_swap hs x y
  have left := sumModes h spec (SaturationAPI.claims ec h hs c) r hw e
  refine ⟨facts.tape_gram_score r.shift_eq hw, e, skew, ?_⟩
  intro x y h
  rcases h with hl|hr
  · exact left x y hl
  · rw [skew x y, left y x hr]
    exact (s.skew.skew _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Market
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.MotionArtin
import OAI.NumberTheory.Langlands.BlochKato.TP.ColorFactor

/-!
# Quoting a fee for a pair of colors

Use the economic axiom on finite quotients. We also omit from the bill any
places at which small-time motion stabilizers project trivially on colors.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

open scoped NNReal
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Small-time inertia rule. -/
def Echo (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] :=
  ∀ (q : FinPlace ℚ) (x : PlacePt K), x.rational = q.toPlace →
    ∀ z ∈ x.D, |z.1.toAdd| < Real.log (q.p.val : ℝ) →
      ∃ (g : AbsGal ℚ), ∃ τ ∈ AbsGal.inertia q.Comp,
        gal K z = g * q.loc.galMap τ * g⁻¹

namespace Quotes

variable {A : Type}

/-- Two separated colors, in a time interval of length < B. -/
structure Bands (χ : AbsGal ℚ → A) (B H : ℝ) (F G : Profile K) : Prop where
  nonneg : 0 ≤ H
  left : ∀ x, F.dual x ≤ H
  right : ∀ x, G.dual x ≤ H
  apart (a z : TimeGroup K) : 0 < F a → 0 < G (a*z) →
    |z.1.toAdd| < B ∧ χ (gal K a⁻¹) ≠ χ (gal K (a*z)⁻¹)

variable {χ : AbsGal ℚ → A} {B H : ℝ} {F G : Profile K}

lemma Bands.miss (h : Bands χ B H F G) (echo : Echo K) {x : PlacePt K}
    (c : Spine.Calm χ B x.rational) (d : ℝ) :
    SealAt F G x d := by
  obtain ⟨q,v,l,n⟩ := c
  refine SealAt.miss fun a z hz ha hg => ?_
  obtain ⟨p,r⟩ := h.apart a z ha hg
  obtain ⟨g,τ,t,e⟩ := echo q x v z hz (p.trans_le l)
  apply r
  symm
  have k := n τ⁻¹ ((AbsGal.inertia q.Comp).inv_mem t) g (g⁻¹ * gal K a⁻¹)
  simpa [map_mul,e,mul_assoc] using k

omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
private lemma blocked (L : GField) (z : TimeGroup K)
    (X : LieAlg (LieQuotient.artin K L).G)
    (e : (LieQuotient.artin K L).proj z.2 = LieAlg.exp X) :
    L.proj (gal K z) = 1 := by
  let π := LieQuotient.toArtin (le_refl (LieQuotient.artin K L))
  have h : IsLocallyConstant (fun y => π (LieAlg.exp y)) :=
    fun _ => (isOpen_discrete _).preimage (π.continuous.comp LieAlg.continuous_exp)
  change GalCompact.artin K L z.2 = _
  rw [← LieQuotient.toArtin_proj (le_refl _),e]
  have u := h.apply_eq_of_preconnectedSpace X 0
  simpa using u


def halfRate : ℝ≥0 := 1/2

/-- Bill for supplying the pulse guard: fee at most H times
a fixed nonnegative rate per place. -/
structure Menu (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (χ : AbsGal ℚ → A) (B : ℝ) (b : Holes) : Prop where
  nonneg : 0 ≤ b
  calm : ∀ v, Spine.Calm χ B v → b v = 0
  shield {H : ℝ} {F G : Profile K} : Bands χ B H F G →
    Shield (halfRate⁻¹ • F) (halfRate⁻¹ • G) (jet (H • b))

theorem menu (R : Rates K) [R.Valid] (echo : Echo K) (n : 0 < B)
    (lc : IsLocallyConstant χ) :
    ∃ b, Menu K χ B b := by
  obtain ⟨L,f⟩ := (eventually_factors_proj lc).exists
  let q := LieQuotient.artin K L
  let M := Real.exp B
  let r : ℝ := ↑(halfRate⁻¹)
  have pos : 0 ≤ r := by unfold r; positivity
  have m : 1 ≤ M := Real.one_le_exp n.le
  obtain ⟨d,l⟩ := jet_cofinal (r • R.pail q M 1 1)
  let b := (d ⊔ 0).filter (fun v => ¬ Spine.Calm χ B v)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro v
    rw [Finsupp.filter_apply]
    split
    · exact le_max_right _ _
    · exact le_rfl
  · intro v h
    simp [b, h]
  · intro H F G h x
    by_cases c : Spine.Calm χ B x.rational
    · have g := (h.miss echo c 0).smul halfRate⁻¹
      simpa [b,c] using g.shield
    have sep : Separated q M H 1 F G := by
      refine Separated.of_gap m h.nonneg h.left h.right
        (fun a z ha hg => Real.exp_le_exp.mpr (h.apart a z ha hg).1.le) ?_
      intro a z ha hg X e
      exfalso
      apply (h.apart a z ha hg).2
      apply f
      simp [blocked L z X e]
    refine (((R.pail_seal m h.nonneg le_rfl sep x).smul halfRate⁻¹).shield).increase ?_
    have k : r * R.pail q M 1 1 x.pinPoint ≤ b x.rational := by
      have k : _ ≤ jet d x.pinPoint := l x.pinPoint
      simp only [Voice.smul_apply, jet_apply, PlacePt.pinPoint_rational] at k
      exact k.trans (by simp [b,c])
    have s : R.pail q M H 1 = H • R.pail q M 1 1 := by
      simp [Rates.pail,smul_add,mul_smul]
    rw [s, Voice.smul_apply,mul_left_comm,jet_apply,PlacePt.pinPoint_rational,
      Finsupp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left k h.nonneg

end Quotes
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

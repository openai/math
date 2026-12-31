module

public import OAI.NumberTheory.Langlands.LocalWeil.Measurable

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Regular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Deep
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam

/-!
# The singular part and the Artin law
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open MeasureTheory.Langlands

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v} (S : Presentation P)

open Wild UpperRam
open scoped ENNReal Pointwise

variable (P)

/-- Normalized mass on a slice. -/
def normalized (m : ℕ) : Measure P.D :=
  (periodMass v)⁻¹ • P.massD.restrict (stepSlice P m)

omit [StabProjection K] in
lemma scaled (m : ℕ) : periodMass v • normalized P m = P.massD.restrict (stepSlice P m) := by
  rw [normalized,smul_smul,ENNReal.mul_inv_cancel (periodMass_ne_zero v)
    ENNReal.ofReal_ne_top,one_smul]

omit [StabProjection K] in
lemma finite_normalized (m : ℕ) : FiniteOffOne (normalized P m) := by
  have b := Measure.restrict_le_self (μ := P.massD) (s := stepSlice P m)
  constructor
  · simp [normalized,le_bot_iff.mp ((b {1}).trans P.finite_massD.zero.le)]
  · intro s hs ho
    rw [normalized,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (periodMass_ne_zero _)))
      ((b s).trans_lt (P.finite_massD.lt_top hs ho))

/-- The Artin law needed for identifying the remainder. -/
def ArtinLaw : Prop :=
  ∀ s, MeasurableSet s → 1 ∉ s →
    normalized P 0 (P.toWeil ⁻¹' s) = subHaar (inertia _) s + wildMeasure _ s

/-- In P.D, the locus over positive depth. -/
def locus : Set P.D := P.toWeil ⁻¹' deep (LocalWeil v.Comp)

omit [HasContact K] in
lemma measurableSet_locus : MeasurableSet (locus P) :=
  measurableSet_deep.preimage (map_continuous _).measurable

variable {P}

namespace Presentation

def remainder : Measure S.W :=
  ((normalized P 0).restrict (locus P)).comap Subtype.val

omit [StabProjection K] [HasContact K] in
lemma emb : MeasurableEmbedding (Subtype.val : S.W → P.D) :=
  MeasurableEmbedding.subtype_coe S.W.isClosed'.measurableSet

lemma finite_remainder : FiniteOffOne S.remainder where
  zero := by
    rw [remainder,S.emb.comap_apply,image_singleton]
    exact le_bot_iff.mp ((Measure.restrict_le_self _).trans (finite_normalized P 0).zero.le)
  lt_top := by
    intro s hs ho
    rw [remainder,S.emb.comap_apply]
    refine (Measure.restrict_le_self _).trans_lt
      ((finite_normalized P 0).lt_top (hs.image continuous_subtype_val) ?_)
    rintro ⟨x,hx,e⟩
    exact ho ((show x = 1 from Subtype.ext e) ▸ hx)

lemma Estimates.below {S : Presentation P} (h : S.Estimates)
    (m : ℕ) {s} (hs : MeasurableSet s) (ho : 1 ∉ s) :
    S.regular m s ≤ normalized P m s := by
  apply (ENNReal.mul_le_mul_iff_right (periodMass_ne_zero v) ENNReal.ofReal_ne_top).mp
  rw [← smul_eq_mul (periodMass v) (normalized _ _ _), ← Measure.smul_apply, scaled]
  exact h.lower m s hs ho

lemma Estimates.above {S : Presentation P} (h : S.Estimates)
    (m : ℕ) {s} (hs : MeasurableSet s) (ho : m = 0 → s ⊆ (S.W : Set P.D)ᶜ) :
    normalized P m s ≤ S.regular m s := by
  apply (ENNReal.mul_le_mul_iff_right (periodMass_ne_zero v) ENNReal.ofReal_ne_top).mp
  rw [← smul_eq_mul, ← Measure.smul_apply, scaled]
  exact h.upper m s hs ho

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Presentation

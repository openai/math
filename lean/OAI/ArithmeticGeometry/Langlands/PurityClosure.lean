module

public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.Labelled
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Weights from eventual good-place purity

Here the coefficient comparison and geometric weights are the P9 ones,
opposite the P7 sign.
-/

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open WeightMonodromy FRep

variable [PeriodRings]
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {j : ℤ}

private theorem ht_zero [GeoAPI] (hX : X.Geometric) (h : X.dim = 0) (τ) : X.ht τ = 0 :=
  Multiset.card_eq_zero.mp ((hX.ht_card τ).trans h)

variable [GoodPrimeTheorem]

private theorem simple_both (hX : X.Geometric) (hs : X.Simple) (ι : QpBar p ≃+* ℂ) :
    ∃ j : ℤ, X.arithWeight = -(j : ℚ) ∧ X.HasWeight ι j := by
  have h := GoodPrimeTheorem.simple hX hs
  obtain ⟨w,hw⟩ := h.weight_int
  refine ⟨-w, by rw [hw, Int.cast_neg, neg_neg], hasWeight_iff_arithmetic.mpr ?_⟩
  filter_upwards [h.weight] with v hv
  intro x hx
  simpa only [hw, Rat.cast_intCast, Int.cast_neg, neg_neg] using ((hv x hx).map ι).norm

private theorem simple_eq (hX : X.Geometric) (hs : X.Simple) (hw : X.HasWeight ι j) :
    X.arithWeight = -(j : ℚ) := by
  obtain ⟨k,eq,h⟩ := simple_both hX hs ι
  rwa [hw.unique h hs.dim_pos]

variable [GeoAPI]

/-- Mean arithmetic weight for an iterated extension pure of one weight. -/
private theorem total (hX : X.Geometric) (hw : X.HasWeight ι j) :
    2 * (∑ τ, ((X.ht τ).sum : ℚ)) =
      -(j : ℚ) * ((Module.finrank ℚ F : ℚ) * X.dim) := by
  induction X using ses_induction with
  | zero X h => simp [ht_zero hX h, h]
  | step X Y Z e hs ih =>
    obtain ⟨ha,hc⟩ := e.geometric hX
    obtain ⟨hwa,hwc⟩ := e.hasWeight_iff.mp hw
    have hx := simple_eq ha hs hwa
    have hd := hs.dim_pos
    have hd' : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [arithWeight, div_eq_iff (by positivity)] at hx
    simp only [e.ht hX, Multiset.sum_add, Int.cast_add, Finset.sum_add_distrib,
      e.dim, Nat.cast_add, mul_add, hx, ih hc hwc]

public theorem geoWeightPurity : GeoWeightPurity where
  simple_weight hX hs ι := by
    obtain ⟨j,-,h⟩ := simple_both hX hs ι
    exact ⟨j,h⟩
  weightsIn_iff {F} _ _ {p} _ {X} hX ι s := by
    constructor
    · intro h Y hs sub
      obtain ⟨j,eq,hw⟩ := simple_both (hX.of_subquotient sub) hs ι
      exact ⟨j,(h.of_isSubquotient sub).mem hw hs.dim_pos,eq⟩
    · intro h
      induction X using ses_induction with
      | zero X hdim => exact weightsIn_of_dim_eq_zero hdim
      | step X Y Z e hs ih =>
        obtain ⟨ha,hc⟩ := e.geometric hX
        obtain ⟨j,eq,hw⟩ := simple_both ha hs ι
        obtain ⟨k,hk,eq'⟩ := h X hs e.isSubquotient_left
        have : j = k := by exact_mod_cast neg_inj.mp (eq.symm.trans eq')
        exact e.weightsIn_iff.mpr ⟨hw.weightsIn (this ▸ hk),
          ih hc fun V hV sub => h V hV (sub.trans e.isSubquotient_right)⟩
  arithWeight_eq {F} _ _ _ _ _ _ _ hX hw hpos := by
    have hd' : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [arithWeight, div_eq_iff (by positivity)]
    exact total hX hw
  finite_weights {F} _ _ {p} _ {X} hX ι := by
    induction X using ses_induction with
    | zero X h => exact ⟨∅,Set.finite_empty,weightsIn_of_dim_eq_zero h⟩
    | step X Y Z e hs ih =>
      obtain ⟨ha,hc⟩ := e.geometric hX
      obtain ⟨j,-,hw⟩ := simple_both ha hs ι
      obtain ⟨s,fin,h⟩ := ih hc
      exact ⟨insert j s,fin.insert _,e.weightsIn_iff.mpr
        ⟨hw.weightsIn (Set.mem_insert _ _), h.mono (Set.subset_insert _ _)⟩⟩

public theorem weightConjugation [LabelledAPI] : WeightConjugation where
  weight_conjugate {F} _ _ {p} _ {X} hX {ι j} hw i {τ τ'} h := by
    induction X using ses_induction with
    | zero X h => simp [ht_zero hX h]
    | step X Y Z e hs ih =>
      obtain ⟨ha,hc⟩ := e.geometric hX
      obtain ⟨hwa,hwc⟩ := e.hasWeight_iff.mp hw
      have eq : X.arithWeight = ((-j : ℤ) : ℚ) := by
        rw [Int.cast_neg, simple_eq ha hs hwa]
      rw [e.ht hX, e.ht hX, LabelledAPI.conjugate ha hs eq i h, ih hc hwc, Multiset.map_add]

end OAI.ArithmeticGeometry.Langlands

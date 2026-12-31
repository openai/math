module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Actuation
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Corresponds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-! # Curve response parameter -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open GlobalLanglandsGroup GaloisReciprocity

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

variable (K ι e X)

lemma char_curveType (g : KF K e) :
    (curveType K ι e X).char g = (aut K e ι X).char (1, g) := by
  simp [curveType]

lemma char_response (g : ZF K e) :
    (response K ι e X).char g = (aut K e ι X).char (1, g.2) := rfl

lemma continuous_curveType : (curveType K ι e X).IsContinuous :=
  (aut K e ι X).isContinuous_rep.comp _
    (ContinuousMonoidHom.inr (Multiplicative ℝ) (KF K e)).continuous

private lemma char_response' : (response K ι e X).char =
    ((curveType K ι e X).comp (MonoidHom.snd ..)).char := by
  funext g
  rw [FRep.char_comp, char_curveType]
  rfl

lemma rep_response : (response K ι e X).rep.Iso
    ((curveType K ι e X).comp (MonoidHom.snd ..)) := by
  apply Param.rep_iso
  · apply FRep.Semisimple.comp_of_surjective
    · exact (continuous_curveType K ι e X).unitary.semisimple
    · exact fun g => ⟨(1, g), rfl⟩
  · exact char_response' ..

variable {X} [PeriodRings]

lemma geometricWeight_spec [GeoWeightPurity] (h : X.Geometric) (hs : X.Simple) :
    X.HasWeight ι (geometricWeight X) ∧
    (geometricWeight X : ℚ) = -X.arithWeight := by
  obtain ⟨j,hj⟩ := GeoWeightPurity.simple_weight h hs ι
  rw [geometricWeight, GeoWeightPurity.arithWeight_eq h hj hs.dim_pos, neg_neg, Int.floor_intCast]
  exact ⟨hj,rfl⟩

variable [LiftAPI K] [Weak K]

lemma response_eq_twist {w : ℤ} (h : X.Geometric) (hw : X.HasWeight ι w) :
    response K ι e X = (aut K e ι X).twist ((w : ℂ)/2) := by
  ext ⟨t,g⟩
  rw [char_response, (Weak.lift K e ι h).timeTrivial hw t g, Param.char_twist]
  have : HasTime.time ((1,g) : ZF K e) = 0 := rfl
  simp [this]

lemma simple_response [GeoWeightPurity] (h : X.Geometric) (hs : X.Simple) :
    (response K ι e X).Simple := by
  rw [response_eq_twist K ι e h (geometricWeight_spec ι h hs).1, Param.simple_twist]
  exact (aut_simple_iff K e ι h).mpr hs

lemma simple_curveType [GeoWeightPurity] (h : X.Geometric) (hs : X.Simple) :
    (curveType K ι e X).Simple :=
  FRep.simple_of_comp
    ((Param.simple_iff_of_char _ (char_response' ..)).mp (simple_response K ι e h hs))

end OAI.NumberTheory.Langlands.BlochKato.GCC

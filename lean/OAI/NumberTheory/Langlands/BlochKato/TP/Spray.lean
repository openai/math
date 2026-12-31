module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Money
public import OAI.NumberTheory.Langlands.MotionArtin

/-!
# Public geometry for spray prices

Local methods supplying `ConeSpray`. They can be mixed point-by-point.
See `EdgePulse` to apply those guards.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open TimeGroup Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- ConeSpray witness at one point; `d` is y-pin duration. -/
def SprayPass (x : PlacePt K) (F : Profile K) (d : ℝ) (X : Pin) : Prop :=
  ∀ ⦃s t : ℝ≥0⦄, s + t = 1 →
    ∃ U E : Profile K, Cover (s • F) U E ∧ t * d ≤ U.fiber x x ∧
      ∀ y, E.fiber x y ≤ X y.pinPoint

variable {x : PlacePt K} {F : Profile K} {d : ℝ} {X : Pin}

/-- Simple payment condition. Coefficients `A B` chosen according to geometry.
Always use unscaled F, d here (i.e. pre-apportionment). -/
def Pays (x : PlacePt K) (F : Profile K) (d : ℝ) (X : Pin) (A B : ℝ) : Prop :=
  ∀ a, 0 < F a → max (A * F a) (B * d / scale a) ≤ X (a • x).pinPoint

/-- Local pitch along a fiber with color identity, visible time multiplied
by the reciprocal local degree. -/
def shard (x : PlacePt K) (E : GField) : ℝ :=
  let v := x.place E.toLField.base
  v.period / (v.weight * Module.finrank ℚ E.toLField)

/-- Only one color per fiber in the positive set. -/
def Focus (x : PlacePt K) (F : Profile K) (E : GField) : Prop :=
  ∀ a b : TimeGroup K, 0 < F a → 0 < F b → a • x = b • x →
    GalCompact.artin K E a.2 = GalCompact.artin K E b.2

/-- Only one time per fiber in the positive set. -/
def Brief (x : PlacePt K) (F : Profile K) : Prop :=
  ∀ a b : TimeGroup K, 0 < F a → 0 < F b → a • x = b • x → a.1 = b.1

/-- Positive set in some closed interval of length L. -/
def Lasts (F : Profile K) (L : ℝ) : Prop :=
  ∃ b, ∀ a, 0 < F a → a.1.toAdd ∈ Icc b (b+L)

structure SprayRules (x : PlacePt K) (F : Profile K) (d : ℝ) (X : Pin) : Prop where
  /-- Duration efficiency 1 on short spans. -/
  short {L} : 0 ≤ L → Lasts F L → L < x.rational.period →
    Pays x F d X x.rational.period 1 → SprayPass x F d X
  /-- Duration efficiency near 1 on any span. -/
  long {L η} : 0 ≤ L → Lasts F L → 0 < η → η < 1 →
    Pays x F d X ((L + 3 * (x.rational.period+1)) / η) ((1-η)⁻¹) → SprayPass x F d X
  /-- PUNCT (duration efficiency 1 on thin finite fibers). -/
  punct {E} : 0 < x.rational.period → Focus x F E → Brief x F →
    Pays x F d X (shard x E) 1 → SprayPass x F d X
  /-- ARC. The numerator has leading coefficient 1 in L. -/
  arc {E : GField} {L} : 0 ≤ L → Lasts F L → Focus x F E →
    (let v := x.place E.toLField.base
     let B := L + 2 * (v.period+1)
     Pays x F d X (B / (v.weight * Module.finrank ℚ E.toLField)) B) → SprayPass x F d X

class HaveSpray : Prop where
  rules {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
      (x : PlacePt K) {F : Profile K} {d : ℝ} {X : Pin} :
    Continuous F → 0 < d → 0 ≤ X → SprayRules x F d X

omit [SecondCountableTopology K]

omit [BorelSpace K] in
lemma Pays.mono {A B A' B'} (h : Pays x F d X A B) (hd : 0 ≤ d)
    (ha : A' ≤ A) (hb : B' ≤ B) : Pays x F d X A' B' :=
  fun _ hf ↦ (max_le_max (mul_le_mul_of_nonneg_right ha hf.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hd) (scale_pos _).le)).trans (h _ hf)

private lemma fiber0 (x y : PlacePt K) : (0 : Profile K).fiber x y = 0 := by
  simp [Profile.fiber]

lemma SprayPass.of_nonpos (hd : d ≤ 0) (hx : 0 ≤ X) : SprayPass x F d X := by
  intro s t _
  refine ⟨0, 0, ?_, ?_, fun y ↦ ?_⟩
  · intro _ _ _ h
    exact (lt_irrefl _ h).elim
  · rw [fiber0]
    exact mul_nonpos_of_nonneg_of_nonpos t.coe_nonneg hd
  rw [fiber0]
  exact hx _

lemma ConeSpray.of_pos {Y : Pin} (hx : 0 ≤ X)
    (h : ∀ x : PlacePt K, 0 < Y x.pinPoint → SprayPass x F (Y x.pinPoint) X) :
    ConeSpray F Y X := by
  intro _ _ hst x
  rcases lt_or_ge 0 (Y x.pinPoint) with hp | hn
  · exact h x hp hst
  · exact SprayPass.of_nonpos hn hx hst

end OAI.NumberTheory.Langlands.BlochKato.TP

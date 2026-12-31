module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Daylight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
public import OAI.NumberTheory.Langlands.Digit.Geometry.Distance

/-!
# Digit embedding in the parallel set
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped NNReal

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
variable {σ : Script K} {p : Nat.Primes} {T : LMS C} {F : SGFun K.groupoid (Row.core C)}
variable {P : Casting σ p T F} {r : Lab K → ℝ} {k : ℝ}

open Digit

namespace Daylight

variable {X : Type} {G : Geometry X}

/-- The temperature model at one label in a node. Coordinates along
the line use Busemann times speed, indeed cost. -/
structure DigitVoice (P : Casting σ p T F) (G : Geometry X)
    (k : ℝ) (A : Lab K) (f : X → T (F.row A)) : Prop where
  on {U} : G.valid U → Offset P (f U) (k * G.dSq U G.std) (k * G.cost U)
  std : f G.std = 0
  iso {U V} : G.valid U → G.valid V → dist (f U) (f V) ^ 2 = k * G.dSq U V
  shift (t) {U} : G.valid U → slide (P.anchor A) (f U) t = f (G.delta t U)

lemma voice (d : Daylight P r k) [Lattice X] [G.Laws]
    (A) (f : X → T (F.row A)) (rate : G.mass = r A)
    (o : ∀ {U}, G.valid U → Offset P (f U) (k * G.dSq U G.std) (k * G.cost U))
    (i : ∀ {U V}, G.valid U → G.valid V → dist (f U) (f V) ^ 2 = k * G.dSq U V) :
    DigitVoice P G k A f := by
  refine ⟨o, ?_, i, fun t U h => ?_⟩
  · have h := (o G.valid_std).norm
    rw [G.dSq_self G.valid_std,mul_zero] at h
    simpa using h
  · have a := G.valid_delta t h
    have e := d.energy (o h) (o a) t 0

    rw [slide_zero, i h a, G.dSq_comm, G.dSq_delta h h, G.dSq_self h, G.cost_delta _ h, rate] at e
    simpa using (show _ = (0 : ℝ) from e.trans (by ring))

end Daylight

namespace Physical

variable {H : PlaceTower} {F : SGFun finiteKit.groupoid (Row.core C)}
variable {P : Casting (script H) p T F}

abbrev digit (P : Casting (script H) p T F) (D : ALab finiteKit) (U : DShell p D) :=
  P.sample ⟨D,U⟩

lemma voice [Digit.API] (d : Daylight P rate k) (D : ALab finiteKit) [PPower p D] :
    Daylight.DigitVoice P (physical p D) k D.lab (digit P D) := by
  apply d.voice _ _ (by rw [mass_physical]; rfl)
  · intro U h
    have ok : (⟨D,U⟩ : Name p).ok := ⟨inferInstance,h⟩
    simpa only [script,samples,ite_eq_left ok] using d.sample ⟨D,U⟩
  · exact fun h i => d.good (.test (Test.dist D h i))

end Physical

namespace Ordinary

variable {o : OrdFrame} {Y} {E : Extra o Y} {F : SGFun o.kit.groupoid (Row.core C)}
variable {P : Casting (script o Y E) p T F}

abbrev digit (P : Casting (script o Y E) p T F) (D : o.replica)
    (U : OShell p (fun i => D.seq i)) :=
  P.sample ⟨D,U⟩

lemma voice [Digit.API] (d : Daylight P o.labScale.rate k) (D : o.replica)
    [∀ i, PPower p (D.seq i)] :
    Daylight.DigitVoice P (o.digit p D) k D.obj.lab (digit P D) := by
  let : o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩
  apply d.voice _ _ rfl

  · intro U h
    have ok : (⟨D,U⟩ : Name o p).ok := ⟨inferInstance,h⟩
    simpa only [script,samples,ite_eq_left ok] using d.sample ⟨D,U⟩
  · exact fun h i => d.good (.test (Or.inl ⟨rfl,.dist D h i⟩))

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


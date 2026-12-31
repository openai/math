module

public import OAI.NumberTheory.Langlands.Profile.Fee
public import OAI.NumberTheory.Langlands.Profile.Crossing

/-!
# Law of contacts and overlaps

The main numerical interface to local erosion and lengths, zero prior.
See Paper 2 §20.3 (and the extension in Paper 8). Strengthened in that
(1) the profiles are fully Borel (bounded, compactly supported, as always),
(2) length even for unseparated positive regions, (3) pressures on actual
positive sets, not closing up at the boundaries.

The overlap at duration t in our application is the codimension, on
a window, of the sum of the two primal kernels. Thus achieving the full
length (t times codimension of first kernel) expresses containment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open _root_.MeasureTheory TopologicalSpace TimeGroup
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

/-- Erode from A into E using U. -/
def Erodes (A U E : Profile G) : Prop :=
  ∀ a z, 0 < A a → 0 < U z → A a + U z / scale a ≤ E (a * z)

/-- A pressure cap for profiles A and B. -/
def Caps (A B U : Profile G) : Prop :=
  ∀ a z, 0 < A a → 0 < B (a * z) → scale a * (A a + B (a * z)) ≤ U z

/-- Numerical laws: contact measure μ tells how much overlap we can have,
and through which duration. O's two real arguments are width and duration;
m is a constant (multiplier). -/
structure OverlapLaw (μ : Measure (TimeGroup G)) (m : ℝ)
    (O : ℝ → ℝ → Profile G → Profile G → ℝ) : Prop where
  /-- Through duration given by U, the entire first packet fits the second.
  Both profiles need to fit individually, not jointly. -/
  erode {A U E} (her : Erodes A U E) {w t} (hA : A.mass ≤ w) (hE : E.mass ≤ w)
    (ht : 0 ≤ t) (ht' : ENNReal.ofReal t ≤ U.fee μ) :
    O w t A E = t * (m * A.mass)
  /-- Ultimate length. -/
  length {A B : Profile G} (hd : Disjoint (Function.support A) (Function.support B)) {w}
    (hw : A.mass + B.mass ≤ w) :
    (⨆ t ≥ 0, ENNReal.ofReal (O w t A B)) =
      ENNReal.ofReal m * (A.crossing B).fee μ
  /-- Achieving the ultimate length. -/
  at_cap {A B : Profile G} (hd : Disjoint (Function.support A) (Function.support B)) {U}
    (hcap : Caps A B U) {w t} (hw : A.mass + B.mass ≤ w)
    (ht : 0 ≤ t) (ht' : U.fee μ ≤ ENNReal.ofReal t) :
    ENNReal.ofReal (O w t A B) = ENNReal.ofReal m * (A.crossing B).fee μ

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact

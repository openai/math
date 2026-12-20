module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice

/-!
# Panels for anchor forcing

A panel is a rounded vertical staircase for the duo. We use physical
thresholds and margins but define the staircase itself in depth units.
At a label, the block is the product of this staircase with a
horizontal packet at the same label, in dual orientation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo

variable {W : Coh} [W.Zonal] {E : Curve}

structure Panel (D : Duo W E) where
  t : ℝ
  margin : ℝ
  stair : Stair
  good : stair.Good.{1} D.B.h (t / D.B.nuLo) (margin / D.B.nuLo)
  rounded : ∀ z ∈ stair.steps, ∃ q : ℚ, z.2 = D.a * q

namespace Panel
variable {D : Duo W E} (I : D.Panel)

def vert (P) := I.stair.cut D.V.age (D.V.pkt P)

def block (P z) := D.cross (I.vert P) (D.H.pkt P z)

/-- A local contact implication. An anchor at label Q with horizontal
depth z' forces a test rectangle through a duration proportional to
the contact, at a rate controlled by both vertical thresholds and
horizontal depths. -/
def AnchorLaw : Prop :=
  ∀ {P Q h y z z' δ} {X},
    P ∈ E.labels → Q ∈ E.labels → h ∈ D.region →
    0 < z → 0 < δ → z + δ ≤ z' →
    D.B.nuLo * (h+y) + δ ≤ I.t →
    W.Reg D.amb X → X ≤ I.block Q z' →
    ∀ {p}, p ∈ D.Ps → ∀ {F : NF} (s : Sector F (some p)) {l},
      P ∈ E.rational F → Q ∈ E.rational F →
      0 < l → E.contact s.lift (P-Q) = l →
      let Z : Slice W := ⟨some p,F,s,δ*l⟩
      Z.take D.amb X ≤ Z.take D.amb (D.rect h P y z)

/-- Interpolation on a cloud. Moving-label blocks force a rectangle
through the shorter duration `(d-z)*l`. -/
def CloudLaw : Prop :=
  ∀ {R k} {P : Fin k → E.Point KB} {h y z d e : ℝ},
    R ∈ E.labels → (∀ i, P i ∈ E.labels) → h ∈ D.region →
    0 ≤ y → 0 < z → z < d → d < k*e → 0 < e →
    D.B.nuLo * (h+y) + d ≤ I.t →
    ∀ {p}, p ∈ D.Ps → ∀ {F : NF} (s : Sector F (some p)) {l},
      R ∈ E.rational F → (∀ i, P i ∈ E.rational F) →
      0 < l → Cloud R P s.lift l →
      (⟨some p,F,s,d*l⟩ : Slice W).Force D.amb ((d-z)*l)
        (fun i => I.block (P i) e) (D.rect h R y z)

end Panel

class PanelTheory : Prop where
  anchor {W : Coh} [W.Zonal] {E : Curve} {D : Duo W E} (I : D.Panel) : I.AnchorLaw
  cloud {W : Coh} [W.Zonal] {E : Curve} {D : Duo W E} (I : D.Panel) : I.CloudLaw

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo

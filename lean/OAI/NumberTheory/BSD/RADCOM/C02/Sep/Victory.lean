module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Paint
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Test
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Tour
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Hall

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil G Print Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Rational boxes in any printer obey the box laws. -/
class Print.PaintLawsAPI : Prop where
  paintLaws {τ : Type} {D : Decor τ}
    {I : Type 1} [Nonempty I] {K : Type} [Field K] [CharZero K] {S : Setup K I}
    (F : Printer S D) [F.Ink] [F.Core] [F.Warm] :
    Enlarge.BoxLaws F.paint

/-- Distances of box points depend only on the book. -/
class Print.PaintDistAPI : Prop where
  dist {τ : Type} {D : Decor τ} (b : Book D) :
    ∃ d : ∀ (L : Layout τ) (i : Slots), QBox i (D.Let L) → QBox i (D.Let L) → ℝ,
    ∀ {I : Type 1} [Nonempty I] {K : Type} [Field K] [CharZero K] {S : Setup K I}
      (F : Printer S D) [F.Ink] [F.Core] [F.Warm]
      {s : Spec S} {r : Ribbon s D}, r.Matches b → F.Tested r →
    ∀ (L : Layout τ) (i : Slots) (x y : QBox i (D.Let L)),
      x.Good → y.Good →
      dist (F.paint L i x) (F.paint L i y) = d L i x y

namespace Sep

/-- Winning all required separation requests. -/
def Victory (N : ℕ → ℕ) {τ : Type} (D : Decor τ) (c : Contact D) : Prop :=
  ∃ req : τ → Request, (∀ q : Request, N q.p ≤ q.D → ∃ t, req t = q) ∧
  ∀ t : τ, ∀ {cold : Cold D} {b : Book D}, b.Sharp cold c →
  ∀ {I : Type 1} [Nonempty I] {K : Type} [Field K] [CharZero K] {S : Setup K I}
    (F : Printer S D) [F.Ink] [F.Core] [F.Warm]
    {s : Spec S} {r : Ribbon s D} (P : T.Price T.Site (T.Tariff.cold ℚ)),
    (∀ {L} (x : Card ℚ D L), cold x = (D.quote P x).unbotD 0) →
    r.Matches b → F.Tested r →
    Wins (req t) (F.paintDist (.one t))

/-- Goal: choose threshold, extra legs and contacts guaranteeing victory. -/
class VictoryAPI : Prop where
  victory :
    ∃ (N : ℕ → ℕ) (τ : Type), ∀ dir : Plane, ‖dir‖ = 1 →
    ∃ (D : Decor τ) (c : Contact D), D.dir = dir ∧ Victory N D c

end Sep
end OAI.NumberTheory.BSD.RADCOM

module

public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Tour

/-!
# Geometry of the book

Rational-box distance is reconstructed from volumes in a book.
`Sound` records the distance formula and elementary volume laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil G Filter MeasureTheory Layout
open scoped Classical Topology

namespace Stamp

variable {τ : Type} {D : Decor τ}

@[instance_reducible] def double (D : Decor τ) (L : Layout τ) (i : Slots)
    (x y : QBox i (D.Let L)) : QBox (i.prod i) (D.Let (L ++ₗ L)) :=
  (x.prod y).relabel (pack L L D.alpha)

theorem good_double {L : Layout τ} {i : Slots} {x y : QBox i (D.Let L)}
    (hx : x.Good) (hy : y.Good) : (double D L i x y).Good :=
  (hx.prod hy).relabel _

namespace Book

variable (b : Book D) (L : Layout τ) (i : Slots)

/-- Modified volume on boxes. -/
def weigh (x : QBox i (D.Let L)) : ℝ :=
  if h : x.Good then b.vol ⟨L, i, x, h⟩ else 0

lemma weigh_good {x : QBox i (D.Let L)} (hx : x.Good) :
    b.weigh L i x = b.vol ⟨L, i, x, hx⟩ :=
  dite_eq_left hx

def strike (x y : QBox i (D.Let L)) (s : ℝ) : ℝ :=
  b.weigh L i (x.concat (y.shift (-s))) - b.weigh L i x


def cube : ℕ → ∀ (L : Layout τ) (i : Slots) (_x _y : QBox i (D.Let L)), ℝ
  | 0, L, i, x, y => ∫ s in Set.Ioi (0 : ℝ), b.strike L i x y s + b.strike L i y x s
  | n+1, L, i, x, y =>
    (cube n (L ++ₗ L) (i.prod i) (double D L i x x) (double D L i y y) +
     cube n (L ++ₗ L) (i.prod i) (double D L i x y) (double D L i y x)) / 4

abbrev Distances (D : Decor τ) :=
  ∀ (L : Layout τ) (i : Slots), QBox i (D.Let L) → QBox i (D.Let L) → ℝ

structure Sound (d : Distances D) : Prop where
  mono (L : Layout τ) (i : Slots) {x y : QBox i (D.Let L)}
    (hx : x.Good) (hy : y.Good) : x ≤ y → b.weigh L i x ≤ b.weigh L i y
  shift (L : Layout τ) (i : Slots) {x : QBox i (D.Let L)} (hx : x.Good) (s : ℝ) :
    b.weigh L i (x.shift s) = b.weigh L i x + s
  perm (L : Layout τ) (i : Slots) {x : QBox i (D.Let L)} (hx : x.Good) (e : i ≃ i) :
    b.weigh L i (x.perm e) = b.weigh L i x
  double (L : Layout τ) (i : Slots) {x y : QBox i (D.Let L)}
    (hx : x.Good) (hy : y.Good) :
    b.weigh (L ++ₗ L) (i.prod i) (double D L i x y) = b.weigh L i x + b.weigh L i y
  axial (L : Layout τ) (i : Slots) {x : QBox i (D.Let L)} (hx : x.Good) :
    d L i (x.shift 1) (QBox.units ..) ^ 2 =
    d L i x (QBox.units ..) ^ 2 + 2 * (b.weigh L i x - b.tax L) + 1
  tends (L : Layout τ) (i : Slots) {x y : QBox i (D.Let L)}
    (hx : x.Good) (hy : y.Good) :
    Tendsto (fun n => b.cube n L i x y) atTop (𝓝 (d L i x y ^ 2 / 2))

end Book
end Stamp
end OAI.NumberTheory.BSD.RADCOM

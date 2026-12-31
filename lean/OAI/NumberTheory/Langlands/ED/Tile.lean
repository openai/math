module

public import OAI.NumberTheory.Langlands.ED.Squares
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Paid
public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ED.AmbientDefs

/-!
# Lattice tiles
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED
@[expose] public section
open FundamentalCurve ArithmeticIntersections Division
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]
variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]
variable {s : k →+* R.k} {X : R.Bundle}

namespace Framed

/-- Lattice tile: a compatible array of lattices. -/
structure Tile (p : Framed k d B) (X : R.Bundle) (ρ : B →ₐ[k] R.End s X.gen)
    (L : Width d → Arith.Form X.gen) : Prop where
  rat (b) : (X.meter s).rat (ρ b)
  step (W x) : X.form.Paid ρ (p.system W x) (L W) (L (W + twice x))

variable {p : Framed k d B} {ρ : B →ₐ[k] R.End s X.gen} {L : Width d → Arith.Form X.gen}

lemma Tile.finite (h : p.Tile X ρ L) (W) : edist (L W) X.form < ⊤ :=
  (h.step W 0).left

lemma Tile.path (h : p.Tile X ρ L) (W l) :
    X.form.Paid ρ (p.pathSystem W l) (L W) (L (W + advance l)) := by
  induction l generalizing W with
  | nil => simpa using Arith.Form.Paid.refl (ρ := ρ) (h.finite W)
  | cons x l ih =>
    rw [pathSystem_cons,advance_cons, ← add_assoc]
    exact (h.step W x).trans (ih _)

/-- Unit route, one step is chosen at each square. -/
abbrev Route (d B : Type) [CommRing B] :=
  Width d → (d → GaussRat) → Bˣ

/-- Route acts integrally. -/
def Follows (u : Route d B) (X : R.Bundle) (ρ : B →ₐ[k] R.End s X.gen)
    (L : Width d → Arith.Form X.gen) : Prop :=
  ∀ W x, (L W).Integral (L (W + twice x)) (KEnd.hom (ρ (u W x)))

def HasPivot (p : Framed k d B) (z : B) : Prop :=
  ∀ W x, IsUnit (p.eval (sqS W x) + p.eval (sqT W x) * z)

def HasPivot.route {z : B} (h : p.HasPivot z) : Route d B :=
  fun W x => (h W x).unit

end Framed

/-- Gauge-based construction of tiles. -/
def Scalar.TileLaw (u : Scalar R) (s : k →+* R.k) : Prop :=
  ∀ {d} [Fintype d] {A : Diagram d R.B} {X : R.Bundle} {g : Gauge A X}
      {B : Type} [CommRing B] [Algebra k B]
      {ρ : B →ₐ[k] R.End s X.gen} {p : Framed k d B},
    u.Horizontal A → g.Based → g.Reads p (fun b => KEnd.hom (ρ b)) →
      (∀ b, (X.meter s).rat (ρ b)) → p.Tile X ρ g.lat

end
end OAI.NumberTheory.Langlands.ED

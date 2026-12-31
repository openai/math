module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Rectangle
import OAI.NumberTheory.Langlands.LatticeModifications.TintRow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

/-!
# Rectangle transport on a row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Filter
open scoped Ac

variable {I J : Type}

/-- Single-row input side. -/
abbrev Side (M : Machine I) (i : I) (a : Lamp (M.bench i))
    (p : Pkt (M.N i) PIT.Grade) :=
  Sb (a.eval (M.wire i p))

/-- Single-row rectangle. -/
def rowBox (M : Machine I) (i : I) (a : Lamp (M.bench i))
    (p q : Pkt (M.N i) PIT.Grade) (X : Side M i a p) (Y : Side M i a q) :
    Side M i a (p.mul q) :=
  (a.eval.map (M.mult i p q)).push (
    a.wr X _ ⊔
    (a.eval.map (tBraid _ _).hom).push (a.wr Y _))

lemma rowBox_congr {M : Machine I} {i : I} {a : Lamp (M.bench i)}
    {p q p' q'} (e : p = p') (d : q = q')
    {X : Side M i a p} {Y : Side M i a q}
    {X' : Side M i a p'} {Y' : Side M i a q'}
    (x : X ≍ X') (y : Y ≍ Y') :
    rowBox M i a p q X Y ≍ rowBox M i a p' q' X' Y' := by
  subst p' q'
  rw [eq_of_heq x, eq_of_heq y]

variable [Serre.Available.{0}] {M : Machine I} {N : Machine J} {i : I}
variable {a : Lamp (M.bench i)} {b : Lamps N} {U : UFrame J}
variable {L : Lens a.eye U (fun j => (b j).eye)}
variable (C : L.Grade (M.R i) N.R) (p q : L.Pkt PIT.Grade)

lemma rowBox_tints (c : L.Closed) (ha : a.Good) (hb : ∀ᶠ j in U.f, (b j).Good)
    {X : Side M i a p.left} {Y : Side M i a q.left}
    {X' : ∀ j, Side N j (b j) (p.right j)}
    {Y' : ∀ j, Side N j (b j) (q.right j)}
    (x : (C.clasp p).Tints X X') (y : (C.clasp q).Tints Y Y') :
    (C.clasp (p.mul q)).Tints (rowBox M i a p.left q.left X Y)
      (fun j => rowBox N j (b j) (p.right j) (q.right j) (X' j) (Y' j)) := by
  rw [← C.spindle_clasp c] at x y ⊢
  have we := L.scales.exact
  have t₁ := (PIT.Row.of_tints ha hb x).wr (C.spindle c q)
  have t₂ := (PIT.Row.of_tints ha hb y).wr (C.spindle c p)
  have br := (L.pas_iff_clasp ..).mp (L.braid (C.spindle c q) (C.spindle c p))
  have t := t₁.sup (t₂.push br we) we
  exact t.push ((L.pas_iff_clasp ..).mp (C.pas_mult c p q)) we

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

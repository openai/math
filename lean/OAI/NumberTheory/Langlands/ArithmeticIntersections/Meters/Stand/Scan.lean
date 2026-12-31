module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand

/-!
# Scanning clips onto stands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Patchwork Epoch

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable {D : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf D)} [L.Law]

namespace Stand

variable (w : Stand L r)

/-- The fee to add to a clip when used on one side of a price. -/
def rebate {X : ℕ → Type} [∀ s, Finite (X s)] (x : r.Clip X) (s : ℕ) :=
  -(x s).val.price.toReal / 2

@[instance_reducible] def slate (A : Row L.cat) (x : r.Clip A.lLab.flat) :
    w.film.Strip A where
  patch s := (r.c s).D.singlePatch (r.fence s) ((w.mount s).space A) (x s) (rebate x s)

open Classical in
/-- Totalized chart constructor from strip. -/
def frame {A : Row L.cat} (x : w.film.Strip A) : w.film.charts A :=
  if h : x.Uses then ⟨x,h⟩ else w.film.charts.origin A

lemma frame_exact {A : Row L.cat} {x : w.film.Strip A} (h : x.Admissible) :
    w.frame x = h.chart :=
  dite_eq_left (show x.Uses from .mk h)

def scan (A : Row L.cat) (x : r.Clip A.lLab.flat) : w.film.charts A :=
  w.frame (w.slate A x)

end Stand

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

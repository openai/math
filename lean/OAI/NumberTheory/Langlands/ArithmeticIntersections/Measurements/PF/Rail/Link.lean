module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Rack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Tolls

/-!
# Port restrictions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Arith Clips Folio
open scoped PrimeCentral

variable {B : Base} {N L I S : Type} {α β : Shape}
variable [Compatible B.R]
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}
variable (s : Shelf X)
local notation "S" => album B.ground

namespace Car

variable {x y : Car B L I α β} {d : x.Seat N} {e : y.Seat N}

/-- Same layout, with restriction maps at ports (bounded generic arrows).
The two lists of port decompositions need not match. -/
structure Link (x y : Car B L I α β) (d : x.Seat N) (e : y.Seat N) where
  src : d.src = e.src
  tgt : d.tgt = e.tgt
  format : d.format = e.format
  score : d.score = e.score
  g : ∀ i, Mor (x.P.g.wire i) (y.P.g.wire i)
  h : ∀ i, Mor (y.Q.g.wire i) (x.Q.g.wire i)
  entries (l i) : x.f l i = α.map g ≫ₐ y.f l i ≫ₐ β.map h

namespace Link
variable (r : Link x y d e) (c b : ℝ≥0)

variable (X) in
abbrev pre (i) : Mor ((x.src X c d).wire i) ((y.src X b e).wire i) :=
  r.g i
variable (X) in
abbrev post (i) : Mor ((y.tgt X b e).wire i) ((x.tgt X c d).wire i) :=
  r.h i

/-- Sum of log sizes **on shifted flags**, with HN factors
`c` for x and `b` for y (typically 0, and 1/#E). -/
def toll : WithBot ℝ :=
  (∑ i, s.q.size 1 1 (r.pre X c b i)) + ∑ i, s.q.size 1 1 (r.post X c b i)

private theorem entries_full (l i) :
    x.housed X c d l i =
      α.map (r.pre X c b) ≫ₐ y.housed X b e l i ≫ₐ β.map (r.post X c b) := by
  apply ((S).unmask (x.src X c d) (x.tgt X c d)).injective
  erw [(S).unmask_seq _ (y.src X b e), (S).unmask_seq _ (y.tgt X b e),
    housed, housed, Equiv.apply_symm_apply, Equiv.apply_symm_apply, (S).unmask_map, (S).unmask_map]
  exact r.entries l i

theorem restrict [Finite L] [Finite I] (hx : x.Valid d) (hy : y.Valid e)
    (k : ℝ) (hk : r.toll s c b ≤ ↑k) :
    X.generic.ofTrial (hx.play.paint c) ≤ (X.generic.ofTrial (hy.play.paint b)).shift k := by
  obtain ⟨u, g⟩ := at_rack s c hx
  obtain ⟨v, h⟩ := at_rack s b hy
  apply g.fee h
  rw [funext (fun l => funext fun i => r.entries_full (X := X) c b l i), r.format, r.score]
  unfold Car.src Car.tgt
  rw [r.src, r.tgt]
  exact token_restrict s.full v (fun i => u.source i) (fun i => u.target i) _ _ k hk

end Link
end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Laws.Limit

/-!
# Upper Mellin bound via powered swap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

variable {g l : Lot J} {e : Axis}
open Band Plane

variable {x y x' y' : Band m A} {z w : Band m B}
variable {p q : Plane m A} {u : Plane m B}

open Filter Topology MeasureTheory
variable {a : Mat B A K} {d : ℝ} {v : Plane m B}

private theorem offset (hx : Ready e g x) (hy : Ready e g y) :
    Tendsto (fun s => curve e g x 1 y (-s) + s * g.size m A) atBot
      (𝓝 (bill e g x - bill e g y)) := by
  have m1 := m.limited_one A
  have k := (curve.tendsto hy hx m1).add_const (bill e g x - bill e g y)
  rw [zero_add] at k
  refine k.congr fun s => ?_
  rw [curve, ← gain.raised (-s) (hy.raise s) hx m1, hy.raise_raise,
    neg_add_cancel,hy.raise_zero,gain.one,curve,gain.one,
    hx.value_raise,sup_comm (raise (-s) x) y]
  ring

/-- Projection opposition, in value form needed to handle equation pairs. -/
theorem Opp.constraint (h : Opp e g p q)
    {i : Mat A B K} {r : Mat C A K} (s : m.Split i r) :
    bill e g (pull i (sheet p)) = -V (rev e) g (act i.tr q) := by
  have n := s.left h.fits
  have oh := Ready.origin (e := e) (m := m) n
  have pp := h.aligned.frayed.ready
  have rr := pp.restrict s
  have pr := h.flip.aligned.frayed.proj s.tr
  have t := offset oh rr
  have k := offset pr.ready (Ready.origin n)
  rw [bill_blank n,zero_sub] at t
  rw [bill_blank n,sub_zero,pr.value] at k
  apply neg_eq_iff_eq_neg.mp
  refine tendsto_nhds_unique_of_eventuallyEq t k (.of_forall fun w => ?_)
  dsimp only
  rw [curve,gain.loss (oh.raise _) rr (m.limited_one _),pull_one,
    ← gain.loss (oh.raise _) pp s.hi.limited,curve,gain.one, ← s.tr.pushes, ← push_raise]
  exact congrArg (· + _) (Laws.transpose (.origin n) h s.hi.limited (-w))

theorem Opp.ceiling (h : Opp e g u v) (hp : Aligned e g p) (ha : m.Limited a)
    (hd : 0 < d) :
    Q e g d (act a p) v ≤ earnings e g d (sheet p) a (sheet u) := by
  exact Laws.ceiling h hp ha hd

theorem earnings.merge (hp : Aligned e g p) (hu : Aligned e g u) (ha : m.Limited a)
    (hd : 0 < d) :
    earnings e g d (sheet p) a (sheet u) ≤
      earnings e g d (sheet (u ⊔ act a p)) 1 (sheet u) := by
  exact Laws.merge hp hu ha hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Corner
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Shunt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open Stove

theorem Stove.Plotter.map {g} {a b c d : V.Pt} (p : Plotter g a b c d) (e : V.Aut) :
    Plotter g (e a) (e b) (e c) (e d) := by
  refine ⟨(Echo.iso ..).trans (p.col.trans (Echo.iso ..).symm),
    (Echo.iso ..).trans (p.row.trans (Echo.iso ..).symm),?_⟩
  simpa only [warp,e.d] using p.gap

variable {I : Obj.{0}} {c : Console E V} {f : I ⟶ᵢ Session E}
variable {X : Read E B} {Y : Read E C}

theorem Console.Tuned.plot [Oven V] (t : c.Tuned f)
    (x : WideArrow X) (y : WideArrow Y) (ind : hIndep X Y)
    {i k} (a : ReadsOnly (f i) X) (b : ReadsOnly (f k) X)
    {u v} (g : Swift short u) (h : Swift short v)
    (p : ReadsOnly u Y) (q : ReadsOnly v Y) :
    Plotter stoveS (c.play short (tandem (f i) u)) (c.play short (tandem (f i) v))
      (c.play short (tandem (f k) u)) (c.play short (tandem (f k) v)) := by
  obtain ⟨e,be,w,r,s⟩ := route c.next ind x y
  rw [← t.corner be w r s g a p,← t.corner be w r s h a q,
    ← t.corner be w r s g b p,← t.corner be w r s h b q]
  exact (rectangle t.chart (t.ready g) (t.ready h) (t.mix g h) i k).map _

@[internal] def track (u : Part E B) : Session E :=
  ★(fun j x => Function.invFun (u j) (u j x))

theorem track_eq (u : Part E B) (j) : track u j = lens (u j) := by standardize; rfl

theorem Console.track_tandem [Oven V] (c : Console E V) (u : Part E B) (v : Part E C) {d : ℕˢ} :
    c.play d (tandem (track u) (track v)) = c.play d (tandem u v) := by
  apply c.play_congr; intro j _
  rw [tandem_eq,tandem_eq, track_eq,track_eq]
  have a := lens_same (u j); have b := lens_same (v j)
  standardize with a b
  exact ⟨fun _ _ h => Prod.ext (a.1 (Prod.mk.inj h).1) (b.1 (Prod.mk.inj h).2),
    fun _ _ h => Prod.ext (a.2 (Prod.mk.inj h).1) (b.2 (Prod.mk.inj h).2)⟩

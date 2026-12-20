module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Exact functors preserve pullbacks
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.IsPullback
open Arr Ob

variable {C : Sheet} {f g h k : C.Arr} {x y z : C.El}
variable {D : Sheet} {F : C.Map D} [F.MidExact]

theorem mapLink (p : IsPullback f g h k) (l t b r : F.Link)
    (sf : f :ₒ l.src ⟶ t.src) (sg : g :ₒ l.src ⟶ b.src)
    (sh : h :ₒ t.src ⟶ r.src) (sk : k :ₒ b.src ⟶ r.src) :
    IsPullback (l.arr t f) (l.arr b g) (t.arr r h) (b.arr r k) := by
  refine ⟨by wt, by wt, by wt, by wt, ?_, ?_⟩
  · rwₒ [← Map.Link.arr_pair]
    exact l.mono_arr _ (by wt) p.mono
  · rwₒ [← Map.Link.arr_pair, ← Map.Link.arr_neg, ← Map.Link.arr_copair]
    exact l.exact_arr _ _ (by wt) (by wt) p.exact

variable (F)

theorem mapOn (p : IsPullback f g h k)
    (s : F.Dom f.src) (t : F.Dom f.tgt) (b : F.Dom g.tgt) (r : F.Dom h.tgt) :
    IsPullback (F.arr f) (F.arr g) (F.arr h) (F.arr k) := by
  have := p.mapLink (F.link f.src) (F.link f.tgt) (F.link g.tgt) (F.link h.tgt)
    (by wt) (by wt) (by wt) (by wt)
  rwₒ [Map.link_arr, Map.link_arr, Map.link_arr, Map.link_arr] at this
  exact this

theorem map [F.Total] (p : IsPullback f g h k) :
    IsPullback (F.arr f) (F.arr g) (F.arr h) (F.arr k) :=
  p.mapOn F (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.IsPullback

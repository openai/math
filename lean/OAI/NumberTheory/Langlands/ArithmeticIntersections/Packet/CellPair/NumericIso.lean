module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Numeric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Finite numerical comparison by independent isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellPair

variable {α : Type} {S : Space} {P P' Q Q' : Slice α S} {p q : Wire} {r t : Cut S}

/-- Useful hypotheses for varying the presentation. -/
structure Slice.OK (P : Slice α S) (p : Wire) : Prop where
  has (x) : P.obj.Has (P.lo x)
  bare : P.obj.Bare
  supports : Supports {p} P.obj
  supports_lo (x) : Supports {p} (P.lo x)

structure Slice.Link (P P' : Slice α S) (p : Wire) (r : Cut S) : Prop where
  iso : r.Iso P.obj P'.obj
  supports : Supports {p} r
  image (x) : r.image (P.lo x) = P'.lo x

def Poly.flip : Poly α → Poly α
 | .rect x y => .rect y x
 | .dual x y => .dual y x
 | .inf u v => .inf u.flip v.flip
 | .sup u v => .sup u.flip v.flip

lemma eval_comm (P Q : Slice α S) (w : Poly α) : eval P Q w = eval Q P w.flip := by
  induction w with
  | rect x y => rw [Poly.flip, eval, eval]; exact Ivl.rect_comm ..
  | dual x y => rw [Poly.flip, eval, eval]; exact Ivl.corect_comm ..
  | sup _ _ i j => rw [Poly.flip, eval, eval, i, j]
  | inf _ _ i j => rw [Poly.flip, eval, eval, i, j]

lemma law_comm (P Q : Slice α S) (w : Poly α) : law P Q w = law Q P w.flip := by
  rw [law, law, eval_comm, Ivl.tensor_comm]

variable (a : P.OK p) (b : Q.OK q)
include a b
lemma has_eval (w : Poly α) : (P.obj ⊗ᵥ Q.obj).Has (eval P Q w) := by
  induction w with
  | rect x y => rw [eval]; exact (a.has x).rect (b.has y)
  | dual x y => rw [eval]; exact (a.has x).corect (b.has y)
  | sup _ _ i j => rw [eval]; exact i.sup j
  | inf _ _ i j => rw [eval]; exact i.inf j

lemma left_law (a' : P'.OK p) (hr : P.Link P' p r) (d : p ≠ q) : law P Q = law P' Q := by
  have away {X Y : Type} [SMul Sym X] [SMul Sym Y] {x : X} {y : Y}
      (sy : Supports {q} y) (sx : Supports {p} x) :
      Apart y x :=
    ⟨_, _, .singleton _, .singleton _, sy, sx, Set.disjoint_singleton.mpr d.symm⟩
  have iso := hr.iso.wk b.bare (away b.supports a.supports)
    (away b.supports a'.supports) (away b.supports hr.supports)
  funext w
  unfold law
  rw [← iso.size_image (has_eval a b w)]
  congr 1
  induction w with
  | rect x y =>
    have sy := b.supports.prod (b.supports_lo y)
    rw [eval, eval, hr.iso.hom.image_rect (a.has x) (b.has y) b.bare
      (away sy a.supports) (away sy a'.supports) (away sy hr.supports)
      (away sy (a.supports_lo x)), hr.image]
  | dual x y =>
    have sy := b.supports.prod (b.supports_lo y)
    rw [eval, eval, hr.iso.image_corect (a.has x) (b.has y) b.bare
      (away sy a.supports) (away sy a'.supports) (away sy hr.supports)
      (away sy (a.supports_lo x)), hr.image]
  | sup u _ i j =>
    rw [eval, eval, iso.hom.image_sup (has_eval a b u), i, j]
  | inf u _ i j =>
    rw [eval, eval, iso.image_inf (has_eval a b u), i, j]

lemma iso_law (a' : P'.OK p) (b' : Q'.OK q) (hr : P.Link P' p r)
    (ht : Q.Link Q' q t) (d : p ≠ q) :
    law P Q = law P' Q' := by
  rw [left_law a b a' hr d]
  funext w
  rw [law_comm P', left_law b a' b' ht d.symm, law_comm P' Q']

omit a b in
lemma slice_ok {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {A : Slots G ι S} (ha : A.MDS) (m : A.Mobile) (P : Chart G ι) :
    (A.slice P).OK P.wire :=
  ⟨ha.has_slot P, A.bare_obj P, m.supports_obj P, m.supports_slot P⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellPair

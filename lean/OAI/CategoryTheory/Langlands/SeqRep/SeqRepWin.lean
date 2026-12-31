module

public import OAI.CategoryTheory.Langlands.SeqRep
public import OAI.NumberTheory.Langlands.WinBasic

/-!
# Transferring window isomorphisms along sequences
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.SeqRep

open NumberTheory.Langlands

variable {J : Type} {c d e : J → Ac.{0}} {C D E : Ac.{0}}
variable (p : SeqRep C c) (q : SeqRep D d) (r : SeqRep E e)

/-- Transfer window-valued functors at each segment, compatibly with changes. -/
structure Windows (F : AF C (Win D)) (f : ∀ i, AF (c i) (Win (d i))) : Prop where
  seg a b : p.Thread q (F.seq (Win.eval _ a b)) (fun i => (f i).seq (Win.eval _ a b))
  ch {X x} (hx : p.Obj X x) a b a' b' :
    q.Arrow ((F X).ch a b a' b') (fun i => (f i (x i)).ch a b a' b')

variable {p q r}

theorem Thread.windows {F f G g} (h : p.Thread q F f) (k : q.Windows r G g) :
    p.Windows r (F.seq G) (fun i => (f i).seq (g i)) where
  seg a b := h.seq (k.seg a b)
  ch hx := k.ch (h.obj hx)

namespace Windows

variable {F f} (h : p.Windows q F f)

include h

theorem post {G g} (k : q.Thread r G g) :
    p.Windows r (F.seq (Win.map G)) (fun i => (f i).seq (Win.map (g i))) where
  seg a b := (h.seg a b).seq k
  ch hx a b u v := k.map (h.ch hx a b u v)

theorem shift (s : ℝ) :
    p.Windows q (F.seq (Win.shift _ s)) (fun i => (f i).seq (Win.shift _ s)) where
  seg a b := h.seg (a+s) (b+s)
  ch hx _ _ _ _ := h.ch hx _ _ _ _

variable {G g} (k : p.Windows q G g) (α : ∀ i, AI (f i) (g i))

abbrev isoSeg (a b) :=
  (h.seg a b).iso (k.seg a b) (fun i => (α i).post (Win.eval _ a b))

theorem isoSeg_arrow {X x} (hx : p.Obj X x) (a b) :
    q.Arrow ((h.isoSeg k α a b).app X).hom (fun i => ((α i).app (x i)).hom.seg a b) :=
  (h.seg a b).iso_arrow (k.seg a b) (fun i => (α i).post (Win.eval _ a b)) hx

def iso : AI F G where
  app X := Win.mkIso (fun a b => (h.isoSeg k α a b).app X) fun {a b u v} ha hb =>
    ((h.ch .rep a b u v).seq (h.isoSeg_arrow k α .rep u v)).congr
      ((h.isoSeg_arrow k α .rep a b).seq (k.ch .rep a b u v))
      (fun i => ((α i).app _).hom.seg_nat ha hb)
  natural m := Mor.seg_ext fun a b => (h.isoSeg k α a b).natural m

theorem iso_arrow {X x} (hx : p.Obj X x) (a b) :
    q.Arrow (((h.iso k α).app X).hom.seg a b) (fun i => ((α i).app (x i)).hom.seg a b) :=
  h.isoSeg_arrow k α hx a b

end Windows

end OAI.CategoryTheory.Langlands.SeqRep

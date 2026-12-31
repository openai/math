module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Thread
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Pocket
public import OAI.NumberTheory.Langlands.Law.Basic
import OAI.CategoryTheory.Langlands.BoxAc.LawBox
import OAI.NumberTheory.Langlands.BiATBasic

/-!
# Loom over a pair

A `PairThread` compares interpretations of pairs. An arrow `Writes`
a recipe if, via source and target charts, it's seen by a pair on
which the recipe converges. Writing the same recipe produces
related arrows (`Edge`) by threading.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open Loom Law

variable {C A D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]

structure PairThread (L : Loom D E) (F : BiAF C A D) (G : BiAF C A E) where
  thread : Thread L (BoxAc.lift F) (BoxAc.lift G)

variable {F : BiAF C A D} {G : BiAF C A E}

theorem pairThread [CaptureAPI] [RankGenerationAPI] [LengthComplete E]
    (h : observeBi F = observeBi G) : ∃ L, Nonempty (PairThread L F G) := by
  have h : RankMatch (BoxAc.lift F) (BoxAc.lift G) := (BoxAc.observe_eq_iff ..).mp h
  obtain ⟨L,⟨t⟩⟩ := h.exists_thread
  exact ⟨L,⟨⟨t⟩⟩⟩

namespace PairThread

variable {L : Loom D E} (t : PairThread L F G)

def tag (x : C) (a : A) : L.Tag (F x a) (G x a) :=
  t.thread.tag (BoxAc.box _ _ x a)


theorem map {x y : C} {a b : A} (f : Mor x y) (g : Mor a b) :
    Edge (t.tag x a) (t.tag y b) (F.map f g) (G.map f g) :=
  t.thread.map ((BoxAc.box _ _).map f g)

theorem cross {x y : C} {a b : A} {X X' : D} {Y Y' : E}
    {i : IsoA (F x a) X} {j : IsoA (F y b) X'}
    {k : IsoA (G x a) Y} {l : IsoA (G y b) Y'}
    {f : Mor X X'} {g : Mor Y Y'}
    (s : Mor x y) (r : Mor a b)
    (h : F.map s r ≫ₐ j.hom = i.hom ≫ₐ f)
    (h' : G.map s r ≫ₐ l.hom = k.hom ≫ₐ g) :
    Edge ((t.tag x a).retag i k) ((t.tag y b).retag j l) f g := by
  simpa [h,h'] using
    ((Edge.retag_inv _ i k).seq ((t.map s r).seq (Edge.retag_hom _ j l)))

end PairThread

variable {N M : Ac.{0}} {p : Pocket N M} {U V : N} {X X' : D} {Y Y' : E}

namespace Pocket.Card

abbrev src (c : p.Card U V) : p.wires.ac := ⟨U,c.hereU⟩
abbrev tgt (c : p.Card U V) : p.wires.ac := ⟨V,c.hereV⟩

@[expose] def Decodes (c : p.Card U V) (H : BiAF p.wires.ac p.J D)
    (f : Mor (H c.src p.h) (H c.tgt p.h)) : Prop :=
  c.recipe.Takes (BoxAc.lift H) f


@[expose] def Writes (c : p.Card U V) (H : BiAF p.wires.ac p.J D)
    (i : IsoA (H c.src p.h) X) (j : IsoA (H c.tgt p.h) X') (f : Mor X X') : Prop :=
  c.Decodes H (i.hom ≫ₐ f ≫ₐ j.inv)

variable {c : p.Card U V}
    {H : BiAF p.wires.ac p.J D} {K : BiAF p.wires.ac p.J E}

theorem Writes.unique {i : IsoA (H c.src p.h) X} {j : IsoA (H c.tgt p.h) X'}
    {f g : Mor X X'} (h : c.Writes H i j f) (h' : c.Writes H i j g) : f = g := by
  apply j.inv_isIso.cancel_right.mp
  apply i.hom_isIso.cancel_left.mp
  exact Recipe.Takes.unique h h'

theorem Decodes.write {f : Mor (H c.src p.h) (H c.tgt p.h)}
    (h : c.Decodes H f) {r : ℝ} {u : AF D E} (hu : u.Scales r)
    (e : BiAI (H.post u) K)
    {i : IsoA (K c.src p.h) Y} {j : IsoA (K c.tgt p.h) Y'} {g : Mor Y Y'}
    (comm : u.map f ≫ₐ (e.app c.tgt p.h).hom ≫ₐ j.hom =
      (e.app c.src p.h).hom ≫ₐ i.hom ≫ₐ g) : c.Writes K i j g := by
  refine Recipe.Takes.forward h hu (BoxAc.extendIso e) ?_
  erw [BoxAc.extendIso_app, BoxAc.extendIso_app]
  change u.map f ≫ₐ (e.app c.tgt p.h).hom = (e.app c.src p.h).hom ≫ₐ i.hom ≫ₐ g ≫ₐ j.inv
  apply j.hom_isIso.cancel_right.mp
  simpa using comm


theorem Decodes.forward {f : Mor (H c.src p.h) (H c.tgt p.h)}
    (h : c.Decodes H f) {r : ℝ} {u : AF D E} (hu : u.Scales r)
    (e : BiAI (H.post u) K)
    {g : Mor (K c.src p.h) (K c.tgt p.h)}
    (comm : u.map f ≫ₐ (e.app c.tgt p.h).hom = (e.app c.src p.h).hom ≫ₐ g) :
    c.Decodes K g := by
  refine Recipe.Takes.forward h hu (BoxAc.extendIso e) ?_
  erw [BoxAc.extendIso_app, BoxAc.extendIso_app]
  exact comm

theorem Takes.decode [Tensor D] {w : AF N D} {χ : AF p.J D}
    {f : Mor (w U ⊗ₒ χ p.h) (w V ⊗ₒ χ p.h)}
    (h : c.Takes w χ f) :
    c.Decodes ((tensorBi D).pre (p.wires.incl.seq w) χ) f := h

private theorem decodes_post (H : AF (BoxAc.cat p.wires.ac p.J) D)
    {f : Mor (H (BoxAc.box _ _ c.src p.h)) (H (BoxAc.box _ _ c.tgt p.h))} :
    c.Decodes ((BoxAc.box _ _).post H) f ↔ c.recipe.Takes H f := by
  constructor
  · intro h
    refine Recipe.Takes.forward h (AF.scales_id D)
      (BoxAc.extendIso (BiAI.refl _)) ?_
    erw [BoxAc.extendIso_app,BoxAc.extendIso_app]
    change f ≫ₐ aid _ = aid _ ≫ₐ f
    simp
  · intro h
    refine Recipe.Takes.forward h (AF.scales_id D)
      (BoxAc.extendIso (BiAI.refl _)) ?_
    erw [BoxAc.extendIso_app,BoxAc.extendIso_app]
    change f ≫ₐ aid _ = aid _ ≫ₐ f
    simp

end Pocket.Card


namespace PairThread

variable {L : Loom D E} (t : PairThread L F G)
    (c : p.Card U V) (w : AF p.wires.ac C) (b : AF p.J A)

theorem decode {f : Mor (F (w c.src) (b p.h)) (F (w c.tgt) (b p.h))}
    (h : c.Decodes (F.pre w b) f) :
    ∃ g, Edge (t.tag (w c.src) (b p.h)) (t.tag (w c.tgt) (b p.h)) f g ∧
      c.Decodes (G.pre w b) g := by
  let J := BoxAc.lift ((BoxAc.box C A).pre w b)
  obtain ⟨g,hg,hg'⟩ := (t.thread.pre J).mate
    ((Pocket.Card.decodes_post (c := c) (J.seq (BoxAc.lift F))).mp h)
  exact ⟨g,hg,(Pocket.Card.decodes_post (J.seq (BoxAc.lift G))).mpr hg'⟩

variable {i : IsoA (F (w c.src) (b p.h)) X} {j : IsoA (F (w c.tgt) (b p.h)) X'}
    (k : IsoA (G (w c.src) (b p.h)) Y) (l : IsoA (G (w c.tgt) (b p.h)) Y')
    {f : Mor X X'}

theorem mate (h : c.Writes (F.pre w b) i j f) :
    ∃ g : Mor Y Y', Edge ((t.tag ..).retag i k) ((t.tag ..).retag j l) f g ∧
      c.Writes (G.pre w b) k l g := by
  obtain ⟨g,hg,hg'⟩ := t.decode c w b h
  refine ⟨k.inv ≫ₐ g ≫ₐ l.hom, ?_, ?_⟩

  · simpa using ((Edge.retag_inv _ i k).seq (hg.seq (Edge.retag_hom _ j l)))
  · unfold Pocket.Card.Writes
    simpa using hg'

variable {k l}

theorem edge {g : Mor Y Y'} (h : c.Writes (F.pre w b) i j f)
    (h' : c.Writes (G.pre w b) k l g) :
    Edge ((t.tag ..).retag i k) ((t.tag ..).retag j l) f g := by
  obtain ⟨_,e,w⟩ := t.mate c w b k l h
  rwa [h'.unique w]

end PairThread
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

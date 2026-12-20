module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Letter
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Root
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Table
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Through
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Spread
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Presentations framing word columns

A `Frame` is a presentation compatible with the anchor presentation
on the word (injections and projections act as arrows of presentations).
Any two presentations framing the same column have the same readings.
The framing property is preserved when tensoring presentations, renaming,
and amplifying.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]

structure Frame (p : L.P I) (A : (L.W I).Col) : Prop where
  table : p.Table (L.s.root I) A
  live : E.Live p (L.tile I)

theorem sub_one : E.SubsetAt L.a (L.tile Unit) (unaryCoord L.C) :=
  fun _ _ h => ⟨_, (L.at_tile ..).mp h ()⟩

theorem sub_one_rev : E.SubsetAt (L.tile Unit) L.a (unaryCoord L.C).symm :=
  fun _ x h => ⟨combine fun _ => x, (L.at_tile ..).mpr fun _ => h⟩

private theorem sub (f : J → I) :
    E.SubsetAt (L.tile J) (L.tile I) (fun p => (f p.1, p.2)) :=
  fun _ x h => ⟨combine (separate x ∘ f), (L.at_tile ..).mpr fun j =>
    (L.at_tile ..).mp h (f j)⟩

theorem sub_rename (e : J ≃ I) :
    E.SubsetAt (L.tile J) (L.tile I) (renameCoord e L.C) := L.sub e

theorem sub_left (e : J ⊕ K ≃ I) :
    E.SubsetAt (L.tile J) (L.tile I) (splitCoord e L.C ∘ Sum.inl) := L.sub (e ∘ Sum.inl)

theorem sub_right (e : J ⊕ K ≃ I) :
    E.SubsetAt (L.tile K) (L.tile I) (splitCoord e L.C ∘ Sum.inr) := L.sub (e ∘ Sum.inr)

theorem unary : L.Frame (L.s.rename (unaryCoord L.C)) (L.W Unit).oneCol where
  table := by rw [← Pr.root_unary]; exact (L.on.root Unit).one
  live := L.live.rename _ L.sub_one

namespace Frame
variable {L}
variable {p q : L.P I} {A : (L.W I).Col}

theorem on (h : L.Frame p A) : p.On A.total := h.table.on

theorem isom (h : L.Frame p A) (k : L.Frame q A) : p.Isom q A.total.id := by
  refine ⟨h.table.id k.table, A.total.iso_id, ?_⟩
  rw [Pr.inv_id]
  exact k.table.id h.table

theorem rename {u : L.P J} {B} (h : L.Frame u B) (e : J ≃ I) :
    L.Frame (u.rename (renameCoord e L.C)) (B.rename e) where
  table := (h.table.rename _).repart (L.X.wordRename_on e) (L.on.root_rename e)
  live := h.live.rename _ (L.sub_rename e)

theorem mix {u : L.P J} {v : L.P K} {B B'} (h : L.Frame u B) (k : L.Frame v B')
    (e : J ⊕ K ≃ I) :
    L.Frame (u.mix v (splitCoord e L.C)) ((L.X.wordBox e).box B B') where
  table := (h.table.mix k.table _).repart (L.X.wordSplit_on e) (L.on.root_split e)
  live := h.live.mix k.live _ (L.sub_left e) (L.sub_right e)

theorem move_src (h : L.Frame p A) {f : E.D.G.Arr} (hf : f.tgt = A.total) :
    f.inv.src = p.s.obj :=
  (Arr.src_inv f).trans (hf.trans h.on.obj.symm)

theorem rename_one {u : L.P J} (h : L.Frame u (L.W J).oneCol) (e : J ≃ I) :
    L.Frame ((u.rename (renameCoord e L.C)).move (L.X.wordRename e).inv)
      (L.W I).oneCol where
  table := (h.table.rename _).move_one (L.X.wordRename_on e) (L.on.root_rename e)
  live :=
    let t := h.rename e
    t.live.move (t.move_src (L.X.wordRename_on e).tgt) (L.X.wordRename_iso e).inv

theorem mix_one {u : L.P J} {v : L.P K}
    (h : L.Frame u (L.W J).oneCol) (k : L.Frame v (L.W K).oneCol)
    (e : J ⊕ K ≃ I) :
    L.Frame ((u.mix v (splitCoord e L.C)).move (L.X.wordSplit e).inv)
      (L.W I).oneCol where
  table := (h.table.mix_one k.table _).move_one (L.X.wordSplit_on e) (L.on.root_split e)
  live :=
    let t := h.mix k e
    t.live.move (t.move_src (L.X.wordSplit_on e).tgt) (L.X.wordSplit_iso e).inv

theorem amp (h : L.Frame p (L.W I).oneCol) (A : (L.W I).Col) :
    ∃ (z : E.Φ.Link) (f : E.D.G.Arr), z.tgt.rk = Nat.card A.I ∧
      f.src = (p.amp z).s.obj ∧ f.Iso ∧ L.Frame ((p.amp z).move f) A := by
  have l : p.On (L.W I) := h.on
  obtain ⟨z, f, hz, hf, i, t⟩ := l.exists_amp Ob.rk_one A
  have s := hf.src.trans (l.amp z).obj.symm
  exact ⟨z, f, hz, s, i, t.reanchor h.table, (h.live.amp z).move s i⟩

end Frame
end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine

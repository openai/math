module

public import OAI.NumberTheory.Langlands.AR.Passive
public import OAI.CategoryTheory.Langlands.SeqRep.Thread.SeqAction
public import OAI.CategoryTheory.Langlands.SeqRep.SeqRepWin

/-!
# Transferring the algebraic parts of arithmetic morphisms

Suppose arithmetic systems parallel given sequences of systems: rows, generic
and local objects have sequence representatives; sequences of arrows between
representatives can be transferred, and generic and window functors are
compatible.

Then morphisms can also be said to parallel given sequences of morphisms. One
can make such a morphism from its three functors; one can compose them; and
one can transfer cells.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I J : Type} {n : I → ℝ}

structure Replay (R : AR n) (r : J → AR n) where
  rows : SeqRep R.C (fun i => (r i).C)
  g : SeqRep R.G (fun i => (r i).G)
  l v : SeqRep (R.L v) (fun i => (r i).L v)
  gen : rows.Thread g R.gen (fun i => (r i).gen)
  win v : rows.Windows (l v) (R.win v) (fun i => (r i).win v)

namespace Replay

variable {R S T : AR n} {r s t : J → AR n}
  (p : Replay R r) (q : Replay S s) (u : Replay T t)

structure Thread (F : R.Hom S) (f : ∀ i, (r i).Hom (s i)) : Prop where
  row : p.rows.Thread q.rows F.row (fun i => (f i).row)
  gen : p.g.Thread q.g F.gen (fun i => (f i).gen)
  loc v : (p.l v).Thread (q.l v) (F.loc v) (fun i => (f i).loc v)
  gi {X x} (hx : p.rows.Obj X x) :
    q.g.Arrow (F.gi.app X).hom (fun i => ((f i).gi.app (x i)).hom)
  wi v {X x} (hx : p.rows.Obj X x) a b :
    (q.l v).Arrow (((F.wi v).app X).hom.seg a b)
      (fun i => (((f i).wi v).app (x i)).hom.seg a b)

section

variable (f : ∀ i, (r i).Hom (s i)) {row gen} {loc : ∀ v, AF (R.L v) (S.L v)}
  (hr : p.rows.Thread q.rows row (fun i => (f i).row))
  (hg : p.g.Thread q.g gen (fun i => (f i).gen))
  (hl : ∀ v, (p.l v).Thread (q.l v) (loc v) (fun i => (f i).loc v))

@[instance_reducible]
def lift : R.Hom S where
  row := row
  gen := gen
  loc := loc
  gi := (p.gen.seq hg).iso (hr.seq q.gen) (fun i => (f i).gi)
  wi v := ((p.win v).post (hl v)).iso (hr.windows (q.win v)) (fun i => (f i).wi v)

theorem lift_thread : p.Thread q (p.lift q f hr hg hl) f where
  row := hr
  gen := hg
  loc := hl
  gi hx := (p.gen.seq hg).iso_arrow (hr.seq q.gen) (fun i => (f i).gi) hx
  wi v _ _ hx :=
    ((p.win v).post (hl v)).iso_arrow (hr.windows (q.win v)) (fun i => (f i).wi v) hx

end

namespace Thread

variable {p q u} {F G : R.Hom S} {f g : ∀ i, (r i).Hom (s i)}
  (h : p.Thread q F f)

include h in
theorem seq {H m} (k : q.Thread u H m) :
    p.Thread u (F.seq H) (fun i => (f i).seq (m i)) where
  row := h.row.seq k.row
  gen := h.gen.seq k.gen
  loc v := (h.loc v).seq (k.loc v)
  gi hx := (k.gen.map (h.gi hx)).seq (k.gi (h.row.obj hx))
  wi v _ _ hx a b := ((k.loc v).map (h.wi v hx a b)).seq (k.wi v (h.row.obj hx) a b)

variable (k : p.Thread q G g) (c : ∀ i, (f i).Cell (g i))

@[instance_reducible]
def cell : F.Cell G where
  row := h.row.trans k.row (fun i => (c i).row)
  gen := h.gen.trans k.gen (fun i => (c i).gen)
  loc v := (h.loc v).trans (k.loc v) (fun i => (c i).loc v)
  gen_sq X := by
    have hx := p.rows.rep_obj X
    have a := h.gen.trans_arrow k.gen (fun i => (c i).gen) (p.gen.obj hx)
    have b := q.gen.map (h.row.trans_arrow k.row (fun i => (c i).row) hx)
    exact (a.seq (k.gi hx)).congr ((h.gi hx).seq b) fun i => (c i).gen_sq _
  loc_sq v X a b := by
    have hx := p.rows.rep_obj X
    have e := (h.loc v).trans_arrow (k.loc v) (fun i => (c i).loc v)
      (((p.win v).seg a b).obj hx)
    have d := ((q.win v).seg a b).map (h.row.trans_arrow k.row (fun i => (c i).row) hx)
    exact (e.seq (k.wi v hx a b)).congr ((h.wi v hx a b).seq d)
      fun i => (c i).loc_sq ..

theorem cell_iso (hc : ∀ i, (c i).IsIso) : (h.cell k c).IsIso where
  row _ := (h.row.trans_arrow k.row (fun i => (c i).row) .rep).isIso fun i => (hc i).row _
  gen _ := (h.gen.trans_arrow k.gen (fun i => (c i).gen) .rep).isIso fun i => (hc i).gen _
  loc v _ := ((h.loc v).trans_arrow (k.loc v) (fun i => (c i).loc v) .rep).isIso fun i =>
    (hc i).loc v _

end Thread

end Replay

end OAI.NumberTheory.Langlands.AR

/-!
# Transferring passive cells and swaps
-/

namespace OAI.NumberTheory.Langlands.AR

variable {Ω J : Type}

theorem swaps_transfer {c d e : J → Ac.{0}} {C D E : Ac.{0}}
    {p : SeqRep C c} {q : SeqRep D d} {r : SeqRep E e}
    {F f G g} (h : p.Thread q F f) (k : q.Thread r G g)
    (a : ∀ i, Panel.Action Ω (f i)) (b : ∀ i, Panel.Action Ω (g i))
    (s : ∀ i, AT ((f i).seq (g i)) ((f i).seq (g i)))
    (hs : ∀ i, Passive.Swaps (a i) (b i) (s i)) :
    Passive.Swaps (h.action a) (k.action b) ((h.seq k).trans (h.seq k) s) := by
  intro m X
  have hx := p.rep_obj X
  have t := (h.seq k).trans_arrow (h.seq k) s hx
  exact ((k.map (h.action_arrow (a := a) hx m)).seq t).congr
    (t.seq (k.action_arrow (a := b) (h.obj hx) m)) (fun i => hs i m _)

namespace Replay

variable {I : Type} {n : I → ℝ} {R S T : AR n} {r s t : J → AR n}
  {p : Replay R r} {q : Replay S s} {u : Replay T t}
  (f : ∀ i, Passive Ω (r i) (s i))
  {F : R.Hom S} (h : p.Thread q F (fun i => (f i).toHom))

@[instance_reducible]
def passive : Passive Ω R S where
  toHom := F
  op m := h.cell h (fun i => (f i).op m)

theorem hasSwap (g : ∀ i, Passive Ω (s i) (t i))
    {G : S.Hom T} (k : q.Thread u G (fun i => (g i).toHom))
    (hs : ∀ i, (f i).HasSwap (g i)) :
    (passive f h).HasSwap (passive g k) := by
  choose c hc using hs
  exact ⟨(h.seq k).cell (h.seq k) c,
    (h.seq k).cell_iso (h.seq k) c (fun i => (hc i).iso),
    swaps_transfer h.row k.row (fun i => (f i).rowOp) (fun i => (g i).rowOp)
      (fun i => (c i).row) (fun i => (hc i).row),
    swaps_transfer h.gen k.gen (fun i => (f i).genOp) (fun i => (g i).genOp)
      (fun i => (c i).gen) (fun i => (hc i).gen),
    fun v => swaps_transfer (h.loc v) (k.loc v)
      (fun i => (f i).locOp v) (fun i => (g i).locOp v)
      (fun i => (c i).loc v) (fun i => (hc i).loc v)⟩

end Replay

end OAI.NumberTheory.Langlands.AR

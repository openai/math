module

public import OAI.NumberTheory.BSD.C12.BLex.XPDefs
public import OAI.NumberTheory.BSD.C12.Action.Form
public import OAI.NumberTheory.BSD.C12.Action.XP
public import OAI.NumberTheory.BSD.C12.Amp.VB
import OAI.NumberTheory.BSD.C06.Match.IntegralAct
import OAI.NumberTheory.BSD.C06.Decor.IntegralBase
import OAI.NumberTheory.BSD.C12.Amp.Lex
import OAI.NumberTheory.BSD.C06.XP.Slice
import OAI.NumberTheory.BSD.C12.BLex.XPBasic

/-!
# Integral actions via the base

Also: promotion to external products.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD
open AC

variable {S : LexChart} {A : AC} {F : LexMod S A.G}
  {α : Type*} [MeasurableSpace α]
  {m : BLex.Form A F} {x : Label F.base.Cut α}

namespace BLex.Form.Act

lemma of_base (hx : F.Act x) (hs : S.X.HasLines)
    (hm : m.Exact) (hi : x.Integral m.base.bundle) :
    m.Act x where
  rank := hm.gen.homRank hs
  gen := hx
  projector s := by
    rw [integral_iff_base hs hm, hx.projector_base]
    exact hi.proj s

/-- Integral action for a form on the external product. Only the
base bundle needs to be identified. -/
lemma xp_pair [A.Tensor]
    {R T : LexChart} {G : LexMod R A.G} {H : LexMod T A.G}
    {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
    {β : Type*} [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β]
    {m' : Form A G} {n : Form A H} {y : Label G.base.Cut β}
    (h : m.Act x) (h' : m'.Act y)
    (f : LexMod.XP₂ p q F G H) (d : f.EndMaps)
    (ht : T.X.HasLines) (hn : n.Exact)
    (e : n.base.bundle ≅ᵦ m.base.bundle ⊗ᵦ m'.base.bundle)
    (he : e.fiber = f.base) :
    n.Act (f.labelPair x y) := by
  apply of_base (h.gen.xp_pair f d (hn.gen.homRank ht) h'.gen) ht hn
  apply (Label.integral_iso _ e).mp
  rw [he, f.labelPair_iso]
  exact (h.base.left _).pair (h'.base.right _) (x.comm_left_right y)

end BLex.Form.Act

lemma AC.Decor.Mark.closed_allows {X : A.G.Obj}
    {D : A.Decor} [D.Lawful] (d : D.Mark X)
    (hd : IsClosed {f | d.Allows d f}) :
    Cell.Closed (fun p : Cell X.Cut => d.Allows d p.proj) where
  isClosed := hd.preimage Cell.continuous_proj
  top := by rw [Cell.proj_top]; exact .id _
  compl := by
    intro p hp
    rw [Cell.proj_compl]
    exact .sub (.id _) hp
  meet := by
    intro p q h hp hq
    rw [h.proj_meet]
    exact hp.comp hq

namespace BLex

variable [A.Tensor]
    {R T : LexChart}
    {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}

/-- Descend a binary external product through compatible retracts. -/
lemma XP₂.exists_retract
    {F F' : BLex S A} {G G' : BLex R A} {H H' : BLex T A}
    (x : XP₂ p q F G H)
    {i : F'.Hom F} {j : G'.Hom G} {k : H'.Hom H}
    {r : F.Hom F'} {s : G.Hom G'} {t : H.Hom H'}
    (hi : r.comp i = F'.id) (hj : s.comp j = G'.id) (hk : t.comp k = H'.id)
    (hm : x.IsMap x (i.comp r) (j.comp s) (k.comp t)) :
    ∃ y : XP₂ p q F' G' H', y.IsMap x i j k ∧ x.IsMap y r s t := by
  obtain ⟨z, hz⟩ := x.over.exists_retract (i := i.over) (j := j.over) (k := k.over)
    (r := r.over) (s := s.over) (t := t.over)
    (congrArg Hom.over hi) (congrArg Hom.over hj) (congrArg Hom.over hk) hm
  exact ⟨.ofOver _ _ _ z, hz⟩

namespace Form.Act

omit [A.Tensor] in
lemma event_retract (h : m.Act x) (s : Set α) :
    (h.event_proj s).lift.comp (h.event_incl s).lift = (h.event s).toBLex.id :=
  Hom.ext_gen (h.idem s).sliceProj_sliceIncl

/-- The external product of two event summands is the rectangular
event summand. -/
lemma event_xp
    {G : LexMod R A.G} {H : LexMod T A.G}
    {β : Type*} [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β]
    {m' : Form A G} {n : Form A H} {y : Label G.base.Cut β}
    (h : m.Act x) (h' : m'.Act y)
    (f : LexMod.XP₂ p q F G H) (d : f.EndMaps)
    (k : n.Act (f.labelPair x y))
    (a : XP₂ p q m.toBLex m'.toBLex n.toBLex) (ha : a.gen = f)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Nonempty (XP₂ p q (h.event s).toBLex (h'.event t).toBLex
      (k.event (s ×ˢ t)).toBLex) := by
  obtain ⟨b, -⟩ := a.exists_retract (h.event_retract s)
    (h'.event_retract t) (k.event_retract (s ×ˢ t)) (by
      subst f
      apply (a.isMap_iff_gen ..).mpr
      exact h.gen.isMap_labelPair a.gen d k.rank h'.gen hs ht)
  exact ⟨b⟩

end Form.Act
end BLex
end OAI.NumberTheory.BSD

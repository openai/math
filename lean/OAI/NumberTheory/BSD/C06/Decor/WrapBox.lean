module

public import OAI.NumberTheory.BSD.C06.Decor.XPExtend
public import OAI.NumberTheory.BSD.C06.Decor.BLexCurry
public import OAI.NumberTheory.BSD.C06.Decor.Width
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C06.XP.Split
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C06.XP.GridDefs
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid

/-!
# Decorations on width external products

If both factors have good widths, their decorations extend to the external
product on its entire acyclic locus. After pushing, agreement on the
inputs implies agreement on the output.

See `Forms.exists_coat_box`, `Coats.push_form_eq_box`.
-/

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD
open AG

section widths

variable {E : Geo} {s : Scope} {A : AC}

namespace BLex

variable (B : BLex (widthChart E s) A)

@[simp] theorem form_good (U : Width) : B.form.Good U ↔ B.Good U :=
  B.formIso.good_iff.symm

@[simp] theorem form_hasGood : B.form.HasGood ↔ B.HasGood :=
  B.formIso.hasGood_iff.symm

@[simp] theorem form_goodPD : B.form.GoodPD ↔ B.GoodPD :=
  B.formIso.goodPD_iff.symm

@[simp] theorem form_isAcyclic (U : Width) : B.form.IsAcyclic U ↔ B.IsAcyclic U :=
  B.form_acyclic _

end BLex

end widths

namespace AC.Decor.Coat

variable {A : AC} {T : LexChart} {G : LexMod T A.G}
variable {D : A.Decor} [D.Lawful] {m : BLex.Form A G}
variable (c : D.Coat m)

theorem transport_mapIso (U V : T.Obj) (e : U.vb ≃ᵥ V.vb) (hU : m.Acyclic U.vb) :
    (c.obj U hU).transport (G.mapIso U V e) = c.obj V (hU.iso e) := by
  rw [Mark.transport_eq_iff, G.mapIso_symm_hom]
  exact ⟨c.map_allows .., c.map_allows ..⟩

end AC.Decor.Coat

namespace LexMod.XP₂

variable {A : AC} [A.Tensor]
variable {D E' K : A.Decor} [K.Lawful] {t : D.Tensor E' K}

section via

variable {S T R : LexChart}
variable {p : AG.Hom R.X S.X} {q : AG.Hom R.X T.X}
variable {F : LexMod S A.G} {G : LexMod T A.G} {H : LexMod R A.G}
variable {x : XP₂ p q F G H}
variable {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}
variable {d : D.Coat m} {e : E'.Coat n} {c : K.Coat o}

theorem Coats.via (h : x.Coats t d e c) (U V W hu hv hw i) :
    (c.obj W hw).transport (x.via U V W i) =
      t.map (d.obj U hu) (e.obj V hv) := by
  rw [XP₂.via, AC.Decor.Mark.transport_trans, c.transport_mapIso]
  exact h ..

end via

variable {E : Geo} {s₁ s₂ s : Scope}
variable {F : LexMod (widthChart E s₁) A.G} {G : LexMod (widthChart E s₂) A.G}
variable {H : LexMod (widthChart E s) A.G} {x : IsBox₂ F G H}
variable {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}

section split

variable [stage.GradeAPI]

section

variable (hx : x.Forms m n o)
include hx

theorem Forms.splitTo (h : FParts₂ s₁ s₂ s) (U V W hu hv hw) :
    (o.eval W).transport (x.splitTo h U V W hu hv hw) =
      (m.eval U).tens (n.eval V) :=
  hx.via ..

theorem Forms.split (h : FParts₂ s₁ s₂ s) (U V hu hv) :
    (o.eval (U+V)).transport (x.split h U V hu hv) =
      (m.eval U).tens (n.eval V) :=
  hx.via ..

end

section

variable {d : D.Lift F} {e : E'.Lift G} {k : K.Lift H}
variable (hx : x.Lifts t d e k)
include hx

theorem Lifts.splitTo (h : FParts₂ s₁ s₂ s) (U V W hu hv hw) :
    (k.eval W).transport (x.splitTo h U V W hu hv hw) =
      t.map (d.eval U) (e.eval V) :=
  hx.via ..

theorem Lifts.split (h : FParts₂ s₁ s₂ s) (U V hu hv) :
    (k.eval (U+V)).transport (x.split h U V hu hv) =
      t.map (d.eval U) (e.eval V) :=
  hx.via ..

end

variable {d : D.Coat m} {e : E'.Coat n} {c : K.Coat o}
variable (hx : x.Coats t d e c)
include hx

theorem Coats.splitTo (h : FParts₂ s₁ s₂ s) (U V W hu hv hw hU hV hW) :
    (c.eval W hW).transport (x.splitTo h U V W hu hv hw) =
      t.map (d.eval U hU) (e.eval V hV) :=
  hx.via ..

theorem Coats.split (h : FParts₂ s₁ s₂ s) (U V hu hv hU hV hW) :
    (c.eval (U+V) hW).transport (x.split h U V hu hv) =
      t.map (d.eval U hU) (e.eval V hV) :=
  hx.via ..

end split

variable [stage.GradeAPI] [XPStageAPI]

private theorem grid_cogen (h : FParts₂ s₁ s₂ s) (E : Geo)
    {M N : Set Width} (hm : IsGrid s₁ M) (hn : IsGrid s₂ N) :
    VB.Cogen (fun i : M × N => splitVB₂ (boxProj E s s₁) (boxProj E s s₂)
      (tagLine E s₁ i.1).vb (tagLine E s₂ i.2).vb) := by
  have hs := (h.addGrid hm hn).stable_tagLine E
  refine VB.Cogen.mono_iso (XPStageAPI.good E Kalg true s _ hs).embed ?_
  rintro ⟨W,U,hU,V,hV,e⟩
  exact ⟨(⟨U,hU⟩, ⟨V,hV⟩), ⟨(splitFrame E h U V W (hm.valid hU) (hn.valid hV) e.symm).iso⟩⟩

theorem Forms.exists_coat_box (hx : x.Forms m n o) (h : FParts₂ s₁ s₂ s)
    (hm : m.HasGood) (hn : n.HasGood)
    (t : D.Tensor E' K) [t.Lawful] (d : D.Coat m) (e : E'.Coat n) :
    ∃ c : K.Coat o, x.Coats t d e c := by
  let I := {U // m.Good U} × {V // n.Good V}
  exact hx.exists_coat (fun i : I => widthTag E s₁ i.1.val) (fun i => widthTag E s₂ i.2.val)
    (grid_cogen h E hm.isGrid hn.isGrid)
    (fun i => i.1.property.isAcyclic) (fun i => i.2.property.isAcyclic)
    (h.boxDense E) t d e

variable {d : D.Coat m} {e : E'.Coat n} {c : K.Coat o}
variable [XPAPI]

theorem Coats.push_form_eq_box (hk : x.Coats t d e c)
    (h : FParts₂ s₁ s₂ s) (hx : x.Forms m n o)
    (hm : m.HasGood) (hn : n.HasGood)
    {K' : A.Decor} [K'.Lawful] (p : K.Push K') [p.Lawful]
    {m' : BLex.Form A F} {n' : BLex.Form A G} {o' : BLex.Form A H}
    (hx' : x.Forms m' n' o')
    (hs : ∀ U V hu hv,
      (p.map (t.map (d.obj U hu) (e.obj V hv))).form = (m'.obj U).tens (n'.obj V)) :
    ∀ W hw, (p.map (c.obj W hw)).form = o'.obj W := by
  let I := {U // m.Good U} × {V // n.Good V}
  refine hk.push_form_eq (fun i : I => widthTag E s₁ i.1.val) (fun i => widthTag E s₂ i.2.val)
    (grid_cogen h E hm.isGrid hn.isGrid)
    (fun i => i.1.property.isAcyclic) (fun i => i.2.property.isAcyclic)
    (fun i => ?_) p hx' (fun _ => hs ..)
  exact hx.toXP.over.acyclic (h.combine_good E Kalg true)
    (hm.isGrid.stable_tagLine E) (hn.isGrid.stable_tagLine E)
    (fun j => Good.isAcyclic j.property) (fun j => Good.isAcyclic j.property) i.1 i.2

end LexMod.XP₂
end OAI.NumberTheory.BSD

module

public import OAI.NumberTheory.BSD.C06.Decor.XP
public import OAI.NumberTheory.BSD.C06.Decor.Coat
public import OAI.NumberTheory.BSD.C06.XP.Geometry

/-!
# Extending external product decorations

On split cogenerators, decorating is immediate, and pure arrows
suffice by density. Given forms on the external product, we can thus
extend decorations to it.

Also for partial decorations. For compatibility after pushing,
use a cogenerating family of acyclic splits.

Also deduce uniqueness and map criteria (via cogeneration).
-/

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.LexMod.XP₂
open AG

variable {A : AC} [A.Tensor] {S T R : LexChart}
variable {p : AG.Hom R.X S.X} {q : AG.Hom R.X T.X}
variable {F F' : LexMod S A.G} {G G' : LexMod T A.G} {H H' : LexMod R A.G}
variable {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}
variable {D E K : A.Decor} [K.Lawful] {t : D.Tensor E K}

theorem split_cogen (h : SplitCogen₂ p q) :
    Cogen fun z : S.Obj × T.Obj =>
      (LexChart.Obj.ofVB (splitVB₂ p q z.1.vb z.2.vb) : R.Obj) := by
  intro W
  obtain ⟨U,V,k,f,hf⟩ := h.embed W
  exact ⟨(.ofVB U, .ofVB V),k,f,hf⟩

namespace Forms

variable {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}

theorem unique (h : x.Forms m n o) (hc : SplitCogen₂ p q)
    {o' : BLex.Form A H} (h' : x.Forms m n o') : o = o' := by
  apply BLex.Form.ext_cogen (split_cogen hc)
  rintro ⟨U,V⟩
  have he := congrArg (fun z => z.transport (x.iso U V).symm)
    ((h U V).trans (h' U V).symm)
  rw [AC.Form.transport_transport_symm, AC.Form.transport_transport_symm] at he
  exact he

theorem integral (h : x.Forms m n o) (hc : SplitCogen₂ p q)
    {m' : BLex.Form A F'} {n' : BLex.Form A G'} {o' : BLex.Form A H'} (h' : y.Forms m' n' o')
    {a : F.Hom F'} {b : G.Hom G'} {c : H.Hom H'} (hxy : x.IsMap y a b c)
    (ha : m.Integral m' a) (hb : n.Integral n' b) : o.Integral o' c :=
  (BLex.Form.integral_iff_cogen (split_cogen hc)).mpr fun _ =>
    h.integral_split h' hxy _ _ (ha _) (hb _)

end Forms

namespace Lifts

variable {m : D.Lift F} {n : E.Lift G} {o : K.Lift H}

theorem unique (h : x.Lifts t m n o) (hc : SplitCogen₂ p q)
    {o' : K.Lift H} (h' : x.Lifts t m n o') : o = o' := by
  apply AC.Decor.Lift.ext_cogen (split_cogen hc)
  rintro ⟨U,V⟩
  have he := congrArg (fun z => z.transport (x.iso U V).symm)
    ((h U V).trans (h' U V).symm)
  rw [AC.Decor.Mark.transport_symm, AC.Decor.Mark.transport_symm] at he
  exact he

theorem allows [t.Lawful] (h : x.Lifts t m n o) (hc : SplitCogen₂ p q)
    {m' : D.Lift F'} {n' : E.Lift G'} {o' : K.Lift H'} (h' : y.Lifts t m' n' o')
    {a : F.Hom F'} {b : G.Hom G'} {c : H.Hom H'} (hxy : x.IsMap y a b c)
    (ha : m.Allows m' a) (hb : n.Allows n' b) : o.Allows o' c :=
  (AC.Decor.Lift.allows_iff_cogen (split_cogen hc)).mpr fun _ =>
    h.allows_split h' hxy _ _ (ha _) (hb _)

end Lifts

variable {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}

/-- Partial matching on the common acyclic locus. -/
def Coats (x : XP₂ p q F G H) (t : D.Tensor E K)
    (d : D.Coat m) (e : E.Coat n) (c : K.Coat o) : Prop :=
  ∀ U V hu hv hw,
    (c.on _ hw).transport (x.iso U V) = t.map (d.obj U hu) (e.obj V hv)

section

variable {I : Type*} (U : I → S.Obj) (V : I → T.Obj)
    (hc : VB.Cogen (fun i => splitVB₂ p q (U i).vb (V i).vb))
    (hm : ∀ i, m.Acyclic (U i).vb)
    (hn : ∀ i, n.Acyclic (V i).vb)
include hc hm hn

open AC.Decor in
theorem Forms.exists_coat (h : x.Forms m n o) (hS : SplitDense₂ p q)
    (t : D.Tensor E K) [t.Lawful] (d : D.Coat m) (e : E.Coat n) :
    ∃ c : K.Coat o, x.Coats t d e c := by
  let J := {U : S.Obj // m.Acyclic U.vb} × {V : T.Obj // n.Acyclic V.vb}
  let b (z : J) : R.Obj := .ofVB (splitVB₂ p q z.1.val.vb z.2.val.vb)
  let mark (z : J) : K.Mark (H.obj (b z)) :=
    (t.map (d.obj _ z.1.property) (e.obj _ z.2.property)).transport
      (x.iso z.1.val z.2.val).symm
  have cg : Cogen b := by
    intro W
    obtain ⟨i,k,f,hf⟩ := hc W
    exact ⟨(⟨_,hm i⟩, ⟨_,hn i⟩),k,f,hf⟩
  have hf (z : J) : (mark z).form = o.obj (b z) := by
    unfold mark
    rw [Mark.form_transport, t.form_map, d.form_obj, e.form_obj, ← h,
      AC.Form.transport_transport_symm]
  have ha (z z' : J) :
      ∀ f, (mark z).Allows (mark z') (H.map (b z) (b z') f) := by
    refine hS.induction _ (fun a b => ?_) ?_
    · show (mark z).Allows (mark z') (H.hom ((a.pull p).tensor (b.pull q)))
      unfold mark
      rw [Mark.allows_transport_iff, Obj.Iso.symm_symm, Mark.transport_allows_iff,
        x.naturality z.1.val _ z.2.val, Obj.Hom.assoc]
      simpa only [Obj.Iso.hom_symm_comp, Obj.Hom.comp_id] using t.allows
        (d.map_allows _ _ z.1.property z'.1.property a)
        (e.map_allows _ _ z.2.property z'.2.property b)
    · intro _ _ h h'
      rw [H.map_add]
      exact h.add h'
  obtain ⟨c,hc⟩ := Coat.exists_of_cogen o cg mark hf ha
  refine ⟨c, fun U V hu hv hw => ?_⟩
  have he := congrArg (fun z => z.transport (x.iso U V))
    (hc (⟨U,hu⟩, ⟨V,hv⟩) hw)
  have hz := Mark.transport_symm (t.map (d.obj U hu) (e.obj V hv)) (x.iso U V).symm
  rw [Obj.Iso.symm_symm] at hz
  exact he.trans hz

variable {d : D.Coat m} {e : E.Coat n} {c : K.Coat o}

theorem Coats.push_form_eq (h : x.Coats t d e c)
    (ho : ∀ i, o.Acyclic (splitVB₂ p q (U i).vb (V i).vb))
    {K' : A.Decor} [K'.Lawful] (s : K.Push K') [s.Lawful]
    {m' : BLex.Form A F} {n' : BLex.Form A G} {o' : BLex.Form A H}
    (h' : x.Forms m' n' o')
    (hs : ∀ i,
      (s.map (t.map (d.obj _ (hm i)) (e.obj _ (hn i)))).form =
        (m'.obj (U i)).tens (n'.obj (V i))) :
    ∀ W hw, (s.map (c.obj W hw)).form = o'.obj W := by
  refine c.push_form_eq_of_cogen s
    (b := fun i => .ofVB (splitVB₂ p q (U i).vb (V i).vb)) hc ho o' ?_
  intro i
  specialize hs i
  rw [← h _ _ (hm i) (hn i) (ho i), s.map_transport, AC.Decor.Mark.form_transport,
    ← h'] at hs
  have he := congrArg (fun L => L.transport (x.iso _ _).symm) hs
  rw [AC.Form.transport_transport_symm, AC.Form.transport_transport_symm] at he
  exact he

end

theorem Forms.exists_lift {d : D.Lift F} {e : E.Lift G}
    (h : x.Forms d.form e.form o) (hS : SplitDense₂ p q)
    (ho : o.Exact) (t : D.Tensor E K) [t.Lawful] :
    ∃ k : K.Lift H, k.form = o ∧ x.Lifts t d e k := by
  obtain ⟨c,hc⟩ := h.exists_coat Prod.fst Prod.snd
    (split_cogen hS.toSplitCogen₂)
    (fun _ => d.exact_form _) (fun _ => e.exact_form _) hS t d.coat e.coat
  exact ⟨c.lift ho,c.form_lift ho,
    fun U V => hc U V (d.exact_form _) (e.exact_form _) (ho _)⟩

end OAI.NumberTheory.BSD.LexMod.XP₂

namespace OAI.NumberTheory.BSD.AC.Decor.Lift

variable {A : AC} {D : A.Decor} [D.Lawful]
variable {S : LexChart} {G H : LexMod S A.G}
variable {I : Type*}

theorem exists_of_coker {b : I → S.Obj} (hb : LexMod.Cogen b)
    (y : ∀ i, D.Mark (G.obj (b i)))
    (ha : ∀ i j g, (y i).Allows (y j) (G.map (b i) (b j) g))
    (q : G.Hom H) {m : BLex.Form A H} (hm : m.Exact)
    (hq : ∀ i, (y i).form.Projects (m.obj (b i)) (q.app (b i)))
    (hc : ∀ i, ∃ X, ∃ x : D.Mark X, ∃ f,
      x.Allows (y i) f ∧ x.form.IsStrict (y i).form f ∧ f.RExact (q.app (b i))) :
    ∃ d : D.Lift H, d.form = m ∧ ∀ i, (y i).Allows (d.obj (b i)) (q.app (b i)) := by
  choose X x f h s e using hc
  choose z a p using fun i => (h i).exists_coker (s i) (e i)
  have ha' i j g : (z i).Allows (z j) (H.map (b i) (b j) g) := by
    apply (a i).cancel_epi (p i)
    rw [← q.naturality]
    exact (a j).comp (ha i j g)
  obtain ⟨d,hd,k⟩ := exists_of_cogen hm hb z (fun i => (p i).eq (hq i)) ha'
  exact ⟨d,hd, fun i => by rw [k]; exact a i⟩

end OAI.NumberTheory.BSD.AC.Decor.Lift
